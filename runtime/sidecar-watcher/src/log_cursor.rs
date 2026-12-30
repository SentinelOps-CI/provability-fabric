// SPDX-License-Identifier: Apache-2.0
//! Bounded polling of newline-delimited records. State is local to one watcher.
use std::fs::File;
use std::io::{self, BufRead, BufReader, Read, Seek, SeekFrom};
use std::path::Path;

#[derive(Clone, Copy, Default)]
pub struct LogCursor {
    offset: u64,
    #[cfg(unix)]
    identity: Option<(u64, u64)>,
}

impl LogCursor {
    /// Advance only over complete records. Never sign a prefix of a partial line.
    pub fn poll(mut self, path: &Path) -> io::Result<(Self, Vec<String>)> {
        let mut file = match File::open(path) {
            Ok(file) => file,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok((self, Vec::new())),
            Err(error) => return Err(error),
        };
        let metadata = file.metadata()?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            let identity = (metadata.dev(), metadata.ino());
            if self.identity != Some(identity) {
                self.offset = 0;
                self.identity = Some(identity);
            }
        }
        if metadata.len() < self.offset {
            self.offset = 0;
        }
        file.seek(SeekFrom::Start(self.offset))?;
        let mut reader = BufReader::new(file);
        let mut records = Vec::new();
        const LIMIT: u64 = 1024 * 1024;
        let start = self.offset;
        while records.len() < 1024 && self.offset - start < LIMIT {
            let mut line = String::new();
            let n = reader.by_ref().take(LIMIT + 1).read_line(&mut line)? as u64;
            if n > LIMIT {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "action exceeds 1 MiB",
                ));
            }
            if !line.ends_with('\n') {
                break;
            }
            self.offset += n;
            records.push(line);
        }
        Ok((self, records))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    #[test]
    fn cursor_commits_only_complete_records() -> io::Result<()> {
        let mut file = tempfile::NamedTempFile::new()?;
        file.write_all(b"first\nsec")?;
        let (cursor, lines) = LogCursor::default().poll(file.path())?;
        assert_eq!(lines, ["first\n"]);
        assert!(cursor.poll(file.path())?.1.is_empty());
        file.write_all(b"ond\n")?;
        let (cursor, lines) = cursor.poll(file.path())?;
        assert_eq!(lines, ["second\n"]);
        std::fs::write(file.path(), b"x\n")?;
        assert_eq!(cursor.poll(file.path())?.1, ["x\n"]);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn cursor_handles_replacement() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("log");
        std::fs::write(&path, b"one\n")?;
        let (cursor, _) = LogCursor::default().poll(&path)?;
        std::fs::rename(&path, dir.path().join("old"))?;
        std::fs::write(&path, b"two\n")?;
        assert_eq!(cursor.poll(&path)?.1, ["two\n"]);
        Ok(())
    }
}
