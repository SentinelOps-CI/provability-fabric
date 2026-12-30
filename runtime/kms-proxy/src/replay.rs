// SPDX-License-Identifier: Apache-2.0
//! Grant reservations on a durable, local SQLite volume shared by proxy processes.
use super::{AttestationToken, OffsetDateTime, StatusCode};
use anyhow::{ensure, Result};
use sha2::{Digest, Sha256};
use sqlx::sqlite::{SqliteConnectOptions, SqlitePool, SqlitePoolOptions, SqliteSynchronous};
use std::path::Path;

pub(super) struct Ledger(SqlitePool);

impl Ledger {
    pub(super) async fn open(path: &Path, initialize: bool) -> Result<Self> {
        ensure!(path.is_absolute(), "KMS_REPLAY_DB must be an absolute path");
        if initialize {
            // Exclusive creation prevents accidentally resetting a live ledger.
            std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(path)?;
        }
        let options = SqliteConnectOptions::new()
            .filename(path)
            .create_if_missing(false)
            .synchronous(SqliteSynchronous::Full)
            .busy_timeout(std::time::Duration::from_secs(3));
        let pool = SqlitePoolOptions::new()
            .max_connections(1)
            .connect_with(options)
            .await?;
        if initialize {
            let mut tx = pool.begin_with("BEGIN IMMEDIATE").await?;
            for statement in [
                "CREATE TABLE replay_clock (id INTEGER PRIMARY KEY CHECK(id=1), last_ns INTEGER NOT NULL)",
                "INSERT INTO replay_clock VALUES (1, 0)",
                "CREATE TABLE reservations (digest BLOB PRIMARY KEY NOT NULL, issued_ns INTEGER NOT NULL)",
                "CREATE INDEX by_issue ON reservations(issued_ns)",
            ] {
                sqlx::query(statement).execute(&mut *tx).await?;
            }
            tx.commit().await?;
        }
        sqlx::query("SELECT last_ns FROM replay_clock WHERE id=1")
            .fetch_one(&pool)
            .await?;
        sqlx::query("SELECT digest, issued_ns FROM reservations LIMIT 0")
            .execute(&pool)
            .await?;
        Ok(Self(pool))
    }

    pub(super) async fn reserve(&self, grant: &AttestationToken) -> StatusCode {
        match self
            .try_reserve(grant, 65_536, OffsetDateTime::now_utc)
            .await
        {
            Ok(status) => status,
            Err(error) => {
                tracing::error!(%error, "grant ledger unavailable");
                StatusCode::SERVICE_UNAVAILABLE
            }
        }
    }

    async fn try_reserve(
        &self,
        grant: &AttestationToken,
        limit: i64,
        clock: impl FnOnce() -> OffsetDateTime,
    ) -> Result<StatusCode> {
        // Acquire the writer lock before checking freshness. Never call the
        // provider until the reservation has been committed to stable storage.
        let mut tx = self.0.begin_with("BEGIN IMMEDIATE").await?;
        let now = clock();
        let ns = i64::try_from(now.unix_timestamp_nanos())?;
        let last: i64 = sqlx::query_scalar("SELECT last_ns FROM replay_clock WHERE id=1")
            .fetch_one(&mut *tx)
            .await?;
        if ns < last {
            return Ok(StatusCode::SERVICE_UNAVAILABLE);
        }
        let cutoff = now - time::Duration::minutes(1);
        if grant.timestamp <= cutoff || grant.timestamp > now {
            return Ok(StatusCode::FORBIDDEN);
        }
        sqlx::query("UPDATE replay_clock SET last_ns=? WHERE id=1")
            .bind(ns)
            .execute(&mut *tx)
            .await?;
        sqlx::query("DELETE FROM reservations WHERE issued_ns<=?")
            .bind(i64::try_from(cutoff.unix_timestamp_nanos())?)
            .execute(&mut *tx)
            .await?;
        let digest = Sha256::digest(grant.token.as_bytes()).to_vec();
        let duplicate: bool =
            sqlx::query_scalar("SELECT EXISTS(SELECT 1 FROM reservations WHERE digest=?)")
                .bind(&digest)
                .fetch_one(&mut *tx)
                .await?;
        let status = if duplicate {
            StatusCode::CONFLICT
        } else if sqlx::query_scalar::<_, i64>("SELECT count(*) FROM reservations")
            .fetch_one(&mut *tx)
            .await?
            >= limit
        {
            StatusCode::SERVICE_UNAVAILABLE
        } else {
            sqlx::query("INSERT INTO reservations(digest, issued_ns) VALUES (?, ?)")
                .bind(digest)
                .bind(i64::try_from(grant.timestamp.unix_timestamp_nanos())?)
                .execute(&mut *tx)
                .await?;
            StatusCode::OK
        };
        tx.commit().await?;
        Ok(status)
    }

    #[cfg(test)]
    pub(super) async fn at(&self, now: OffsetDateTime, grant: &AttestationToken) -> StatusCode {
        self.try_reserve(grant, 1, || now).await.unwrap()
    }
}
