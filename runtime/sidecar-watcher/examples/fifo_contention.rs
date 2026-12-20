// SPDX-License-Identifier: Apache-2.0
//! Matched, fixed-work throughput experiment. Run in release mode.
//! Each consumer has a fixed quota so there is no shared progress counter.
//! Report the slowest worker completion, including queue retries and scheduling.
//! Compilation, thread creation, queue construction and validation are untimed.

use crossbeam_queue::ArrayQueue;
use sidecar_watcher::concurrency::LockFreeRingBuffer;
use std::sync::Barrier;
use std::thread;
use std::time::Instant;

const ITEMS: usize = 100_000;
const ROUNDS: usize = 10;

trait Queue: Sync {
    fn send(&self, value: usize) -> Result<(), usize>;
    fn receive(&self) -> Option<usize>;
}

impl Queue for LockFreeRingBuffer<usize> {
    fn send(&self, value: usize) -> Result<(), usize> {
        self.push(value)
    }

    fn receive(&self) -> Option<usize> {
        self.pop()
    }
}

impl Queue for ArrayQueue<usize> {
    fn send(&self, value: usize) -> Result<(), usize> {
        self.push(value)
    }

    fn receive(&self) -> Option<usize> {
        self.pop()
    }
}

fn measure(queue: &impl Queue, producers: usize, consumers: usize) -> (u128, u64, u64) {
    assert_eq!(ITEMS % producers, 0);
    assert_eq!(ITEMS % consumers, 0);
    let per_writer = ITEMS / producers;
    let per_reader = ITEMS / consumers;
    let ready = &Barrier::new(producers + consumers + 1);
    let start = &Barrier::new(producers + consumers + 1);

    thread::scope(|scope| {
        let mut writers = Vec::new();
        let mut readers = Vec::new();
        for producer in 0..producers {
            writers.push(scope.spawn(move || {
                let mut retries = 0u64;
                ready.wait();
                start.wait();
                for offset in 0..per_writer {
                    let value = producer * per_writer + offset;
                    while let Err(rejected) = queue.send(value) {
                        assert_eq!(rejected, value);
                        retries += 1;
                        thread::yield_now();
                    }
                }
                (Instant::now(), retries)
            }));
        }
        for _ in 0..consumers {
            readers.push(scope.spawn(move || {
                let mut values = Vec::with_capacity(per_reader);
                let mut retries = 0u64;
                ready.wait();
                start.wait();
                while values.len() < per_reader {
                    match queue.receive() {
                        Some(value) => values.push(value),
                        None => {
                            retries += 1;
                            thread::yield_now();
                        }
                    }
                }
                (Instant::now(), retries, values)
            }));
        }

        ready.wait();
        let began = Instant::now();
        start.wait();
        let mut finished = began;
        let mut full = 0;
        let mut empty = 0;
        for writer in writers {
            let (end, retries) = writer.join().unwrap();
            finished = finished.max(end);
            full += retries;
        }
        let mut batches = Vec::new();
        for reader in readers {
            let (end, retries, values) = reader.join().unwrap();
            finished = finished.max(end);
            empty += retries;
            batches.push(values);
        }
        assert_eq!(queue.receive(), None);

        // Each reader observes a subsequence of each writer's ordered stream.
        // Completion order across readers is not a valid dequeue order.
        let mut seen = vec![false; ITEMS];
        for batch in batches {
            let mut last = vec![None; producers];
            for value in batch {
                assert!(value < ITEMS && !seen[value], "invalid or duplicate value {value}");
                seen[value] = true;
                let writer = value / per_writer;
                if let Some(previous) = last[writer] {
                    assert!(previous < value, "producer order violation");
                }
                last[writer] = Some(value);
            }
        }
        assert!(seen.into_iter().all(|present| present));
        (finished.duration_since(began).as_nanos(), full, empty)
    })
}

fn main() {
    assert!(!cfg!(debug_assertions), "use --release");
    println!("implementation,slots,producers,consumers,round,position,items,elapsed_ns,full,empty");
    for round in 0..ROUNDS {
        for slots in [32, 1024] {
            for (p, c) in [(1, 1), (4, 1), (4, 4)] {
                for position in 0..2 {
                    let (name, (ns, full, empty)) = if (round + position) % 2 == 0 {
                        let queue = LockFreeRingBuffer::new(slots);
                        assert_eq!(queue.slot_capacity(), slots);
                        ("ring", measure(&queue, p, c))
                    } else {
                        ("crossbeam", measure(&ArrayQueue::new(slots - 1), p, c))
                    };
                    println!("{name},{slots},{p},{c},{round},{position},{ITEMS},{ns},{full},{empty}");
                }
            }
        }
    }
}
