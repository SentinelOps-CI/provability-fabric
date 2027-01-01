/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright 2025 Provability-Fabric Contributors
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

use arc_swap::ArcSwap;
use crossbeam_queue::ArrayQueue;
use parking_lot::RwLock;
use std::hash::{BuildHasher, Hash, RandomState};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

/// Bounded multi-producer, multi-consumer FIFO. Preserve the historical
/// reserved slot, including the zero-usable-slot case (ArrayQueue requires
/// a nonzero capacity). Values move through the queue without cloning.
pub struct LockFreeRingBuffer<T> {
    queue: Option<ArrayQueue<T>>,
    capacity: usize,
}

impl<T> LockFreeRingBuffer<T> {
    pub fn new(capacity: usize) -> Self {
        let capacity = capacity
            .checked_next_power_of_two()
            .expect("ring capacity overflow");
        Self {
            queue: (capacity > 1).then(|| ArrayQueue::new(capacity - 1)),
            capacity,
        }
    }

    /// Number of slots including the reserved slot.
    pub fn slot_capacity(&self) -> usize {
        self.capacity
    }

    /// Return the unmodified item if the queue is full.
    #[inline]
    pub fn push(&self, item: T) -> Result<(), T> {
        match &self.queue {
            Some(queue) => queue.push(item),
            None => Err(item),
        }
    }

    #[inline]
    pub fn pop(&self) -> Option<T> {
        self.queue.as_ref()?.pop()
    }

    /// Snapshot only. Concurrent producers and consumers can change it immediately.
    #[inline]
    pub fn len(&self) -> usize {
        self.queue.as_ref().map_or(0, ArrayQueue::len)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn is_full(&self) -> bool {
        self.len() == self.capacity - 1
    }
}

/// Event ingress backed by a bounded FIFO.
pub struct EventIngress<T> {
    ring_buffer: Arc<LockFreeRingBuffer<T>>,
    worker_handles: Vec<thread::JoinHandle<()>>,
    shutdown_flag: Arc<std::sync::atomic::AtomicBool>,
}

impl<T: Send + 'static> EventIngress<T> {
    /// Create new event ingress with worker threads
    pub fn new(capacity: usize, worker_count: usize) -> Self {
        let ring_buffer = Arc::new(LockFreeRingBuffer::new(capacity));
        let mut worker_handles = Vec::new();

        // Create a shared shutdown flag instead of cloning the receiver
        let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));

        for worker_id in 0..worker_count {
            let ring_buffer = Arc::clone(&ring_buffer);
            let shutdown_flag = Arc::clone(&shutdown_flag);

            let handle = thread::spawn(move || {
                Self::worker_loop_with_flag(worker_id, ring_buffer, shutdown_flag);
            });

            worker_handles.push(handle);
        }

        Self {
            ring_buffer,
            worker_handles,
            shutdown_flag,
        }
    }

    /// Submit event for processing (hot path)
    #[inline(always)]
    pub fn submit_event(&self, event: T) -> Result<(), T> {
        self.ring_buffer.push(event)
    }

    /// Get current queue size
    pub fn queue_size(&self) -> usize {
        self.ring_buffer.len()
    }

    /// Check if queue is full
    pub fn is_full(&self) -> bool {
        self.ring_buffer.is_full()
    }

    /// Shutdown event ingress
    pub fn shutdown(self) -> Result<(), Box<dyn std::error::Error>> {
        // Set shutdown flag
        self.shutdown_flag
            .store(true, std::sync::atomic::Ordering::Relaxed);

        // Wait for all workers to finish
        for handle in self.worker_handles {
            let _ = handle.join();
        }

        Ok(())
    }

    /// Worker loop for processing events with shutdown flag
    fn worker_loop_with_flag(
        worker_id: usize,
        ring_buffer: Arc<LockFreeRingBuffer<T>>,
        shutdown_flag: Arc<std::sync::atomic::AtomicBool>,
    ) {
        let mut processed_count = 0;
        let mut last_yield_time = Instant::now();

        loop {
            // Check for shutdown signal
            if shutdown_flag.load(std::sync::atomic::Ordering::Relaxed) {
                break;
            }

            // Process events from ring buffer
            let mut batch_count = 0;
            while let Some(_event) = ring_buffer.pop() {
                // Process the event here
                // For now, just count it
                batch_count += 1;
                processed_count += 1;

                // Yield periodically to avoid starving other threads
                if batch_count >= 100 || last_yield_time.elapsed() >= Duration::from_micros(50) {
                    thread::yield_now();
                    last_yield_time = Instant::now();
                    batch_count = 0;
                }
            }

            // If no events, yield to avoid busy waiting
            if batch_count == 0 {
                thread::yield_now();
            }
        }

        println!("Worker {} processed {} events", worker_id, processed_count);
    }
}

/// Epoch-based policy management with ArcSwap
pub struct EpochPolicyManager<T> {
    current_policy: ArcSwap<T>,
    epoch: AtomicUsize,
    update_notify: Arc<RwLock<Vec<mpsc::Sender<()>>>>,
}

impl<T: Clone> EpochPolicyManager<T> {
    /// Create new epoch policy manager
    pub fn new(initial_policy: T) -> Self {
        Self {
            current_policy: ArcSwap::new(Arc::new(initial_policy)),
            epoch: AtomicUsize::new(0),
            update_notify: Arc::new(RwLock::new(Vec::new())),
        }
    }

    /// Get current policy (lock-free read)
    #[inline(always)]
    pub fn get_policy(&self) -> Arc<T> {
        self.current_policy.load().clone()
    }

    /// Update policy with new epoch (atomic)
    pub fn update_policy(&self, new_policy: T) -> usize {
        let new_epoch = self.epoch.fetch_add(1, Ordering::SeqCst) + 1;
        self.current_policy.store(Arc::new(new_policy));

        // Notify all subscribers
        let notify_list = self.update_notify.read();
        for sender in notify_list.iter() {
            let _ = sender.send(());
        }

        new_epoch
    }

    /// Subscribe to policy updates
    pub fn subscribe(&self) -> mpsc::Receiver<()> {
        let (tx, rx) = mpsc::channel();
        let mut notify_list = self.update_notify.write();
        notify_list.push(tx);
        rx
    }

    /// Get current epoch
    pub fn current_epoch(&self) -> usize {
        self.epoch.load(Ordering::SeqCst)
    }
}

type BucketEntries<K, V> = Vec<(K, V)>;

/// Concurrent map with a reader-writer lock per bucket. The historical
/// type name is retained for callers. Equal keys must hash identically.
pub struct LockFreeHashMap<K, V> {
    buckets: Vec<Arc<RwLock<BucketEntries<K, V>>>>,
    hasher: RandomState,
    bucket_count: usize,
    mask: usize,
}

impl<K, V> LockFreeHashMap<K, V> {
    /// Create a map with at least one bucket.
    pub fn new(capacity: usize) -> Self {
        let bucket_count = capacity.next_power_of_two();
        let buckets = (0..bucket_count)
            .map(|_| Arc::new(RwLock::new(Vec::new())))
            .collect();

        Self {
            buckets,
            hasher: RandomState::new(),
            bucket_count,
            mask: bucket_count - 1,
        }
    }

    /// Number of hash buckets backing this map.
    pub fn bucket_count(&self) -> usize {
        self.bucket_count
    }
}

impl<K: PartialEq + Hash, V: Clone> LockFreeHashMap<K, V> {
    /// Get a snapshot of the value under the bucket read lock.
    #[inline(always)]
    pub fn get(&self, key: &K) -> Option<V> {
        let bucket_index = self.hash_key(key) & self.mask;
        let bucket = &self.buckets[bucket_index];
        let bucket_guard = bucket.read();

        for (k, v) in bucket_guard.iter() {
            if k == key {
                return Some(v.clone());
            }
        }

        None
    }

    /// Insert key-value pair
    pub fn insert(&self, key: K, value: V) {
        let bucket_index = self.hash_key(&key) & self.mask;
        let bucket = &self.buckets[bucket_index];
        let mut bucket_guard = bucket.write();

        // Check if key already exists
        for (k, v) in bucket_guard.iter_mut() {
            if k == &key {
                *v = value;
                return;
            }
        }

        // Add new entry
        bucket_guard.push((key, value));
    }

    /// Remove key-value pair
    pub fn remove(&self, key: &K) -> Option<V> {
        let bucket_index = self.hash_key(key) & self.mask;
        let bucket = &self.buckets[bucket_index];
        let mut bucket_guard = bucket.write();

        for (i, (k, v)) in bucket_guard.iter().enumerate() {
            if k == key {
                let value = v.clone();
                bucket_guard.remove(i);
                return Some(value);
            }
        }

        None
    }

    /// Hash key to bucket index
    #[inline(always)]
    fn hash_key(&self, key: &K) -> usize {
        // All operations on this map must share the same random seed.
        self.hasher.hash_one(key) as usize
    }
}

/// Performance metrics for concurrency operations
#[derive(Debug, Default)]
pub struct ConcurrencyMetrics {
    pub events_processed: AtomicUsize,
    pub events_dropped: AtomicUsize,
    pub average_processing_time: AtomicUsize, // in microseconds
    pub queue_size: AtomicUsize,
    pub policy_updates: AtomicUsize,
}

impl ConcurrencyMetrics {
    /// Record event processing
    pub fn record_event_processed(&self, processing_time: Duration) {
        self.events_processed.fetch_add(1, Ordering::Relaxed);
        let time_us = processing_time.as_micros() as usize;
        self.average_processing_time
            .store(time_us, Ordering::Relaxed);
    }

    /// Record dropped event
    pub fn record_event_dropped(&self) {
        self.events_dropped.fetch_add(1, Ordering::Relaxed);
    }

    /// Record policy update
    pub fn record_policy_update(&self) {
        self.policy_updates.fetch_add(1, Ordering::Relaxed);
    }

    /// Get metrics snapshot
    pub fn snapshot(&self) -> ConcurrencyMetricsSnapshot {
        ConcurrencyMetricsSnapshot {
            events_processed: self.events_processed.load(Ordering::Relaxed),
            events_dropped: self.events_dropped.load(Ordering::Relaxed),
            average_processing_time: self.average_processing_time.load(Ordering::Relaxed),
            queue_size: self.queue_size.load(Ordering::Relaxed),
            policy_updates: self.policy_updates.load(Ordering::Relaxed),
        }
    }
}

/// Snapshot of concurrency metrics
#[derive(Debug, Clone)]
pub struct ConcurrencyMetricsSnapshot {
    pub events_processed: usize,
    pub events_dropped: usize,
    pub average_processing_time: usize,
    pub queue_size: usize,
    pub policy_updates: usize,
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use std::thread;
    use std::time::Duration;

    #[test]
    fn test_lock_free_ring_buffer() {
        let buffer = LockFreeRingBuffer::new(8);

        // Test basic operations
        assert!(buffer.is_empty());
        assert!(!buffer.is_full());

        // Push items
        for i in 0..7 {
            assert!(buffer.push(i).is_ok());
        }

        assert!(!buffer.is_empty());
        assert!(buffer.is_full());

        // Try to push when full
        assert!(buffer.push(99).is_err());

        // Pop items
        for i in 0..7 {
            assert_eq!(buffer.pop(), Some(i));
        }

        assert!(buffer.is_empty());
        assert_eq!(buffer.pop(), None);
    }

    #[test]
    fn fifo_matches_reference_for_short_histories() {
        use sha2::{Digest, Sha256};
        use std::fmt::Write;

        // scripts/verify-lean.sh regenerates the same transcript from Lean.
        let mut digest = Sha256::new();
        for capacity in [0, 1, 2, 3, 5, 8] {
            for history in 0..1024 {
                let queue = LockFreeRingBuffer::new(capacity);
                let mut expected = Vec::new();
                let slots = capacity.next_power_of_two();
                assert_eq!(queue.slot_capacity(), slots);
                let mut row = format!("{capacity},{slots},{history}");
                for i in 0..10 {
                    if history & (1 << i) == 0 {
                        let outcome = queue.push(i);
                        if expected.len() == slots - 1 {
                            assert_eq!(outcome, Err(i));
                        } else {
                            assert_eq!(outcome, Ok(()));
                            expected.push(i);
                        }
                        match outcome {
                            Ok(()) => row.push_str(",A"),
                            Err(x) => write!(row, ",R{x}").unwrap(),
                        }
                    } else {
                        let item = (!expected.is_empty()).then(|| expected.remove(0));
                        let outcome = queue.pop();
                        assert_eq!(outcome, item);
                        match outcome {
                            Some(x) => write!(row, ",P{x}").unwrap(),
                            None => row.push_str(",E"),
                        }
                    }
                    write!(row, ":{}", queue.len()).unwrap();
                    assert_eq!(queue.len(), expected.len());
                    assert_eq!(queue.is_empty(), expected.is_empty());
                    assert_eq!(queue.is_full(), expected.len() == slots - 1);
                }
                row.push('\n');
                digest.update(row.as_bytes());
                for item in expected {
                    assert_eq!(queue.pop(), Some(item));
                }
                assert_eq!(queue.pop(), None);
            }
        }
        assert_eq!(
            format!("{:x}", digest.finalize()),
            include_str!("../fifo-traces.sha256").trim()
        );
    }

    // ID 0/1 pushes 1/2, ID 2/3 pops. Zero denotes rejection or an empty pop.
    // These calls are bracketed by a single sequentially consistent clock.
    #[derive(Debug, Clone, Copy)]
    struct ObservedCall {
        start: usize,
        end: usize,
        reply: usize,
    }

    fn fifo_witness(
        cases: &[Vec<usize>],
        limit: usize,
        initial: usize,
        calls: &[ObservedCall; 4],
        pending: &[usize],
    ) -> bool {
        cases.iter().any(|row| {
            if row[..2] != [limit, initial]
                || &row[10..] != pending
                || row[6..10] != calls.map(|c| c.reply)
            {
                return false;
            }
            // An earlier entry in this proposed order cannot have started
            // after a later entry finished. Overlapping calls allow either order.
            let order = &row[2..6];
            order.iter().enumerate().all(|(i, &id)| {
                order[i + 1..]
                    .iter()
                    .all(|&later| calls[id].start < calls[later].end)
            })
        })
    }

    #[test]
    fn fifo_concurrent_histories_match_lean() {
        use std::collections::BTreeSet;
        use std::sync::Barrier;

        let mut keys = BTreeSet::new();
        let cases: Vec<Vec<usize>> = include_str!("../fifo-concurrent.csv")
            .lines()
            .map(|line| {
                let row: Vec<usize> = line.split(',').map(|x| x.parse().unwrap()).collect();
                assert!(row.len() >= 10);
                assert!([0, 1, 3].contains(&row[0]) && row[1] <= row[0]);
                let mut ids = row[2..6].to_vec();
                ids.sort_unstable();
                assert_eq!(ids, [0, 1, 2, 3]);
                assert!(keys.insert(row[..6].to_vec()));
                row
            })
            .collect();
        assert_eq!(cases.len(), 7 * 24);

        // A reversed delivery could match if both pushes overlapped. These
        // intervals force the first push to precede the second.
        let mut calls = std::array::from_fn(|i| ObservedCall {
            start: 4 * i,
            end: 4 * i + 1,
            reply: [1, 1, 1, 2][i],
        });
        assert!(fifo_witness(&cases, 3, 0, &calls, &[]));
        assert!(!fifo_witness(&cases, 3, 0, &calls, &[1]));
        calls[2].reply = 2;
        calls[3].reply = 1;
        assert!(!fifo_witness(&cases, 3, 0, &calls, &[]));
        calls[0].end = 6;
        assert!(fifo_witness(&cases, 3, 0, &calls, &[]));

        for limit in [0, 1, 3] {
            for initial in 0..=limit {
                for _ in 0..16 {
                    let queue = LockFreeRingBuffer::new(limit + 1);
                    for i in 0..initial {
                        queue.push(10 + i).unwrap();
                    }
                    let ready = Barrier::new(4);
                    let clock = AtomicUsize::new(0);
                    let observe = |id: usize| {
                        ready.wait();
                        let start = clock.fetch_add(1, Ordering::SeqCst);
                        let reply = if id < 2 {
                            match queue.push(id + 1) {
                                Ok(()) => 1,
                                Err(item) => {
                                    assert_eq!(item, id + 1);
                                    0
                                }
                            }
                        } else {
                            queue.pop().unwrap_or(0)
                        };
                        let end = clock.fetch_add(1, Ordering::SeqCst);
                        ObservedCall { start, end, reply }
                    };
                    let calls = thread::scope(|scope| {
                        let observe = &observe;
                        [0, 1, 2, 3]
                            .map(|id| scope.spawn(move || observe(id)))
                            .map(|handle| handle.join().unwrap())
                    });
                    let len = queue.len();
                    assert!(len <= limit);
                    let pending: Vec<_> = (0..len).map(|_| queue.pop().unwrap()).collect();
                    assert_eq!(queue.pop(), None);
                    assert!(
                        fifo_witness(&cases, limit, initial, &calls, &pending),
                        "limit={limit} initial={initial} calls={calls:?} pending={pending:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn fifo_transfers_ownership_without_retaining_a_copy() {
        let queue = LockFreeRingBuffer::new(2);
        let item = Arc::new(42);
        let weak = Arc::downgrade(&item);
        queue.push(item).unwrap();
        assert_eq!(queue.push(Arc::new(7)).unwrap_err().as_ref(), &7);
        let popped = queue.pop().unwrap();
        assert!(weak.ptr_eq(&Arc::downgrade(&popped)));
        drop(popped);
        assert!(weak.upgrade().is_none());
        assert!(queue.is_empty());
    }

    #[test]
    fn test_concurrent_ring_buffer() {
        // Count alone misses a duplicate paired with a loss. Check every ID.
        let queue = LockFreeRingBuffer::new(32);
        let start = Instant::now();
        let deadline = start + Duration::from_secs(10);
        thread::scope(|scope| {
            for producer in 0..4 {
                let queue = &queue;
                scope.spawn(move || {
                    for i in 0..1000 {
                        while queue.push(producer * 1000 + i).is_err() {
                            assert!(Instant::now() < deadline, "producer stalled");
                            thread::yield_now();
                        }
                    }
                });
            }
            let consumers: Vec<_> = (0..2)
                .map(|_| {
                    scope.spawn(|| {
                        let mut ids = Vec::new();
                        while ids.len() < 2000 {
                            if let Some(id) = queue.pop() {
                                ids.push(id);
                            } else {
                                assert!(Instant::now() < deadline, "consumer stalled");
                                thread::yield_now();
                            }
                        }
                        ids
                    })
                })
                .collect();
            let mut ids: Vec<_> = consumers
                .into_iter()
                .flat_map(|h| h.join().unwrap())
                .collect();
            // Includes worker creation and joins. Check the deliveries before
            // emitting a descriptive measurement. No throughput threshold.
            let elapsed = start.elapsed();
            ids.sort_unstable();
            assert!(ids.into_iter().eq(0..4000));
            println!(
                "\nfifo_mpmc producers=4 consumers=2 items=4000 wall_ns={}",
                elapsed.as_nanos()
            );
        });
        assert!(queue.is_empty());
    }

    #[test]
    fn test_epoch_policy_manager() {
        let manager = EpochPolicyManager::new("initial_policy".to_string());

        // Test initial policy
        let policy = manager.get_policy();
        assert_eq!(*policy, "initial_policy");
        assert_eq!(manager.current_epoch(), 0);

        // Test policy update
        let epoch = manager.update_policy("updated_policy".to_string());
        assert_eq!(epoch, 1);

        let policy = manager.get_policy();
        assert_eq!(*policy, "updated_policy");
        assert_eq!(manager.current_epoch(), 1);
    }

    #[test]
    fn test_lock_free_hash_map_across_threads() {
        let map = LockFreeHashMap::new(1024);
        thread::scope(|scope| {
            scope.spawn(|| {
                for i in 0..256 {
                    map.insert(format!("key-{i}"), i);
                }
            });
        });
        for i in 0..256 {
            let key = format!("key-{i}");
            assert_eq!(map.get(&key), Some(i));
            map.insert(key.clone(), i + 1);
            assert_eq!(map.remove(&key), Some(i + 1));
            assert_eq!(map.get(&key), None);
        }
    }

    #[test]
    fn test_lock_free_hash_map_collisions() {
        let map = LockFreeHashMap::new(1);
        map.insert("first", 1);
        map.insert("second", 2);
        map.insert("first", 3);
        assert_eq!(map.remove(&"first"), Some(3));
        assert_eq!(map.get(&"first"), None);
        assert_eq!(map.get(&"second"), Some(2));
    }

    #[test]
    fn test_lock_free_hash_map() {
        let map = LockFreeHashMap::new(16);

        // Test insert and get
        map.insert("key1".to_string(), "value1".to_string());
        map.insert("key2".to_string(), "value2".to_string());

        assert_eq!(map.get(&"key1".to_string()), Some("value1".to_string()));
        assert_eq!(map.get(&"key2".to_string()), Some("value2".to_string()));
        assert_eq!(map.get(&"key3".to_string()), None);

        // Test update
        map.insert("key1".to_string(), "updated_value1".to_string());
        assert_eq!(
            map.get(&"key1".to_string()),
            Some("updated_value1".to_string())
        );

        // Test remove
        assert_eq!(
            map.remove(&"key1".to_string()),
            Some("updated_value1".to_string())
        );
        assert_eq!(map.get(&"key1".to_string()), None);
    }

    #[test]
    fn test_event_ingress() {
        let ingress = EventIngress::new(100, 2);

        // Submit events
        for i in 0..50 {
            assert!(ingress.submit_event(i).is_ok());
        }

        // Wait a bit for processing
        thread::sleep(Duration::from_millis(100));

        // Shutdown
        ingress.shutdown().unwrap();
    }

    // The thread clock brackets the wall timer and includes both timer reads.
    // It is descriptive only. Preemption still counts against the wall limit.
    #[cfg(target_os = "linux")]
    fn thread_ns() -> u128 {
        use rustix::time::{clock_gettime, ClockId};
        let now = clock_gettime(ClockId::ThreadCPUTime);
        now.tv_sec as u128 * 1_000_000_000 + now.tv_nsec as u128
    }

    #[test]
    fn test_performance_benchmark() {
        // No consumer runs while filling. Retrying a failed push would hang.
        let buffer = Arc::new(LockFreeRingBuffer::new(100_000));
        #[cfg(target_os = "linux")]
        let before = thread_ns();
        let start = Instant::now();
        for i in 0..100_000 {
            buffer.push(i).expect("queue filled before capacity");
        }
        let push_duration = start.elapsed();
        #[cfg(target_os = "linux")]
        let push_cpu = thread_ns() - before;

        #[cfg(target_os = "linux")]
        let before = thread_ns();
        let start = Instant::now();
        let mut count = 0;
        while buffer.pop().is_some() {
            count += 1;
        }
        let pop_duration = start.elapsed();
        #[cfg(target_os = "linux")]
        let pop_cpu = thread_ns() - before;
        assert_eq!(count, 100_000);

        // Always record both observations, even if the first misses its limit.
        println!("100k push operations: {:?}", push_duration);
        println!("100k pop operations: {:?}", pop_duration);

        // Diagnostic only. ArrayQueue advances a shared cursor with a CAS.
        // Measure the uncontended primitive separately, after the queue, and
        // never subtract it from the elapsed times or adjust the thresholds.
        let cursor = AtomicUsize::new(0);
        #[cfg(target_os = "linux")]
        let before = thread_ns();
        let start = Instant::now();
        for _ in 0..100_000 {
            let at = cursor.load(Ordering::Relaxed);
            cursor
                .compare_exchange(at, at + 1, Ordering::SeqCst, Ordering::Relaxed)
                .expect("private cursor changed");
        }
        let elapsed = start.elapsed();
        #[cfg(target_os = "linux")]
        let cas_cpu = thread_ns() - before;
        assert_eq!(cursor.load(Ordering::Relaxed), 100_000);
        println!("100k uncontended cursor updates: {:?}", elapsed);

        #[cfg(target_os = "linux")]
        println!(
            "fifo_ns push={} pop={} cas={} push_cpu={push_cpu} pop_cpu={pop_cpu} cas_cpu={cas_cpu}",
            push_duration.as_nanos(),
            pop_duration.as_nanos(),
            elapsed.as_nanos()
        );

        let limit = Duration::from_millis(1);
        assert!(
            push_duration < limit && pop_duration < limit,
            "100k FIFO operations must each finish under 1ms: push {push_duration:?}, pop {pop_duration:?}"
        );
    }
}
