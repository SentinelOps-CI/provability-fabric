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
use parking_lot::{Mutex, RwLock};
use parking_lot::lock_api::{GuardNoSend, Mutex as ApiMutex, RawMutex};
use std::collections::VecDeque;
use std::collections::hash_map::RandomState;
use std::hash::{BuildHasher, Hash};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::mpsc;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

// Experimental raw lock for short, preallocated FIFO critical sections.
// Keep this private: no user callbacks, blocking work or allocation while held.
// lock_api owns the data access and RAII guard; only the atomic lock word is
// implemented here. This is an unfair mutex, not a lock-free algorithm.
struct ShortSectionMutex(AtomicBool);

impl ShortSectionMutex {
    #[cold]
    #[inline(never)]
    fn lock_slow(&self) {
        let mut attempts = 0usize;
        loop {
            // Test-and-test-and-set avoids repeatedly writing a contended line.
            if !self.0.load(Ordering::Relaxed) && self.try_lock() {
                return;
            }
            if attempts < 32 {
                std::hint::spin_loop();
            } else if attempts < 40 {
                thread::yield_now();
            } else {
                // A preempted holder must not leave waiters spinning forever.
                // Sleep is a scheduling hint, not a fairness or latency guarantee.
                thread::sleep(Duration::from_micros(50));
            }
            attempts = attempts.saturating_add(1);
        }
    }
}

// SAFETY: The only successful acquisition is an atomic false-to-true CAS.
// No second acquisition can succeed until the holder releases the word.
// Acquire synchronizes with the preceding Release store, publishing protected
// data. Relaxed observations never confer ownership. lock_api pairs unlock
// with its unique RAII guard, including during unwind. GuardNoSend keeps
// ownership thread-local. Neither lock path can panic after taking ownership.
unsafe impl RawMutex for ShortSectionMutex {
    const INIT: Self = Self(AtomicBool::new(false));
    type GuardMarker = GuardNoSend;

    #[inline(always)]
    fn lock(&self) {
        if !self.try_lock() {
            self.lock_slow();
        }
    }

    #[inline(always)]
    fn try_lock(&self) -> bool {
        self.0.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok()
    }

    #[inline(always)]
    unsafe fn unlock(&self) {
        // SAFETY: RawMutex's caller contract requires the current acquisition.
        self.0.store(false, Ordering::Release);
    }

    #[inline]
    fn is_locked(&self) -> bool {
        self.0.load(Ordering::Relaxed)
    }
}

/// Bounded concurrent FIFO, using an experimental short-section mutex.
/// Historical type name retained for source compatibility; no lock-free,
/// starvation-free or worst-case time guarantee is claimed.
///
/// Preserve rounded capacity, reserved slot and ownership semantics.
/// The deque is preallocated to the usable limit; accepted pushes never grow
/// it and pop transfers ownership outside the critical section.
pub struct LockFreeRingBuffer<T> {
    buffer: ApiMutex<ShortSectionMutex, VecDeque<T>>,
    capacity: usize,
}

impl<T: Default + Clone> LockFreeRingBuffer<T> {
    pub fn new(capacity: usize) -> Self {
        let actual_capacity = capacity.next_power_of_two();
        Self {
            buffer: ApiMutex::new(VecDeque::with_capacity(actual_capacity - 1)),
            capacity: actual_capacity,
        }
    }

    pub fn slot_capacity(&self) -> usize {
        self.capacity
    }

    #[inline(always)]
    pub fn push(&self, item: T) -> Result<(), T> {
        let mut queue = self.buffer.lock();
        if queue.len() == self.capacity - 1 {
            Err(item)
        } else {
            queue.push_back(item);
            Ok(())
        }
    }

    #[inline(always)]
    pub fn pop(&self) -> Option<T> {
        self.buffer.lock().pop_front()
    }

    /// Linearizable observation; this does not reserve a subsequent operation.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.buffer.lock().len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline(always)]
    pub fn is_full(&self) -> bool {
        self.len() == self.capacity - 1
    }
}

/// Event ingress using a bounded concurrent FIFO.
pub struct EventIngress<T> {
    ring_buffer: Arc<LockFreeRingBuffer<T>>,
    worker_handles: Vec<thread::JoinHandle<()>>,
    shutdown_flag: Arc<std::sync::atomic::AtomicBool>,
}

impl<T: Default + Clone + Send + 'static> EventIngress<T> {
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

/// One coherent policy/epoch observation. Retaining the policy Arc keeps
/// the selected policy alive after later publications.
pub struct PolicySnapshot<T> {
    pub epoch: usize,
    pub policy: Arc<T>,
}

/// Epoch-based policy management with a single atomic snapshot publication.
pub struct EpochPolicyManager<T> {
    snapshot: ArcSwap<PolicySnapshot<T>>,
    // Serialize publishers, including notifications, so publication order
    // matches the assigned epoch order.
    publish_lock: Mutex<()>,
    update_notify: RwLock<Vec<mpsc::Sender<()>>>,
}

impl<T: Clone> EpochPolicyManager<T> {
    pub fn new(initial_policy: T) -> Self {
        Self {
            snapshot: ArcSwap::from_pointee(PolicySnapshot {
                epoch: 0,
                policy: Arc::new(initial_policy),
            }),
            publish_lock: Mutex::new(()),
            update_notify: RwLock::new(Vec::new()),
        }
    }

    /// Obtain policy and epoch from the same immutable publication.
    #[inline]
    pub fn get_snapshot(&self) -> Arc<PolicySnapshot<T>> {
        self.snapshot.load_full()
    }

    /// Compatibility accessor. Use get_snapshot when the epoch also matters:
    /// independent accessor calls may observe different publications.
    #[inline]
    pub fn get_policy(&self) -> Arc<T> {
        Arc::clone(&self.snapshot.load().policy)
    }

    /// Publish a new policy and epoch together. Epoch exhaustion rejects
    /// publication by panicking before mutation, rather than reusing an epoch.
    pub fn update_policy(&self, new_policy: T) -> usize {
        let _publisher = self.publish_lock.lock();
        let new_epoch = self.snapshot.load().epoch.checked_add(1)
            .expect("policy epoch exhausted");
        self.snapshot.store(Arc::new(PolicySnapshot {
            epoch: new_epoch,
            policy: Arc::new(new_policy),
        }));
        // Notifications are wakeups, not a historical snapshot stream.
        self.update_notify.write().retain(|sender| sender.send(()).is_ok());
        new_epoch
    }

    /// Subscribe to future publication wakeups. Read get_snapshot after
    /// subscribing to acquire the current state.
    pub fn subscribe(&self) -> mpsc::Receiver<()> {
        let (tx, rx) = mpsc::channel();
        self.update_notify.write().push(tx);
        rx
    }

    pub fn current_epoch(&self) -> usize {
        self.snapshot.load().epoch
    }
}

type BucketEntries<K, V> = Vec<(K, V)>;

/// Sharded concurrent hash map protected by per-bucket read/write locks.
/// The legacy type name does not imply lock-free progress.
pub struct LockFreeHashMap<K, V> {
    buckets: Vec<Arc<RwLock<BucketEntries<K, V>>>>,
    bucket_count: usize,
    mask: usize,
    hash_builder: RandomState,
}

impl<K: Clone + Eq + Hash, V: Clone> LockFreeHashMap<K, V> {
    /// Create a map using one stable, randomly seeded hash builder.
    pub fn new(capacity: usize) -> Self {
        let bucket_count = capacity.next_power_of_two();
        let buckets = (0..bucket_count)
            .map(|_| Arc::new(RwLock::new(Vec::new())))
            .collect();

        Self {
            buckets,
            bucket_count,
            mask: bucket_count - 1,
            hash_builder: RandomState::new(),
        }
    }

    /// Number of hash buckets backing this map.
    pub fn bucket_count(&self) -> usize {
        self.bucket_count
    }

    /// Get a cloned value under the selected bucket's read lock.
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
        // Equal keys must select the same bucket across calls and threads.
        self.hash_builder.hash_one(key) as usize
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
    fn short_section_mutex_exclusion_publication_and_unwind() {
        use std::panic::{catch_unwind, AssertUnwindSafe};
        let mutex = ApiMutex::<ShortSectionMutex, usize>::new(0);
        let guard = mutex.lock();
        assert!(mutex.try_lock().is_none());
        thread::scope(|scope| {
            let held = scope.spawn(|| assert!(mutex.try_lock().is_none()));
            held.join().unwrap();
        });
        drop(guard);

        // Exercise guard drop during unwind. The increment is committed before
        // panic, so the next acquisition must see it and be able to progress.
        let result = catch_unwind(AssertUnwindSafe(|| {
            let mut guard = mutex.lock();
            *guard = 1;
            panic!("intentional guard unwind");
        }));
        assert!(result.is_err());
        assert_eq!(*mutex.try_lock().expect("released on unwind"), 1);

        let (tx, rx) = mpsc::channel();
        thread::spawn(move || {
            let mutex = Arc::new(mutex);
            let barrier = Arc::new(std::sync::Barrier::new(8));
            let active = Arc::new(AtomicUsize::new(0));
            let mut handles = Vec::new();
            for _ in 0..8 {
                let (mutex, barrier, active) =
                    (Arc::clone(&mutex), Arc::clone(&barrier), Arc::clone(&active));
                handles.push(thread::spawn(move || {
                    barrier.wait();
                    for _ in 0..2000 {
                        let mut guard = mutex.lock();
                        // The separate atomic is an independent overlap oracle.
                        assert_eq!(active.fetch_add(1, Ordering::SeqCst), 0);
                        *guard += 1;
                        assert_eq!(active.fetch_sub(1, Ordering::SeqCst), 1);
                    }
                }));
            }
            for handle in handles { handle.join().unwrap(); }
            assert_eq!(*mutex.lock(), 16001);
            tx.send(()).unwrap();
        });
        rx.recv_timeout(Duration::from_secs(15)).expect("raw mutex exclusion campaign failed or stalled");
        println!("PASS: 16000 contended critical sections, try-lock and unwind controls");
    }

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
    fn test_ring_buffer_exhaustive_bounded_traces() {
        // Compare with an independent sequential list model, including the
        // historical unusable reserved-slot capacities zero and one.
        for capacity in [0usize, 1, 2, 3, 8, 17] {
            for trace in 0u16..1024 {
                let queue = LockFreeRingBuffer::new(capacity);
                let limit = capacity.next_power_of_two() - 1;
                let mut model = Vec::new();
                for step in 0..10 {
                    if trace & (1 << step) != 0 {
                        if model.len() == limit {
                            assert_eq!(queue.push(step), Err(step));
                        } else {
                            model.push(step);
                            assert_eq!(queue.push(step), Ok(()));
                        }
                    } else {
                        let expected = if model.is_empty() { None } else { Some(model.remove(0)) };
                        assert_eq!(queue.pop(), expected);
                    }
                    assert_eq!(queue.len(), model.len());
                    assert_eq!(queue.is_empty(), model.is_empty());
                    assert_eq!(queue.is_full(), model.len() == limit);
                }
            }
        }
    }

    #[test]
    fn test_ring_buffer_transfers_ownership_on_pop() {
        let queue = LockFreeRingBuffer::new(2);
        let value = Arc::new(());
        queue.push(value.clone()).unwrap();
        assert_eq!(Arc::strong_count(&value), 2);
        let returned = queue.pop().unwrap();
        assert!(Arc::ptr_eq(&value, &returned));
        drop(returned);
        assert_eq!(Arc::strong_count(&value), 1);
        queue.push(value.clone()).unwrap();
        let rejected = queue.push(value.clone()).unwrap_err();
        drop(rejected);
        assert_eq!(Arc::strong_count(&value), 2);
        drop(queue);
        assert_eq!(Arc::strong_count(&value), 1);
    }

    #[test]
    fn test_concurrent_ring_buffer() {
        use std::sync::mpsc;

        let buffer = Arc::new(LockFreeRingBuffer::new(1024));
        let (done_tx, done_rx) = mpsc::channel();

        thread::spawn(move || {
            let mut handles = Vec::new();

            // Spawn producer threads
            for thread_id in 0..4 {
                let buffer = Arc::clone(&buffer);
                let handle = thread::spawn(move || {
                    for i in 0..1000 {
                        let value = thread_id * 1000 + i;
                        while buffer.push(value).is_err() {
                            thread::yield_now();
                        }
                    }
                });
                handles.push(handle);
            }

            // Spawn consumer thread
            let buffer_clone = Arc::clone(&buffer);
            let consumer_handle = thread::spawn(move || {
                let mut values = Vec::with_capacity(4000);
                while values.len() < 4000 {
                    if let Some(value) = buffer_clone.pop() {
                        values.push(value);
                    } else {
                        thread::yield_now();
                    }
                }
                values
            });

            for handle in handles {
                handle.join().unwrap();
            }

            let consumed = consumer_handle.join().unwrap();
            let _ = done_tx.send(consumed);
        });

        let consumed = done_rx
            .recv_timeout(Duration::from_secs(10))
            .expect("concurrent ring buffer hung (likely lost items under MPMC race)");
        let mut expected = [0; 4];
        for &value in &consumed {
            let producer = value / 1000;
            assert!(producer < 4);
            assert_eq!(value % 1000, expected[producer]);
            expected[producer] += 1;
        }
        assert_eq!(expected, [1000; 4]);
        let mut sorted = consumed;
        sorted.sort_unstable();
        assert_eq!(sorted, (0..4000).collect::<Vec<_>>());
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum QueueOp {
        Push(usize),
        Pop,
        Len,
        Empty,
        Full,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum QueueResult {
        Push(Result<(), usize>),
        Pop(Option<usize>),
        Len(usize),
        Bool(bool),
    }

    #[derive(Clone, Debug)]
    struct HistoryEntry {
        start: usize,
        end: usize,
        op: QueueOp,
        result: QueueResult,
    }

    fn model_step(model: &mut Vec<usize>, limit: usize, op: QueueOp) -> QueueResult {
        match op {
            QueueOp::Push(value) if model.len() == limit => QueueResult::Push(Err(value)),
            QueueOp::Push(value) => {
                model.push(value);
                QueueResult::Push(Ok(()))
            }
            QueueOp::Pop => QueueResult::Pop(if model.is_empty() {
                None
            } else {
                Some(model.remove(0))
            }),
            QueueOp::Len => QueueResult::Len(model.len()),
            QueueOp::Empty => QueueResult::Bool(model.is_empty()),
            QueueOp::Full => QueueResult::Bool(model.len() == limit),
        }
    }

    // Exhaustive linearization search for a completed bounded history. Only
    // reorder overlapping operations; completed-before-invoked order is fixed.
    fn linearizable(history: &[HistoryEntry], limit: usize, used: u16, model: Vec<usize>) -> bool {
        if used.count_ones() as usize == history.len() {
            return true;
        }
        for (i, entry) in history.iter().enumerate() {
            let bit = 1u16 << i;
            if used & bit != 0 || history.iter().enumerate().any(|(j, prev)| {
                used & (1u16 << j) == 0 && prev.end < entry.start
            }) {
                continue;
            }
            let mut next = model.clone();
            if model_step(&mut next, limit, entry.op) == entry.result
                && linearizable(history, limit, used | bit, next)
            {
                return true;
            }
        }
        false
    }

    #[test]
    fn test_mpmc_bounded_histories() {
        use std::sync::{Barrier, atomic::AtomicUsize};

        // Nonvacuity: a completed successful pop on an initially empty queue
        // cannot be explained by any sequential ordering.
        assert!(!linearizable(&[HistoryEntry {
            start: 0, end: 1, op: QueueOp::Pop, result: QueueResult::Pop(Some(99)),
        }], 1, 0, Vec::new()));
        let (tx, rx) = mpsc::channel();
        thread::spawn(move || {
            for seed in 0..128usize {
                let capacity = [1usize, 2, 4, 8][seed % 4];
                let queue = LockFreeRingBuffer::new(capacity);
                let clock = AtomicUsize::new(0);
                let barrier = Barrier::new(3);
                let history = thread::scope(|scope| {
                    let mut handles = Vec::new();
                    for actor in 0..3 {
                        let (queue, clock, barrier) = (&queue, &clock, &barrier);
                        handles.push(scope.spawn(move || {
                            barrier.wait();
                            let mut local = Vec::new();
                            for step in 0..3 {
                                let choice = (seed / 4 + actor * 3 + step * 7) % 5;
                                let op = match choice {
                                    0 => QueueOp::Push(actor * 3 + step),
                                    1 => QueueOp::Pop,
                                    2 => QueueOp::Len,
                                    3 => QueueOp::Empty,
                                    _ => QueueOp::Full,
                                };
                                let start = clock.fetch_add(1, Ordering::SeqCst);
                                let result = match op {
                                    QueueOp::Push(value) => QueueResult::Push(queue.push(value)),
                                    QueueOp::Pop => QueueResult::Pop(queue.pop()),
                                    QueueOp::Len => QueueResult::Len(queue.len()),
                                    QueueOp::Empty => QueueResult::Bool(queue.is_empty()),
                                    QueueOp::Full => QueueResult::Bool(queue.is_full()),
                                };
                                let end = clock.fetch_add(1, Ordering::SeqCst);
                                local.push(HistoryEntry { start, end, op, result });
                                thread::yield_now();
                            }
                            local
                        }));
                    }
                    handles.into_iter().flat_map(|handle| handle.join().unwrap()).collect::<Vec<_>>()
                });
                assert_eq!(history.len(), 9);
                assert!(linearizable(&history, capacity - 1, 0, Vec::new()),
                    "seed={seed} capacity={capacity} history={history:?}");
            }
            tx.send(()).unwrap();
        });
        rx.recv_timeout(Duration::from_secs(15)).expect("bounded history campaign failed or stalled");
        println!("PASS: 128 completed MPMC histories, including size/full/empty observations");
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
    fn policy_snapshots_match_assigned_epochs_under_concurrent_publication() {
        use std::sync::atomic::AtomicBool;
        let manager = Arc::new(EpochPolicyManager::new(0usize));
        let done = Arc::new(AtomicBool::new(false));
        let start = Arc::new(std::sync::Barrier::new(5));
        let wakeups = manager.subscribe();
        let reader = {
            let manager = Arc::clone(&manager);
            let done = Arc::clone(&done);
            let start = Arc::clone(&start);
            thread::spawn(move || {
                let mut observed = Vec::new();
                start.wait();
                // Bound memory and the number of observations even if the
                // writers are temporarily descheduled.
                for _ in 0..20_000 {
                    let snapshot = manager.get_snapshot();
                    observed.push((snapshot.epoch, *snapshot.policy));
                    if done.load(Ordering::Acquire) {
                        break;
                    }
                    thread::yield_now();
                }
                observed
            })
        };
        let mut writers = Vec::new();
        for worker in 0..4 {
            let manager = Arc::clone(&manager);
            let start = Arc::clone(&start);
            writers.push(thread::spawn(move || {
                start.wait();
                (1..=100).map(|i| {
                    let value = worker * 100 + i;
                    (manager.update_policy(value), value)
                }).collect::<Vec<_>>()
            }));
        }
        let mut assignments = std::collections::BTreeMap::from([(0, 0)]);
        for writer in writers {
            for (epoch, value) in writer.join().unwrap() {
                assert!(assignments.insert(epoch, value).is_none());
            }
        }
        done.store(true, Ordering::Release);
        let observed = reader.join().unwrap();
        assert!(!observed.is_empty());
        assert_eq!(assignments.keys().copied().collect::<Vec<_>>(), (0..=400).collect::<Vec<_>>());
        for (epoch, value) in &observed {
            assert_eq!(assignments.get(epoch), Some(value));
        }
        assert!(observed.windows(2).all(|pair| pair[0].0 <= pair[1].0));
        let final_snapshot = manager.get_snapshot();
        assert_eq!(final_snapshot.epoch, 400);
        assert_eq!(assignments.get(&400), Some(final_snapshot.policy.as_ref()));
        assert_eq!(wakeups.try_iter().count(), 400);
    }

    #[test]
    fn equal_hash_keys_resolve_across_allocations_threads_and_collisions() {
        #[derive(Clone, Debug, Eq, PartialEq)]
        struct CollisionKey(String);
        impl std::hash::Hash for CollisionKey {
            fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
                // Force equal hash values for distinct keys.
                0u8.hash(state);
            }
        }
        let map = Arc::new(LockFreeHashMap::new(64));
        let key = CollisionKey("first".to_string());
        let other = CollisionKey("second".to_string());
        map.insert(key.clone(), 1);
        map.insert(other.clone(), 2);
        let worker = {
            let map = Arc::clone(&map);
            thread::spawn(move || {
                let key = CollisionKey("first".to_string());
                assert_eq!(map.get(&key), Some(1));
                map.insert(key, 3);
            })
        };
        worker.join().unwrap();
        assert_eq!(map.get(&key), Some(3));
        assert_eq!(map.get(&other), Some(2));
        assert_eq!(map.remove(&key), Some(3));
        assert_eq!(map.get(&key), None);
        assert_eq!(map.remove(&other), Some(2));
        assert_eq!(map.get(&other), None);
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

    // Diagnostic only. Keep the original release test and its threshold intact.
    // Factor value width, allocation wrapper, and per-call reference opacity in
    // the SAME optimized test binary; compare the historical mutex backend.
    #[test]
    #[ignore = "explicit release-only diagnostic; run via FIFO qualification"]
    fn test_fifo_release_factorial_diagnostics() {
        assert!(!cfg!(debug_assertions), "release build required");
        const N: usize = 100_000;
        const ROUNDS: usize = 15;
        struct MutexReference<T> {
            inner: parking_lot::Mutex<std::collections::VecDeque<T>>,
            limit: usize,
        }
        impl<T> MutexReference<T> {
            fn new(n: usize) -> Self {
                let slots = n.next_power_of_two();
                Self { inner: parking_lot::Mutex::new(std::collections::VecDeque::with_capacity(slots)),
                    limit: slots - 1 }
            }
            #[inline(always)]
            fn push(&self, value: T) -> Result<(), T> {
                let mut q = self.inner.lock();
                if q.len() >= self.limit { Err(value) } else { q.push_back(value); Ok(()) }
            }
            #[inline(always)]
            fn pop(&self) -> Option<T> { self.inner.lock().pop_front() }
            #[inline(always)]
            fn is_empty(&self) -> bool { self.inner.lock().is_empty() }
        }
        // Preserve the previous candidate as an independent same-binary control.
        struct CrossbeamReference<T>(Option<crossbeam_queue::ArrayQueue<T>>);
        impl<T> CrossbeamReference<T> {
            fn new(n: usize) -> Self {
                let limit = n.next_power_of_two() - 1;
                Self((limit != 0).then(|| crossbeam_queue::ArrayQueue::new(limit)))
            }
            #[inline(always)]
            fn push(&self, value: T) -> Result<(), T> {
                match &self.0 { Some(queue) => queue.push(value), None => Err(value) }
            }
            #[inline(always)]
            fn pop(&self) -> Option<T> { self.0.as_ref().and_then(crossbeam_queue::ArrayQueue::pop) }
            #[inline(always)]
            fn is_empty(&self) -> bool { self.0.as_ref().is_none_or(|q| q.is_empty()) }
        }
        macro_rules! run {
            ($queue:expr, $ty:ty, $opaque:expr) => {{
                let queue = $queue;
                let start = Instant::now();
                for i in 0..N {
                    let value = std::hint::black_box(i as $ty);
                    let result = if $opaque {
                        std::hint::black_box(&queue).push(value)
                    } else { queue.push(value) };
                    assert!(result.is_ok());
                }
                let push = start.elapsed().as_nanos();
                let start = Instant::now();
                for i in 0..N {
                    let result = if $opaque {
                        std::hint::black_box(&queue).pop()
                    } else { queue.pop() };
                    assert_eq!(std::hint::black_box(result), Some(i as $ty));
                }
                let pop = start.elapsed().as_nanos();
                assert!(queue.is_empty());
                (push, pop)
            }};
        }
        macro_rules! case {
            ($backend:ident, $ty:ty, $arc:expr, $opaque:expr) => {
                if $arc {
                    run!(Arc::new($backend::<$ty>::new(N)), $ty, $opaque)
                } else {
                    run!($backend::<$ty>::new(N), $ty, $opaque)
                }
            };
        }
        // Rotate all 24 cells per round to reduce ordering bias. No warm-up,
        // no sample deletion, no threshold adjudication from these diagnostics.
        for round in 0..ROUNDS {
            for offset in 0..24 {
                let cell = (round + offset) % 24;
                let backend = cell / 8;
                let wide = cell & 4 != 0;
                let arc = cell & 2 != 0;
                let opaque = cell & 1 != 0;
                let (push, pop) = match cell {
                    0 => case!(LockFreeRingBuffer, i32, false, false),
                    1 => case!(LockFreeRingBuffer, i32, false, true),
                    2 => case!(LockFreeRingBuffer, i32, true, false),
                    3 => case!(LockFreeRingBuffer, i32, true, true),
                    4 => case!(LockFreeRingBuffer, usize, false, false),
                    5 => case!(LockFreeRingBuffer, usize, false, true),
                    6 => case!(LockFreeRingBuffer, usize, true, false),
                    7 => case!(LockFreeRingBuffer, usize, true, true),
                    8 => case!(MutexReference, i32, false, false),
                    9 => case!(MutexReference, i32, false, true),
                    10 => case!(MutexReference, i32, true, false),
                    11 => case!(MutexReference, i32, true, true),
                    12 => case!(MutexReference, usize, false, false),
                    13 => case!(MutexReference, usize, false, true),
                    14 => case!(MutexReference, usize, true, false),
                    15 => case!(MutexReference, usize, true, true),
                    16 => case!(CrossbeamReference, i32, false, false),
                    17 => case!(CrossbeamReference, i32, false, true),
                    18 => case!(CrossbeamReference, i32, true, false),
                    19 => case!(CrossbeamReference, i32, true, true),
                    20 => case!(CrossbeamReference, usize, false, false),
                    21 => case!(CrossbeamReference, usize, false, true),
                    22 => case!(CrossbeamReference, usize, true, false),
                    23 => case!(CrossbeamReference, usize, true, true),
                    _ => unreachable!(),
                };
                println!("PF_FIFO_FACTOR,{},{},{},{},{},{},{}",
                    ["candidate", "mutex", "crossbeam"][backend],
                    if wide { "usize" } else { "i32" },
                    if arc { "arc" } else { "stack" },
                    if opaque { "opaque" } else { "direct" },
                    round, push, pop);
            }
        }
    }

    // Compare the candidate with the previous Crossbeam implementation under
    // concurrent workloads, separately from the original release gate. Timing
    // includes the shared completion counter, barriers and thread joins.
    #[test]
    #[ignore = "explicit release-only contention diagnostic"]
    fn test_fifo_contended_diagnostics() {
        assert!(!cfg!(debug_assertions), "release build required");
        const ITEMS: usize = 5000;
        const ROUNDS: usize = 6;
        const SLOTS: usize = 128;
        trait ConcurrentQueue: Send + Sync + 'static {
            fn push(&self, item: usize) -> Result<(), usize>;
            fn pop(&self) -> Option<usize>;
        }
        impl ConcurrentQueue for LockFreeRingBuffer<usize> {
            fn push(&self, item: usize) -> Result<(), usize> { self.push(item) }
            fn pop(&self) -> Option<usize> { self.pop() }
        }
        impl ConcurrentQueue for crossbeam_queue::ArrayQueue<usize> {
            fn push(&self, item: usize) -> Result<(), usize> { self.push(item) }
            fn pop(&self) -> Option<usize> { self.pop() }
        }

        // Diagnostic-only safe alternatives. SyncChannel serializes receiver
        // access and exposes only push/pop; no concurrent size API is inferred.
        struct ParkingReference(parking_lot::Mutex<VecDeque<usize>>, usize);
        impl ParkingReference {
            fn new(usable: usize) -> Self {
                Self(parking_lot::Mutex::new(VecDeque::with_capacity(usable)), usable)
            }
        }
        impl ConcurrentQueue for ParkingReference {
            fn push(&self, item: usize) -> Result<(), usize> {
                let mut q = self.0.lock();
                if q.len() >= self.1 { Err(item) } else { q.push_back(item); Ok(()) }
            }
            fn pop(&self) -> Option<usize> { self.0.lock().pop_front() }
        }
        struct SyncChannel {
            sender: mpsc::SyncSender<usize>,
            receiver: parking_lot::Mutex<mpsc::Receiver<usize>>,
        }
        impl SyncChannel {
            fn new(usable: usize) -> Self {
                let (sender, receiver) = mpsc::sync_channel(usable);
                Self { sender, receiver: parking_lot::Mutex::new(receiver) }
            }
        }
        impl ConcurrentQueue for SyncChannel {
            fn push(&self, item: usize) -> Result<(), usize> {
                self.sender.try_send(item).map_err(|err| match err {
                    mpsc::TrySendError::Full(value) | mpsc::TrySendError::Disconnected(value) => value,
                })
            }
            fn pop(&self) -> Option<usize> { self.receiver.lock().try_recv().ok() }
        }

        fn validate<Q: ConcurrentQueue>(make: impl Fn(usize) -> Q) {
            for usable in [0usize, 1, 3, 7, 16] {
                for trace in 0usize..1024 {
                    let queue = make(usable);
                    let mut reference = VecDeque::new();
                    for i in 0..10 {
                        if trace & (1 << i) != 0 {
                            let expected = if reference.len() == usable {
                                Err(i)
                            } else { reference.push_back(i); Ok(()) };
                            assert_eq!(queue.push(i), expected);
                        } else {
                            assert_eq!(queue.pop(), reference.pop_front());
                        }
                    }
                    while let Some(expected) = reference.pop_front() {
                        assert_eq!(queue.pop(), Some(expected));
                    }
                    assert_eq!(queue.pop(), None);
                }
            }
        }

        fn sequential<Q: ConcurrentQueue>(queue: Q) -> (u128, u128) {
            let queue = Arc::new(queue);
            let start = Instant::now();
            for i in 0..100_000 {
                assert_eq!(std::hint::black_box(&queue).push(std::hint::black_box(i)), Ok(()));
            }
            let push = start.elapsed().as_nanos();
            let start = Instant::now();
            for i in 0..100_000 {
                assert_eq!(std::hint::black_box(std::hint::black_box(&queue).pop()), Some(i));
            }
            let pop = start.elapsed().as_nanos();
            assert_eq!(queue.pop(), None);
            (push, pop)
        }

        fn measure<Q: ConcurrentQueue>(
            queue: Q, producers: usize, consumers: usize,
        ) -> (u128, usize, usize, usize, usize) {
            let (tx, rx) = mpsc::channel();
            thread::spawn(move || {
                let queue = Arc::new(queue);
                let total = producers * ITEMS;
                let barrier = Arc::new(std::sync::Barrier::new(producers + consumers + 1));
                let popped = Arc::new(AtomicUsize::new(0));
                let mut producers_handles = Vec::new();
                let mut consumers_handles = Vec::new();
                for producer in 0..producers {
                    let (queue, barrier) = (Arc::clone(&queue), Arc::clone(&barrier));
                    producers_handles.push(thread::spawn(move || {
                        let mut retries = 0usize;
                        barrier.wait();
                        for item in 0..ITEMS {
                            let mut value = producer * ITEMS + item;
                            loop {
                                match queue.push(value) {
                                    Ok(()) => break,
                                    Err(returned) => {
                                        value = returned;
                                        retries += 1;
                                        thread::yield_now();
                                    }
                                }
                            }
                        }
                        retries
                    }));
                }
                for _ in 0..consumers {
                    let (queue, barrier, popped) =
                        (Arc::clone(&queue), Arc::clone(&barrier), Arc::clone(&popped));
                    consumers_handles.push(thread::spawn(move || {
                        let mut values = Vec::with_capacity(total);
                        let mut retries = 0usize;
                        barrier.wait();
                        while popped.load(Ordering::Acquire) < total {
                            if let Some(value) = queue.pop() {
                                values.push(value);
                                popped.fetch_add(1, Ordering::AcqRel);
                            } else {
                                retries += 1;
                                thread::yield_now();
                            }
                        }
                        (values, retries)
                    }));
                }
                let start = Instant::now();
                barrier.wait();
                let push_retries: usize = producers_handles.into_iter()
                    .map(|h| h.join().unwrap()).sum();
                let results: Vec<_> = consumers_handles.into_iter()
                    .map(|h| h.join().unwrap()).collect();
                let elapsed = start.elapsed().as_nanos();
                let min_deliveries = results.iter().map(|r| r.0.len()).min().unwrap();
                let max_deliveries = results.iter().map(|r| r.0.len()).max().unwrap();
                let pop_retries = results.iter().map(|r| r.1).sum();
                // A single consumer has a total dequeue order. Check each
                // producer's FIFO subsequence before the multiset check.
                if consumers == 1 {
                    let mut next = vec![0usize; producers];
                    for &value in &results[0].0 {
                        let producer = value / ITEMS;
                        assert!(producer < producers);
                        assert_eq!(value % ITEMS, next[producer]);
                        next[producer] += 1;
                    }
                    assert!(next.iter().all(|&n| n == ITEMS));
                }
                let mut values: Vec<_> = results.into_iter().flat_map(|r| r.0).collect();
                values.sort_unstable();
                assert_eq!(values, (0..total).collect::<Vec<_>>());
                assert!(queue.pop().is_none());
                tx.send((elapsed, min_deliveries, max_deliveries, push_retries, pop_retries)).unwrap();
            });
            rx.recv_timeout(Duration::from_secs(15))
                .expect("contended diagnostic failed or stalled")
        }

        validate(ParkingReference::new);
        validate(SyncChannel::new);
        println!("PASS: 10240 sequential bounded traces for two safe diagnostic alternatives");
        let names = ["candidate", "crossbeam", "parking_lot", "sync_channel"];
        for round in 0..ROUNDS {
            for offset in 0..4 {
                let backend = (round + offset) % 4;
                let (push, pop) = match backend {
                    0 => sequential(LockFreeRingBuffer::new(131_072)),
                    1 => sequential(crossbeam_queue::ArrayQueue::new(131_071)),
                    2 => sequential(ParkingReference::new(131_071)),
                    3 => sequential(SyncChannel::new(131_071)),
                    _ => unreachable!(),
                };
                println!("PF_FIFO_ALTERNATIVE_SEQ,{},{},{},{}", names[backend], round, push, pop);
            }
            for (producers, consumers) in [(1, 1), (4, 1), (4, 4)] {
                for offset in 0..4 {
                    let backend = (round + offset) % 4;
                    let result = match backend {
                        0 => measure(LockFreeRingBuffer::new(SLOTS), producers, consumers),
                        1 => measure(crossbeam_queue::ArrayQueue::new(SLOTS - 1), producers, consumers),
                        2 => measure(ParkingReference::new(SLOTS - 1), producers, consumers),
                        3 => measure(SyncChannel::new(SLOTS - 1), producers, consumers),
                        _ => unreachable!(),
                    };
                    println!("PF_FIFO_CONTENDED,{},{},{},{},{},{},{},{},{},{}",
                        names[backend], producers, consumers, round, producers * ITEMS,
                        result.0, result.1, result.2, result.3, result.4);
                }
            }
        }
        println!("PASS: 72 contended workload measurements, all deliveries verified");
    }

    #[test]
    fn test_performance_benchmark() {
        // Capacity must exceed push count: single-threaded push cannot drain while filling.
        let buffer = Arc::new(LockFreeRingBuffer::new(100_000));

        // Benchmark push operations
        let start = Instant::now();
        for i in 0..100_000 {
            assert!(buffer.push(std::hint::black_box(i)).is_ok());
        }
        let push_duration = start.elapsed();

        // Benchmark pop operations
        let start = Instant::now();
        for expected in 0..100_000 {
            assert_eq!(std::hint::black_box(buffer.pop()), Some(expected));
        }
        let pop_duration = start.elapsed();
        assert!(buffer.is_empty());

        println!("100k push operations: {:?}", push_duration);
        println!("100k pop operations: {:?}", pop_duration);

        // Keep the original threshold in the dedicated optimized CI gate.
        if !cfg!(debug_assertions) {
            assert!(push_duration.as_millis() < 1, "Push too slow: {:?}", push_duration);
            assert!(pop_duration.as_millis() < 1, "Pop too slow: {:?}", pop_duration);
        }
    }
}
