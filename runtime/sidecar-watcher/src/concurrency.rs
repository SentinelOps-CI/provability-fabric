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
use crossbeam_utils::{Backoff, CachePadded};
use parking_lot::RwLock;
use std::hash::{BuildHasher, Hash, RandomState};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::sync::Arc;
use std::thread;
use std::time::Duration;
use try_lock::TryLock;

/// Bounded MPMC FIFO with one reserved slot. The historical public name is
/// retained for source compatibility. Progress is slot-dependent: a descheduled
/// owner can delay another caller at the same slot. No lock-free guarantee.
pub struct LockFreeRingBuffer<T> {
    head: CachePadded<AtomicUsize>,
    tail: CachePadded<AtomicUsize>,
    slots: Box<[TryLock<Option<T>>]>,
}

impl<T> LockFreeRingBuffer<T> {
    pub fn new(capacity: usize) -> Self {
        let capacity = capacity
            .checked_next_power_of_two()
            .expect("ring capacity overflow");
        Self {
            head: CachePadded::new(AtomicUsize::new(0)),
            tail: CachePadded::new(AtomicUsize::new(0)),
            slots: (0..capacity).map(|_| TryLock::new(None)).collect(),
        }
    }

    /// Number of slots including the reserved slot.
    pub fn slot_capacity(&self) -> usize {
        self.slots.len()
    }

    // The tail guard protects publication but does not synchronize with a
    // pop from another slot. A stale head can therefore suggest false full.
    // Reacquire the observed front slot before rejecting the caller's item.
    // Never wait while holding two guards. On contention release and retry.
    #[cold]
    fn confirm_full(&self, tail: usize, front: usize) -> bool {
        let mask = self.slots.len() - 1;
        if mask == 0 {
            return true;
        }
        let oldest = front & mask;
        if oldest == (tail & mask) {
            return false;
        }
        let Some(_guard) = self.slots[oldest].try_lock() else {
            return false;
        };
        self.head.load(Ordering::Acquire) == front
    }

    // Only the owner of the slot for cursor c can advance that cursor from
    // c to c+1. Recheck under the guard: another caller may have advanced
    // while we were acquiring it. Unlock publishes the cursor update to the
    // next owner, including a caller that started with a stale position.
    // Power-of-two indexing preserves the slot mapping across usize wrap.
    #[inline(always)]
    pub fn push(&self, item: T) -> Result<(), T> {
        let mask = self.slots.len() - 1;
        let backoff = Backoff::new();
        loop {
            let tail = self.tail.load(Ordering::Acquire);
            if let Some(mut slot) = self.slots[tail & mask].try_lock() {
                if self.tail.load(Ordering::Acquire) == tail {
                    let front = self.head.load(Ordering::Acquire);
                    if tail.wrapping_sub(front) >= mask {
                        if self.confirm_full(tail, front) {
                            return Err(item);
                        }
                        drop(slot);
                        backoff.snooze();
                        continue;
                    }
                    // No user callbacks or drops inside the critical section.
                    debug_assert!(slot.is_none());
                    *slot = Some(item);
                    self.tail.store(tail.wrapping_add(1), Ordering::Release);
                    return Ok(());
                }
            }
            backoff.snooze();
        }
    }

    #[inline(always)]
    pub fn pop(&self) -> Option<T> {
        let mask = self.slots.len() - 1;
        let backoff = Backoff::new();
        loop {
            let head = self.head.load(Ordering::Acquire);
            if let Some(mut slot) = self.slots[head & mask].try_lock() {
                if self.head.load(Ordering::Acquire) == head {
                    if self.tail.load(Ordering::Acquire) == head {
                        return None;
                    }
                    let value = slot.take();
                    debug_assert!(value.is_some());
                    self.head.store(head.wrapping_add(1), Ordering::Release);
                    return value;
                }
            }
            backoff.snooze();
        }
    }

    /// Snapshot only. Concurrent operations can change it immediately.
    pub fn len(&self) -> usize {
        loop {
            let head = self.head.load(Ordering::Acquire);
            let len = self.tail.load(Ordering::Acquire).wrapping_sub(head);
            if len < self.slots.len() && head == self.head.load(Ordering::Acquire) {
                return len;
            }
            std::hint::spin_loop();
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn is_full(&self) -> bool {
        self.len() == self.slots.len() - 1
    }
}

/// Each bit identifies a worker that is about to park or already parked.
/// Only producers and the owning worker can clear a registration.
struct IngressWaiters {
    idle: Box<[AtomicUsize]>,
    closed: std::sync::atomic::AtomicBool,
    live: AtomicUsize,
}

/// One guard per worker. Thread handles remain in the ingress until shutdown,
/// including for workers that have already unwound.
struct WorkerGuard(Arc<IngressWaiters>);

impl Drop for WorkerGuard {
    fn drop(&mut self) {
        self.0.live.fetch_sub(1, Ordering::Release);
    }
}

impl IngressWaiters {
    const WIDTH: usize = usize::BITS as usize;

    // Clear the selected bit before waking its owner so racing producers
    // can claim different workers. A stale snapshot always gets rechecked.
    fn claim(&self) -> Option<usize> {
        for (index, word) in self.idle.iter().enumerate() {
            // Pair publication with registration even if nobody is waiting.
            // If registration follows this RMW, the worker observes the
            // published item on recheck. Otherwise we claim its wakeup bit.
            let mut mask = word.fetch_or(0, Ordering::SeqCst);
            while mask != 0 {
                let offset = mask.trailing_zeros() as usize;
                let bit = 1 << offset;
                let previous = word.fetch_and(!bit, Ordering::SeqCst);
                if previous & bit != 0 {
                    return Some(index * Self::WIDTH + offset);
                }
                mask = previous;
            }
        }
        None
    }

    fn wait<T>(&self, id: usize, queue: &LockFreeRingBuffer<T>) {
        let word = &self.idle[id / Self::WIDTH];
        let bit = 1 << (id % Self::WIDTH);
        word.fetch_or(bit, Ordering::SeqCst);
        // Register before rechecking work and shutdown. An earlier unpark
        // leaves a token. Spurious wakeups are harmless; the loop drains again.
        if !self.closed.load(Ordering::SeqCst) && queue.is_empty() {
            thread::park();
        }
        word.fetch_and(!bit, Ordering::SeqCst);
    }
}

/// Event ingress backed by a bounded FIFO.
pub struct EventIngress<T> {
    ring_buffer: Arc<LockFreeRingBuffer<T>>,
    worker_handles: Vec<thread::JoinHandle<()>>,
    waiters: Arc<IngressWaiters>,
}

impl<T: Send + 'static> EventIngress<T> {
    /// With no workers the ingress is unavailable and returns every submission.
    pub fn new(capacity: usize, worker_count: usize) -> Self {
        let mut ingress = Self {
            ring_buffer: Arc::new(LockFreeRingBuffer::new(capacity)),
            worker_handles: Vec::with_capacity(worker_count),
            waiters: Arc::new(IngressWaiters {
                idle: (0..worker_count.div_ceil(IngressWaiters::WIDTH))
                    .map(|_| AtomicUsize::new(0))
                    .collect(),
                closed: std::sync::atomic::AtomicBool::new(false),
                live: AtomicUsize::new(worker_count),
            }),
        };
        for id in 0..worker_count {
            let queue = Arc::clone(&ingress.ring_buffer);
            let worker = WorkerGuard(Arc::clone(&ingress.waiters));
            ingress.worker_handles.push(thread::spawn(move || {
                let waiters = &worker.0;
                let mut misses = 0;
                loop {
                    // Once closed, ownership excludes further submissions.
                    // Drain after observing closure, then exit.
                    let closing = waiters.closed.load(Ordering::Acquire);
                    let mut batch = 0;
                    while let Some(event) = queue.pop() {
                        misses = 0;
                        drop(event);
                        batch += 1;
                        if batch == 100 {
                            thread::yield_now();
                            batch = 0;
                        }
                    }
                    if closing {
                        return;
                    }
                    // Avoid repeatedly parking and waking during a burst.
                    // An idle worker yields a bounded number of times.
                    if misses < 64 {
                        misses += 1;
                        thread::yield_now();
                    } else {
                        waiters.wait(id, &queue);
                        misses = 0;
                    }
                }
            }));
        }
        ingress
    }

    /// Return the original event if no worker remains or there is no space.
    /// A worker may still fail after admission. Check shutdown for failures.
    pub fn submit_event(&self, event: T) -> Result<(), T> {
        if self.waiters.live.load(Ordering::Acquire) == 0 {
            return Err(event);
        }
        self.ring_buffer.push(event)?;
        if let Some(id) = self.waiters.claim() {
            self.worker_handles[id].thread().unpark();
        }
        Ok(())
    }

    pub fn queue_size(&self) -> usize {
        self.ring_buffer.len()
    }

    pub fn is_full(&self) -> bool {
        self.waiters.live.load(Ordering::Acquire) == 0 || self.ring_buffer.is_full()
    }

    /// Join all workers and report any panic. A successful return means
    /// the queue drained. If all workers failed, items may be left unhandled.
    pub fn shutdown(mut self) -> Result<(), Box<dyn std::error::Error>> {
        self.close();
        let mut failed = false;
        for handle in self.worker_handles.drain(..) {
            failed |= handle.join().is_err();
        }
        if failed {
            return Err("event ingress worker panicked".into());
        }
        Ok(())
    }
}

impl<T> EventIngress<T> {
    fn close(&self) {
        self.waiters.closed.store(true, Ordering::SeqCst);
        for handle in &self.worker_handles {
            handle.thread().unpark();
        }
    }
}

impl<T> Drop for EventIngress<T> {
    fn drop(&mut self) {
        self.close();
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
    use std::time::{Duration, Instant};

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
    fn fifo_full_recheck_rejects_stale_or_busy_front() {
        let queue = LockFreeRingBuffer::new(2);
        queue.push(7).unwrap();
        assert!(queue.confirm_full(1, 0));
        {
            let _reader = queue.slots[0].try_lock().unwrap();
            assert!(!queue.confirm_full(1, 0));
        }
        assert_eq!(queue.pop(), Some(7));
        assert!(!queue.confirm_full(1, 0));
        queue.push(8).unwrap();
        assert_eq!(queue.pop(), Some(8));
    }

    #[test]
    fn fifo_cursors_cross_machine_word_boundary() {
        let queue = LockFreeRingBuffer::new(4);
        queue.head.store(usize::MAX - 1, Ordering::Relaxed);
        queue.tail.store(usize::MAX - 1, Ordering::Relaxed);
        for v in 0..3 {
            assert_eq!(queue.push(v), Ok(()));
        }
        assert_eq!(queue.push(3), Err(3));
        assert!(queue.is_full());
        assert_eq!(queue.pop(), Some(0));
        assert_eq!(queue.push(3), Ok(()));
        for v in 1..4 {
            assert_eq!(queue.pop(), Some(v));
        }
        assert!(queue.is_empty());
    }

    #[test]
    fn fifo_snapshots_survive_repeated_wraparound() {
        for requested in [2, 3, 4, 5, 17, 127, 128, 129] {
            let queue = LockFreeRingBuffer::new(requested);
            let limit = requested.next_power_of_two() - 1;
            for round in 0..64 {
                assert!(queue.is_empty());
                for index in 0..limit {
                    assert!(!queue.is_full());
                    queue.push((round, index)).unwrap();
                }
                assert!(queue.is_full());
                assert_eq!(queue.push((round, limit)), Err((round, limit)));
                for index in 0..limit {
                    assert!(!queue.is_empty());
                    assert_eq!(queue.pop(), Some((round, index)));
                }
                assert_eq!(queue.len(), 0);
                assert!(!queue.is_full());
            }
        }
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

    /// Descriptive only. The timing runner uses one test thread so the
    /// process clock covers the idle workers without concurrent test traffic.
    #[cfg(target_os = "linux")]
    #[test]
    fn fifo_ingress_observation() {
        use rustix::time::{clock_gettime, ClockId};
        let cpu_ns = || {
            let time = clock_gettime(ClockId::ProcessCPUTime);
            time.tv_sec as u128 * 1_000_000_000 + time.tv_nsec as u128
        };
        let ingress = EventIngress::new(131_072, 4);
        let idle_start = Instant::now();
        let before = cpu_ns();
        thread::sleep(Duration::from_millis(150));
        let idle_cpu = cpu_ns() - before;
        let idle_wall = idle_start.elapsed().as_nanos();

        let start = Instant::now();
        for item in 0..100_000 {
            ingress
                .submit_event(item)
                .expect("burst fits even without consumers");
        }
        let submit = start.elapsed().as_nanos();
        ingress.shutdown().expect("workers must drain and join");
        let total = start.elapsed().as_nanos();
        println!(
            "\nfifo_ingress_ns workers=4 items=100000 idle_wall={idle_wall} idle_cpu={idle_cpu} submit={submit} total={total}"
        );
    }

    #[test]
    fn fifo_ingress_wakes_and_drains_on_shutdown() {
        struct Delivery(usize, mpsc::Sender<(usize, thread::ThreadId)>);
        impl Drop for Delivery {
            fn drop(&mut self) {
                let _ = self.1.send((self.0, thread::current().id()));
            }
        }
        let (sent, received) = mpsc::channel();
        let ingress = EventIngress::new(1024, 4);
        let deadline = Instant::now() + Duration::from_secs(10);
        while ingress.waiters.idle[0].load(Ordering::SeqCst) != 0b1111 {
            assert!(Instant::now() < deadline, "workers did not become idle");
            thread::yield_now();
        }
        assert!(ingress.submit_event(Delivery(0, sent.clone())).is_ok());
        let (id, worker) = received.recv_timeout(Duration::from_secs(5)).unwrap();
        assert_eq!(id, 0);
        assert_ne!(worker, thread::current().id());
        for id in 1..=1000 {
            assert!(ingress.submit_event(Delivery(id, sent.clone())).is_ok());
        }
        ingress.shutdown().unwrap();
        let mut ids: Vec<_> = received
            .try_iter()
            .map(|(id, worker)| {
                assert_ne!(worker, thread::current().id());
                id
            })
            .collect();
        ids.sort_unstable();
        assert!(ids.into_iter().eq(1..=1000));
    }

    #[test]
    fn fifo_ingress_returns_unserviceable_items_and_releases_idle_workers() {
        for (capacity, workers) in [(0, 1), (1, 2), (8, 0)] {
            let ingress = EventIngress::new(capacity, workers);
            assert!(ingress.is_full());
            let item = Box::new(7);
            let address = std::ptr::from_ref(item.as_ref());
            let returned = ingress.submit_event(item).unwrap_err();
            assert!(std::ptr::eq(address, returned.as_ref()));
            assert_eq!(ingress.queue_size(), 0);
            ingress.shutdown().unwrap();
        }

        let ingress = EventIngress::<usize>::new(16, 2);
        let workers = Arc::downgrade(&ingress.waiters);
        drop(ingress);
        let deadline = Instant::now() + Duration::from_secs(5);
        while workers.strong_count() > 0 {
            assert!(Instant::now() < deadline, "detached workers still running");
            thread::yield_now();
        }
    }

    #[test]
    fn fifo_ingress_reports_worker_failure() {
        enum Event {
            Broken,
            Item(Box<usize>),
        }
        impl Drop for Event {
            fn drop(&mut self) {
                if matches!(self, Self::Broken) {
                    panic!("worker failure fixture");
                }
            }
        }

        // Test both a sole worker and a pool with one surviving worker.
        for count in [1, 2] {
            let ingress = EventIngress::new(8, count);
            assert!(ingress.submit_event(Event::Broken).is_ok());
            let deadline = Instant::now() + Duration::from_secs(5);
            while !ingress
                .worker_handles
                .iter()
                .any(thread::JoinHandle::is_finished)
            {
                assert!(Instant::now() < deadline, "failed worker did not exit");
                thread::yield_now();
            }
            let item = Box::new(42);
            let address = std::ptr::from_ref(item.as_ref());
            let result = ingress.submit_event(Event::Item(item));
            if count == 1 {
                let rejected = result.unwrap_err();
                let Event::Item(value) = &rejected else {
                    panic!("wrong item returned")
                };
                assert!(std::ptr::eq(address, value.as_ref()));
                assert_eq!(ingress.queue_size(), 0);
            } else {
                assert!(result.is_ok());
                while ingress.queue_size() != 0 {
                    assert!(Instant::now() < deadline, "surviving worker stalled");
                    thread::yield_now();
                }
            }
            assert_eq!(ingress.is_full(), count == 1);
            assert!(ingress.shutdown().is_err());
        }
    }

    #[test]
    fn fifo_ingress_concurrent_submitters_do_not_lose_wakeups() {
        struct Item(usize, mpsc::Sender<usize>);
        impl Drop for Item {
            fn drop(&mut self) {
                let _ = self.1.send(self.0);
            }
        }

        let ingress = EventIngress::new(8, 2);
        let (sent, received) = mpsc::channel();
        let deadline = Instant::now() + Duration::from_secs(10);
        thread::scope(|scope| {
            for producer in 0..4 {
                let ingress = &ingress;
                let sent = sent.clone();
                scope.spawn(move || {
                    for i in 0..1000 {
                        let mut item = Item(producer * 1000 + i, sent.clone());
                        while let Err(rejected) = ingress.submit_event(item) {
                            item = rejected;
                            assert!(Instant::now() < deadline, "ingress stalled");
                            thread::yield_now();
                        }
                    }
                });
            }
        });
        // Verify progress before shutdown, which independently wakes all workers.
        let mut ids: Vec<_> = (0..4000)
            .map(|_| {
                received
                    .recv_timeout(deadline.saturating_duration_since(Instant::now()))
                    .unwrap()
            })
            .collect();
        ids.sort_unstable();
        assert!(ids.into_iter().eq(0..4000));
        ingress.shutdown().unwrap();
        assert!(received.try_recv().is_err());
    }

    #[test]
    fn fifo_ingress_claims_each_waiter_once_across_words() {
        let waiters = IngressWaiters {
            idle: vec![AtomicUsize::new(usize::MAX), AtomicUsize::new(1)].into_boxed_slice(),
            closed: std::sync::atomic::AtomicBool::new(false),
            live: AtomicUsize::new(0),
        };
        let mut claimed: Vec<_> = thread::scope(|scope| {
            let producers = [(); 4].map(|_| {
                scope.spawn(|| std::iter::from_fn(|| waiters.claim()).collect::<Vec<_>>())
            });
            producers
                .into_iter()
                .flat_map(|p| p.join().unwrap())
                .collect()
        });
        claimed.sort_unstable();
        assert!(claimed.into_iter().eq(0..=usize::BITS as usize));
        assert_eq!(waiters.claim(), None);
    }

    #[test]
    fn test_event_ingress() {
        let ingress = EventIngress::new(100, 2);
        for id in 0..50 {
            assert!(ingress.submit_event(id).is_ok());
        }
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

        // Diagnostic only. Preserve the historical shared cursor CAS control.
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
