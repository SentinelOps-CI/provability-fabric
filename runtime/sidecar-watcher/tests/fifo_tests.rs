// SPDX-License-Identifier: Apache-2.0
// Bounded history oracle adapted from queue_spin_candidate_qualification.rs
// at f22610f07c41e70f3674dd1022e5f02997826fa8. Enumerate all 2^9 action patterns.
use super::LockFreeRingBuffer;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc, Barrier};
use std::thread;
use std::time::Duration;

#[test]
fn wraparound_and_overflow() {
    for capacity in [0usize, 1, 2, 3, 5, 16, 31] {
        let q = LockFreeRingBuffer::new(capacity);
        let slots = capacity.next_power_of_two();
        assert_eq!(q.slot_capacity(), slots);
        for round in 0..64 {
            for i in 0..slots - 1 {
                assert_eq!(q.push(round * slots + i), Ok(()));
            }
            assert!(q.is_full());
            assert_eq!(q.push(usize::MAX), Err(usize::MAX));
            for i in 0..slots - 1 {
                assert_eq!(q.pop(), Some(round * slots + i));
            }
            assert!(q.is_empty());
            assert_eq!(q.pop(), None);
        }
    }
    assert!(std::panic::catch_unwind(|| LockFreeRingBuffer::<u8>::new(usize::MAX)).is_err());
}

#[test]
fn unwind_releases_guard() {
    let queue = LockFreeRingBuffer::new(4);
    queue.push(7).unwrap();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        queue.access(|_| panic!("forced unwind"));
    }));
    assert!(result.is_err());
    assert!(!queue.held.load(Ordering::Acquire));
    assert_eq!(queue.pop(), Some(7));
}

#[derive(Clone, Copy, Debug)]
enum Action { Push(usize), Pop }

#[derive(Clone, Copy, Debug)]
enum Outcome { Push(Result<(), usize>), Pop(Option<usize>) }

#[derive(Clone, Copy, Debug)]
struct Event { start: usize, end: usize, action: Action, result: Outcome }

// Independent bounded linearizability checker: enumerate only orders
// consistent with real-time precedence. Replay all results against a
// sequential bounded FIFO. Nine operations => at most 9! orders.
fn linearizable(events: &[Event], capacity: usize, used: u16, model: &VecDeque<usize>) -> bool {
    if used.count_ones() as usize == events.len() { return true; }
    for (i, event) in events.iter().enumerate() {
        let bit = 1u16 << i;
        if used & bit != 0 { continue; }
        if events.iter().enumerate().any(|(j, predecessor)|
            used & (1u16 << j) == 0 && predecessor.end < event.start) {
            continue;
        }
        let mut next = model.clone();
        let valid = match (event.action, event.result) {
            (Action::Push(value), Outcome::Push(actual)) => {
                let expected = if next.len() == capacity { Err(value) } else {
                    next.push_back(value); Ok(())
                };
                actual == expected
            }
            (Action::Pop, Outcome::Pop(actual)) => actual == next.pop_front(),
            _ => false,
        };
        if valid && linearizable(events, capacity, used | bit, &next) { return true; }
    }
    false
}

#[test]
fn bounded_concurrent_histories() {
    // Checker sensitivity: a fabricated impossible pop must be rejected.
    let invalid = [Event { start: 0, end: 1, action: Action::Pop,
                           result: Outcome::Pop(Some(42)) }];
    assert!(!linearizable(&invalid, 1, 0, &VecDeque::new()));
    // Multiple overlapping producers/consumers, full/empty results included.
    for trial in 0..512usize {
        let slots = if trial % 2 == 0 { 2 } else { 4 };
        let q = Arc::new(LockFreeRingBuffer::new(slots));
        let clock = Arc::new(AtomicUsize::new(0));
        let barrier = Arc::new(Barrier::new(3));
        let mut joins = Vec::new();
        for worker in 0..3usize {
            let (q, clock, barrier) = (q.clone(), clock.clone(), barrier.clone());
            joins.push(thread::spawn(move || {
                let mut events = Vec::new();
                barrier.wait();
                for step in 0..3usize {
                    let action = if (trial >> (worker*3+step)) & 1 == 1 {
                        Action::Push(worker*3+step)
                    } else { Action::Pop };
                    let start = clock.fetch_add(1, Ordering::SeqCst);
                    if (trial + worker + step) % 3 == 0 { thread::yield_now(); }
                    let result = match action {
                        Action::Push(value) => Outcome::Push(q.push(value)),
                        Action::Pop => Outcome::Pop(q.pop()),
                    };
                    let end = clock.fetch_add(1, Ordering::SeqCst);
                    events.push(Event { start, end, action, result });
                }
                events
            }));
        }
        let events: Vec<_> = joins.into_iter().flat_map(|j| j.join().unwrap()).collect();
        assert!(linearizable(&events, slots-1, 0, &VecDeque::new()), "nonlinearizable trial {trial}: {events:?}");
    }

}

#[test]
fn sustained_delivery() {
    // Bounded sustained MPMC test. Multiple consumers do not establish
    // producer order by completion order; exact-once delivery is checked
    // here, with bounded linearizability above and single-consumer order below.
    for consumer_count in [1usize,4] {
        let (done_tx,done_rx) = mpsc::channel();
        thread::spawn(move || {
            let q = Arc::new(LockFreeRingBuffer::new(32));
            let finished = Arc::new(AtomicUsize::new(0));
            let mut producers = Vec::new();
            let mut consumers = Vec::new();
            for producer in 0..4 {
                let (q,finished) = (q.clone(),finished.clone());
                producers.push(thread::spawn(move || {
                    for offset in 0..1000 {
                        let mut value = producer*1000+offset;
                        loop {
                            match q.push(value) {
                                Ok(()) => break,
                                Err(v) => {value=v;thread::yield_now();}
                            }
                        }
                    }
                    finished.fetch_add(1, Ordering::Release);
                }));
            }
            for _ in 0..consumer_count {
                let (q,finished) = (q.clone(),finished.clone());
                consumers.push(thread::spawn(move || {
                    let mut values=Vec::new();
                    loop {
                        if let Some(value)=q.pop(){values.push(value);}
                        else if finished.load(Ordering::Acquire)==4 {
                            // Recheck after observing all producer completions.
                            if let Some(value)=q.pop(){values.push(value);} else {break;}
                        } else {thread::yield_now();}
                    }
                    values
                }));
            }
            for j in producers {j.join().unwrap();}
            let mut values: Vec<_> = consumers.into_iter().flat_map(|j|j.join().unwrap()).collect();
            assert_eq!(q.len(),0);
            if consumer_count==1 {
                let mut expected=[0;4];
                for &v in &values {
                    assert!(v<4000);
                    assert_eq!(v%1000,expected[v/1000]);
                    expected[v/1000]+=1;
                }
                assert_eq!(expected,[1000;4]);
            }
            values.sort_unstable();
            assert_eq!(values,(0..4000).collect::<Vec<_>>());
            done_tx.send(()).unwrap();
        });
        done_rx.recv_timeout(Duration::from_secs(15)).expect("FIFO MPMC timeout or failure");
    }
}

#[test]
fn migrate_full_wrapped_ring_preserves_ownership() {
    let queue = LockFreeRingBuffer::new(4);
    let values: Vec<_> = (0..5).map(Arc::new).collect();
    for value in &values[..3] {
        queue.push(value.clone()).unwrap();
    }
    for value in &values[..2] {
        assert!(Arc::ptr_eq(&queue.pop().unwrap(), value));
    }
    for value in &values[3..] {
        queue.push(value.clone()).unwrap();
    }
    assert!(queue.shared.get().is_none());
    queue.promote();
    assert!(queue.is_full());
    let refused = queue.push(values[0].clone()).unwrap_err();
    assert!(Arc::ptr_eq(&refused, &values[0]));
    drop(refused);
    for value in &values[2..] {
        assert!(Arc::ptr_eq(&queue.pop().unwrap(), value));
    }
    assert!(queue.is_empty());
    assert!(values.iter().all(|value| Arc::strong_count(value) == 1));
    for size in [0, 1] {
        let empty = LockFreeRingBuffer::new(size);
        empty.promote();
        assert_eq!(empty.push(1), Err(1));
        assert!(empty.is_full() && empty.is_empty());
        assert_eq!(empty.pop(), None);
    }
}

#[test]
fn competing_migrations_publish_one_queue() {
    let q = LockFreeRingBuffer::new(16);
    for value in 0..7 {
        q.push(value).unwrap();
    }
    let barrier = Barrier::new(8);
    thread::scope(|scope| {
        for value in 7..15 {
            let q = &q;
            let barrier = &barrier;
            scope.spawn(move || {
                barrier.wait();
                let shared = q.promote();
                assert!(std::ptr::eq(shared, q.shared.get().unwrap()));
                q.push(value).unwrap();
            });
        }
    });
    assert!(q.is_full());
    for expected in 0..7 {
        assert_eq!(q.pop(), Some(expected));
    }
    let mut tail: Vec<_> = (0..8).map(|_| q.pop().unwrap()).collect();
    tail.sort_unstable();
    assert_eq!(tail, (7..15).collect::<Vec<_>>());
    assert!(q.is_empty());
}
