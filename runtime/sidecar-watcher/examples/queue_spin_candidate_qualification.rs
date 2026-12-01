// SPDX-License-Identifier: Apache-2.0
//! Independent candidate experiment, not production substitution.
//! Every timed iteration checks the original FIFO result. The baseline
//! and candidate are run on the same host with rotating order.
mod queue_spin_candidate;
use queue_spin_candidate::SpinFifo;
use sidecar_watcher::concurrency::LockFreeRingBuffer;
use std::{
    collections::VecDeque,
    hint::black_box,
    sync::{atomic::{AtomicUsize, Ordering}, mpsc, Arc, Barrier},
    thread,
    time::{Duration, Instant},
};

const OPS: usize = 100_000;
const SLOTS: usize = 131_072;
const ROUNDS: usize = 31;
const LIMIT_NS: u128 = 1_000_000;

trait Queue: Send + Sync {
    fn push(&self, item: usize) -> Result<(), usize>;
    fn pop(&self) -> Option<usize>;
    fn len(&self) -> usize;
}
impl Queue for SpinFifo<usize> {
    fn push(&self, item: usize) -> Result<(), usize> { Self::push(self, item) }
    fn pop(&self) -> Option<usize> { Self::pop(self) }
    fn len(&self) -> usize { Self::len(self) }
}
impl Queue for LockFreeRingBuffer<usize> {
    fn push(&self, item: usize) -> Result<(), usize> { Self::push(self, item) }
    fn pop(&self) -> Option<usize> { Self::pop(self) }
    fn len(&self) -> usize { Self::len(self) }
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

fn validate() {
    // Exhaustive sequential bounded traces.
    for slots in [0usize, 1, 2, 3, 8, 17] {
        let limit = slots.next_power_of_two() - 1;
        for trace in 0u16..1024 {
            let q = SpinFifo::new(slots);
            let mut model = VecDeque::new();
            for step in 0..10 {
                if trace & (1 << step) != 0 {
                    let expected = if model.len() == limit { Err(step) } else {
                        model.push_back(step); Ok(())
                    };
                    assert_eq!(q.push(step), expected);
                } else {
                    assert_eq!(q.pop(), model.pop_front());
                }
                assert_eq!(q.len(), model.len());
            }
        }
    }
    // Ownership on success, full refusal, pop and queue destruction.
    let q = SpinFifo::new(2);
    let item = Arc::new(());
    q.push(item.clone()).unwrap();
    let rejected = q.push(item.clone()).unwrap_err();
    assert!(Arc::ptr_eq(&item, &rejected));
    drop(rejected);
    let consumed = q.pop().unwrap();
    assert!(Arc::ptr_eq(&item, &consumed));
    drop(consumed);
    assert_eq!(Arc::strong_count(&item), 1);
    q.push(item.clone()).unwrap();
    drop(q);
    assert_eq!(Arc::strong_count(&item), 1);

    // Checker sensitivity: a fabricated impossible pop must be rejected.
    let invalid = [Event { start: 0, end: 1, action: Action::Pop,
                           result: Outcome::Pop(Some(42)) }];
    assert!(!linearizable(&invalid, 1, 0, &VecDeque::new()));
    // Multiple overlapping producers/consumers, full/empty results included.
    for trial in 0..256usize {
        let slots = if trial % 2 == 0 { 2 } else { 4 };
        let q = Arc::new(SpinFifo::new(slots));
        let clock = Arc::new(AtomicUsize::new(0));
        let barrier = Arc::new(Barrier::new(3));
        let mut joins = Vec::new();
        for worker in 0..3usize {
            let (q, clock, barrier) = (q.clone(), clock.clone(), barrier.clone());
            joins.push(thread::spawn(move || {
                let mut events = Vec::new();
                barrier.wait();
                for step in 0..3usize {
                    let action = if (trial >> ((worker*3+step)%8)) & 1 == 1 {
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

    // Bounded sustained MPMC test. Multiple consumers do not establish
    // producer order by completion order; exact-once delivery is checked
    // here, with bounded linearizability above and single-consumer order below.
    for consumer_count in [1usize,4] {
        let (done_tx,done_rx) = mpsc::channel();
        thread::spawn(move || {
            let q = Arc::new(SpinFifo::new(32));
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
        done_rx.recv_timeout(Duration::from_secs(15)).expect("candidate MPMC timeout or failure");
    }
    eprintln!("PASS: 6144 sequential traces, ownership, 256 bounded concurrent histories, 8000 sustained deliveries");
}

fn exercise<Q: Queue>(queue: &Q) -> (u128,u128) {
    let start=Instant::now();
    for item in 0..OPS {
        assert_eq!(black_box(queue).push(black_box(item)),Ok(()));
    }
    let push=start.elapsed().as_nanos();
    let start=Instant::now();
    for expected in 0..OPS {
        assert_eq!(black_box(black_box(queue).pop()),Some(expected));
    }
    let pop=start.elapsed().as_nanos();
    assert_eq!(queue.pop(),None);
    assert_eq!(queue.len(),0);
    (push,pop)
}
fn sample<Q:Queue>(queue:Q,warm:bool)->(u128,u128) {
    if warm { let _=exercise(&queue); }
    exercise(&queue)
}
fn main() {
    assert!(!cfg!(debug_assertions),"release build required");
    validate();
    println!("implementation,allocation_state,round,push_ns,pop_ns,both_below_1ms");
    // All samples retained, no platform-based filtering or timing retries.
    let mut fresh_candidate_pass=0;
    for round in 0..ROUNDS {
        for warm in [false,true] {
            for offset in 0..2 {
                let candidate=(round+offset+usize::from(warm))%2==1;
                let (push,pop)=if candidate {
                    sample(SpinFifo::new(SLOTS),warm)
                }else{
                    sample(LockFreeRingBuffer::new(SLOTS),warm)
                };
                let pass=push<LIMIT_NS&&pop<LIMIT_NS;
                if candidate&&!warm&&pass {fresh_candidate_pass+=1;}
                println!("{},{},{},{},{},{}",
                    if candidate{"spin_fifo"}else{"production_crossbeam"},
                    if warm{"warm"}else{"fresh"},round,push,pop,pass);
            }
        }
    }
    eprintln!("Candidate fresh samples meeting original threshold: {fresh_candidate_pass}/{ROUNDS}");
    // Do not substitute the production gate: qualification of the candidate
    // is deliberately stringent, and this independent job fails on any miss.
    if fresh_candidate_pass != ROUNDS {
        eprintln!("REJECT: candidate not consistently below original threshold");
        std::process::exit(1);
    }
}
