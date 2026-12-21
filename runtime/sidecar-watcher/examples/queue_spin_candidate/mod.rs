// SPDX-License-Identifier: Apache-2.0
//! Experimental serialized bounded FIFO. Not production, not lock-free.
//!
//! Compared to the current ArrayQueue, the uncontended path performs one
//! acquire CAS and a release store, rather than per-slot publication plus
//! queue-index synchronization. It trades concurrent progress for simplicity.
//! A preempted holder can delay all other threads; no fairness bound is claimed.
use std::{
    cell::UnsafeCell,
    collections::VecDeque,
    hint::spin_loop,
    sync::atomic::{AtomicBool, Ordering},
    thread,
};

pub struct SpinFifo<T> {
    locked: AtomicBool,
    items: UnsafeCell<VecDeque<T>>,
    limit: usize,
}

// SAFETY: T: Send permits ownership transfer across threads. All access to
// the UnsafeCell is serialized by the acquire/release lock. No reference to
// the deque or its elements escapes the private with_items method. Dropping
// the queue requires exclusive ownership and uses ordinary VecDeque drop.
unsafe impl<T: Send> Sync for SpinFifo<T> {}

struct Release<'a>(&'a AtomicBool);

impl Drop for Release<'_> {
    #[inline(always)]
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

impl<T> SpinFifo<T> {
    pub fn new(slots: usize) -> Self {
        let limit = slots.checked_next_power_of_two().expect("slot capacity overflow") - 1;
        Self {
            locked: AtomicBool::new(false),
            items: UnsafeCell::new(VecDeque::with_capacity(limit)),
            limit,
        }
    }

    #[inline(always)]
    fn acquire(&self) -> Release<'_> {
        let mut spins = 0;
        loop {
            if self.locked.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok() {
                return Release(&self.locked);
            }
            // Test/test-and-set avoids repeatedly writing a contended line.
            while self.locked.load(Ordering::Relaxed) {
                if spins < 32 {
                    spin_loop();
                    spins += 1;
                } else {
                    thread::yield_now();
                    spins = 0;
                }
            }
        }
    }

    #[inline(always)]
    fn with_items<R>(&self, f: impl FnOnce(&mut VecDeque<T>) -> R) -> R {
        let _release = self.acquire();
        // SAFETY: only the unique lock holder accesses the deque; the RAII
        // guard releases on normal return and unwinding. The closure result
        // cannot borrow from the short-lived mutable reference.
        f(unsafe { &mut *self.items.get() })
    }

    #[inline(always)]
    pub fn push(&self, value: T) -> Result<(), T> {
        self.with_items(|items| {
            if items.len() == self.limit {
                Err(value)
            } else {
                items.push_back(value);
                Ok(())
            }
        })
    }

    #[inline(always)]
    pub fn pop(&self) -> Option<T> {
        self.with_items(VecDeque::pop_front)
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.with_items(|items| items.len())
    }
}
