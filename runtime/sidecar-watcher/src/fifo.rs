// SPDX-License-Identifier: Apache-2.0
//! Serialized bounded FIFO. The historical public type name is retained for
//! compatibility. A descheduled owner delays all other users. There is no
//! fairness or lock-free progress guarantee.

use std::cell::UnsafeCell;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;

struct Ring<T> {
    slots: Box<[Option<T>]>,
    head: usize,
    tail: usize,
}

/// One reserved slot distinguishes full from empty. Queue operations serialize
/// on a short critical section. No allocation or user callback occurs inside it.
pub struct LockFreeRingBuffer<T> {
    held: AtomicBool,
    mask: usize,
    ring: UnsafeCell<Ring<T>>,
}

// SAFETY: all shared access to ring is through with_ring. Only the successful
// false -> true transition grants access, and the next acquire synchronizes
// with the preceding release. No borrow of ring escapes. T crosses threads by
// ownership transfer only. Destruction requires exclusive ownership.
unsafe impl<T: Send> Sync for LockFreeRingBuffer<T> {}

struct Release<'a>(&'a AtomicBool);

impl Drop for Release<'_> {
    #[inline]
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

impl<T> LockFreeRingBuffer<T> {
    pub fn new(capacity: usize) -> Self {
        let count = capacity.checked_next_power_of_two().expect("FIFO capacity overflow");
        let mut slots = Vec::with_capacity(count);
        slots.resize_with(count, || None);
        Self {
            held: AtomicBool::new(false),
            mask: count - 1,
            ring: UnsafeCell::new(Ring {
                slots: slots.into_boxed_slice(),
                head: 0,
                tail: 0,
            }),
        }
    }

    pub fn slot_capacity(&self) -> usize {
        self.mask + 1
    }

    #[cold]
    fn acquire_contended(&self) {
        let mut spins = 0;
        loop {
            while self.held.load(Ordering::Relaxed) {
                if spins < 16 {
                    std::hint::spin_loop();
                    spins += 1;
                } else {
                    thread::yield_now();
                }
            }
            if self.held.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok() {
                return;
            }
        }
    }

    #[inline(always)]
    fn with_ring<R>(&self, f: impl FnOnce(&mut Ring<T>) -> R) -> R {
        if self.held.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            self.acquire_contended();
        }
        let _release = Release(&self.held);
        // SAFETY: we own the only grant, including during unwinding. The
        // closure's result R is independent of the temporary mutable borrow.
        f(unsafe { &mut *self.ring.get() })
    }

    #[inline(always)]
    pub fn push(&self, item: T) -> Result<(), T> {
        self.with_ring(|ring| {
            let next = (ring.tail + 1) & self.mask;
            if next == ring.head {
                return Err(item);
            }
            // Occupied slots are exactly [head, tail) modulo the slot count.
            debug_assert!(ring.slots[ring.tail].is_none());
            ring.slots[ring.tail] = Some(item);
            ring.tail = next;
            Ok(())
        })
    }

    #[inline(always)]
    pub fn pop(&self) -> Option<T> {
        self.with_ring(|ring| {
            if ring.head == ring.tail {
                return None;
            }
            let item = ring.slots[ring.head].take();
            debug_assert!(item.is_some());
            ring.head = (ring.head + 1) & self.mask;
            item
        })
    }

    /// Snapshot only. Concurrent operations can change occupancy immediately.
    #[inline]
    pub fn len(&self) -> usize {
        self.with_ring(|ring| ring.tail.wrapping_sub(ring.head) & self.mask)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn is_full(&self) -> bool {
        self.len() == self.mask
    }
}

#[cfg(test)]
#[path = "fifo_tests.rs"]
mod tests;
