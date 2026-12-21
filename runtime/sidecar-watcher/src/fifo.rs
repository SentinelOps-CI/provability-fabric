// SPDX-License-Identifier: Apache-2.0
//! Bounded FIFO with one-way migration on contention. The historical type
//! name is retained for compatibility. A paused ring owner delays migration.

use crossbeam_queue::ArrayQueue;
use std::cell::UnsafeCell;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::OnceLock;

struct Ring<T> {
    slots: Box<[Option<T>]>,
    head: usize,
    tail: usize,
}

impl<T> Ring<T> {
    #[inline]
    fn pop(&mut self, mask: usize) -> Option<T> {
        if self.head == self.tail {
            return None;
        }
        let item = self.slots[self.head].take();
        debug_assert!(item.is_some());
        self.head = (self.head + 1) & mask;
        item
    }
}

enum Backend<'a, T> {
    Local(&'a mut Ring<T>),
    Shared(&'a ArrayQueue<T>),
}

/// The rounded slot count includes one reserved slot in either representation.
pub struct LockFreeRingBuffer<T> {
    held: AtomicBool,
    mask: usize,
    ring: UnsafeCell<Ring<T>>,
    shared: OnceLock<ArrayQueue<T>>,
}

// SAFETY: ring access is exclusive under held. Only an exchange observing
// false grants access, and its acquire observes the preceding owner's release.
// No ring borrow escapes access(). OnceLock publishes the fully populated
// ArrayQueue, which synchronizes its own users. T is transferred by ownership.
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
        assert!(capacity <= 1usize << (usize::BITS - 1), "FIFO capacity overflow");
        let count = capacity.next_power_of_two();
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
            shared: OnceLock::new(),
        }
    }

    pub fn slot_capacity(&self) -> usize {
        self.mask + 1
    }

    #[cold]
    fn promote(&self) -> &ArrayQueue<T> {
        loop {
            if let Some(queue) = self.shared.get() {
                return queue;
            }
            if !self.held.swap(true, Ordering::Acquire) {
                break;
            }
            std::thread::yield_now();
        }
        let _release = Release(&self.held);
        // Another contender might have migrated the ring just before the
        // exchange. Only the initializer touches the old storage.
        self.shared.get_or_init(|| {
            // SAFETY: held is ours until after OnceLock publishes the queue.
            let ring = unsafe { &mut *self.ring.get() };
            // Zero usable slots are handled by push before entering access.
            let queue = ArrayQueue::new(self.mask.max(1));
            while let Some(value) = ring.pop(self.mask) {
                // Both representations have the same logical capacity.
                assert!(queue.push(value).is_ok(), "FIFO migration overflow");
            }
            ring.slots = Box::default();
            queue
        })
    }

    #[inline(always)]
    fn access<R>(&self, f: impl FnOnce(Backend<'_, T>) -> R) -> R {
        if let Some(queue) = self.shared.get() {
            return f(Backend::Shared(queue));
        }
        if self.held.swap(true, Ordering::Acquire) {
            return f(Backend::Shared(self.promote()));
        }
        let release = Release(&self.held);
        // Pair the initial optimistic read with a second check under the
        // guard. A completed migration invalidates the old ring permanently.
        if let Some(queue) = self.shared.get() {
            drop(release);
            return f(Backend::Shared(queue));
        }
        // SAFETY: exclusive access, released by RAII even on unwind.
        f(Backend::Local(unsafe { &mut *self.ring.get() }))
    }

    #[inline(always)]
    pub fn push(&self, item: T) -> Result<(), T> {
        if self.mask == 0 {
            return Err(item);
        }
        self.access(|backend| match backend {
            Backend::Shared(queue) => queue.push(item),
            Backend::Local(ring) => {
                let next = (ring.tail + 1) & self.mask;
                if next == ring.head {
                    return Err(item);
                }
                debug_assert!(ring.slots[ring.tail].is_none());
                ring.slots[ring.tail] = Some(item);
                ring.tail = next;
                Ok(())
            }
        })
    }

    #[inline(always)]
    pub fn pop(&self) -> Option<T> {
        self.access(|backend| match backend {
            Backend::Shared(queue) => queue.pop(),
            Backend::Local(ring) => ring.pop(self.mask),
        })
    }

    /// Snapshot only. Concurrent operations can change occupancy immediately.
    #[inline]
    pub fn len(&self) -> usize {
        self.access(|backend| match backend {
            Backend::Shared(queue) => queue.len(),
            Backend::Local(ring) => ring.tail.wrapping_sub(ring.head) & self.mask,
        })
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn is_full(&self) -> bool {
        self.len() == self.mask
    }
}

#[cfg(test)]
#[path = "../tests/fifo_tests.rs"]
mod tests;
