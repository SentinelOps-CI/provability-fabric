// SPDX-License-Identifier: Apache-2.0

export type RateDecision = 'allow' | 'rate' | 'capacity'
const WINDOW_MS = 60_000
const MAX_KEYS = 4096
const MAX_ACTIVE = 64
const MAX_KEY_BYTES = 4096
const MAX_REQUESTS = 100

/** Per-process bounded admission state. Monotonic time is independent of
 * wall-clock corrections. Live quota entries are never evicted to make room.
 * Both methods are synchronous: no await can split a state transition.
 */
export class ProductionMcpAdmission {
  private readonly windows = new Map<string, number[]>()
  private active = 0

  constructor(
    private readonly clock: () => number = () => performance.now(),
    private readonly maxKeys: number = MAX_KEYS,
    private readonly maxActive: number = MAX_ACTIVE,
  ) {
    if (!Number.isInteger(maxKeys) || maxKeys < 1 || maxKeys > MAX_KEYS ||
        !Number.isInteger(maxActive) || maxActive < 1 || maxActive > MAX_ACTIVE) {
      throw new Error('Invalid MCP admission bounds')
    }
  }

  /** Returns an idempotent release function, or undefined at capacity. */
  enter(): (() => void) | undefined {
    if (this.active >= this.maxActive) return undefined
    this.active++
    let released = false
    return () => {
      if (!released) { released = true; this.active-- }
    }
  }

  charge(key: string, requests: number): RateDecision {
    if (!Number.isInteger(requests) || requests < 1 || requests > MAX_REQUESTS ||
        !key || Buffer.byteLength(key, 'utf8') > MAX_KEY_BYTES) return 'capacity'
    const now = this.clock()
    if (!Number.isFinite(now)) return 'capacity'
    const cutoff = now - WINDOW_MS
    let stamps = this.windows.get(key)
    if (!stamps && this.windows.size >= this.maxKeys) {
      // Entries are appended in monotonic order. Prune only completely expired
      // windows; partially live windows still retain their key and budget.
      for (const [candidate, values] of this.windows) {
        if (values[values.length - 1] <= cutoff) this.windows.delete(candidate)
      }
      if (this.windows.size >= this.maxKeys) return 'capacity'
    }
    stamps = (stamps ?? []).filter(stamp => stamp > cutoff)
    if (stamps.length >= requests) return 'rate'
    stamps.push(now)
    this.windows.set(key, stamps)
    return 'allow'
  }
}
