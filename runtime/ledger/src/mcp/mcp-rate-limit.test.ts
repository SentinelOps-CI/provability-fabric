/**
 * SPDX-License-Identifier: Apache-2.0
 * Copyright 2025 Provability-Fabric Contributors
 */

import assert from 'node:assert/strict';
import { beforeEach, describe, it } from 'node:test';
import winston from 'winston';
import { SlidingWindowRateLimiter } from './sliding-window-rate-limiter.js';
import { JCSValidator } from './jcs-validator.js';

function silentLogger(): winston.Logger {
  return winston.createLogger({
    silent: true,
    transports: [new winston.transports.Console()],
  });
}

describe('SlidingWindowRateLimiter', () => {
  let now: number;
  beforeEach(() => {
    now = Date.parse('2026-07-22T12:00:00.000Z');
  });

  it('denies after N acquisitions in the same window', () => {
    const limiter = new SlidingWindowRateLimiter(() => now);
    const key = 'tenant-a:tools/list';
    const limit = { requests: 3, windowMs: 60_000 };

    assert.strictEqual(limiter.tryAcquire(key, limit), true);
    assert.strictEqual(limiter.tryAcquire(key, limit), true);
    assert.strictEqual(limiter.tryAcquire(key, limit), true);
    assert.strictEqual(limiter.tryAcquire(key, limit), false);
    assert.strictEqual(limiter.currentCount(key, limit.windowMs), 3);
  });

  it('isolates keys by tenant:method', () => {
    const limiter = new SlidingWindowRateLimiter(() => now);
    const limit = { requests: 1, windowMs: 60_000 };

    assert.strictEqual(limiter.tryAcquire('tenant-a:tools/list', limit), true);
    assert.strictEqual(limiter.tryAcquire('tenant-a:tools/list', limit), false);
    assert.strictEqual(limiter.tryAcquire('tenant-b:tools/list', limit), true);
    assert.strictEqual(limiter.tryAcquire('tenant-a:tools/call', limit), true);
  });

  it('allows new acquisitions after sliding-window rollover', () => {
    const limiter = new SlidingWindowRateLimiter(() => now);
    const key = 'tenant-a:tools/list';
    const limit = { requests: 2, windowMs: 60_000 };

    assert.strictEqual(limiter.tryAcquire(key, limit), true);
    assert.strictEqual(limiter.tryAcquire(key, limit), true);
    assert.strictEqual(limiter.tryAcquire(key, limit), false);

    now += 60_001;

    assert.strictEqual(limiter.tryAcquire(key, limit), true);
    assert.strictEqual(limiter.tryAcquire(key, limit), true);
    assert.strictEqual(limiter.tryAcquire(key, limit), false);
  });

  it('prunes only timestamps that fall outside the window', () => {
    const limiter = new SlidingWindowRateLimiter(() => now);
    const key = 'tenant-a:resources/read';
    const limit = { requests: 2, windowMs: 10_000 };

    assert.strictEqual(limiter.tryAcquire(key, limit), true);
    now += 5_000;
    assert.strictEqual(limiter.tryAcquire(key, limit), true);
    assert.strictEqual(limiter.tryAcquire(key, limit), false);

    now += 5_001;
    assert.strictEqual(limiter.currentCount(key, limit.windowMs), 1);
    assert.strictEqual(limiter.tryAcquire(key, limit), true);
    assert.strictEqual(limiter.tryAcquire(key, limit), false);
  });
});

describe('JCSValidator cache hit rate', () => {
  it('reports zero hit rate before validation', () => {
    const validator = new JCSValidator(silentLogger());
    assert.strictEqual(validator.getStats().cacheHitRate, 0);
    assert.strictEqual(validator.getStats().cacheHits, 0);
    assert.strictEqual(validator.getStats().cacheMisses, 0);
  });

  it('computes hit rate after a warm cache', () => {
    const validator = new JCSValidator(silentLogger());
    const schema = validator.getSchema('tool_call');
    assert.notStrictEqual(schema, null);

    const input = { name: 'echo', arguments: { text: 'hi' } };
    const first = validator.validateInput(input, schema!);
    const second = validator.validateInput(input, schema!);
    const third = validator.validateInput(input, schema!);

    assert.strictEqual(first.valid, true);
    assert.deepStrictEqual(second, first);
    assert.deepStrictEqual(third, first);

    const stats = validator.getStats();
    assert.strictEqual(stats.cacheMisses, 1);
    assert.strictEqual(stats.cacheHits, 2);
    assert.strictEqual(stats.cacheSize, 1);
    assert.ok(Math.abs((stats.cacheHitRate) - (2 / 3)) < 0.005);
  });

  it('retains hit/miss counters after clearCache', () => {
    const validator = new JCSValidator(silentLogger());
    const schema = validator.getSchema('tool_call')!;
    const input = { name: 'echo', arguments: {} };

    validator.validateInput(input, schema);
    validator.validateInput(input, schema);
    validator.clearCache();

    const stats = validator.getStats();
    assert.strictEqual(stats.cacheSize, 0);
    assert.strictEqual(stats.cacheMisses, 1);
    assert.strictEqual(stats.cacheHits, 1);
    assert.ok(Math.abs((stats.cacheHitRate) - (0.5)) < 0.005);
  });
});
