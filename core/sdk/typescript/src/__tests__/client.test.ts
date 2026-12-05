// SPDX-License-Identifier: Apache-2.0
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import http from 'http';
import { AddressInfo } from 'net';
import { ProvabilityFabricClient } from '../client.js';
import { ProvabilityFabricSDK } from '../index.js';
import { createIdempotentRetry, retryMiddleware } from '../retry.js';
import { ProvabilityFabricError } from '../errors.js';

type Handler = (
  req: http.IncomingMessage,
  res: http.ServerResponse,
  url: URL
) => void | Promise<void>;

async function withMockServer(
  handler: Handler,
  fn: (baseUrl: string, counts: { hits: Map<string, number> }) => Promise<void>
): Promise<void> {
  const hits = new Map<string, number>();
  const server = http.createServer(async (req, res) => {
    const url = new URL(req.url ?? '/', 'http://127.0.0.1');
    const key = `${req.method ?? 'GET'} ${url.pathname}`;
    hits.set(key, (hits.get(key) ?? 0) + 1);
    try {
      await handler(req, res, url);
    } catch {
      res.statusCode = 500;
      res.end(JSON.stringify({ error: 'handler failed' }));
    }
  });

  await new Promise<void>((resolve) => server.listen(0, '127.0.0.1', resolve));
  const { port } = server.address() as AddressInfo;
  const baseUrl = `http://127.0.0.1:${port}`;

  try {
    await fn(baseUrl, { hits });
  } finally {
    await new Promise<void>((resolve, reject) =>
      server.close((err) => (err ? reject(err) : resolve()))
    );
  }
}

describe('ProvabilityFabricClient HTTP lifecycle', () => {
  it('connect() probes /health and enables subsequent requests', async () => {
    await withMockServer(
      (req, res, url) => {
        if (url.pathname === '/health') {
          res.setHeader('Content-Type', 'application/json');
          res.end(JSON.stringify({ status: 'healthy', timestamp: '2026-01-01T00:00:00Z' }));
          return;
        }
        if (url.pathname === '/api/status') {
          res.setHeader('Content-Type', 'application/json');
          res.end(
            JSON.stringify({
              service: 'Provability-Fabric Ledger',
              status: 'running',
            })
          );
          return;
        }
        res.statusCode = 404;
        res.end('not found');
      },
      async (baseUrl, { hits }) => {
        const client = new ProvabilityFabricClient({
          endpoint: baseUrl,
          retries: 0,
          timeout: 2000,
        });
        assert.strictEqual(client.isConnected(), false);

        await client.connect();
        assert.strictEqual(client.isConnected(), true);
        assert.strictEqual(hits.get('GET /health'), 1);

        const status = await client.getStatus();
        assert.strictEqual(status.status, 'running');
        assert.ok(typeof status.service === 'string' && status.service.includes('Ledger'));

        await client.disconnect();
        assert.strictEqual(client.isConnected(), false);

        await assert.rejects(client.getStatus(), {
          code: 'NOT_CONNECTED',
        });
      }
    );
  });

  it('connect() fails closed when /health is unhealthy', async () => {
    await withMockServer(
      (_req, res) => {
        res.statusCode = 503;
        res.end(JSON.stringify({ status: 'down' }));
      },
      async (baseUrl) => {
        const client = new ProvabilityFabricClient({
          endpoint: baseUrl,
          retries: 0,
          timeout: 2000,
        });
        await assert.rejects(client.connect(), ProvabilityFabricError);
        assert.strictEqual(client.isConnected(), false);
      }
    );
  });

  it('retries idempotent GET on 503 then succeeds', async () => {
    let apiHits = 0;
    await withMockServer(
      (_req, res, url) => {
        res.setHeader('Content-Type', 'application/json');
        if (url.pathname === '/health') {
          res.end(JSON.stringify({ status: 'healthy' }));
          return;
        }
        apiHits += 1;
        if (apiHits < 3) {
          res.statusCode = 503;
          res.end(JSON.stringify({ error: 'unavailable' }));
          return;
        }
        res.end(JSON.stringify({ status: 'running', attempts: apiHits }));
      },
      async (baseUrl, { hits }) => {
        const client = new ProvabilityFabricClient({
          endpoint: baseUrl,
          retries: 3,
          baseDelay: 1,
          maxDelay: 5,
          timeout: 2000,
        });
        await client.connect();
        const status = await client.getStatus();
        assert.strictEqual(status.status, 'running');
        assert.strictEqual(hits.get('GET /api/status'), 3);
      }
    );
  });

  it('does not retry non-idempotent POST', async () => {
    let posts = 0;
    await withMockServer(
      (_req, res, url) => {
        res.setHeader('Content-Type', 'application/json');
        if (url.pathname === '/health') {
          res.end(JSON.stringify({ status: 'healthy' }));
          return;
        }
        posts += 1;
        res.statusCode = 503;
        res.end(JSON.stringify({ error: 'unavailable' }));
      },
      async (baseUrl) => {
        const client = new ProvabilityFabricClient({
          endpoint: baseUrl,
          retries: 5,
          baseDelay: 1,
          maxDelay: 5,
          timeout: 2000,
        });
        await client.connect();
        await assert.rejects(client.request('POST', '/usage', { n: 1 }), {
          statusCode: 503,
        });
        assert.strictEqual(posts, 1);
      }
    );
  });

  it('SDK initializeClient returns a working HTTP client (not null)', async () => {
    await withMockServer(
      (_req, res, url) => {
        res.setHeader('Content-Type', 'application/json');
        if (url.pathname === '/health') {
          res.end(JSON.stringify({ status: 'healthy' }));
          return;
        }
        res.end(JSON.stringify({ status: 'running' }));
      },
      async (baseUrl) => {
        const sdk = new ProvabilityFabricSDK({
          endpoint: baseUrl,
          retries: 0,
          timeout: 2000,
        });
        const client = sdk.getClient();
        assert.ok(client instanceof ProvabilityFabricClient);
        await sdk.connect();
        assert.strictEqual(client.isConnected(), true);
        await sdk.disconnect();
      }
    );
  });
});

describe('retryMiddleware (idempotent outbound)', () => {
  it('retries GET and does not retry POST', async () => {
    let gets = 0;
    let posts = 0;
    const retry = retryMiddleware({ maxRetries: 2, baseDelay: 1, maxDelay: 5 });

    const getResult = await retry('GET', async () => {
      gets += 1;
      if (gets < 3) {
        const err = new ProvabilityFabricError('fail', 'HTTP_ERROR', 503);
        throw err;
      }
      return 'ok';
    });
    assert.strictEqual(getResult, 'ok');
    assert.strictEqual(gets, 3);

    await assert.rejects(
      retry('POST', async () => {
        posts += 1;
        throw new ProvabilityFabricError('fail', 'HTTP_ERROR', 503);
      }),
      { statusCode: 503 }
    );
    assert.strictEqual(posts, 1);
  });

  it('createIdempotentRetry matches retryMiddleware', async () => {
    const a = createIdempotentRetry({ maxRetries: 0, baseDelay: 1, maxDelay: 1 });
    const b = retryMiddleware({ maxRetries: 0, baseDelay: 1, maxDelay: 1 });
    assert.strictEqual(await a('GET', async () => 1), 1);
    assert.strictEqual(await b('HEAD', async () => 2), 2);
  });
});
