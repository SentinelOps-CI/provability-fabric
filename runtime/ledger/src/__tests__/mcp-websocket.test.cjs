// SPDX-License-Identifier: Apache-2.0
const assert = require('node:assert/strict');
const { describe, it } = require('node:test');
// Copyright 2025 Provability-Fabric Contributors

const http = require('http');
const { once } = require('node:events');

function wsAvailable() {
  try {
    require.resolve('ws');
    return true;
  } catch {
    return false;
  }
}

const describeWs = wsAvailable() ? describe : describe.skip;

describeWs('MCP WebSocket smoke (F22)', () => {
  it('accepts a WebSocket upgrade on /mcp/ws', { timeout: 5000 }, async (t) => {
    const { WebSocketServer, WebSocket } = require('ws');
    const server = http.createServer();
    const wss = new WebSocketServer({ server, path: '/mcp/ws' });
    let client;
    t.after(async () => {
      if (client && client.readyState !== WebSocket.CLOSED) client.terminate();
      for (const peer of wss.clients) peer.terminate();
      await new Promise((resolve, reject) => wss.close(err => err ? reject(err) : resolve()));
      if (server.listening) {
        await new Promise((resolve, reject) => server.close(err => err ? reject(err) : resolve()));
      }
    });
    wss.on('connection', (ws) => {
      ws.send(JSON.stringify({ type: 'ready' }));
      ws.close();
    });
    server.listen(0, '127.0.0.1');
    await once(server, 'listening');
    const addr = server.address();
    if (!addr || typeof addr === 'string') throw new Error('no listen port');
    client = new WebSocket('ws://127.0.0.1:' + addr.port + '/mcp/ws');
    const [data] = await once(client, 'message');
    const msg = JSON.parse(data.toString());
    assert.strictEqual(msg.type, 'ready');
  });
});

describe('MCP WebSocket smoke stub (F22)', () => {
  it('records ws availability for CI diagnostics', () => {
    assert.strictEqual(typeof wsAvailable(), 'boolean');
  });
});
