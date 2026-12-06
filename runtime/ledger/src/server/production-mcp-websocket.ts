// SPDX-License-Identifier: Apache-2.0
import type { IncomingMessage, Server } from 'node:http'
import type { Duplex } from 'node:stream'
import type { Request, Response } from 'express'
import { WebSocket, WebSocketServer, type RawData } from 'ws'
import { authMiddleware } from '../auth.js'
import { verifiedUser, type VerifiedIdentity } from './production-authority.js'
import { only, parse, record, requestId, RpcError, type DispatchMcp } from './production-mcp.js'

const MAX_CONNECTIONS = 256
const MAX_PENDING = 32
const MAX_SESSION_MS = 15 * 60_000
const AUTH_TIMEOUT_MS = 8_000

/** Apply exactly the same express-jwt verifier to the HTTP upgrade request.
 * The middleware reads the real IncomingMessage headers and sets its verified
 * user property; it does not write to the response. No alternate token parser.
 */
async function authenticate(req: IncomingMessage): Promise<VerifiedIdentity | undefined> {
  const request = req as Request
  return new Promise(resolve => {
    const callback = (error?: unknown) => resolve(error ? undefined : verifiedUser(request))
    try { Promise.resolve(authMiddleware(request, {} as Response, callback)).catch(() => resolve(undefined)) }
    catch { resolve(undefined) }
  })
}
function reject(socket: Duplex, status: number): void {
  if (socket.destroyed) return
  const reason = ({ 400: 'Bad Request', 401: 'Unauthorized', 403: 'Forbidden', 404: 'Not Found',
    429: 'Too Many Requests', 500: 'Internal Server Error', 503: 'Service Unavailable' } as Record<number, string>)[status] ?? 'Error'
  socket.end('HTTP/1.1 ' + status + ' ' + reason + '\r\nConnection: close\r\nContent-Length: 0\r\n\r\n')
}
function bytes(data: RawData): Buffer {
  return Buffer.isBuffer(data) ? data : Array.isArray(data) ? Buffer.concat(data) : Buffer.from(data)
}

/** Authenticated RPC transport only. No broadcast, client-selected tenant, or
 * subscription acknowledgement until an actual authorized event source exists.
 */
export function attachProductionMcpWebSocket(server: Server, dispatch: DispatchMcp): () => void {
  const wss = new WebSocketServer({ noServer: true, maxPayload: 16 * 1024, perMessageDeflate: false })
  let pending = 0
  let stopped = false
  const pendingSockets = new Set<Duplex>()

  function bind(ws: WebSocket, identity: VerifiedIdentity, tenantId: string): void {
    let busy = false
    const close = (code: number, reason: string) => {
      ws.close(code, reason)
      setTimeout(() => ws.terminate(), 1000).unref()
    }
    const sessionDeadline = performance.now() + MAX_SESSION_MS
    const expired = () => Date.now() >= identity.expiresAt * 1000 || performance.now() >= sessionDeadline
    const lifetime = Math.min(MAX_SESSION_MS, Math.max(0, identity.expiresAt * 1000 - Date.now()))
    const timer = setTimeout(() => close(1008, 'Session expired'), lifetime)
    timer.unref()
    ws.on('error', () => { setTimeout(() => ws.terminate(), 1000).unref() })
    ws.once('close', () => clearTimeout(timer))
    const send = (value: unknown) => {
      if (expired()) { close(1008, 'Session expired'); return }
      if (ws.readyState === WebSocket.OPEN) {
        const encoded = JSON.stringify(value)
        if (Buffer.byteLength(encoded) + ws.bufferedAmount > 1024 * 1024) {
          close(1008, 'Response or backpressure limit'); return
        }
        ws.send(encoded, error => { if (error) ws.terminate() })
      }
    }
    ws.on('message', async (data: RawData, isBinary: boolean) => {
      if (busy) { close(1008, 'One outstanding request allowed'); return }
      if (expired()) { close(1008, 'Session expired'); return }
      if (isBinary) { close(1003, 'Text messages required'); return }
      busy = true
      let rpc: unknown
      try {
        const message: unknown = JSON.parse(bytes(data).toString('utf8'))
        if (!record(message) || message.type !== 'mcp_request' || !only(message, ['type', 'mcpRequest'])) {
          throw new RpcError(-32600, 'Unsupported message or tenant selector')
        }
        rpc = message.mcpRequest
        const parsed = parse(rpc)
        const outcome = await dispatch(identity, parsed, tenantId)
        const response = outcome.status === 200
          ? { jsonrpc: '2.0', id: parsed.id, result: outcome.result }
          : { jsonrpc: '2.0', id: parsed.id, error: outcome.error }
        send({ type: 'mcp_response', status: outcome.status, response })
        if (outcome.status === 401 || outcome.status === 403 && outcome.error.message === 'Tenant access denied') {
          close(1008, 'Identity no longer authorized')
        }
      } catch (cause) {
        const failure = cause instanceof RpcError ? cause : new RpcError(-32600, 'Invalid message')
        send({ type: 'mcp_response', status: 400, response: {
          jsonrpc: '2.0', id: requestId(rpc), error: { code: failure.code, message: failure.message },
        } })
      } finally { busy = false }
    })
  }

  const upgrade = async (req: IncomingMessage, socket: Duplex, head: Buffer) => {
    if (req.url !== '/mcp/ws' || req.method !== 'GET') { reject(socket, 404); return }
    if (stopped || pending >= MAX_PENDING || wss.clients.size >= MAX_CONNECTIONS) { reject(socket, 503); return }
    pending++
    pendingSockets.add(socket)
    let cancelled = false
    const onError = () => { cancelled = true; socket.destroy() }
    socket.on('error', onError)
    const timeout = setTimeout(() => { cancelled = true; reject(socket, 503); socket.destroy() }, AUTH_TIMEOUT_MS)
    timeout.unref()
    try {
      // No URL token or alternate identity mechanism; bearer header only.
      if (typeof req.headers.authorization !== 'string') { reject(socket, 401); return }
      const identity = await authenticate(req)
      if (cancelled || stopped || socket.destroyed) return
      if (!identity) { reject(socket, 401); return }
      const admission = await dispatch(identity, { id: 'upgrade', operation: 'discover', limit: 100 })
      if (cancelled || stopped || socket.destroyed) return
      if (admission.status !== 200) { reject(socket, admission.status); return }
      if (wss.clients.size >= MAX_CONNECTIONS) { reject(socket, 503); return }
      wss.handleUpgrade(req, socket, head, ws => {
        bind(ws, Object.freeze({ ...identity }), admission.tenantId)
      })
    } catch { reject(socket, 500) }
    finally {
      clearTimeout(timeout)
      socket.off('error', onError)
      pendingSockets.delete(socket)
      pending--
    }
  }
  server.on('upgrade', upgrade)
  return () => {
    stopped = true
    server.off('upgrade', upgrade)
    for (const socket of pendingSockets) socket.destroy()
    for (const client of wss.clients) client.terminate()
    wss.close()
  }
}
