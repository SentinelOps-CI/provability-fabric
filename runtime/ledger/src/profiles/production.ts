// SPDX-License-Identifier: Apache-2.0
// Copyright 2025 Provability-Fabric Contributors
import { PrismaClient } from '@prisma/client'
import express from 'express'
import { ApolloServer } from '@apollo/server'
import { expressMiddleware } from '@as-integrations/express4'
import bodyParser from 'body-parser'
import cors from 'cors'
import { authMiddleware } from '../auth.js'
import { typeDefs } from '../server/schema.js'
import { createResolvers } from '../server/resolvers.js'
import { requireVerifiedTenant, verifiedUser } from '../server/production-authority.js'
import { registerProductionRestRoutes } from '../server/production-rest.js'
import { createReadPolicyClient, createMcpDispatcher, registerProductionMcp } from '../server/production-mcp.js'
import { attachProductionMcpWebSocket } from '../server/production-mcp-websocket.js'
import { assertRestrictedServingRole } from '../server/serving-role.js'
import { assertReceiptServingRole, loadReceiptSigners, registerProductionReceipts } from '../server/production-receipts.js'
import { withVerifiedTenantTransaction } from '../server/tenant-transaction.js'

export async function startProductionProfile(): Promise<void> {
  if (!process.env.AUTH0_DOMAIN?.trim() || !process.env.AUTH0_AUDIENCE?.trim()) {
    throw new Error('Production ledger requires AUTH0_DOMAIN and AUTH0_AUDIENCE')
  }
  const prisma = new PrismaClient()
  try {
    await assertRestrictedServingRole(prisma)
    const receiptSigners = loadReceiptSigners(process.env.PF_RETRIEVAL_RECEIPT_KEYS_JSON)
    if (receiptSigners.size) await assertReceiptServingRole(prisma)
    const app = express()
    const port = process.env.PORT || 4000
    app.use(cors())
    // Receipt admission must precede JSON parsing as well as verification and SQL.
    registerProductionReceipts(app, prisma, receiptSigners)
    app.use(bodyParser.json())
    registerProductionRestRoutes(app, prisma)
    const dispatchMcp = createMcpDispatcher(prisma, createReadPolicyClient(
      process.env.SIDECAR_URL || 'http://localhost:8006',
      'https://' + process.env.AUTH0_DOMAIN + '/',
      process.env.PF_MCP_POLICY_TOKEN,
    ))
    registerProductionMcp(app, dispatchMcp)
    const apolloServer = new ApolloServer({
      typeDefs,
      resolvers: createResolvers({ prisma }, (user, operation) =>
        withVerifiedTenantTransaction(prisma, user.tid, (tx, id) =>
          operation(tx, { ...user, tid: id })
        )
      ),
      includeStacktraceInErrorResponses: false,
      formatError: error => error.extensions?.code === 'INTERNAL_SERVER_ERROR'
        ? { message: 'Operation failed', extensions: { code: 'INTERNAL_SERVER_ERROR' } }
        : error,
    })
    await apolloServer.start()
    app.use('/graphql', authMiddleware, requireVerifiedTenant(prisma),
      expressMiddleware(apolloServer, { context: async ({ req }) => ({ user: verifiedUser(req)! }) })
    )
    const httpServer = app.listen(port, () => {
      console.log(`Ledger service ready at http://localhost:${port}`)
      console.log('Production MCP read-only HTTP and WebSocket RPC configured')
    })
    const stopMcpWebSocket = attachProductionMcpWebSocket(httpServer, dispatchMcp)
    const shutdown = async () => {
      stopMcpWebSocket()
      httpServer.close()
      try { await apolloServer.stop(); await prisma.$disconnect() }
      finally { process.exit(0) }
    }
    process.on('SIGINT', shutdown)
    process.on('SIGTERM', shutdown)
  } catch (error) {
    await prisma.$disconnect()
    throw error
  }
}
