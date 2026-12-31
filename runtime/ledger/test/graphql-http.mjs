// SPDX-License-Identifier: Apache-2.0
// Exercise the compiled schema, resolvers and Express adapter without a database.
// The fixture supplies the context normally provided by the auth middleware.
import assert from 'node:assert/strict'
import { once } from 'node:events'
import test from 'node:test'
import { ApolloServer } from '@apollo/server'
import { expressMiddleware } from '@as-integrations/express4'
import express from 'express'
import { createResolvers } from '../dist/server/resolvers.js'
import { typeDefs } from '../dist/server/schema.js'

test('GraphQL over Express scopes each resolver call to the current tenant', async (t) => {
  const calls = []
  const prisma = {
    tenant: {
      async findUnique({ where }) {
        calls.push(where)
        return { id: where.id }
      },
    },
  }
  const server = new ApolloServer({ typeDefs, resolvers: createResolvers({ prisma }) })
  await server.start()
  t.after(() => server.stop())

  const app = express()
  app.use('/graphql', express.json(), expressMiddleware(server, {
    context: async ({ req }) => ({ user: { tid: req.get('x-fixture-tenant') } }),
  }))
  const listener = app.listen(0, '127.0.0.1')
  t.after(() => new Promise((resolve, reject) => {
    listener.close(error => error ? reject(error) : resolve())
  }))
  await once(listener, 'listening')
  const url = `http://127.0.0.1:${listener.address().port}/graphql`
  const post = (tenant, query) => fetch(url, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json', 'x-fixture-tenant': tenant },
    body: JSON.stringify({ query }),
    signal: AbortSignal.timeout(5000),
  })

  await Promise.all(['alpha', 'beta'].map(async id => {
    const response = await post(id, '{ tenant { id } }')
    assert.equal(response.status, 200)
    assert.deepEqual(await response.json(), { data: { tenant: { id } } })
  }))
  const invalid = await post('gamma', '{ tenant { unknownField } }')
  assert.equal(invalid.status, 400)
  assert.ok((await invalid.json()).errors.length > 0)
  assert.deepEqual(calls.map(where => where.id).sort(), ['alpha', 'beta'])
})
