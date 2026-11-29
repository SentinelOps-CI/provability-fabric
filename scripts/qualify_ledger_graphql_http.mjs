// SPDX-License-Identifier: Apache-2.0
// Actual loopback HTTP integration control for the prospective Apollo migration.
import assert from "node:assert/strict";
import { once } from "node:events";
import express from "express";
import { ApolloServer } from "@apollo/server";
import { expressMiddleware } from "@as-integrations/express4";

const apollo = new ApolloServer({
  typeDefs: "type Query { identity: String!, failure: String } type Mutation { echo(value: String!): String! }",
  resolvers: {
    Query: {
      identity: (_parent, _args, context) => context.identity,
      failure: () => { throw new Error("fixture execution failure"); },
    },
    Mutation: { echo: (_parent, { value }) => value },
  },
  includeStacktraceInErrorResponses: false,
});
await apollo.start();
const app = express();
app.use("/graphql", express.json(), expressMiddleware(apollo, {
  context: async ({ req }) => ({ identity: req.get("x-fixture-identity") ?? "anonymous" }),
}));
const server = app.listen(0, "127.0.0.1");
try {
  await once(server, "listening");
  const url = "http://127.0.0.1:" + server.address().port + "/graphql";
  async function query(query, variables, identity = "tenant-a") {
    const response = await fetch(url, { method: "POST", headers: {
      "content-type": "application/json", "x-fixture-identity": identity,
    }, body: JSON.stringify({ query, variables }), signal: AbortSignal.timeout(5000) });
    return { status: response.status, body: await response.json() };
  }
  for (const identity of ["tenant-a", "tenant-b"]) {
    const result = await query("{ identity }", {}, identity);
    assert.equal(result.status, 200);
    assert.deepEqual(result.body.data, { identity });
    assert.equal(result.body.errors, undefined);
  }
  const mutation = await query("mutation($v:String!){echo(value:$v)}", { v: "fixture" });
  assert.equal(mutation.status, 200);
  assert.deepEqual(mutation.body.data, { echo: "fixture" });
  const invalid = await query("{ nonexistent }", {});
  assert.equal(invalid.status, 400);
  assert.equal(invalid.body.errors[0].extensions.code, "GRAPHQL_VALIDATION_FAILED");
  const failure = await query("{ identity failure }", {});
  assert.equal(failure.status, 200);
  assert.deepEqual(failure.body.data, { identity: "tenant-a", failure: null });
  assert.equal(failure.body.errors[0].message, "fixture execution failure");
  assert.equal(failure.body.errors[0].extensions.stacktrace, undefined);
  console.log("PASS: 5 actual Apollo HTTP middleware controls");
} finally {
  await apollo.stop();
  await new Promise((resolve, reject) => server.close(error => error ? reject(error) : resolve()));
}
