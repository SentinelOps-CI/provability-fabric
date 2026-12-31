# Ledger service (GraphQL)

## Setup

Use Node.js 22.18 or later for Apollo Server 6, GraphQL 17 and the Express 4 adapter. The container and ledger CI use Node.js 22.

Run these commands from this directory.

```bash
npm ci
npx prisma generate
npm run build
node --test test/graphql-http.mjs
```

`@prisma/client` is generated into `node_modules/.prisma` and `node_modules/@prisma/client` after `prisma generate`. Do not commit `node_modules` or generated Prisma output.

## Common commands

- `npm run dev:minimal` — minimal local server
- `npm test` — Jest tests
- `npm run prisma:migrate` — apply migrations (development)
- `npm run prisma:studio` — Prisma Studio UI

See [package.json](package.json) for all scripts.
