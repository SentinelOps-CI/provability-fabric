# syntax=docker/dockerfile:1.7
# SPDX-License-Identifier: Apache-2.0
# Copyright 2025 Provability-Fabric Contributors

FROM node:22-bookworm-slim AS builder

WORKDIR /app
RUN apt-get update && apt-get install -y --no-install-recommends openssl ca-certificates \
    && rm -rf /var/lib/apt/lists/*
COPY package*.json ./
RUN --mount=type=cache,target=/root/.npm npm ci --include=dev --no-audit --no-fund

COPY . .
RUN npx prisma generate
RUN rm -rf dist node_modules/.cache/tsbuildinfo && npm run build
RUN test -f dist/index.js
# Keep the locked production graph and generated Prisma client only.
RUN sha256sum package-lock.json > /tmp/ledger-lock.sha256 \
    && npm prune --omit=dev --ignore-scripts --no-audit --no-fund \
    && sha256sum -c /tmp/ledger-lock.sha256 \
    && npm ls --omit=dev --all >/dev/null \
    && node --input-type=module -e 'import { PrismaClient } from "@prisma/client"; if (typeof PrismaClient !== "function") process.exit(1)' \
    && test -x node_modules/.bin/prisma \
    && test ! -e node_modules/.bin/jest \
    && test ! -e node_modules/.bin/tsc

FROM node:22-bookworm-slim AS runner

WORKDIR /app

RUN apt-get update && apt-get install -y --no-install-recommends openssl ca-certificates curl \
    && rm -rf /var/lib/apt/lists/*

COPY --from=builder /app/dist ./dist
COPY --from=builder /app/node_modules ./node_modules
COPY --from=builder /app/package*.json ./
COPY --from=builder /app/prisma ./prisma

EXPOSE 4000

ENV NODE_ENV=production
ENV PROFILE=production
RUN chown -R node:node /app
USER node

# Production serving must never run administrative schema migrations.
# Apply migrations in a separate one-shot deployment job using the same image.
CMD ["node", "dist/index.js"]