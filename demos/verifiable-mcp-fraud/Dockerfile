# SPDX-License-Identifier: Apache-2.0
# Copyright 2025 SentinelOps Platform Contributors

# Keep the checked-in file: SDK dependency at its exact relative path.
# Both install contexts are isolated from the repository root workspace.
FROM node:22-alpine AS build
WORKDIR /repo/core/sdk/typescript
COPY core/sdk/typescript/package.json core/sdk/typescript/package-lock.json ./
RUN npm ci --no-audit --no-fund
COPY core/sdk/typescript/ ./
RUN npm run build && test -s dist/index.js
WORKDIR /repo/demos/verifiable-mcp-fraud
COPY demos/verifiable-mcp-fraud/package.json demos/verifiable-mcp-fraud/package-lock.json ./
RUN npm ci --no-audit --no-fund
COPY demos/verifiable-mcp-fraud/ ./
RUN npm run build && test -s dist/src/fraud-mcp-server.js

FROM node:22-alpine AS production
RUN apk add --no-cache curl
ENV NODE_ENV=production
WORKDIR /repo/core/sdk/typescript
COPY core/sdk/typescript/package.json core/sdk/typescript/package-lock.json ./
RUN npm ci --omit=dev --no-audit --no-fund
COPY --from=build /repo/core/sdk/typescript/dist ./dist
WORKDIR /repo/demos/verifiable-mcp-fraud
COPY demos/verifiable-mcp-fraud/package.json demos/verifiable-mcp-fraud/package-lock.json ./
RUN npm ci --omit=dev --no-audit --no-fund \
    && test "$(readlink -f node_modules/@provability-fabric/core-sdk-typescript)" = "/repo/core/sdk/typescript" \
    && node -e 'require.resolve("@provability-fabric/core-sdk-typescript")'
COPY --from=build /repo/demos/verifiable-mcp-fraud/dist ./dist
RUN addgroup -g 1001 -S nodejs \
    && adduser -S appuser -u 1001 -G nodejs \
    && chown -R appuser:nodejs /repo
USER appuser
EXPOSE 3001
HEALTHCHECK --interval=30s --timeout=3s --start-period=5s --retries=3 \
    CMD curl -f http://localhost:3001/health || exit 1
CMD ["npm", "start"]
