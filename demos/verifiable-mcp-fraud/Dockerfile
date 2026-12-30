# SPDX-License-Identifier: Apache-2.0
# Copyright 2025 SentinelOps Platform Contributors

# Both Compose and CI use the repository root as the build context.
FROM node:20-alpine AS sdk
WORKDIR /sdk
COPY core/sdk/typescript/package.json core/sdk/typescript/package-lock.json ./
RUN npm ci --no-audit --no-fund
COPY core/sdk/typescript/tsconfig.json ./
COPY core/sdk/typescript/src/ ./src/
RUN npm run build

# Preserve the demo lockfile's file:../../core/sdk/typescript link in both
# images. The SDK has no runtime dependencies and only needs its compiled files.
FROM node:20-alpine AS demo
WORKDIR /app/demos/verifiable-mcp-fraud
COPY --from=sdk /sdk/package.json /app/core/sdk/typescript/
COPY --from=sdk /sdk/dist/ /app/core/sdk/typescript/dist/
COPY demos/verifiable-mcp-fraud/package.json demos/verifiable-mcp-fraud/package-lock.json ./

FROM demo AS builder
RUN npm ci --no-audit --no-fund
COPY demos/verifiable-mcp-fraud/tsconfig.json ./
COPY demos/verifiable-mcp-fraud/src/ ./src/
COPY demos/verifiable-mcp-fraud/scripts/ ./scripts/
RUN npm run build

FROM demo AS production
RUN apk add --no-cache curl
ENV NODE_ENV=production
RUN npm ci --omit=dev --no-audit --no-fund \
  && node --input-type=module -e "import { SentinelOpsClient } from '@provability-fabric/core-sdk-typescript'; if (typeof SentinelOpsClient !== 'function') process.exit(1)" \
  && npm cache clean --force
COPY --from=builder /app/demos/verifiable-mcp-fraud/dist/ ./dist/

# Non-root user
RUN addgroup -g 1001 -S nodejs \
  && adduser -S appuser -u 1001 -G nodejs \
  && chown -R appuser:nodejs /app
USER appuser

EXPOSE 3001

# Health check
HEALTHCHECK --interval=30s --timeout=3s --start-period=5s --retries=3 \
  CMD curl -f http://localhost:3001/health || exit 1

# Start script points to dist/src/...
CMD ["npm", "start"]
