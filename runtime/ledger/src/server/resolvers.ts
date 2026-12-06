// SPDX-License-Identifier: Apache-2.0
// Copyright 2025 Provability-Fabric Contributors

import type { Prisma, PrismaClient } from '@prisma/client'
import type { GraphQLContext, ServerDeps, UserContext } from './types.js'

/** Production uses a restricted transaction per top-level field; dev uses its fixture client. */
export type RunTenantOperation = <T>(
  user: UserContext,
  operation: (db: Prisma.TransactionClient, user: UserContext) => Promise<T>,
) => Promise<T>

export function createResolvers({ prisma }: ServerDeps, run: RunTenantOperation = (user, operation) => operation(prisma, user)) {
  return {
    Query: {
      tenant: async (_: unknown, __: unknown, { user }: GraphQLContext) => run(user, async (prisma, user) => {
        return prisma.tenant.findUnique({ where: { id: user.tid } })
      }),
      capsules: async (_: unknown, __: unknown, { user }: GraphQLContext) => run(user, async (prisma, user) => {
        return prisma.capsule.findMany({
          where: { tenantId: user.tid },
          include: { tenant: true, premiumQuotes: true },
        })
      }),
      capsule: async (_: unknown, { hash }: { hash: string }, { user }: GraphQLContext) => run(user, async (prisma, user) => {
        return prisma.capsule.findFirst({
          where: { hash, tenantId: user.tid },
          include: { tenant: true, premiumQuotes: true },
        })
      }),
      premiumQuotes: async (_: unknown, __: unknown, { user }: GraphQLContext) => run(user, async (prisma, user) => {
        return prisma.premiumQuote.findMany({
          where: { tenantId: user.tid },
          include: { tenant: true },
        })
      }),
      premiumQuote: async (
        _: unknown,
        { capsuleHash }: { capsuleHash: string },
        { user }: GraphQLContext
      ) => run(user, async (prisma, user) => {
        return prisma.premiumQuote.findFirst({
          where: { capsuleHash, tenantId: user.tid },
          include: { tenant: true },
        })
      }),
    },
    Mutation: {
      createCapsule: async (
        _: unknown,
        args: { hash: string; specSig: string; riskScore: number; reason?: string },
        { user }: GraphQLContext
      ) => run(user, async (prisma, user) => {
        return prisma.capsule.create({
          data: {
            hash: args.hash,
            specSig: args.specSig,
            riskScore: args.riskScore,
            reason: args.reason,
            tenantId: user.tid,
          },
          include: { tenant: true, premiumQuotes: true },
        })
      }),
      publish: async (
        _: unknown,
        args: { hash: string; specSig: string; risk: number; reason?: string },
        { user }: GraphQLContext
      ) => run(user, async (prisma, user) => {
        return prisma.capsule.create({
          data: {
            hash: args.hash,
            specSig: args.specSig,
            riskScore: args.risk,
            reason: args.reason,
            tenantId: user.tid,
          },
          include: { tenant: true, premiumQuotes: true },
        })
      }),
      updateCapsule: async (
        _: unknown,
        args: { hash: string; riskScore: number; reason?: string },
        { user }: GraphQLContext
      ) => run(user, async (prisma, user) => {
        const existing = await prisma.capsule.findFirst({
          where: { hash: args.hash, tenantId: user.tid },
        })
        if (!existing) {
          throw new Error('Capsule not found')
        }
        return prisma.capsule.update({
          where: { hash: args.hash, tenantId: user.tid },
          data: { riskScore: args.riskScore, reason: args.reason },
          include: { tenant: true, premiumQuotes: true },
        })
      }),
      createPremiumQuote: async (
        _: unknown,
        args: { capsuleHash: string; riskScore: number; annualUsd: number },
        { user }: GraphQLContext
      ) => run(user, async (prisma, user) => {
        return prisma.premiumQuote.create({
          data: {
            capsuleHash: args.capsuleHash,
            riskScore: args.riskScore,
            annualUsd: args.annualUsd,
            tenantId: user.tid,
          },
          include: { tenant: true },
        })
      }),
    },
  }
}

/** Exported for unit tests — builds the tenant-scoped update where clause. */
export function buildUpdateCapsuleWhere(hash: string, user: UserContext) {
  return { hash, tenantId: user.tid }
}

export type ResolversPrisma = PrismaClient
