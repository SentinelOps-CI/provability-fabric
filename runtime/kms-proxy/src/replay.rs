// SPDX-License-Identifier: Apache-2.0
//! Serialize grant reservations across all proxies using one PostgreSQL primary.
use super::{AttestationToken, OffsetDateTime, StatusCode};
use anyhow::{ensure, Result};
use sha2::{Digest, Sha256};
use sqlx::postgres::{PgConnectOptions, PgPool, PgPoolOptions, PgSslMode};
use std::time::Duration;

pub(super) struct Ledger(PgPool);

impl Ledger {
    pub(super) async fn open(url: &str, initialize: bool) -> Result<Self> {
        let options: PgConnectOptions = url.parse()?;
        ensure!(
            matches!(options.get_host(), "127.0.0.1" | "::1")
                || matches!(options.get_ssl_mode(), PgSslMode::VerifyFull),
            "remote replay database requires sslmode=verify-full"
        );
        let pool = PgPoolOptions::new()
            .max_connections(4)
            .acquire_timeout(Duration::from_secs(5))
            .connect_with(options)
            .await?;
        if initialize {
            // No IF NOT EXISTS: a second initialization must never reset the clock.
            let mut tx = pool.begin().await?;
            for statement in [
                "CREATE SCHEMA pf_kms",
                "CREATE TABLE pf_kms.replay_clock (id INTEGER PRIMARY KEY CHECK(id=1), last_ns BIGINT NOT NULL)",
                "INSERT INTO pf_kms.replay_clock VALUES (1, 0)",
                "CREATE TABLE pf_kms.reservations (digest BYTEA PRIMARY KEY, issued_ns BIGINT NOT NULL)",
                "CREATE INDEX by_issue ON pf_kms.reservations(issued_ns)",
            ] {
                sqlx::query(statement).execute(&mut *tx).await?;
            }
            tx.commit().await?;
        }
        sqlx::query("SELECT last_ns FROM pf_kms.replay_clock WHERE id=1")
            .fetch_one(&pool)
            .await?;
        sqlx::query("SELECT digest, issued_ns FROM pf_kms.reservations LIMIT 0")
            .execute(&pool)
            .await?;
        Ok(Self(pool))
    }

    pub(super) async fn reserve(&self, grant: &AttestationToken) -> StatusCode {
        match self
            .try_reserve(grant, 65_536, OffsetDateTime::now_utc)
            .await
        {
            Ok(status) => status,
            Err(error) => {
                tracing::error!(%error, "grant ledger unavailable");
                StatusCode::SERVICE_UNAVAILABLE
            }
        }
    }

    async fn try_reserve(
        &self,
        grant: &AttestationToken,
        limit: i64,
        clock: impl FnOnce() -> OffsetDateTime,
    ) -> Result<StatusCode> {
        // Acquire the writer lock before checking freshness. Never call the
        // provider until the reservation has been committed to stable storage.
        let mut tx = self.0.begin().await?;
        sqlx::query("SET LOCAL synchronous_commit = on")
            .execute(&mut *tx)
            .await?;
        sqlx::query("SET LOCAL lock_timeout = '3s'")
            .execute(&mut *tx)
            .await?;
        let last: i64 =
            sqlx::query_scalar("SELECT last_ns FROM pf_kms.replay_clock WHERE id=1 FOR UPDATE")
                .fetch_one(&mut *tx)
                .await?;
        let now = clock();
        let ns = i64::try_from(now.unix_timestamp_nanos())?;
        if ns < last {
            return Ok(StatusCode::SERVICE_UNAVAILABLE);
        }
        let cutoff = now - time::Duration::minutes(1);
        if grant.timestamp <= cutoff || grant.timestamp > now {
            return Ok(StatusCode::FORBIDDEN);
        }
        sqlx::query("UPDATE pf_kms.replay_clock SET last_ns=$1 WHERE id=1")
            .bind(ns)
            .execute(&mut *tx)
            .await?;
        sqlx::query("DELETE FROM pf_kms.reservations WHERE issued_ns<=$1")
            .bind(i64::try_from(cutoff.unix_timestamp_nanos())?)
            .execute(&mut *tx)
            .await?;
        let digest = Sha256::digest(grant.token.as_bytes()).to_vec();
        let duplicate: bool =
            sqlx::query_scalar("SELECT EXISTS(SELECT 1 FROM pf_kms.reservations WHERE digest=$1)")
                .bind(&digest)
                .fetch_one(&mut *tx)
                .await?;
        let status = if duplicate {
            StatusCode::CONFLICT
        } else if sqlx::query_scalar::<_, i64>("SELECT count(*) FROM pf_kms.reservations")
            .fetch_one(&mut *tx)
            .await?
            >= limit
        {
            StatusCode::SERVICE_UNAVAILABLE
        } else {
            sqlx::query("INSERT INTO pf_kms.reservations(digest, issued_ns) VALUES ($1, $2)")
                .bind(digest)
                .bind(i64::try_from(grant.timestamp.unix_timestamp_nanos())?)
                .execute(&mut *tx)
                .await?;
            StatusCode::OK
        };
        tx.commit().await?;
        Ok(status)
    }

    #[cfg(test)]
    pub(super) async fn at(&self, now: OffsetDateTime, grant: &AttestationToken) -> StatusCode {
        self.try_reserve(grant, 1, || now).await.unwrap()
    }
}
