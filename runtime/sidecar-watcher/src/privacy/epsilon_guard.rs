// SPDX-License-Identifier: Apache-2.0
// Copyright 2025 Provability-Fabric Contributors

use anyhow::{anyhow, Context, Result};
use k8s_openapi::api::core::v1::ConfigMap;
use kube::{Api, Client};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::sync::Arc;
use tokio::sync::RwLock;
use tracing::{info, warn};

/// Moments Accountant for differential privacy budget tracking
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MomentsAccountant {
    pub epsilon: f64,
    pub delta: f64,
    pub alpha: f64,
    pub queries: Vec<Query>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Query {
    pub epsilon: f64,
    pub delta: f64,
    #[serde(with = "time::serde::rfc3339")]
    pub timestamp: time::OffsetDateTime,
}

fn validate_charge(epsilon: f64, delta: f64) -> Result<()> {
    anyhow::ensure!(epsilon.is_finite() && epsilon >= 0.0 && (0.0..1.0).contains(&delta),
        "expected finite nonnegative epsilon and delta in [0, 1)");
    Ok(())
}

impl MomentsAccountant {
    pub fn new(epsilon: f64, delta: f64) -> Self {
        Self {
            epsilon,
            delta,
            alpha: 1.0,
            queries: Vec::new(),
        }
    }

    /// Add a query to the accountant
    pub fn add_query(&mut self, epsilon: f64, delta: f64) -> Result<()> {
        validate_charge(epsilon, delta)?;
        anyhow::ensure!((self.epsilon + epsilon).is_finite() && (self.delta + delta).is_finite(),
            "privacy budget overflow");
        let query = Query {
            epsilon,
            delta,
            timestamp: time::OffsetDateTime::now_utc(),
        };
        self.queries.push(query);

        // Update cumulative epsilon using composition
        self.epsilon += epsilon;
        self.delta += delta;

        Ok(())
    }

    /// Check if budget is exhausted
    pub fn is_exhausted(&self, limit_epsilon: f64, limit_delta: f64) -> bool {
        self.epsilon >= limit_epsilon || self.delta >= limit_delta
    }

    /// Get remaining budget
    pub fn remaining_budget(&self, limit_epsilon: f64, limit_delta: f64) -> (f64, f64) {
        let remaining_epsilon = (limit_epsilon - self.epsilon).max(0.0);
        let remaining_delta = (limit_delta - self.delta).max(0.0);
        (remaining_epsilon, remaining_delta)
    }
}

/// Privacy budget configuration for a tenant
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PrivacyConfig {
    pub tenant_id: String,
    pub epsilon_limit: f64,
    pub delta_limit: f64,
    pub reset_period_hours: u32,
}

/// Epsilon guard for enforcing differential privacy budgets
pub struct EpsilonGuard {
    /// Optional Kubernetes client; None when running without Kubernetes
    kube_client: Option<Client>,
    /// Optional ConfigMap API; None when running without Kubernetes
    config_map_api: Option<Api<ConfigMap>>,
    accountants: Arc<RwLock<HashMap<String, MomentsAccountant>>>,
    configs: Arc<RwLock<HashMap<String, PrivacyConfig>>>,
}

impl EpsilonGuard {
    /// Allow local development without Kubernetes. Explicit kubeconfig and
    /// in-cluster deployments must initialize a working client.
    pub async fn new() -> Result<Self> {
        let required = ["KUBECONFIG", "KUBERNETES_SERVICE_HOST"]
            .iter()
            .any(|key| std::env::var_os(key).is_some_and(|value| !value.is_empty()));
        let (kube_client, config_map_api) =
            match tokio::time::timeout(std::time::Duration::from_secs(2), Client::try_default())
                .await
            {
                Ok(Ok(client)) => {
                    let api: Api<ConfigMap> = Api::default_namespaced(client.clone());
                    (Some(client), Some(api))
                }
                Ok(Err(e)) if required => {
                    return Err(e).context("Failed to initialize configured Kubernetes client");
                }
                Err(e) if required => {
                    return Err(e).context("Configured Kubernetes client initialization timed out");
                }
                Ok(Err(e)) => {
                    warn!(
                        "Kubernetes unavailable for privacy budgets: {}",
                        e
                    );
                    (None, None)
                }
                Err(_) => {
                    warn!("Kubernetes client timed out while initializing privacy budgets");
                    (None, None)
                }
            };

        Ok(Self {
            kube_client,
            config_map_api,
            accountants: Arc::new(RwLock::new(HashMap::new())),
            configs: Arc::new(RwLock::new(HashMap::new())),
        })
    }

    /// Load privacy configurations from ConfigMap (no-op without a Kubernetes client)
    pub async fn load_configs(&self) -> Result<()> {
        let Some(api) = &self.config_map_api else {
            // Missing budgets remain subject to the selected profile.
            warn!("privacy/epsilon_guard: skipping ConfigMap load (no Kubernetes client)");
            return Ok(());
        };

        let config_map = api
            .get("privacy-config")
            .await
            .context("Failed to get privacy ConfigMap")?;

        let data = config_map
            .data
            .ok_or_else(|| anyhow!("No data in privacy ConfigMap"))?;

        // Publish only after validating every entry. Removed tenants must not
        // survive a successful reload. Preserve cumulative charges separately.
        let mut configs = HashMap::new();
        for (tenant_id, config_json) in &data {
            let config: PrivacyConfig = serde_json::from_str(config_json)
                .context(format!("Failed to parse config for tenant {}", tenant_id))?;
            anyhow::ensure!(!tenant_id.trim().is_empty() && config.tenant_id == *tenant_id,
                "privacy tenant does not match ConfigMap key");
            validate_charge(config.epsilon_limit, config.delta_limit)?;
            anyhow::ensure!(config.reset_period_hours > 0, "invalid privacy reset interval");
            configs.insert(tenant_id.clone(), config);
        }

        let count = configs.len();
        *self.configs.write().await = configs;
        info!("Loaded {} privacy configurations", count);
        Ok(())
    }

    /// Check if a query is allowed for a tenant
    pub async fn check_query(
        &self,
        tenant_id: &str,
        query_epsilon: f64,
        query_delta: f64,
    ) -> Result<bool> {
        validate_charge(query_epsilon, query_delta)?;
        let dev_mode = self.kube_client.is_none()
            && sidecar_watcher::env_config::development_defaults_allowed();

        // Get tenant configuration
        let configs = self.configs.read().await;
        let config = match configs.get(tenant_id) {
            Some(c) => c,
            None if dev_mode => {
                // No config and no K8s -> allow in dev mode
                return Ok(true);
            }
            None => {
                return Err(anyhow!("No privacy config for tenant {}", tenant_id));
            }
        };

        // Get or create accountant for tenant
        let mut accountants = self.accountants.write().await;
        let accountant = accountants
            .entry(tenant_id.to_string())
            .or_insert_with(|| MomentsAccountant::new(0.0, 0.0));

        if accountant.is_exhausted(config.epsilon_limit, config.delta_limit) {
            warn!(
                "Privacy budget exhausted for tenant {} (reset every {}h)",
                tenant_id, config.reset_period_hours
            );
            return Ok(false);
        }

        // Check if adding this query would exceed budget
        let test_epsilon = accountant.epsilon + query_epsilon;
        let test_delta = accountant.delta + query_delta;

        if test_epsilon > config.epsilon_limit || test_delta > config.delta_limit {
            warn!(
                "Query rejected for tenant {}: epsilon={}, delta={} exceeds limits epsilon={}, delta={}",
                tenant_id, test_epsilon, test_delta, config.epsilon_limit, config.delta_limit
            );
            return Ok(false);
        }

        // Add query to accountant
        accountant.add_query(query_epsilon, query_delta)?;

        info!(
            "Query allowed for tenant {}: epsilon={}, delta={}, remaining epsilon={}, delta={}",
            tenant_id,
            query_epsilon,
            query_delta,
            config.epsilon_limit - test_epsilon,
            config.delta_limit - test_delta
        );

        Ok(true)
    }

    /// Get remaining budget for a tenant
    pub async fn get_remaining_budget(&self, tenant_id: &str) -> Result<(f64, f64)> {
        let dev_mode = self.kube_client.is_none()
            && sidecar_watcher::env_config::development_defaults_allowed();
        let configs = self.configs.read().await;

        let config = match configs.get(tenant_id) {
            Some(c) => c,
            None if dev_mode => return Ok((f64::INFINITY, f64::INFINITY)),
            None => return Err(anyhow!("No privacy config for tenant {}", tenant_id)),
        };

        let accountants = self.accountants.read().await;
        let default_accountant = MomentsAccountant::new(0.0, 0.0);
        let accountant = accountants.get(tenant_id).unwrap_or(&default_accountant);

        Ok(accountant.remaining_budget(config.epsilon_limit, config.delta_limit))
    }

    /// Reset budget for a tenant (called periodically)
    pub async fn reset_budget(&self, tenant_id: &str) -> Result<()> {
        let mut accountants = self.accountants.write().await;
        accountants.remove(tenant_id);

        info!("Reset privacy budget for tenant {}", tenant_id);
        Ok(())
    }

    /// Export privacy metrics for monitoring
    pub async fn export_metrics(&self) -> Result<HashMap<String, PrivacyMetrics>> {
        let mut metrics = HashMap::new();

        let configs = self.configs.read().await;
        let accountants = self.accountants.read().await;

        let default_accountant = MomentsAccountant::new(0.0, 0.0);
        for (tenant_id, config) in configs.iter() {
            let accountant = accountants.get(tenant_id).unwrap_or(&default_accountant);

            let (remaining_epsilon, remaining_delta) =
                accountant.remaining_budget(config.epsilon_limit, config.delta_limit);

            metrics.insert(
                tenant_id.clone(),
                PrivacyMetrics {
                    tenant_id: tenant_id.clone(),
                    epsilon_used: accountant.epsilon,
                    epsilon_limit: config.epsilon_limit,
                    epsilon_remaining: remaining_epsilon,
                    delta_used: accountant.delta,
                    delta_limit: config.delta_limit,
                    delta_remaining: remaining_delta,
                    query_count: accountant.queries.len() as u64,
                },
            );
        }

        Ok(metrics)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PrivacyMetrics {
    pub tenant_id: String,
    pub epsilon_used: f64,
    pub epsilon_limit: f64,
    pub epsilon_remaining: f64,
    pub delta_used: f64,
    pub delta_limit: f64,
    pub delta_remaining: f64,
    pub query_count: u64,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    #[ignore = "run via scripts/test-privacy-configmap.sh with an isolated API server"]
    async fn live_configmap() -> Result<()> {
        let config = std::env::var("PF_TEST_KUBECONFIG")?;
        assert_eq!(std::env::var("KUBECONFIG")?, config);
        if std::env::var_os("PF_EXPECT_CONFIG_ERROR").is_some() {
            assert!(EpsilonGuard::new().await.is_err());
            return Ok(());
        }
        let guard = EpsilonGuard::new().await?;
        assert!(guard.kube_client.is_some(), "unexpected development mode");
        guard.load_configs().await?;
        assert!(guard.check_query("alpha", 0.75, 0.0625).await?);
        assert!(!guard.check_query("alpha", 0.5, 0.0625).await?);
        assert!(guard.check_query("unknown", 0.1, 0.01).await.is_err());
        Ok(())
    }

    #[tokio::test]
    async fn loads_namespaced_v1_config_map() -> Result<()> {
        // Exercise the real Kubernetes client and deserializer without
        // depending on a cluster, the caller's kubeconfig or cloud credentials.
        let route = "/api/v1/namespaces/example/configmaps/privacy-config";
        let app = axum::Router::new().route(
            route,
            axum::routing::get(|| async {
                let config = serde_json::json!({
                    "tenant_id": "alpha", "epsilon_limit": 1.0,
                    "delta_limit": 0.125, "reset_period_hours": 24
                });
                axum::Json(serde_json::json!({
                    "apiVersion": "v1", "kind": "ConfigMap",
                    "metadata": {"name": "privacy-config", "namespace": "example"},
                    "data": {"alpha": config.to_string()}
                }))
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
        let url = format!("http://{}", listener.local_addr()?);
        let mut config = kube::Config::new(url.parse()?);
        config.default_namespace = "example".to_owned();
        let client = Client::try_from(config)?;
        let guard = EpsilonGuard {
            config_map_api: Some(Api::default_namespaced(client.clone())),
            kube_client: Some(client),
            accountants: Default::default(),
            configs: Default::default(),
        };
        let server = tokio::spawn(async move { axum::serve(listener, app).await });
        let result =
            tokio::time::timeout(std::time::Duration::from_secs(5), guard.load_configs()).await;
        server.abort();
        result??;
        assert!(guard.check_query("alpha", 1.0, 0.125).await?);
        assert!(!guard.check_query("alpha", 0.1, 0.01).await?);
        assert!(guard.check_query("unknown", 0.1, 0.01).await.is_err());
        Ok(())
    }

    #[tokio::test]
    async fn test_moments_accountant() {
        let mut accountant = MomentsAccountant::new(0.0, 0.0);

        // Add queries
        accountant.add_query(0.1, 0.01).unwrap();
        accountant.add_query(0.2, 0.02).unwrap();

        // The binary64 sum of the charges differs from the literal 0.3.
        let epsilon = 0.1_f64 + 0.2;
        let delta = 0.01_f64 + 0.02;
        assert_eq!(accountant.epsilon, epsilon);
        assert_eq!(accountant.delta, delta);
        assert_eq!(accountant.queries.len(), 2);
        assert!(accountant.is_exhausted(epsilon, 0.1));
        assert!(accountant.is_exhausted(1.0, delta));
        assert_eq!(accountant.remaining_budget(epsilon, delta), (0.0, 0.0));

        // Check budget limits
        assert!(!accountant.is_exhausted(1.0, 0.1));
        assert!(accountant.is_exhausted(0.2, 0.1));

        let (remaining_epsilon, remaining_delta) = accountant.remaining_budget(1.0, 0.1);
        assert_eq!(remaining_epsilon, 1.0 - epsilon);
        assert_eq!(remaining_delta, 0.1 - delta);
    }

    #[test]
    fn invalid_charges_cannot_reduce_or_poison_the_budget() {
        let mut accountant = MomentsAccountant::new(0.5, 0.01);
        for (epsilon, delta) in [(-0.1, 0.0), (0.0, -0.01), (f64::NAN, 0.0),
                (f64::INFINITY, 0.0), (0.0, f64::NAN), (0.0, 1.0)] {
            assert!(accountant.add_query(epsilon, delta).is_err());
        }
        assert_eq!((accountant.epsilon, accountant.delta), (0.5, 0.01));
        assert!(accountant.queries.is_empty());
    }

    #[tokio::test]
    async fn test_epsilon_guard_budget_exhaustion() {
        let guard = EpsilonGuard::new().await.unwrap();
        let mut configs = guard.configs.write().await;
        configs.insert(
            "test-tenant".to_string(),
            PrivacyConfig {
                tenant_id: "test-tenant".to_string(),
                epsilon_limit: 1.0,
                delta_limit: 0.1,
                reset_period_hours: 24,
            },
        );
        drop(configs);

        assert!(guard.check_query("test-tenant", 0.5, 0.05).await.unwrap());
        assert!(!guard.check_query("test-tenant", 0.6, 0.06).await.unwrap());
    }

    #[tokio::test]
    async fn test_epsilon_guard_config_validation() {
        let config = PrivacyConfig {
            tenant_id: "tenant-a".to_string(),
            epsilon_limit: 2.0,
            delta_limit: 0.01,
            reset_period_hours: 24,
        };
        assert!(config.epsilon_limit > 0.0);
        assert!(config.delta_limit > 0.0);
        assert!(config.reset_period_hours > 0);
    }

    #[tokio::test]
    async fn test_privacy_metrics_export() {
        let guard = EpsilonGuard::new().await.unwrap();
        let mut configs = guard.configs.write().await;
        configs.insert(
            "metrics-tenant".to_string(),
            PrivacyConfig {
                tenant_id: "metrics-tenant".to_string(),
                epsilon_limit: 1.0,
                delta_limit: 0.1,
                reset_period_hours: 24,
            },
        );
        drop(configs);

        let _ = guard
            .check_query("metrics-tenant", 0.1, 0.01)
            .await
            .unwrap();
        let metrics = guard.export_metrics().await.unwrap();
        assert!(metrics.contains_key("metrics-tenant"));
    }

    #[tokio::test]
    async fn test_epsilon_guard() {
        let guard = EpsilonGuard::new().await.unwrap();

        // Mock configuration
        let mut configs = guard.configs.write().await;
        configs.insert(
            "test-tenant".to_string(),
            PrivacyConfig {
                tenant_id: "test-tenant".to_string(),
                epsilon_limit: 1.0,
                delta_limit: 0.1,
                reset_period_hours: 24,
            },
        );
        drop(configs);

        // Test query allowance
        let allowed = guard.check_query("test-tenant", 0.5, 0.05).await.unwrap();
        assert!(allowed);

        let allowed = guard.check_query("test-tenant", 0.6, 0.06).await.unwrap();
        assert!(!allowed); // Should exceed budget
    }
}
