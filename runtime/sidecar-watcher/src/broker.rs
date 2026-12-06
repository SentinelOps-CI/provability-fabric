use anyhow::{Context, Result};
use crate::utc_timestamp::UtcTimestamp;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::sync::Arc;
use tokio::sync::RwLock;
use tracing::{error, info, warn};
use uuid::Uuid;

#[derive(Debug, Deserialize, Serialize)]
pub struct KernelDecision {
    pub approved_steps: Vec<ApprovedStep>,
    pub reason: String,
    pub valid: bool,
    pub errors: Option<Vec<String>>,
    pub warnings: Option<Vec<String>>,
}

#[derive(Debug, Deserialize, Serialize, Clone)]
pub struct ApprovedStep {
    pub step_index: usize,
    pub tool: String,
    pub args: HashMap<String, serde_json::Value>,
    pub receipts: Option<Vec<AccessReceipt>>,
}

#[derive(Debug, Deserialize, Serialize, Clone)]
pub struct AccessReceipt {
    pub receipt_id: String,
    pub tenant: String,
    pub subject_id: String,
    pub query_hash: String,
    pub index_shard: String,
    pub timestamp: i64,
    pub result_hash: String,
    pub sign_alg: String,
    pub sig: String,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct ToolCall {
    pub tool: String,
    pub args: HashMap<String, serde_json::Value>,
    pub step_index: Option<usize>,
    pub plan_id: String,
}

#[derive(Debug, Serialize)]
pub struct ToolResult {
    pub success: bool,
    pub result: Option<serde_json::Value>,
    pub error: Option<String>,
    pub execution_id: String,
    pub timestamp: UtcTimestamp,
}

#[derive(Debug, Clone, Serialize)]
pub struct Violation {
    pub violation_type: String,
    pub reason: String,
    pub tool_call: ToolCall,
    pub timestamp: UtcTimestamp,
}

pub struct BrokerIntegration {
    kernel_url: String,
    http_client: reqwest::Client,
    approved_steps: Arc<RwLock<HashMap<String, Option<Vec<ApprovedStep>>>>>,
    violation_log: Arc<RwLock<Vec<Violation>>>,
    enforcement_mode: bool,
}

impl BrokerIntegration {
    pub fn new(kernel_url: String, enforcement_mode: bool) -> Self {
        Self {
            kernel_url,
            http_client: reqwest::Client::builder()
                .redirect(reqwest::redirect::Policy::none())
                .timeout(std::time::Duration::from_secs(30))
                .build()
                .expect("Failed to create broker HTTP client"),
            approved_steps: Arc::new(RwLock::new(HashMap::new())),
            violation_log: Arc::new(RwLock::new(Vec::new())),
            enforcement_mode,
        }
    }

    async fn reserve_plan(&self, id: &str) -> Result<()> {
        anyhow::ensure!(!id.is_empty() && id.len() <= 128 &&
            id.bytes().all(|b| b.is_ascii_alphanumeric() || b"_.:-".contains(&b)),
            "Invalid plan ID");
        let mut plans = self.approved_steps.write().await;
        anyhow::ensure!(!plans.contains_key(id), "Plan ID already consumed");
        anyhow::ensure!(plans.len() < 4096, "Plan ID capacity exhausted");
        plans.insert(id.to_string(), None);
        Ok(())
    }

    pub async fn submit_plan(&self, plan_json: &str) -> Result<KernelDecision> {
        let plan_id = self.extract_plan_id(plan_json)?;
        self.reserve_plan(&plan_id).await?;
        let response = self
            .http_client
            .post(format!("{}/approve", self.kernel_url))
            .header("Content-Type", "application/json")
            .body(plan_json.to_string())
            .send()
            .await
            .context("Failed to submit plan to kernel")?;

        if !response.status().is_success() {
            return Err(anyhow::anyhow!("Kernel approval request returned non-success status"));
        }
        let decision: KernelDecision = response
            .json()
            .await
            .context("Failed to parse kernel decision")?;

        if decision.valid {
            let plan: serde_json::Value = serde_json::from_str(plan_json)?;
            let submitted = plan.get("steps").and_then(|v| v.as_array()).context("Missing submitted steps")?;
            anyhow::ensure!(!decision.approved_steps.is_empty() &&
                decision.approved_steps.len() <= submitted.len(), "Invalid approval population");
            let mut seen = std::collections::HashSet::new();
            for step in &decision.approved_steps {
                anyhow::ensure!(seen.insert(step.step_index), "Duplicate approved step index");
                let original = submitted.get(step.step_index).context("Unknown approved step index")?;
                anyhow::ensure!(original.get("tool").and_then(|v| v.as_str()) == Some(step.tool.as_str())
                    && original.get("args") == Some(&serde_json::to_value(&step.args)?),
                    "Approved tool or arguments differ from submission");
            }
            let mut approved_steps = self.approved_steps.write().await;
            approved_steps.insert(plan_id, Some(decision.approved_steps.clone()));
            info!("Plan approved with {} steps", decision.approved_steps.len());
        } else {
            warn!("Plan rejected: {}", decision.reason);
        }

        Ok(decision)
    }

    fn extract_plan_id(&self, plan_json: &str) -> Result<String> {
        let plan: serde_json::Value =
            serde_json::from_str(plan_json).context("Failed to parse plan JSON")?;

        plan.get("plan_id")
            .and_then(|v| v.as_str())
            .map(|s| s.to_string())
            .ok_or_else(|| anyhow::anyhow!("Plan ID not found"))
    }

    pub async fn execute_tool(&self, tool_call: &ToolCall) -> Result<ToolResult> {
        let execution_id = Uuid::new_v4().to_string();
        let timestamp = UtcTimestamp::now();

        if !self.enforcement_mode {
            return Ok(ToolResult {
                success: false,
                result: Some(serde_json::json!({
                    "type": "authorization_not_evaluated",
                    "effect_status": "not_executed",
                    "tool": tool_call.tool,
                    "execution_id": execution_id
                })),
                error: Some("No qualified execution adapter configured".to_string()),
                execution_id,
                timestamp,
            });
        }

        // Check if this tool call is approved
        let approved_steps = self.approved_steps.read().await;
        let plan_steps = approved_steps.get(&tool_call.plan_id).and_then(Option::as_ref);

        match plan_steps {
            Some(steps) => {
                // Find the approved step that matches this tool call
                let approved_step = steps.iter().find(|step| {
                    step.tool == tool_call.tool
                        && Some(step.step_index) == tool_call.step_index
                        && step.args == tool_call.args
                });

                match approved_step {
                    Some(step) => {
                        info!("Evaluating approved tool: {}", step.tool);
                        let result = self.execute_approved_tool(step, &execution_id).await?;
                        Ok(ToolResult {
                            success: false,
                            result: Some(result),
                            error: Some("No qualified execution adapter configured".to_string()),
                            execution_id,
                            timestamp,
                        })
                    }
                    None => {
                        let violation = Violation {
                            violation_type: "UNAPPROVED_TOOL".to_string(),
                            reason: format!("Tool '{}' not in approved steps", tool_call.tool),
                            tool_call: tool_call.clone(),
                            timestamp,
                        };

                        {
                            let mut violations = self.violation_log.write().await;
                            violations.push(violation.clone());
                        }

                        error!("Tool execution blocked: {}", violation.reason);
                        Ok(ToolResult {
                            success: false,
                            result: None,
                            error: Some(violation.reason),
                            execution_id,
                            timestamp,
                        })
                    }
                }
            }
            None => {
                let violation = Violation {
                    violation_type: "NO_PLAN_APPROVAL".to_string(),
                    reason: "No approved plan found".to_string(),
                    tool_call: tool_call.clone(),
                    timestamp,
                };

                {
                    let mut violations = self.violation_log.write().await;
                    violations.push(violation.clone());
                }

                error!("Tool execution blocked: {}", violation.reason);
                Ok(ToolResult {
                    success: false,
                    result: None,
                    error: Some(violation.reason),
                    execution_id,
                    timestamp,
                })
            }
        }
    }

    async fn execute_approved_tool(
        &self,
        step: &ApprovedStep,
        execution_id: &str,
    ) -> Result<serde_json::Value> {
        // Verify receipts if present
        if let Some(ref receipts) = step.receipts {
            for receipt in receipts {
                self.verify_receipt(receipt)?;
            }
        }

        Ok(serde_json::json!({
            "type": "authorization_only",
            "effect_status": "not_executed",
            "tool": step.tool,
            "execution_id": execution_id
        }))
    }

    fn verify_receipt(&self, receipt: &AccessReceipt) -> Result<()> {
        pf_dsse::verify_access_receipt(
            &pf_dsse::AccessReceiptPayload {
                receipt_id: receipt.receipt_id.clone(),
                tenant: receipt.tenant.clone(),
                subject_id: receipt.subject_id.clone(),
                query_hash: receipt.query_hash.clone(),
                index_shard: receipt.index_shard.clone(),
                timestamp: receipt.timestamp,
                result_hash: receipt.result_hash.clone(),
                result_count: 0,
                query_time_ms: 0,
                signature: String::new(),
            },
            &receipt.sign_alg,
            &receipt.sig,
        )
        .map_err(|e| anyhow::anyhow!(e.to_string()))?;

        info!("Receipt verified: {}", receipt.receipt_id);
        Ok(())
    }

    pub async fn get_violations(&self) -> Vec<Violation> {
        let violations = self.violation_log.read().await;
        violations.clone()
    }

    pub fn set_enforcement_mode(&mut self, mode: bool) {
        self.enforcement_mode = mode;
        info!("Enforcement mode set to: {}", mode);
    }

    pub fn is_enforcement_mode(&self) -> bool {
        self.enforcement_mode
    }
}

#[cfg(test)]
mod execution_boundary_tests {
    use super::*;

    #[tokio::test]
    async fn no_effect_claim_in_either_mode() {
        let mut broker = BrokerIntegration::new("http://localhost:8080".to_string(),false);
        let args = HashMap::from([("to".to_string(),serde_json::json!("fixture@example.invalid"))]);
        let call = ToolCall {tool:"email".to_string(),args:args.clone(),step_index:Some(0),plan_id:"fixture".to_string()};
        let no_policy = broker.execute_tool(&call).await.unwrap();
        assert!(!no_policy.success);
        assert_eq!(no_policy.result.unwrap()["effect_status"],"not_executed");
        broker.set_enforcement_mode(true);
        broker.reserve_plan("fixture").await.unwrap();
        let pending=broker.execute_tool(&call).await.unwrap();
        assert!(!pending.success && pending.result.is_none());
        assert!(broker.reserve_plan("fixture").await.is_err());
        broker.approved_steps.write().await.insert("fixture".to_string(),Some(vec![ApprovedStep {
            step_index:0,tool:"email".to_string(),args,receipts:None
        }]));
        assert!(broker.reserve_plan("fixture").await.is_err());
        let evaluated = broker.execute_tool(&call).await.unwrap();
        assert!(!evaluated.success);
        assert_eq!(evaluated.result.unwrap()["type"],"authorization_only");
        let mut changed=call.clone();
        changed.args.clear();
        let denied=broker.execute_tool(&changed).await.unwrap();
        assert!(!denied.success);
        assert!(denied.result.is_none());
    }
}
