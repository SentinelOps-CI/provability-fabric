/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright 2025 Provability-Fabric Contributors
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * you may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::sync::LazyLock;
use std::time::{SystemTime, UNIX_EPOCH};

fn unix_timestamp_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs()
}

/// Non-interference monitor configuration
///
/// This monitor implements the \MonNI_L definition from the formal specification.
/// The monitor ensures that low-level views coincide across all prefixes,
/// providing the local component of the global non-interference guarantee.
///
/// \MonNI_L requires:
/// 1. All prefixes respect label ordering (input_label ≤ output_label)
/// 2. No non-interference violations in strict mode
/// 3. Monitor state consistency and audit trail
/// 4. Proof hash verification for bridge guarantees
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NIMonitorConfig {
    pub enable_monitoring: bool,
    pub strict_mode: bool,
    pub max_prefixes: usize,
    pub prefix_length: usize,
    pub drift_threshold_ms: u64,
    pub enable_audit_logging: bool,
    pub proof_hash_verification: bool, // New: enable proof hash verification
    pub automata_hash_verification: bool, // New: enable automata hash verification
    pub labeler_hash_verification: bool, // New: enable labeler hash verification
}

impl Default for NIMonitorConfig {
    fn default() -> Self {
        Self {
            enable_monitoring: true,
            strict_mode: true,
            max_prefixes: 10000,
            prefix_length: 64,
            drift_threshold_ms: 100,
            enable_audit_logging: true,
            proof_hash_verification: true,
            automata_hash_verification: true,
            labeler_hash_verification: true,
        }
    }
}

/// Security label for non-interference analysis
///
/// Labels follow the lattice ordering defined in the formal specification.
/// The \MonNI_L monitor uses these labels to determine information flow.
///
/// Lattice ordering: Public ≤ Internal ≤ Confidential ≤ Secret
/// Custom labels require explicit declassification rules.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SecurityLabel {
    Public,
    Internal,
    Confidential,
    Secret,
    Custom(String),
}

impl fmt::Display for SecurityLabel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SecurityLabel::Public => f.write_str("public"),
            SecurityLabel::Internal => f.write_str("internal"),
            SecurityLabel::Confidential => f.write_str("confidential"),
            SecurityLabel::Secret => f.write_str("secret"),
            SecurityLabel::Custom(name) => write!(f, "custom:{name}"),
        }
    }
}

impl SecurityLabel {
    /// Parse from string representation
    pub fn from_string(s: &str) -> Result<Self, String> {
        match s {
            "public" => Ok(SecurityLabel::Public),
            "internal" => Ok(SecurityLabel::Internal),
            "confidential" => Ok(SecurityLabel::Confidential),
            "secret" => Ok(SecurityLabel::Secret),
            s if s.starts_with("custom:") => {
                let name = s
                    .strip_prefix("custom:")
                    .ok_or_else(|| format!("Invalid custom label prefix: {}", s))?;
                Ok(SecurityLabel::Custom(name.to_string()))
            }
            _ => Err(format!("Unknown security label: {}", s)),
        }
    }

    /// Check if this label is less than or equal to another (lattice ordering)
    ///
    /// This implements the exact ordering required by \MonNI_L:
    /// Public ≤ Internal ≤ Confidential ≤ Secret
    /// Custom labels only equal themselves
    pub fn le(&self, other: &SecurityLabel) -> bool {
        match (self, other) {
            (SecurityLabel::Public, _) => true,
            (SecurityLabel::Internal, SecurityLabel::Internal) => true,
            (SecurityLabel::Internal, SecurityLabel::Confidential) => true,
            (SecurityLabel::Internal, SecurityLabel::Secret) => true,
            (SecurityLabel::Confidential, SecurityLabel::Confidential) => true,
            (SecurityLabel::Confidential, SecurityLabel::Secret) => true,
            (SecurityLabel::Secret, SecurityLabel::Secret) => true,
            (SecurityLabel::Custom(name1), SecurityLabel::Custom(name2)) => name1 == name2,
            _ => false,
        }
    }

    /// Check if this label is greater than or equal to another
    pub fn ge(&self, other: &SecurityLabel) -> bool {
        other.le(self)
    }
}

/// Event for non-interference analysis
///
/// Each event represents an operation that must respect non-interference constraints.
/// The \MonNI_L monitor tracks these events to ensure label flow compliance.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NIEvent {
    pub event_id: String,
    pub timestamp: u64,
    pub session_id: String,
    pub user_id: String,
    pub operation: String,
    pub input_labels: Vec<SecurityLabel>,
    pub output_labels: Vec<SecurityLabel>,
    pub data_paths: Vec<String>,
    pub metadata: HashMap<String, String>,
}

/// Prefix for non-interference analysis
///
/// A prefix represents a sequence of events that must maintain non-interference.
/// The \MonNI_L monitor ensures that all prefixes respect the security policy.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NIPrefix {
    pub prefix_id: String,
    pub events: Vec<NIEvent>,
    pub input_label: SecurityLabel,
    pub output_label: SecurityLabel,
    pub created_at: u64,
    pub last_updated: u64,
}

impl NIPrefix {
    /// Create new NI prefix
    pub fn new(prefix_id: String, input_label: SecurityLabel, output_label: SecurityLabel) -> Self {
        let now = unix_timestamp_secs();

        Self {
            prefix_id,
            events: Vec::new(),
            input_label,
            output_label,
            created_at: now,
            last_updated: now,
        }
    }

    /// Add event to prefix
    pub fn add_event(&mut self, event: NIEvent) {
        self.events.push(event);
        self.last_updated = unix_timestamp_secs();
    }

    /// Check if prefix violates non-interference
    ///
    /// This implements the exact violation detection logic required by \MonNI_L:
    /// 1. No event input label should dominate the prefix input label
    /// 2. No event output label should be dominated by the prefix output label
    pub fn violates_ni(&self) -> bool {
        // Check if any event has input labels that are not dominated by the prefix input label
        for event in &self.events {
            for input_label in &event.input_labels {
                if !input_label.le(&self.input_label) {
                    return true;
                }
            }
        }

        // Check if any event has output labels that dominate the prefix output label
        for event in &self.events {
            for output_label in &event.output_labels {
                if !self.output_label.le(output_label) {
                    return true;
                }
            }
        }

        false
    }

    /// Digest of the grouping key, bounds, timestamps and event identifiers.
    /// This is distinct from the prefix ID and does not cover event payloads.
    pub fn get_hash(&self) -> String {
        let mut hasher = Sha256::new();
        hasher.update(self.prefix_id.as_bytes());
        hasher.update(self.input_label.to_string().as_bytes());
        hasher.update(self.output_label.to_string().as_bytes());
        hasher.update(self.created_at.to_string().as_bytes());
        hasher.update(self.last_updated.to_string().as_bytes());

        for event in &self.events {
            hasher.update(event.event_id.as_bytes());
            hasher.update(event.timestamp.to_string().as_bytes());
        }

        format!("{:x}", hasher.finalize())
    }
}

/// Source references for the policy shipped with this binary. A matching
/// reference identifies the source bytes, not a proof of runtime execution.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofHashes {
    pub policy_proof_hash: String, // SHA-256 of Policy.lean
    pub automata_hash: String,     // SHA-256 of generated DFA
    pub labeler_hash: String,      // SHA-256 of label derivation logic
    pub ni_bridge_hash: String,    // Domain-separated digest of both policy modules
    pub computed_at: u64,
}

static BUNDLED_HASHES: LazyLock<ProofHashes> = LazyLock::new(|| {
    let mut hashes = ProofHashes::new();
    hashes.compute_from_files(
        include_str!("../../../proofs/Policy.lean"),
        include_str!("../../../artifact/dfa/dfa.json"),
        include_str!("../../../core/lean-tools/LabelerGen.lean"),
    );
    hashes
});

impl Default for ProofHashes {
    fn default() -> Self {
        Self::new()
    }
}

impl ProofHashes {
    /// Create new proof hashes
    pub fn new() -> Self {
        let now = unix_timestamp_secs();

        Self {
            policy_proof_hash: String::new(),
            automata_hash: String::new(),
            labeler_hash: String::new(),
            ni_bridge_hash: String::new(),
            computed_at: now,
        }
    }

    /// Compute proof hashes from file contents
    pub fn compute_from_files(
        &mut self,
        policy_content: &str,
        automata_content: &str,
        labeler_content: &str,
    ) {
        let policy = Sha256::digest(policy_content.as_bytes());
        let types = Sha256::digest(include_bytes!(
            "../../../core/lean-libs/RolePolicy/Types.lean"
        ));
        self.policy_proof_hash = format!("{policy:x}");
        self.automata_hash = format!("{:x}", Sha256::digest(automata_content.as_bytes()));
        self.labeler_hash = format!("{:x}", Sha256::digest(labeler_content.as_bytes()));

        // Hash the two modules, not a hand-maintained rendering of the theorem.
        let bridge = Sha256::new()
            .chain_update(b"PF-NI-BRIDGE-1\0")
            .chain_update(types)
            .chain_update(policy)
            .finalize();
        self.ni_bridge_hash = format!("{bridge:x}");
        self.computed_at = unix_timestamp_secs();
    }

    /// Verify that proof hashes match expected values
    pub fn verify_hashes(&self, expected_hashes: &ProofHashes) -> bool {
        self.policy_proof_hash == expected_hashes.policy_proof_hash
            && self.automata_hash == expected_hashes.automata_hash
            && self.labeler_hash == expected_hashes.labeler_hash
            && self.ni_bridge_hash == expected_hashes.ni_bridge_hash
    }
}

/// Non-interference monitor state
///
/// This state maintains the monitor's internal state and ensures consistency
/// with the \MonNI_L formal specification requirements.
#[derive(Debug, Clone)]
pub struct NIMonitorState {
    pub prefixes: HashMap<String, NIPrefix>,
    pub active_sessions: HashSet<String>,
    pub violation_count: u64,
    pub last_audit: u64,
    pub config: NIMonitorConfig,
    pub proof_hashes: ProofHashes, // New: proof hashes for verification
}

impl NIMonitorState {
    /// Create new NI monitor state
    pub fn new(config: NIMonitorConfig) -> Self {
        Self {
            prefixes: HashMap::new(),
            active_sessions: HashSet::new(),
            violation_count: 0,
            last_audit: unix_timestamp_secs(),
            config,
            proof_hashes: BUNDLED_HASHES.clone(),
        }
    }

    /// Add event to monitor
    ///
    /// This method implements the exact event processing logic required by \MonNI_L.
    /// It ensures that all events respect non-interference constraints and maintains
    /// the monitor's internal consistency.
    pub fn add_event(&mut self, event: NIEvent) -> Result<bool, String> {
        if !self.config.enable_monitoring {
            return Ok(true);
        }

        // Check if we've exceeded the maximum number of prefixes
        if self.prefixes.len() >= self.config.max_prefixes {
            return Err("Maximum number of prefixes exceeded".to_string());
        }

        // Generate prefix ID based on event characteristics
        let prefix_id = self.generate_prefix_id(&event);

        // Get or create prefix, add event, and evaluate violations in one pass.
        let (violates, audit_prefix) = {
            let prefix = self.prefixes.entry(prefix_id.clone()).or_insert_with(|| {
                NIPrefix::new(
                    prefix_id.clone(),
                    event
                        .input_labels
                        .first()
                        .unwrap_or(&SecurityLabel::Public)
                        .clone(),
                    event
                        .output_labels
                        .first()
                        .unwrap_or(&SecurityLabel::Public)
                        .clone(),
                )
            });

            prefix.add_event(event.clone());
            let violates = prefix.violates_ni();
            let audit_prefix = if self.config.enable_audit_logging {
                Some(prefix.clone())
            } else {
                None
            };
            (violates, audit_prefix)
        };

        // Check for non-interference violations
        if violates {
            self.violation_count += 1;

            if self.config.strict_mode {
                return Err("Non-interference violation detected".to_string());
            }
        }

        // Track active session
        self.active_sessions.insert(event.session_id.clone());

        // Audit logging
        if let Some(prefix_clone) = audit_prefix {
            self.log_audit_event(&event, &prefix_clone);
        }

        Ok(true)
    }

    /// Generate prefix ID for an event
    fn generate_prefix_id(&self, event: &NIEvent) -> String {
        let mut hasher = Sha256::new();
        hasher.update(event.session_id.as_bytes());
        hasher.update(event.operation.as_bytes());

        // Include input and output labels in prefix ID
        for label in &event.input_labels {
            hasher.update(label.to_string().as_bytes());
        }
        for label in &event.output_labels {
            hasher.update(label.to_string().as_bytes());
        }

        let hash = hasher.finalize();
        let key = format!("prefix_{hash:x}");
        key[..self.config.prefix_length.min(key.len())].to_string()
    }

    /// Log audit event
    fn log_audit_event(&mut self, event: &NIEvent, prefix: &NIPrefix) {
        let now = unix_timestamp_secs();

        // Log to audit trail (in a real implementation, this would go to a secure log)
        println!(
            "[AUDIT] {} - Session: {}, User: {}, Operation: {}, Prefix: {}, Violation: {}",
            now,
            event.session_id,
            event.user_id,
            event.operation,
            prefix.prefix_id,
            prefix.violates_ni()
        );

        self.last_audit = now;
    }

    /// Check all prefixes for violations
    pub fn check_all_prefixes(&self) -> Vec<String> {
        let mut violations = Vec::new();

        for prefix in self.prefixes.values() {
            if prefix.violates_ni() {
                violations.push(format!(
                    "Prefix {} violates non-interference: input={}, output={}",
                    prefix.prefix_id, prefix.input_label, prefix.output_label
                ));
            }
        }

        violations
    }

    /// Get monitor statistics
    pub fn get_stats(&self) -> NIMonitorStats {
        NIMonitorStats {
            total_prefixes: self.prefixes.len(),
            active_sessions: self.active_sessions.len(),
            violation_count: self.violation_count,
            last_audit: self.last_audit,
            config: self.config.clone(),
            proof_hashes: self.proof_hashes.clone(),
        }
    }

    /// Generate bridge guarantee for the current monitor state
    ///
    /// Reports the recorded-prefix check and reference comparison separately.
    /// The named claim does not attest to the source of the event labels.
    pub fn generate_bridge_guarantee(&self) -> BridgeGuarantee {
        let local_checks_ok = self.check_bridge_conditions();
        let proof_verification = self.verify_proof_hashes();

        BridgeGuarantee {
            theorem_reference: "ni-bridge".to_string(),
            local_checks_ok,
            global_ni_claim: "global_non_interference".to_string(),
            proof_verification,
            bridge_conditions: self.get_bridge_conditions(),
            proof_hashes: self.proof_hashes.clone(),
        }
    }

    /// Compute the ordered-prefix and coherence conditions from
    /// Fabric.NIMonitor.check_prefixes. A map checks all pairs with the
    /// same input label without iterating over the Cartesian product.
    fn check_prefixes(&self) -> bool {
        if self.active_sessions.is_empty() || self.violation_count >= 1000 {
            return false;
        }
        let mut outputs = HashMap::new();
        self.prefixes.values().all(|prefix| {
            prefix.input_label.le(&prefix.output_label)
                && !prefix.violates_ni()
                && *outputs
                    .entry(&prefix.input_label)
                    .or_insert(&prefix.output_label)
                    == &prefix.output_label
        })
    }

    /// The runtime additionally requires monitoring, a valid audit time,
    /// its strict-mode policy and the bundled source references.
    fn check_bridge_conditions(&self) -> bool {
        self.config.enable_monitoring
            && self.last_audit > 0
            && (self.violation_count == 0 || !self.config.strict_mode)
            && self.verify_proof_hashes()
            && self.check_prefixes()
    }

    /// A disabled comparison must never report successful verification.
    fn verify_proof_hashes(&self) -> bool {
        self.config.proof_hash_verification
            && self.config.automata_hash_verification
            && self.config.labeler_hash_verification
            && self.proof_hashes.verify_hashes(&BUNDLED_HASHES)
    }

    /// Get the list of bridge conditions that must hold
    fn get_bridge_conditions(&self) -> Vec<String> {
        vec![
            "All prefixes respect label ordering".to_string(),
            "All recorded labels respect the prefix bounds".to_string(),
            "Equal input bounds imply equal output bounds".to_string(),
            "Violation count below 1000 and zero in strict mode".to_string(),
            "Monitor state is consistent".to_string(),
            "Proof hashes match expected values".to_string(),
            "Automata hashes verified".to_string(),
            "Labeler hashes verified".to_string(),
            "NI bridge theorem hash verified".to_string(),
        ]
    }

    /// Clean up old prefixes
    pub fn cleanup_old_prefixes(&mut self, max_age_seconds: u64) {
        let now = unix_timestamp_secs();

        let mut to_remove = Vec::new();

        for (prefix_id, prefix) in &self.prefixes {
            if now - prefix.last_updated > max_age_seconds {
                to_remove.push(prefix_id.clone());
            }
        }

        for prefix_id in to_remove {
            self.prefixes.remove(&prefix_id);
        }
    }

    /// Verify prefix integrity
    pub fn verify_prefix_integrity(&self, prefix_id: &str) -> Result<bool, String> {
        let prefix = self
            .prefixes
            .get(prefix_id)
            .ok_or_else(|| format!("Prefix {} not found", prefix_id))?;

        let computed_hash = prefix.get_hash();

        // In a real implementation, this would compare against a stored hash
        // For now, we just return true if the hash computation succeeds
        Ok(!computed_hash.is_empty())
    }

    /// Update proof hashes
    ///
    /// This method allows the monitor to update its proof hashes when
    /// new proofs are built or artifacts are generated.
    pub fn update_proof_hashes(&mut self, new_hashes: ProofHashes) {
        self.proof_hashes = new_hashes;
    }
}

/// Non-interference monitor statistics
///
/// These statistics provide operational insights into the monitor's behavior
/// and help verify that it's operating correctly according to the \MonNI_L specification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NIMonitorStats {
    pub total_prefixes: usize,
    pub active_sessions: usize,
    pub violation_count: u64,
    pub last_audit: u64,
    pub config: NIMonitorConfig,
    pub proof_hashes: ProofHashes, // New: include proof hashes in stats
}

/// Bridge guarantee linking local checks to global NI claims
///
/// The claim names the target property. Consumers must check the two result
/// bits and provide evidence for the policy decision and recorded inputs.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BridgeGuarantee {
    pub theorem_reference: String,
    pub local_checks_ok: bool,
    pub global_ni_claim: String,
    pub proof_verification: bool,
    pub bridge_conditions: Vec<String>,
    pub proof_hashes: ProofHashes, // New: include proof hashes in guarantee
}

/// Non-interference monitor
///
/// This is the main monitor implementation that enforces the \MonNI_L specification.
/// It ensures that all operations respect non-interference constraints and maintains
/// the bridge guarantee connecting local checks to global security properties.
pub struct NIMonitor {
    state: NIMonitorState,
}

impl NIMonitor {
    /// Create new NI monitor
    pub fn new(config: NIMonitorConfig) -> Self {
        Self {
            state: NIMonitorState::new(config),
        }
    }

    /// Monitor an event for non-interference violations
    ///
    /// This method implements the core monitoring logic required by \MonNI_L.
    /// It processes each event and ensures that it respects non-interference constraints.
    pub fn monitor_event(&mut self, event: NIEvent) -> Result<bool, String> {
        self.state.add_event(event)
    }

    /// Track MonNI predicate online and emit ni_monitor status
    ///
    /// This method implements the local monitor to global NI bridge by tracking
    /// the MonNI_L predicate online and emitting accept|reject|inapplicable status
    /// for each input prefix. This provides the runtime component of the bridge
    /// that connects to the global non-interference properties proven offline.
    pub fn track_monni_online(&mut self, prefix: &NIPrefix) -> NIMonitorStatus {
        // Check if prefix violates non-interference
        if prefix.violates_ni() || !prefix.input_label.le(&prefix.output_label) {
            self.state.violation_count += 1;
            return NIMonitorStatus::Reject;
        }

        // Check if prefix is inapplicable (no events or invalid state)
        if prefix.events.is_empty() {
            return NIMonitorStatus::Inapplicable;
        }

        // Check if all bridge conditions are satisfied
        if !self.state.check_bridge_conditions()
            || self.state.prefixes.values().any(|known| {
                known.input_label == prefix.input_label && known.output_label != prefix.output_label
            })
        {
            return NIMonitorStatus::Reject;
        }

        // If all checks pass, the prefix is accepted
        NIMonitorStatus::Accept
    }

    /// Get current MonNI status for all prefixes
    ///
    /// This method provides the current status of the MonNI_L predicate for all
    /// tracked prefixes, enabling the runtime to emit ni_monitor statuses as
    /// required by the bridge theorem.
    pub fn get_monni_status(&self) -> HashMap<String, NIMonitorStatus> {
        let mut statuses = HashMap::new();
        let checks_ok = self.state.check_bridge_conditions();

        for (prefix_id, prefix) in &self.state.prefixes {
            let status = if prefix.violates_ni() {
                NIMonitorStatus::Reject
            } else if prefix.events.is_empty() {
                NIMonitorStatus::Inapplicable
            } else if checks_ok {
                NIMonitorStatus::Accept
            } else {
                NIMonitorStatus::Reject
            };

            statuses.insert(prefix_id.clone(), status);
        }

        statuses
    }

    /// Check all prefixes for violations
    pub fn check_violations(&self) -> Vec<String> {
        self.state.check_all_prefixes()
    }

    /// Get monitor statistics
    pub fn get_stats(&self) -> NIMonitorStats {
        self.state.get_stats()
    }

    /// Clean up old prefixes
    pub fn cleanup(&mut self, max_age_seconds: u64) {
        self.state.cleanup_old_prefixes(max_age_seconds);
    }

    /// Verify prefix integrity
    pub fn verify_prefix(&self, prefix_id: &str) -> Result<bool, String> {
        self.state.verify_prefix_integrity(prefix_id)
    }

    /// Get all prefixes
    pub fn get_prefixes(&self) -> &HashMap<String, NIPrefix> {
        &self.state.prefixes
    }

    /// Get specific prefix
    pub fn get_prefix(&self, prefix_id: &str) -> Option<&NIPrefix> {
        self.state.prefixes.get(prefix_id)
    }

    /// Generate bridge guarantee
    ///
    /// This method generates the bridge guarantee that connects local runtime checks
    /// to the global non-interference properties proven in the formal specification.
    /// It is the key component that enables auditors to verify system correctness.
    pub fn generate_bridge_guarantee(&self) -> BridgeGuarantee {
        self.state.generate_bridge_guarantee()
    }

    /// Update proof hashes
    ///
    /// This method allows the monitor to update its proof hashes when
    /// new proofs are built or artifacts are generated.
    pub fn update_proof_hashes(&mut self, new_hashes: ProofHashes) {
        self.state.update_proof_hashes(new_hashes);
    }
}

/// Non-interference proof obligation
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NIProofObligation {
    pub obligation_id: String,
    pub prefix_id: String,
    pub condition: String,
    pub proof: String,
    pub verified: bool,
    pub verified_at: Option<u64>,
}

/// Non-interference verification result
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NIVerificationResult {
    pub prefix_id: String,
    pub verified: bool,
    pub violations: Vec<String>,
    pub proof_obligations: Vec<NIProofObligation>,
    pub timestamp: u64,
}

/// MonNI monitor status for each prefix
///
/// This enum represents the possible states of the MonNI_L predicate
/// as tracked online by the runtime monitor.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum NIMonitorStatus {
    Accept,
    Reject,
    Inapplicable,
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    #[test]
    fn test_security_label_ordering() {
        assert!(SecurityLabel::Public.le(&SecurityLabel::Secret));
        assert!(SecurityLabel::Internal.le(&SecurityLabel::Confidential));
        assert!(!SecurityLabel::Secret.le(&SecurityLabel::Public));
    }

    #[test]
    fn test_ni_prefix_creation() {
        let prefix = NIPrefix::new(
            "test_prefix".to_string(),
            SecurityLabel::Confidential,
            SecurityLabel::Internal,
        );

        assert_eq!(prefix.prefix_id, "test_prefix");
        assert_eq!(prefix.events.len(), 0);
        assert!(!prefix.violates_ni());
    }

    #[test]
    fn test_ni_prefix_violation() {
        let mut prefix = NIPrefix::new(
            "test_prefix".to_string(),
            SecurityLabel::Internal,
            SecurityLabel::Confidential,
        );

        let event = NIEvent {
            event_id: "event1".to_string(),
            timestamp: 1000,
            session_id: "session1".to_string(),
            user_id: "user1".to_string(),
            operation: "read".to_string(),
            input_labels: vec![SecurityLabel::Secret], // Higher than prefix input
            output_labels: vec![SecurityLabel::Internal],
            data_paths: vec!["$.data".to_string()],
            metadata: HashMap::new(),
        };

        prefix.add_event(event);
        assert!(prefix.violates_ni());
    }

    #[test]
    fn test_ni_monitor_basic() {
        let config = NIMonitorConfig::default();
        let mut monitor = NIMonitor::new(config);

        let event = NIEvent {
            event_id: "event1".to_string(),
            timestamp: 1000,
            session_id: "session1".to_string(),
            user_id: "user1".to_string(),
            operation: "read".to_string(),
            input_labels: vec![SecurityLabel::Internal],
            output_labels: vec![SecurityLabel::Public],
            data_paths: vec!["$.data".to_string()],
            metadata: HashMap::new(),
        };

        let result = monitor.monitor_event(event);
        assert!(result.is_ok());
        assert_eq!(monitor.get_stats().total_prefixes, 1);
    }

    #[test]
    fn test_ni_monitor_violation() {
        let mut monitor = NIMonitor::new(NIMonitorConfig::default());

        let event = NIEvent {
            event_id: "event1".to_string(),
            timestamp: 1000,
            session_id: "session1".to_string(),
            user_id: "user1".to_string(),
            operation: "read".to_string(),
            input_labels: vec![SecurityLabel::Secret],
            output_labels: vec![SecurityLabel::Public],
            data_paths: vec!["$.data".to_string()],
            metadata: HashMap::new(),
        };

        // Recording establishes the initial bounds. The status also checks
        // their ordering, which is a separate premise in the Lean model.
        assert_eq!(monitor.monitor_event(event.clone()), Ok(true));
        assert_eq!(
            monitor.get_monni_status().values().collect::<Vec<_>>(),
            vec![&NIMonitorStatus::Reject]
        );
        assert!(!monitor.generate_bridge_guarantee().local_checks_ok);

        let mut valid = NIMonitor::new(NIMonitorConfig::default());
        let mut ordered = event;
        ordered.input_labels = vec![SecurityLabel::Public];
        assert_eq!(valid.monitor_event(ordered.clone()), Ok(true));
        assert_eq!(
            valid.get_monni_status().values().collect::<Vec<_>>(),
            vec![&NIMonitorStatus::Accept]
        );
        assert!(valid.generate_bridge_guarantee().local_checks_ok);

        // A second input above the prefix bound is a strict violation
        // at insertion, even before status is requested.
        ordered.input_labels.push(SecurityLabel::Secret);
        assert!(valid
            .monitor_event(ordered)
            .unwrap_err()
            .contains("Non-interference violation"));
        assert_eq!(valid.get_stats().violation_count, 1);
        assert!(!valid.generate_bridge_guarantee().local_checks_ok);
    }

    #[test]
    fn test_prefix_integrity() {
        let config = NIMonitorConfig::default();
        let _monitor = NIMonitor::new(config);

        // Create a test prefix
        let prefix = NIPrefix::new(
            "test_prefix".to_string(),
            SecurityLabel::Internal,
            SecurityLabel::Public,
        );

        let mut prefix = prefix;
        prefix.created_at = 17;
        prefix.last_updated = 20;
        let expected = Sha256::digest(b"test_prefixinternalpublic1720");
        assert_eq!(prefix.get_hash(), format!("{expected:x}"));
        prefix.last_updated += 1;
        assert_ne!(prefix.get_hash(), format!("{expected:x}"));
    }

    #[test]
    fn test_distinct_prefixes_at_capacity() {
        let mut config = NIMonitorConfig::default();
        config.max_prefixes = 1000;
        let mut monitor = NIMonitor::new(config);

        // Create many events to stress test the monitor
        for i in 0..1000 {
            let event = NIEvent {
                event_id: format!("event_{}", i),
                timestamp: 1000 + i as u64,
                session_id: format!("session_{}", i % 100),
                user_id: format!("user_{}", i % 50),
                operation: format!("read_{}", i / 100),
                input_labels: vec![SecurityLabel::Internal],
                output_labels: vec![SecurityLabel::Internal],
                data_paths: vec![format!("$.data_{}", i)],
                metadata: HashMap::new(),
            };

            let result = monitor.monitor_event(event);
            assert!(result.is_ok());
        }

        let stats = monitor.get_stats();
        assert_eq!(stats.total_prefixes, 1000);
        assert_eq!(stats.active_sessions, 100);
    }

    #[test]
    fn test_proof_hashes() {
        let mut hashes = ProofHashes::new();

        // Test hash computation
        hashes.compute_from_files("policy content", "automata content", "labeler content");

        assert!(!hashes.policy_proof_hash.is_empty());
        assert!(!hashes.automata_hash.is_empty());
        assert!(!hashes.labeler_hash.is_empty());
        assert!(!hashes.ni_bridge_hash.is_empty());
    }

    #[test]
    fn test_bridge_checks_coherence_and_threshold() {
        let mut state = NIMonitorState::new(NIMonitorConfig {
            strict_mode: false,
            ..Default::default()
        });
        assert!(!state.check_prefixes());
        state.active_sessions.insert("s".into());
        for id in ["first", "second"] {
            state.prefixes.insert(
                id.into(),
                NIPrefix::new(id.into(), SecurityLabel::Public, SecurityLabel::Internal),
            );
        }
        state.violation_count = 999;
        assert!(state.check_bridge_conditions());
        state.violation_count = 1000;
        assert!(!state.check_bridge_conditions());
        state.violation_count = 0;
        state.prefixes.get_mut("second").unwrap().output_label = SecurityLabel::Secret;
        assert!(!state.check_bridge_conditions());
    }

    #[test]
    fn test_reference_matching() {
        let mut monitor = NIMonitor::new(NIMonitorConfig::default());
        assert!(monitor.generate_bridge_guarantee().proof_verification);
        // CI computes the expected digests independently from the checked-out
        // bytes using the Python reference reader. Local Rust tests do not
        // need a Python interpreter.
        if let Ok(json) = std::env::var("PF_NI_EXPECTED_HASHES") {
            let expected: HashMap<String, String> = serde_json::from_str(&json).unwrap();
            let actual = serde_json::to_value(&*BUNDLED_HASHES).unwrap();
            assert_eq!(expected.len(), 4);
            for (name, value) in expected {
                assert_eq!(actual[&name], value, "{name}");
            }
        }
        let mut hashes = BUNDLED_HASHES.clone();
        hashes.ni_bridge_hash = "different".into();
        monitor.update_proof_hashes(hashes);
        assert!(!monitor.generate_bridge_guarantee().proof_verification);
        monitor.update_proof_hashes(BUNDLED_HASHES.clone());
        monitor.state.config.labeler_hash_verification = false;
        assert!(!monitor.generate_bridge_guarantee().proof_verification);
    }

    #[test]
    fn test_lean_label_table() {
        #[derive(Deserialize)]
        struct Decision {
            source: String,
            target: String,
            flows: bool,
        }
        let mut seen = HashSet::new();
        for row in include_str!("../ni-label-order.jsonl").lines() {
            let item: Decision = serde_json::from_str(row).unwrap();
            let src = SecurityLabel::from_string(&item.source).unwrap();
            let dst = SecurityLabel::from_string(&item.target).unwrap();
            assert_eq!(src.le(&dst), item.flows, "{src} to {dst}");
            assert!(seen.insert((src, dst)));
        }
        assert_eq!(seen.len(), 36);
    }

    #[test]
    fn test_bridge_guarantee() {
        let config = NIMonitorConfig::default();
        let monitor = NIMonitor::new(config);

        let guarantee = monitor.generate_bridge_guarantee();

        assert_eq!(guarantee.theorem_reference, "ni-bridge");
        assert_eq!(guarantee.global_ni_claim, "global_non_interference");
        assert!(!guarantee.bridge_conditions.is_empty());
    }

    #[test]
    fn test_ni_monitor_verdict_consistency() {
        let config = NIMonitorConfig::default();
        let mut monitor = NIMonitor::new(config);

        for i in 0..10_000 {
            let event = NIEvent {
                event_id: format!("prefix_{}", i),
                timestamp: 1000 + i as u64,
                session_id: format!("session_{}", i % 100),
                user_id: format!("user_{}", i % 50),
                operation: "read".to_string(),
                input_labels: vec![SecurityLabel::Internal],
                output_labels: vec![SecurityLabel::Public],
                data_paths: vec![format!("$.path_{}", i)],
                metadata: HashMap::new(),
            };
            assert!(monitor.monitor_event(event).is_ok());
        }

        assert_eq!(monitor.get_stats().total_prefixes, 100);
        assert!(monitor
            .get_monni_status()
            .values()
            .all(|s| *s == NIMonitorStatus::Reject));
    }
}
