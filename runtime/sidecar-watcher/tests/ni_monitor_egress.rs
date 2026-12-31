/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright 2025 Provability-Fabric Contributors
 */

use sidecar_watcher::egress_cert::{EgressCertificate, WitnessVerification};
use sidecar_watcher::ni_monitor::{
    NIEvent, NIMonitor, NIMonitorConfig, NIMonitorStatus, SecurityLabel,
};
use std::collections::HashMap;

fn sample_ni_event() -> NIEvent {
    NIEvent {
        event_id: "event_1".to_string(),
        timestamp: 1_735_000_000,
        session_id: "session_123".to_string(),
        user_id: "user_123".to_string(),
        operation: "read".to_string(),
        input_labels: vec![SecurityLabel::Internal],
        output_labels: vec![SecurityLabel::Public],
        data_paths: vec!["$.data".to_string()],
        metadata: HashMap::new(),
    }
}

#[test]
fn test_ni_monitor_accepts_valid_event() {
    let mut monitor = NIMonitor::new(NIMonitorConfig::default());
    let result = monitor.monitor_event(sample_ni_event());
    assert!(result.is_ok(), "expected NI monitor to accept valid event");
}

#[test]
fn test_egress_certificate_sign_and_verify() {
    let mut cert = EgressCertificate::new(
        "session-1".to_string(),
        "bundle-1".to_string(),
        "plan-hash".to_string(),
        "policy-hash".to_string(),
    );
    cert.content.witness_verification = WitnessVerification {
        merkle_path_valid: true,
        field_commit_valid: true,
        label_derivation_valid: true,
        witness_hash: "witness".to_string(),
        verification_time_ms: 1,
    };
    let key = ed25519_dalek::SigningKey::generate(&mut rand::rngs::OsRng);
    cert.sign(&key).unwrap();
    assert!(cert.verify_signature(&key.verifying_key()).unwrap());
}

#[test]
fn test_egress_certificate_schema_fields() {
    let cert = EgressCertificate::new(
        "session-1".to_string(),
        "bundle-1".to_string(),
        "plan-hash".to_string(),
        "policy-hash".to_string(),
    );
    assert_eq!(cert.content.metadata.version, "v2.0");
    assert!(!cert.content.metadata.session_id.is_empty());
}

#[test]
fn ten_thousand_distinct_prefixes_at_capacity() {
    const COUNT: usize = 10_000;
    let config = NIMonitorConfig::default();
    assert_eq!(config.max_prefixes, COUNT);
    let mut monitor = NIMonitor::new(config);

    // Event IDs alone do not distinguish prefixes. Give each event its own
    // session and use an ordered label pair for the positive case.
    for i in 0..COUNT {
        let mut event = sample_ni_event();
        event.session_id = format!("capacity-{i}");
        event.event_id = format!("event-{i}");
        event.output_labels = vec![SecurityLabel::Internal];
        assert_eq!(monitor.monitor_event(event), Ok(true));
    }

    let stats = monitor.get_stats();
    assert_eq!(stats.total_prefixes, COUNT);
    assert_eq!(stats.active_sessions, COUNT);
    assert_eq!(stats.violation_count, 0);
    let verdicts = monitor.get_monni_status();
    assert_eq!(verdicts.len(), COUNT);
    assert!(verdicts.values().all(|v| *v == NIMonitorStatus::Accept));
    for (id, prefix) in monitor.get_prefixes() {
        assert_eq!(prefix.events.len(), 1);
        assert!(verdicts.contains_key(id));
    }

    // One more distinct session must fail without evicting accepted prefixes.
    let mut extra = sample_ni_event();
    extra.session_id = "overflow".into();
    extra.output_labels = vec![SecurityLabel::Internal];
    assert!(monitor.monitor_event(extra).is_err());
    assert_eq!(monitor.get_stats().active_sessions, COUNT);
    assert_eq!(monitor.get_monni_status(), verdicts);
}
