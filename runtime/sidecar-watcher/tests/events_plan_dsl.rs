/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright 2025 Provability-Fabric Contributors
 */

use sidecar_watcher::events::{EventMediator, EventType, PlanNode, TypedEvent};
use std::collections::HashMap;

fn matching_pair() -> (TypedEvent, PlanNode) {
    let mut args = HashMap::new();
    args.insert("param".to_string(), serde_json::json!("value"));
    let event = TypedEvent::new(
        EventType::Call,
        args,
        vec!["input".to_string()],
        vec!["output".to_string()],
        vec!["cap1".to_string()],
        "session123".to_string(),
        "plan_hash".to_string(),
    )
    .unwrap();

    let plan_node = PlanNode {
        operation: EventType::Call,
        field_commit: event.field_commit().to_string(),
        args_hash: event.args_hash().to_string(),
        caps_required: vec!["cap1".to_string()],
        labels_in: vec!["input".to_string()],
        labels_out: vec!["output".to_string()],
    };
    (event, plan_node)
}

fn with_plan(node: PlanNode) -> EventMediator {
    let mut mediator = EventMediator::new(vec![EventType::Call], true);
    mediator.add_plan_node("node1".to_string(), node);
    mediator
}

#[test]
fn test_event_mediator_matches_plan_node() {
    let (event, node) = matching_pair();
    assert_eq!(with_plan(node).mediate_event(&event), Ok(true));
}

#[test]
fn rejects_missing_plan_and_mismatched_commitments() {
    let (event, node) = matching_pair();
    let empty = EventMediator::new(vec![EventType::Call], true);
    assert!(empty
        .mediate_event(&event)
        .unwrap_err()
        .starts_with("No plan node"));

    let mut missing = node.clone();
    missing.field_commit.clear();
    assert_eq!(
        with_plan(missing).mediate_event(&event).unwrap_err(),
        "Field commitment mismatch"
    );
    let mut wrong = node;
    wrong.args_hash.push('x');
    assert_eq!(
        with_plan(wrong).mediate_event(&event).unwrap_err(),
        "Arguments hash mismatch"
    );
}

#[test]
fn rejects_inconsistent_event_and_unplanned_output() {
    let (event, node) = matching_pair();
    let mediator = with_plan(node);
    let mut altered = event.clone();
    altered.args.field_commit.clear();
    assert_eq!(
        mediator.mediate_event(&altered).unwrap_err(),
        "Event integrity check failed"
    );
    let mut altered = event.clone();
    altered.args.args_hash.clear();
    assert_eq!(
        mediator.mediate_event(&altered).unwrap_err(),
        "Event integrity check failed"
    );
    let mut extra = event;
    extra.labels_out.push("unplanned".into());
    assert_eq!(
        mediator.mediate_event(&extra).unwrap_err(),
        "Output label unplanned not in plan node"
    );
}

#[test]
fn test_event_mediator_rejects_unknown_operation() {
    let mediator = EventMediator::new(vec![EventType::Log], true);
    let event = TypedEvent::new(
        EventType::Call,
        HashMap::new(),
        vec![],
        vec![],
        vec![],
        "session123".to_string(),
        "plan_hash".to_string(),
    )
    .unwrap();
    assert!(mediator.mediate_event(&event).is_err());
}
