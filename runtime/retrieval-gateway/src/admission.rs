// SPDX-License-Identifier: Apache-2.0
//! Process-local admission for authenticated and ABAC-authorized queries.
//! All matching rate budgets are charged atomically, before cache/storage.
//! A permit covers handler execution through signing and receipt submission;
//! it releases on success, error or cancellation. No waiting admission queue.
use crate::abac::{AbacPolicy, QueryContext};
use std::{
    collections::{HashMap, HashSet, VecDeque},
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};
use tokio::sync::{OwnedSemaphorePermit, Semaphore};

const WINDOW: Duration = Duration::from_secs(60);
const MAX_CHARGES: usize = 32_768;
const MAX_SCOPES: usize = 32;
const MAX_CONCURRENT: usize = 1024;
const MAX_IDENTITY_BYTES: usize = 512;

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum ScopeKey {
    Tenant(String),
    Subject(String, String),
    SubjectLabel(String, String, String),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AdmissionError {
    InvalidIdentity,
    RateLimit,
    ConcurrentLimit,
    Capacity,
}

#[derive(Default)]
struct RateState {
    counts: HashMap<ScopeKey, usize>,
    events: VecDeque<(Instant, Vec<ScopeKey>)>,
    charges: usize,
}

impl RateState {
    // Caller serializes time sampling and this entire transition.
    fn charge(
        &mut self,
        now: Instant,
        budgets: Vec<(ScopeKey, usize)>,
        capacity: usize,
    ) -> Result<(), AdmissionError> {
        while self.events.front().is_some_and(|(at, _)| now.saturating_duration_since(*at) >= WINDOW) {
            let (_, keys) = self.events.pop_front().expect("front exists");
            self.charges -= keys.len();
            for key in keys {
                let count = self.counts.get_mut(&key).expect("charged key exists");
                *count -= 1;
                if *count == 0 {
                    self.counts.remove(&key);
                }
            }
        }
        if budgets.iter().any(|(key, limit)| self.counts.get(key).copied().unwrap_or(0) >= *limit) {
            return Err(AdmissionError::RateLimit);
        }
        if budgets.len() > capacity.saturating_sub(self.charges) {
            // Never evict a live charge to admit another request.
            return Err(AdmissionError::Capacity);
        }
        let keys: Vec<_> = budgets.into_iter().map(|(key, _)| key).collect();
        for key in &keys {
            *self.counts.entry(key.clone()).or_default() += 1;
        }
        self.charges += keys.len();
        if !keys.is_empty() {
            self.events.push_back((now, keys));
        }
        Ok(())
    }
}

pub fn validate_limits(policy: &AbacPolicy) -> anyhow::Result<()> {
    let limits = &policy.query_context;
    anyhow::ensure!(
        (1..=MAX_CONCURRENT).contains(&limits.complexity_limits.max_concurrent_queries),
        "Invalid retrieval concurrency limit"
    );
    anyhow::ensure!(
        (1..=MAX_SCOPES).contains(&limits.rate_limits.len()),
        "Invalid number of retrieval rate scopes"
    );
    let mut seen = HashSet::new();
    for limit in &limits.rate_limits {
        let scope = limit.scope.as_str();
        let known = matches!(scope, "tenant" | "subject")
            || scope.strip_prefix("subject+label:").is_some_and(|label| {
                label.len() <= MAX_IDENTITY_BYTES
                    && policy.label_policies.iter().any(|rule| rule.label == label)
            });
        anyhow::ensure!(
            known && seen.insert(scope)
                && (1..=MAX_CHARGES).contains(&(limit.requests_per_minute as usize)),
            "Invalid or duplicate retrieval rate scope"
        );
    }
    Ok(())
}

/// Scope identity is exact, with subject budgets nested under the tenant.
/// This avoids cross-tenant budget interference for equal subject strings.
enum RateScope {
    Tenant,
    Subject,
    SubjectLabel(String),
}

pub struct Admission {
    state: Mutex<RateState>,
    slots: Arc<Semaphore>,
    limits: Vec<(RateScope, usize)>,
}

impl Admission {
    pub fn new(policy: &AbacPolicy) -> anyhow::Result<Self> {
        validate_limits(policy)?;
        let limits = policy.query_context.rate_limits.iter().map(|limit| {
            let scope = match limit.scope.as_str() {
                "tenant" => RateScope::Tenant,
                "subject" => RateScope::Subject,
                scope => RateScope::SubjectLabel(
                    scope.strip_prefix("subject+label:").expect("validated scope").into()
                ),
            };
            (scope, limit.requests_per_minute as usize)
        }).collect();
        Ok(Self {
            state: Mutex::new(RateState::default()),
            slots: Arc::new(Semaphore::new(policy.query_context.complexity_limits.max_concurrent_queries)),
            limits,
        })
    }

    pub fn try_admit(
        &self, context: &QueryContext,
    ) -> Result<OwnedSemaphorePermit, AdmissionError> {
        let valid = |s: &str| !s.trim().is_empty()
            && s.len() <= MAX_IDENTITY_BYTES
            && !s.chars().any(char::is_control);
        if !valid(&context.tenant) || !valid(&context.subject_id) {
            return Err(AdmissionError::InvalidIdentity);
        }
        // A concurrency rejection does not consume any rate budget.
        let permit = Arc::clone(&self.slots).try_acquire_owned()
            .map_err(|_| AdmissionError::ConcurrentLimit)?;
        let mut budgets = Vec::new();
        for (scope, limit) in &self.limits {
            let key = match scope {
                RateScope::Tenant => ScopeKey::Tenant(context.tenant.clone()),
                RateScope::Subject => ScopeKey::Subject(context.tenant.clone(), context.subject_id.clone()),
                RateScope::SubjectLabel(label) => {
                    if !context.labels_filter.iter().any(|selected| selected == label) {
                        continue;
                    }
                    ScopeKey::SubjectLabel(context.tenant.clone(), context.subject_id.clone(), label.clone())
                }
            };
            budgets.push((key, *limit));
        }
        let mut state = self.state.lock().map_err(|_| AdmissionError::Capacity)?;
        state.charge(Instant::now(), budgets, MAX_CHARGES)?;
        Ok(permit)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn tenant(name: &str) -> ScopeKey { ScopeKey::Tenant(name.into()) }
    fn subject(tenant: &str, subject: &str) -> ScopeKey {
        ScopeKey::Subject(tenant.into(), subject.into())
    }
    #[test]
    fn exact_window_and_no_partial_charge() {
        let mut state = RateState::default();
        let t = Instant::now();
        let budgets = || vec![(tenant("a"), 2), (subject("a", "alice"), 1)];
        state.charge(t, budgets(), 10).unwrap();
        assert_eq!(state.charge(t + Duration::from_secs(59), budgets(), 10), Err(AdmissionError::RateLimit));
        assert_eq!(state.counts[&tenant("a")], 1);
        state.charge(t + Duration::from_secs(59), vec![(tenant("a"), 2), (subject("a", "bob"), 1)], 10).unwrap();
        assert_eq!(state.charge(t + Duration::from_secs(59), vec![(tenant("a"), 2)], 10), Err(AdmissionError::RateLimit));
        state.charge(t + WINDOW, budgets(), 10).unwrap();
        assert_eq!(state.counts[&tenant("a")], 2);
        assert_eq!(state.charges, 4);
    }
    #[test]
    fn capacity_never_evicts_live_charges() {
        let mut state = RateState::default();
        let t = Instant::now();
        state.charge(t, vec![(tenant("a"), 9), (subject("a", "alice"), 9)], 2).unwrap();
        assert_eq!(state.charge(t, vec![(tenant("b"), 9)], 2), Err(AdmissionError::Capacity));
        assert_eq!(state.charges, 2);
        state.charge(t + WINDOW, vec![(tenant("b"), 9)], 2).unwrap();
        assert_eq!(state.counts.len(), 1);
        assert_eq!(state.charges, 1);
    }
    fn policy() -> AbacPolicy {
        let mut p: AbacPolicy = serde_yaml::from_str(include_str!("../abac.yaml")).unwrap();
        p.query_context.complexity_limits.max_concurrent_queries = 1;
        p.query_context.rate_limits[0].requests_per_minute = 2;
        p.query_context.rate_limits[1].requests_per_minute = 1;
        p.query_context.rate_limits[2].scope = "subject+label:public".into();
        p.query_context.rate_limits[2].requests_per_minute = 1;
        p
    }
    fn context(tenant: &str, subject: &str) -> QueryContext {
        QueryContext {
            tenant: tenant.into(), subject_id: subject.into(), query: "query".into(),
            labels_filter: vec!["public".into()], query_hash: "fixture".into(),
            index_shard: format!("shard_{tenant}"), allowed_labels: vec!["public".into()],
            capabilities: vec![],
        }
    }
    #[test]
    fn concurrent_rejection_does_not_charge_and_equal_subjects_are_tenant_scoped() {
        let p = policy();
        let a = Admission::new(&p).unwrap();
        let first = a.try_admit(&context("a", "alice")).unwrap();
        assert!(matches!(a.try_admit(&context("b", "alice")), Err(AdmissionError::ConcurrentLimit)));
        drop(first);
        assert!(matches!(a.try_admit(&context("a", "alice")), Err(AdmissionError::RateLimit)));
        drop(a.try_admit(&context("b", "alice")).unwrap());
        drop(a.try_admit(&context("a", "bob")).unwrap());
        assert!(matches!(a.try_admit(&context("a", "carol")), Err(AdmissionError::RateLimit)));
    }
    #[test]
    fn label_budget_applies_once_and_all_budgets_commit_together() {
        let mut p = policy();
        p.query_context.rate_limits[0].requests_per_minute = 4;
        p.query_context.rate_limits[1].requests_per_minute = 4;
        let a = Admission::new(&p).unwrap();
        let mut c = context("a", "alice");
        c.labels_filter.push("public".into());
        drop(a.try_admit(&c).unwrap());
        assert!(matches!(a.try_admit(&c), Err(AdmissionError::RateLimit)));
        c.labels_filter = vec!["private".into()];
        for _ in 0..3 { drop(a.try_admit(&c).unwrap()); }
        assert!(matches!(a.try_admit(&c), Err(AdmissionError::RateLimit)));
    }
    #[test]
    fn simultaneous_requests_never_overspend_shared_budget() {
        let mut p = policy();
        p.query_context.complexity_limits.max_concurrent_queries = 32;
        p.query_context.rate_limits[0].requests_per_minute = 3;
        p.query_context.rate_limits[1].requests_per_minute = 32;
        p.query_context.rate_limits[2].requests_per_minute = 32;
        let a = Admission::new(&p).unwrap();
        let barrier = std::sync::Barrier::new(32);
        let results = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..32).map(|i| {
                let (a, barrier) = (&a, &barrier);
                scope.spawn(move || {
                    barrier.wait();
                    a.try_admit(&context("a", &format!("subject-{i}")))
                        .map(|permit| drop(permit))
                })
            }).collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect::<Vec<_>>()
        });
        assert_eq!(results.iter().filter(|r| r.is_ok()).count(), 3);
        assert_eq!(results.iter().filter(|r| **r == Err(AdmissionError::RateLimit)).count(), 29);
        assert_eq!(a.state.lock().unwrap().charges, 9);
    }
    #[test]
    fn invalid_configuration_fails_before_serving() {
        let mut p = policy();
        p.query_context.rate_limits[0].scope = "unknown".into();
        assert!(Admission::new(&p).is_err());
        let mut p = policy();
        p.query_context.rate_limits[0].scope = "subject".into();
        assert!(Admission::new(&p).is_err());
        let mut p = policy();
        p.query_context.rate_limits[0].requests_per_minute = 0;
        assert!(Admission::new(&p).is_err());
        let mut p = policy();
        p.query_context.complexity_limits.max_concurrent_queries = 0;
        assert!(Admission::new(&p).is_err());
        let mut p = policy();
        p.query_context.rate_limits[2].scope = "subject+label:unknown".into();
        assert!(Admission::new(&p).is_err());
    }
}
