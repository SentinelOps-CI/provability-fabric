/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright 2025 Provability-Fabric Contributors
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::collections::VecDeque;
use std::error::Error;
use std::fs;
use std::path::Path;

/// Event kind for fast dispatch
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum EventKind {
    Call = 0,
    Emit = 1,
    Log = 2,
    Declassify = 3,
    Retrieve = 4,
    DataQuery = 5,
    Search = 6,
    Fetch = 7,
    Get = 8,
    Compute = 9,
    Analyze = 10,
    Transform = 11,
    Aggregate = 12,
    Notify = 13,
    Alert = 14,
    Report = 15,
    Export = 16,
    Validate = 17,
    Verify = 18,
    Audit = 19,
    ComplianceCheck = 20,
}

impl EventKind {
    #[inline(always)]
    #[allow(clippy::should_implement_trait)]
    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "call" => Some(EventKind::Call),
            "emit" => Some(EventKind::Emit),
            "log" => Some(EventKind::Log),
            "declassify" => Some(EventKind::Declassify),
            "retrieve" => Some(EventKind::Retrieve),
            "data_query" => Some(EventKind::DataQuery),
            "search" => Some(EventKind::Search),
            "fetch" => Some(EventKind::Fetch),
            "get" => Some(EventKind::Get),
            "compute" => Some(EventKind::Compute),
            "analyze" => Some(EventKind::Analyze),
            "transform" => Some(EventKind::Transform),
            "aggregate" => Some(EventKind::Aggregate),
            "notify" => Some(EventKind::Notify),
            "alert" => Some(EventKind::Alert),
            "report" => Some(EventKind::Report),
            "export" => Some(EventKind::Export),
            "validate" => Some(EventKind::Validate),
            "verify" => Some(EventKind::Verify),
            "audit" => Some(EventKind::Audit),
            "compliance_check" => Some(EventKind::ComplianceCheck),
            _ => None,
        }
    }
}

/// State ID type for efficient indexing
pub type StateId = u32;

/// Call tag for event classification
pub type CallTag = u16;

/// Emit bucket for event classification
pub type EmitBucket = u16;

/// Optimized DFA state structure with C layout for cache locality
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DFAState {
    pub id: StateId,
    pub is_accepting: bool,
    pub call_transitions: [StateId; 256], // Jump table for call events
    pub emit_transitions: [StateId; 256], // Jump table for emit events
    pub default_state: StateId,           // Fallback state
}

impl Default for DFAState {
    fn default() -> Self {
        Self {
            id: 0,
            is_accepting: false,
            call_transitions: [0; 256],
            emit_transitions: [0; 256],
            default_state: 0,
        }
    }
}

// Two overlapping words cover every byte of a 4..=8 byte name. Include
// length in the comparison: e.g. "aaaa" and "aaaaa" have the same words.
struct ShortCall {
    tag: CallTag,
    len: usize,
    first: [u8; 4],
    last: [u8; 4],
    target: StateId,
}

impl ShortCall {
    fn compile(tag: CallTag, tool: &str, target: StateId) -> Option<Self> {
        let bytes = tool.as_bytes();
        if bytes.len() > 8 {
            return None;
        }
        Some(Self {
            tag,
            len: bytes.len(),
            first: *bytes.first_chunk()?,
            last: *bytes.last_chunk()?,
            target,
        })
    }

    #[inline(always)]
    fn matches(&self, event: &Event) -> bool {
        let bytes = event.tool_name.as_bytes();
        self.tag == event.call_tag
            && self.len == bytes.len()
            && bytes.first_chunk() == Some(&self.first)
            && bytes.last_chunk() == Some(&self.last)
    }
}

/// A row retains the external state ID. Named calls distinguish tools that
/// share a tag. Cold event kinds and wide numeric selectors use sparse storage.
struct DispatchRow {
    jumps: DFAState,
    short_call: Option<ShortCall>,
    named_calls: Vec<(CallTag, String, StateId)>,
    sparse: HashMap<(EventKind, u16), StateId>,
}

impl DispatchRow {
    fn new(id: StateId) -> Self {
        Self {
            jumps: DFAState {
                id,
                default_state: id,
                call_transitions: [id; 256],
                emit_transitions: [id; 256],
                is_accepting: false,
            },
            short_call: None,
            named_calls: Vec::new(),
            sparse: HashMap::new(),
        }
    }

    fn insert(&mut self, event: &str, target: StateId) -> Result<(), String> {
        let invalid = || format!("Unsupported optimized event: {event}");
        let (kind, args) = match event.split_once('(') {
            Some((kind, args)) => (kind, args.strip_suffix(')').ok_or_else(invalid)?),
            None => (event, ""),
        };
        let kind = EventKind::from_str(kind).ok_or_else(invalid)?;
        match kind {
            EventKind::Call => {
                let (first, second) = args.split_once(',').unwrap_or((args, ""));
                // Retain the numeric call(tag) and call(tag,metadata) forms.
                if let Ok(tag) = first.parse::<CallTag>() {
                    if let Some(slot) = self.jumps.call_transitions.get_mut(usize::from(tag)) {
                        *slot = target;
                    } else {
                        self.sparse.insert((kind, tag), target);
                    }
                } else {
                    if first.is_empty() {
                        return Err(invalid());
                    }
                    let tag = second.parse::<CallTag>().map_err(|_| invalid())?;
                    self.named_calls.push((tag, first.to_owned(), target));
                }
            }
            EventKind::Emit => {
                let bucket = args
                    .strip_prefix("plan")
                    .unwrap_or(args)
                    .parse::<EmitBucket>()
                    .map_err(|_| invalid())?;
                if let Some(slot) = self.jumps.emit_transitions.get_mut(usize::from(bucket)) {
                    *slot = target;
                } else {
                    self.sparse.insert((kind, bucket), target);
                }
            }
            _ => {
                // Non-call, non-emit events only carry their kind in Event.
                self.sparse.insert((kind, 0), target);
            }
        }
        Ok(())
    }

    #[inline(always)]
    fn step(&self, event: &Event) -> StateId {
        let selector = match event.kind {
            EventKind::Call => {
                // Most exported rows have one named call. Compare it directly
                // instead of computing a lexicographic ordering on every step.
                if let Some(call) = &self.short_call {
                    if call.matches(event) {
                        return call.target;
                    }
                } else {
                    match self.named_calls.as_slice() {
                        [] => {}
                        [(tag, tool, next)] => {
                            if event.call_tag == *tag && event.tool_name == *tool {
                                return *next;
                            }
                        }
                        calls => {
                            let key = (event.call_tag, event.tool_name.as_str());
                            if let Ok(index) = calls
                                .binary_search_by(|(tag, tool, _)| (*tag, tool.as_str()).cmp(&key))
                            {
                                return calls[index].2;
                            }
                        }
                    }
                }
                if let Some(&next) = self.jumps.call_transitions.get(usize::from(event.call_tag)) {
                    return next;
                }
                event.call_tag
            }
            EventKind::Emit => {
                if let Some(&next) = self
                    .jumps
                    .emit_transitions
                    .get(usize::from(event.emit_bucket))
                {
                    return next;
                }
                event.emit_bucket
            }
            _ => 0,
        };
        self.sparse
            .get(&(event.kind, selector))
            .copied()
            .unwrap_or(self.jumps.default_state)
    }
}

/// High-performance DFA engine with zero-allocation hot path
pub struct OptimizedDFA {
    states: Vec<DispatchRow>,
    start_state: StateId,
    rate_limiters: HashMap<String, RateLimiter>,
}

/// Optimized rate limiter with ring buffer
#[derive(Debug, Clone)]
struct RateLimiter {
    window_ms: u32,
    bound: u32,
    events: VecDeque<u32>, // Ring buffer of timestamps in milliseconds
    count: usize,
}

impl RateLimiter {
    fn new(window_ms: u32, bound: u32) -> Self {
        Self {
            window_ms,
            bound,
            events: VecDeque::with_capacity(bound as usize * 2),
            count: 0,
        }
    }

    #[inline(always)]
    fn check(&mut self, current_time_ms: u32) -> bool {
        self.cleanup_old_events(current_time_ms);
        self.count < self.bound as usize
    }

    #[inline(always)]
    fn record(&mut self, current_time_ms: u32) {
        self.cleanup_old_events(current_time_ms);
        if self.count < self.bound as usize {
            self.events.push_back(current_time_ms);
            self.count += 1;
        }
    }

    #[inline(always)]
    fn cleanup_old_events(&mut self, current_time_ms: u32) {
        let window_start = current_time_ms.saturating_sub(self.window_ms);
        while let Some(&timestamp) = self.events.front() {
            if timestamp < window_start {
                self.events.pop_front();
                self.count = self.count.saturating_sub(1);
            } else {
                break;
            }
        }
    }
}

/// Event structure for hot path processing
#[derive(Debug, Clone)]
pub struct Event {
    pub kind: EventKind,
    pub call_tag: CallTag,
    pub emit_bucket: EmitBucket,
    pub tool_name: String,
    pub timestamp: u32,
}

impl Event {
    pub fn new(
        kind: EventKind,
        call_tag: CallTag,
        emit_bucket: EmitBucket,
        tool_name: String,
    ) -> Self {
        Self {
            kind,
            call_tag,
            emit_bucket,
            tool_name,
            timestamp: 0, // Will be set by caller
        }
    }
}

/// DFA table structure matching Lean export
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DFATable {
    pub states: Vec<u32>,
    pub start: u32,
    pub accepting: Vec<u32>,
    pub transitions: Vec<Transition>,
    pub rate_limits: Vec<RateLimit>,
}

/// Transition: (from_state, event, to_state)
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Transition {
    pub from_state: u32,
    pub event: String,
    pub to_state: u32,
}

/// Rate limit: (tool, window_ms, bound)
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RateLimit {
    pub tool: String,
    pub window_ms: u32,
    pub bound: u32,
}

/// DFA interpreter state
#[derive(Debug, Clone)]
pub struct DFAInterpreter {
    table: DFATable,
    current_state: u32,
    transition_map: HashMap<(u32, String), u32>,
    rate_limiters: HashMap<String, LegacyRateLimiter>,
}

impl OptimizedDFA {
    /// Compile each declared edge. The caller observes state IDs, including
    /// destinations of rare edges, so IDs and transitions must remain stable.
    pub fn from_table(mut table: DFATable) -> Result<Self, Box<dyn Error>> {
        table.states.sort_unstable();
        if table.states.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("Duplicate state ID".into());
        }
        let index = |id| {
            table
                .states
                .binary_search(&id)
                .map_err(|_| format!("Unknown DFA state {id}"))
        };
        index(table.start)?;
        let mut states: Vec<_> = table.states.iter().copied().map(DispatchRow::new).collect();
        for id in table.accepting {
            states[index(id)?].jumps.is_accepting = true;
        }
        for edge in table.transitions {
            index(edge.to_state)?;
            states[index(edge.from_state)?].insert(&edge.event, edge.to_state)?;
        }
        for row in &mut states {
            if let [(tag, name, target)] = row.named_calls.as_slice() {
                if let Some(call) = ShortCall::compile(*tag, name, *target) {
                    row.short_call = Some(call);
                    row.named_calls = Vec::new();
                    continue;
                }
            }
            row.named_calls.sort_unstable();
            if row.named_calls.windows(2).any(|pair| {
                pair[0].0 == pair[1].0 && pair[0].1 == pair[1].1 && pair[0].2 != pair[1].2
            }) {
                return Err(format!("Conflicting named calls in state {}", row.jumps.id).into());
            }
        }
        let rate_limiters = table
            .rate_limits
            .into_iter()
            .map(|limit| (limit.tool, RateLimiter::new(limit.window_ms, limit.bound)))
            .collect();

        Ok(Self {
            states,
            start_state: table.start,
            rate_limiters,
        })
    }

    /// Dense state IDs use one direct lookup. Sparse IDs cost logarithmic time
    /// and need storage proportional only to the number of declared states.
    #[inline(always)]
    fn row(&self, state: StateId) -> Option<&DispatchRow> {
        if let Some(row) = self.states.get(state as usize) {
            if row.jumps.id == state {
                return Some(row);
            }
        }
        let index = self
            .states
            .binary_search_by_key(&state, |row| row.jumps.id)
            .ok()?;
        Some(&self.states[index])
    }

    /// Missing edges leave the optimized cursor unchanged. The exact string
    /// interpreter reports missing transitions as errors.
    #[inline(always)]
    pub fn step(&self, state: StateId, event: &Event) -> StateId {
        match self.row(state) {
            Some(row) => row.step(event),
            None => state,
        }
    }

    /// Process event with rate limiting
    pub fn process_event(&mut self, event: &Event, current_time_ms: u32) -> Result<bool, String> {
        // Check rate limits
        if !self.check_rate_limits(event, current_time_ms) {
            return Err("Rate limit exceeded".to_string());
        }

        // Update rate limiters
        self.update_rate_limits(event, current_time_ms);

        Ok(true)
    }

    /// Check rate limits for event
    #[inline(always)]
    fn check_rate_limits(&mut self, event: &Event, current_time_ms: u32) -> bool {
        for (tool, limiter) in &mut self.rate_limiters {
            if event.tool_name.contains(tool) && !limiter.check(current_time_ms) {
                return false;
            }
        }
        true
    }

    /// Update rate limiters
    #[inline(always)]
    fn update_rate_limits(&mut self, event: &Event, current_time_ms: u32) {
        for (tool, limiter) in &mut self.rate_limiters {
            if event.tool_name.contains(tool) {
                limiter.record(current_time_ms);
            }
        }
    }

    /// Initial cursor for callers of step.
    pub fn current_state(&self) -> StateId {
        self.start_state
    }

    pub fn is_accepting(&self, state: StateId) -> bool {
        self.row(state).is_some_and(|row| row.jumps.is_accepting)
    }

    /// Transition and accepting-state references are validated during compilation.
    pub fn validate(&self) -> Result<(), String> {
        self.row(self.start_state)
            .map(|_| ())
            .ok_or_else(|| "Start state not in states list".to_owned())
    }
}

/// Legacy rate limiter with sliding window
#[derive(Debug, Clone)]
struct LegacyRateLimiter {
    window_ms: u32,
    bound: u32,
    events: Vec<(u64, String)>, // (timestamp, event_hash)
}

impl LegacyRateLimiter {
    fn new(window_ms: u32, bound: u32) -> Self {
        Self {
            window_ms,
            bound,
            events: Vec::new(),
        }
    }

    fn check(&self, current_time: u64, _event_hash: &str) -> bool {
        let window_start = current_time.saturating_sub(self.window_ms as u64);

        let relevant_events = self
            .events
            .iter()
            .filter(|(t, _)| *t >= window_start)
            .count();

        relevant_events < self.bound as usize
    }

    fn update(&mut self, current_time: u64, event_hash: String) {
        self.events.push((current_time, event_hash));

        // Clean old events outside window
        let window_start = current_time.saturating_sub(self.window_ms as u64);

        self.events.retain(|(t, _)| *t >= window_start);
    }
}

impl DFAInterpreter {
    /// Load DFA table from JSON file
    pub fn from_file<P: AsRef<Path>>(path: P) -> Result<Self, Box<dyn Error>> {
        let content = fs::read_to_string(path)?;
        let table: DFATable = serde_json::from_str(&content)?;
        Ok(Self::from_table(table))
    }

    /// Create interpreter from DFA table
    pub fn from_table(table: DFATable) -> Self {
        let mut transition_map = HashMap::new();

        // Build transition lookup map
        for transition in &table.transitions {
            transition_map.insert(
                (transition.from_state, transition.event.clone()),
                transition.to_state,
            );
        }

        // Initialize rate limiters
        let mut rate_limiters = HashMap::new();
        for rate_limit in &table.rate_limits {
            rate_limiters.insert(
                rate_limit.tool.clone(),
                LegacyRateLimiter::new(rate_limit.window_ms, rate_limit.bound),
            );
        }

        Self {
            current_state: table.start,
            table,
            transition_map,
            rate_limiters,
        }
    }

    /// Reset interpreter to start state
    pub fn reset(&mut self) {
        self.current_state = self.table.start;
    }

    /// Check if current state is accepting
    pub fn is_accepting(&self) -> bool {
        self.table.accepting.contains(&self.current_state)
    }

    /// Process an event and transition
    pub fn process_event(&mut self, event: &str, current_time: u64) -> Result<bool, String> {
        // Check rate limits first
        if !self.check_rate_limits(event, current_time) {
            return Err("Rate limit exceeded".to_string());
        }

        // Find transition
        let key = (self.current_state, event.to_string());
        let next_state = *self.transition_map.get(&key).ok_or_else(|| {
            format!(
                "No transition for state {} with event {}",
                self.current_state, event
            )
        })?;

        // Update rate limiters
        self.update_rate_limits(event, current_time);

        // Transition to next state
        self.current_state = next_state;
        Ok(true)
    }

    /// Check all applicable rate limits
    fn check_rate_limits(&self, event: &str, current_time: u64) -> bool {
        for (tool, limiter) in &self.rate_limiters {
            if event.contains(tool) && !limiter.check(current_time, event) {
                return false;
            }
        }
        true
    }

    /// Update all applicable rate limiters
    fn update_rate_limits(&mut self, event: &str, current_time: u64) {
        for (tool, limiter) in &mut self.rate_limiters {
            if event.contains(tool) {
                limiter.update(current_time, event.to_string());
            }
        }
    }

    /// Get current state
    pub fn current_state(&self) -> u32 {
        self.current_state
    }

    /// Validate DFA table integrity
    pub fn validate(&self) -> Result<(), String> {
        // Check that start state exists
        if !self.table.states.contains(&self.table.start) {
            return Err("Start state not in states list".to_string());
        }

        // Check that all accepting states exist
        for &accepting_state in &self.table.accepting {
            if !self.table.states.contains(&accepting_state) {
                return Err(format!(
                    "Accepting state {} not in states list",
                    accepting_state
                ));
            }
        }

        // Check that all transition states exist
        for transition in &self.table.transitions {
            if !self.table.states.contains(&transition.from_state) {
                return Err(format!(
                    "From state {} not in states list",
                    transition.from_state
                ));
            }
            if !self.table.states.contains(&transition.to_state) {
                return Err(format!(
                    "To state {} not in states list",
                    transition.to_state
                ));
            }
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn single_call_preserves_exact_name_and_tag() {
        for name in [
            "a",
            "abc",
            "aaaa",
            "aaaaa",
            "abcdef",
            "abcdefg",
            "abcdefgh",
            "abcdefghi",
            "é日",
            "a\0bcde",
        ] {
            let dfa = OptimizedDFA::from_table(DFATable {
                states: vec![0, 1, 2],
                start: 0,
                accepting: vec![1],
                transitions: vec![
                    Transition {
                        from_state: 0,
                        event: format!("call({name},1)"),
                        to_state: 1,
                    },
                    Transition {
                        from_state: 0,
                        event: "call(1)".into(),
                        to_state: 2,
                    },
                ],
                rate_limits: vec![],
            })
            .unwrap();
            let mut event = Event::new(EventKind::Call, 1, 0, name.to_owned());
            assert_eq!(dfa.step(0, &event), 1);
            event.call_tag = 2;
            assert_eq!(dfa.step(0, &event), 0);
            event.call_tag = 1;
            event.tool_name.push('a');
            assert_eq!(dfa.step(0, &event), 2);
            for (index, ch) in name.char_indices() {
                event.tool_name = name.to_owned();
                event
                    .tool_name
                    .replace_range(index..index + ch.len_utf8(), "!");
                assert_eq!(dfa.step(0, &event), 2);
            }
        }
    }

    #[test]
    fn test_optimized_dfa_creation() {
        let table = DFATable {
            states: vec![0, 1, 2],
            start: 0,
            accepting: vec![0, 1, 2],
            transitions: vec![
                Transition {
                    from_state: 0,
                    event: "call(tool1,1)".to_string(),
                    to_state: 1,
                },
                Transition {
                    from_state: 1,
                    event: "emit(plan1)".to_string(),
                    to_state: 2,
                },
            ],
            rate_limits: vec![RateLimit {
                tool: "tool1".to_string(),
                window_ms: 1000,
                bound: 10,
            }],
        };

        let dfa = OptimizedDFA::from_table(table).unwrap();
        assert_eq!(dfa.current_state(), 0);
        assert!(dfa.is_accepting(0));
    }

    #[test]
    fn test_hot_path_step() {
        let table = DFATable {
            states: vec![0, 1, 2],
            start: 0,
            accepting: vec![0, 1, 2],
            transitions: vec![
                Transition {
                    from_state: 0,
                    event: "call(tool1,1)".to_string(),
                    to_state: 1,
                },
                Transition {
                    from_state: 1,
                    event: "emit(plan1)".to_string(),
                    to_state: 2,
                },
            ],
            rate_limits: vec![],
        };

        let dfa = OptimizedDFA::from_table(table).unwrap();

        let event = Event::new(EventKind::Call, 1, 0, "tool1".to_string());
        let next_state = dfa.step(0, &event);
        assert_eq!(next_state, 1);
    }

    #[test]
    fn sparse_ids_and_named_calls_match_declared_edges() {
        let table = DFATable {
            states: vec![42, 0, u32::MAX],
            start: 42,
            accepting: vec![u32::MAX],
            transitions: vec![
                Transition {
                    from_state: 42,
                    event: "call(x,1)".into(),
                    to_state: 0,
                },
                Transition {
                    from_state: 42,
                    event: "call(y,1)".into(),
                    to_state: u32::MAX,
                },
                Transition {
                    from_state: 0,
                    event: "emit(plan1)".into(),
                    to_state: u32::MAX,
                },
                Transition {
                    from_state: u32::MAX,
                    event: "log(hash1)".into(),
                    to_state: 42,
                },
            ],
            rate_limits: vec![],
        };
        let mut exact = DFAInterpreter::from_table(table.clone());
        let dfa = OptimizedDFA::from_table(table).unwrap();
        dfa.validate().unwrap();
        assert_eq!(exact.current_state(), 42);
        assert_eq!(dfa.current_state(), 42);
        assert_eq!(
            dfa.step(42, &Event::new(EventKind::Call, 1, 0, "y".into())),
            u32::MAX
        );
        assert_eq!(
            dfa.step(42, &Event::new(EventKind::Call, 1, 0, "z".into())),
            42
        );
        assert_eq!(
            dfa.step(42, &Event::new(EventKind::Call, 2, 0, "x".into())),
            42
        );
        assert!(exact.process_event("call(z,1)", 0).is_err());
        let mut state = dfa.current_state();
        for (text, event) in [
            ("call(x,1)", Event::new(EventKind::Call, 1, 0, "x".into())),
            (
                "emit(plan1)",
                Event::new(EventKind::Emit, 0, 1, String::new()),
            ),
            (
                "log(hash1)",
                Event::new(EventKind::Log, 0, 0, String::new()),
            ),
        ] {
            exact.process_event(text, 0).unwrap();
            state = dfa.step(state, &event);
            assert_eq!(state, exact.current_state());
            assert_eq!(dfa.is_accepting(state), exact.is_accepting());
        }
    }

    #[test]
    fn numeric_selectors_keep_rare_and_wide_edges() {
        let mut transitions: Vec<_> = (0..256)
            .map(|tag| Transition {
                from_state: 0,
                event: format!("call({tag})"),
                to_state: 1,
            })
            .collect();
        transitions.push(Transition {
            from_state: 1,
            event: "call(65535,meta)".into(),
            to_state: 2,
        });
        transitions.push(Transition {
            from_state: 2,
            event: "emit(256)".into(),
            to_state: 0,
        });
        let table = DFATable {
            states: vec![0, 1, 2],
            start: 0,
            accepting: vec![0, 1, 2],
            transitions,
            rate_limits: vec![],
        };
        let dfa = OptimizedDFA::from_table(table).unwrap();
        for tag in 0..256 {
            assert_eq!(
                dfa.step(0, &Event::new(EventKind::Call, tag, 0, String::new())),
                1
            );
        }
        assert_eq!(
            dfa.step(1, &Event::new(EventKind::Call, u16::MAX, 0, String::new())),
            2
        );
        assert_eq!(
            dfa.step(2, &Event::new(EventKind::Emit, 0, 256, String::new())),
            0
        );
        assert_eq!(
            dfa.step(2, &Event::new(EventKind::Emit, 0, 0, String::new())),
            2
        );
    }

    #[test]
    fn test_rate_limiting() {
        let table = DFATable {
            states: vec![0, 1],
            start: 0,
            accepting: vec![0, 1],
            transitions: vec![Transition {
                from_state: 0,
                event: "call(tool1,1)".to_string(),
                to_state: 1,
            }],
            rate_limits: vec![RateLimit {
                tool: "tool1".to_string(),
                window_ms: 1000,
                bound: 2,
            }],
        };

        let mut dfa = OptimizedDFA::from_table(table).unwrap();

        let event = Event::new(EventKind::Call, 1, 0, "tool1".to_string());

        // First two calls should succeed
        assert!(dfa.process_event(&event, 1000).is_ok());
        assert!(dfa.process_event(&event, 1500).is_ok());

        // Third call should fail
        assert!(dfa.process_event(&event, 2000).is_err());
    }

    #[test]
    fn test_performance_benchmark() {
        let table = DFATable {
            states: vec![0, 1, 2, 3, 4, 5],
            start: 0,
            accepting: vec![0, 1, 2, 3, 4, 5],
            transitions: vec![
                Transition {
                    from_state: 0,
                    event: "call(tool1,1)".to_string(),
                    to_state: 1,
                },
                Transition {
                    from_state: 1,
                    event: "emit(plan1)".to_string(),
                    to_state: 2,
                },
                Transition {
                    from_state: 2,
                    event: "log(hash1)".to_string(),
                    to_state: 3,
                },
            ],
            rate_limits: vec![],
        };

        let dfa = OptimizedDFA::from_table(table).unwrap();

        let event = Event::new(EventKind::Call, 1, 0, "tool1".to_string());

        // Observe scheduling separately without discounting it from the gate.
        #[cfg(target_os = "linux")]
        let thread_ns = || {
            use rustix::time::{clock_gettime, ClockId};
            let now = clock_gettime(ClockId::ThreadCPUTime);
            now.tv_sec as u128 * 1_000_000_000 + now.tv_nsec as u128
        };
        #[cfg(target_os = "linux")]
        let before = thread_ns();

        // Benchmark hot path
        let start = Instant::now();
        for _ in 0..100_000 {
            std::hint::black_box(dfa.step(0, &event));
        }
        let duration = start.elapsed();
        #[cfg(target_os = "linux")]
        {
            let cpu = thread_ns() - before;
            println!("\ndfa_ns wall={} cpu={cpu}", duration.as_nanos());
        }

        // Should complete in less than 1ms for 100k operations
        assert!(
            duration.as_millis() < 1,
            "Hot path too slow: {:?}",
            duration
        );
        println!("100k hot path operations took: {:?}", duration);
    }

    #[test]
    fn test_legacy_dfa_loading() {
        let table = DFATable {
            states: vec![0, 1, 2],
            start: 0,
            accepting: vec![0, 1, 2],
            transitions: vec![
                Transition {
                    from_state: 0,
                    event: "call(tool1,hash1)".to_string(),
                    to_state: 1,
                },
                Transition {
                    from_state: 1,
                    event: "log(hash2)".to_string(),
                    to_state: 2,
                },
                Transition {
                    from_state: 2,
                    event: "emit(plan1)".to_string(),
                    to_state: 0,
                },
            ],
            rate_limits: vec![
                RateLimit {
                    tool: "tool1".to_string(),
                    window_ms: 1000,
                    bound: 10,
                },
                RateLimit {
                    tool: "egress".to_string(),
                    window_ms: 5000,
                    bound: 1024,
                },
            ],
        };

        let interpreter = DFAInterpreter::from_table(table);
        assert_eq!(interpreter.current_state(), 0);
        assert!(interpreter.is_accepting());
    }

    #[test]
    fn test_dfa_transitions() {
        let table = DFATable {
            states: vec![0, 1, 2],
            start: 0,
            accepting: vec![0, 1, 2],
            transitions: vec![
                Transition {
                    from_state: 0,
                    event: "call(tool1,hash1)".to_string(),
                    to_state: 1,
                },
                Transition {
                    from_state: 1,
                    event: "log(hash2)".to_string(),
                    to_state: 2,
                },
            ],
            rate_limits: vec![],
        };

        let mut interpreter = DFAInterpreter::from_table(table);

        // Process first event
        let result = interpreter.process_event("call(tool1,hash1)", 1000);
        assert!(result.is_ok());
        assert_eq!(interpreter.current_state(), 1);
        assert!(interpreter.is_accepting());

        // Process second event
        let result = interpreter.process_event("log(hash2)", 2000);
        assert!(result.is_ok());
        assert_eq!(interpreter.current_state(), 2);
        assert!(interpreter.is_accepting());
    }

    #[test]
    fn test_rate_limiting_window() {
        let table = DFATable {
            states: vec![0, 1],
            start: 0,
            accepting: vec![0, 1],
            // All three events have legal edges. Only the time window
            // determines whether the final transition is taken.
            transitions: vec![
                Transition {
                    from_state: 0,
                    event: "call(tool1,hash1)".to_string(),
                    to_state: 1,
                },
                Transition {
                    from_state: 1,
                    event: "call(tool1,hash2)".to_string(),
                    to_state: 1,
                },
                Transition {
                    from_state: 1,
                    event: "call(tool1,hash3)".to_string(),
                    to_state: 0,
                },
            ],
            rate_limits: vec![RateLimit {
                tool: "tool1".to_string(),
                window_ms: 1000,
                bound: 2,
            }],
        };

        let mut interpreter = DFAInterpreter::from_table(table);

        // First call should succeed
        let result = interpreter.process_event("call(tool1,hash1)", 1000);
        assert!(result.is_ok());

        // Second call should succeed
        let result = interpreter.process_event("call(tool1,hash2)", 1500);
        assert!(result.is_ok());

        // Third call should fail (rate limit exceeded)
        let result = interpreter.process_event("call(tool1,hash3)", 2000);
        assert!(result.is_err());
        assert_eq!(result.unwrap_err(), "Rate limit exceeded");
        assert_eq!(interpreter.current_state(), 1);
        assert!(interpreter.process_event("call(tool1,hash3)", 2001).is_ok());
        assert_eq!(interpreter.current_state(), 0);
    }

    #[test]
    fn test_dfa_validation() {
        let invalid_table = DFATable {
            states: vec![0, 1],
            start: 2, // Invalid start state
            accepting: vec![0, 1],
            transitions: vec![],
            rate_limits: vec![],
        };

        let interpreter = DFAInterpreter::from_table(invalid_table);
        let validation = interpreter.validate();
        assert!(validation.is_err());
        assert_eq!(validation.unwrap_err(), "Start state not in states list");
    }
}
