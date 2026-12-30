# ActionDSL Extension and Sidecar Integration Implementation

## Overview

This document summarizes the implementation of Items 3 and 4 from the sprint planning:

- **Item 3**: ActionDSL Extension (read/write operations + ABAC primitives)
- **Item 4**: Sidecar Integration (permitD enforcement hooks + witness validation)

## Item 3: ActionDSL Extension

### Extended Action Types

The ActionDSL has been extended to support comprehensive action types:

```lean
inductive ExtendedAction where
  | Call (tool : String) (args : List String)
  | Read (doc : String) (path : List String)
  | Write (doc : String) (path : List String)
  | Log (message : String)
  | Declassify (from_label : String) (to_label : String)
  | Emit (event : String) (data : String)
```

### ABAC (Attribute-Based Access Control) Primitives

New ABAC primitives have been added to support fine-grained access control:

```lean
inductive ABACExpr where
  | Attr (key : String) (value : String)           -- User attributes
  | Session (key : String) (value : String)        -- Session data
  | EpochIn (start : Nat) (end : Nat)              -- Epoch validation
  | Scope (tenant : String)                         -- Tenant scope
  | And (left : ABACExpr) (right : ABACExpr)       -- Logical AND
  | Or (left : ABACExpr) (right : ABACExpr)        -- Logical OR
  | Not (expr : ABACExpr)                          -- Logical NOT
  | True                                            -- Always true
  | False                                           -- Always false
```

### DSL Rules and Policies

The DSL now supports comprehensive rule definitions:

```lean
inductive DSLRule where
  | Allow (role : String) (action : ExtendedAction) (guard : ABACExpr)
  | Forbid (role : String) (action : ExtendedAction) (guard : ABACExpr)
  | RateLimit (key : String) (window_ms : Nat) (max_operations : Nat)
  | Budget (max_cost : Float) (currency : String)
```

### DFA Generation

The extended ActionDSL can be compiled to Deterministic Finite Automata (DFAs):

```lean
structure ProductDFA where
  states : List DFAState
  transitions : List DFATransition
  rate_limiters : List RateLimiter
  initial_state : Nat
  metadata : List (String × String)
```

### Example Policy

A comprehensive example policy demonstrates the new capabilities:

```json
{
  "capabilities": [
    {
      "capability_id": "document-read",
      "type": "read",
      "resource": {
        "doc_id": "user-profiles",
        "path": ["personal", "email"]
      },
      "conditions": {
        "abac": {
          "allow": {
            "role": "reader",
            "action": "read",
            "guard": {
              "type": "and",
              "left": {"type": "scope", "tenant": "tenant-a"},
              "right": {"type": "session", "key": "auth_level", "value": "verified"}
            }
          }
        }
      }
    }
  ]
}
```

## Item 4: Sidecar Integration

### Policy adapter

The Rust `PolicyAdapter` evaluates runtime events using a role evaluator
implemented in Rust. The `LeanInterface` name refers to the policy model.
The adapter does not invoke compiled Lean code.

Revocation is checked first. When `epoch_validation` is enabled, the context
epoch must equal the current permission snapshot. Both stale and future
epochs are rejected before the enforcement mode is consulted. Enabling
`witness_validation` or `high_assurance_mode` makes document reads and writes
depend on field evidence. The current context supplies a session ID and
attributes. It does not carry a trusted path witness or label derivation.
The adapter reports both checks as unavailable for these requests.

### Enforcement modes

Enforce and Monitor require both the permission decision and the applicable
evidence checks. Shadow only permits a failed decision when the runtime
explicitly enables shadow operation. Revocations still reject requests. Epoch mismatches
also reject requests when epoch validation is enabled. Consumers must read `allowed` for the final outcome.
`permit_decision` records the underlying decision before mode handling.

### Policy evaluation

The following pseudocode describes the decision after translating an event
to an action and context.

```rust
if revoked || (validate_epoch && context_epoch != current_epoch) {
    return false;
}
let needs_evidence = (validate_witness || high_assurance) && document_action;
let checks_ok = permit && !needs_evidence;
checks_ok || (shadow && shadow_enabled)
```

`tests/lean/AdapterPolicy.lean`
models these decisions with the role result, revocation status and environment
permission as inputs. It proves the acceptance criterion, rejection after
revocation, equality of checked epochs, and the condition for allowing a
document action with missing evidence. The proofs assume correct event
translation and an accurate snapshot.

## Testing

From the repository root, run the source proofs and the Rust regression cases.

```bash
make lean-offline
cargo test --locked -p sidecar-watcher --lib policy_adapter::tests::
cargo test --locked -p sidecar-watcher --test integration_tests --test declassify_engine
```

The tests cover matching, stale and future epochs, missing evidence for
reads and writes, and rejection of label-widening rules. A deployment that
accepts evidence-bearing requests still needs a trusted source of document
proofs and an integration check for that source.

## Next Steps

### Immediate Actions

1. **Build and Test**: Ensure all components compile and tests pass
2. **Integration Testing**: Test the complete pipeline from DSL to enforcement
3. **Performance Testing**: Measure DFA generation and enforcement overhead

### Future Enhancements

1. **Advanced ABAC**: Support for more complex attribute relationships
2. **Policy Optimization**: Efficient DFA generation for large policies
3. **Real-time Updates**: Dynamic policy updates without restart
4. **Advanced Witnessing**: Support for zero-knowledge proofs
