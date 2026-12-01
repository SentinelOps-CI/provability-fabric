# Tool execution evidence boundary

Both legacy broker implementations returned manufactured documents, search
results, email_sent or generic successful tool results. There is no actual
effect adapter behind those branches. A matching approved step now binds the
exact argument map and an explicit step index; a successful policy evaluation
returns authorization_only, effect_status=not_executed and success=false.
Non-enforcement mode returns authorization_not_evaluated and success=false.
No fabricated external results or successful execution metric is emitted.
Rate-limit regression tests check the authorization-only classification,
not execution. HTTP approval transport rejects redirects and non-success status.

This is containment, not a production mediator. Approval response authenticity,
plan lifetime, principal binding, receipt provenance, durable exactly-once
external effects, and concurrency between plan replacement and execution
remain unresolved. A future real adapter must consume a trusted, scoped,
immutable authorization and distinguish rejected, committed, and ambiguous
outcomes. No live email, search or retrieval was attempted.
