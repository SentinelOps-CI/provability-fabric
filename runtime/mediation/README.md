# Reference mediation experiment

The executable reference mediates one local integer debit effect. An operator
provisions tenant/subject/token-digest bindings and account constraints.
Authorization, replay identity, budget, spam and assumption comparisons precede
the effect. A SQLite transaction commits the journal row, account mutation and
effect row together, or rolls all of them back. Independent test connections
observe actual committed state. The only external input is a typed request;
the caller cannot select an arbitrary command or ledger endpoint.

This is a bounded constructive experiment for #502, not a deployed PF service.
It uses asserted spam and assumption fields, not independently verified
classifiers or attestations. Static in-process credentials are not production
identity brokerage. SQLite is a single local trust domain; it does not prove
atomicity across an external actuator and the platform ledger. The test
injected SQL rollback is not a power-loss durability campaign. No runtime
attack prompt is executed, no red-team gate is unblocked. A real production
adapter must isolate the effect capability, authenticate all requests,
derive rather than trust the relevant observations, and resolve ambiguous
external commits using a durable protocol and independent evidence.
