# Separate-process effect experiment

The coordinator commits a reservation in one SQLite database before issuing a
domain-separated authenticated grant to a subprocess actuator. The actuator
commits one immutable debit record in a different SQLite database, keyed by
tenant and operation, with a digest over all inputs. It acknowledges committed
state with a separately keyed receipt. A lost response leaves a pending
reservation, which continues to consume budget. Repeating the identical grant
reconciles the outcome; a conflicting operation cannot change its effect.
The test oracle reads both databases independently. No cross-database atomic
commit is claimed.

This reference assumes a trusted coordinator, actuator and filesystem, durable
SQLite transactions and an actuator that honors idempotency. It does not
establish OS privilege separation, independent public-key issuance, remote
actuator trust, actual classifier correctness, power-loss durability or
external exactly-once behavior for a non-idempotent tool. Test fault injection
drops a response after an actual commit; it is not a real network outage.
Pending operations cannot be automatically canceled. The implementation is
not integrated into either production broker, and #502 stays open.

The two symmetric keys must be unique to one coordinator/actuator deployment and its durable stores. The trusted coordinator holds both keys in this experiment; receipt authentication is not independent nonrepudiation. There is no grant expiry, key rotation, cancellation or disaster-recovery protocol. The test subprocess is trusted and inherits the same OS user; its output is not an adversarial streaming interface.
