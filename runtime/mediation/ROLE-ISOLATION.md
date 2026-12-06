# Disposable Linux role isolation experiment

The reference actuator listens on a local Unix socket and checks the
kernel-reported peer UID before reading a bounded framed request. The native
test creates two distinct unprivileged numeric Linux UIDs with empty
supplementary group lists. Root provisions keys and stores in separate
mode-0700 directories and runs each role under its own UID. The source copy
is root-owned and read-only to both roles. A third UID attempts to submit an
otherwise valid signed grant and must be rejected. The independent root
observer reads both durable stores and verifies the actuator signature.
The privileged fixture is intended only for disposable hosted Linux CI.

This qualifies a narrow DAC/peer-credential boundary under a trusted kernel,
root, fixture, coordinator and actuator. It does not qualify a production
network service, arbitrary effect adapters, OS exploit resistance, sandboxing
against all syscall or resource attacks, remote identity, key rotation,
physical rollback or crash durability. The listener is serial and has no
production lifecycle or availability contract. Root and same-UID processes
remain trusted; the test does not imply general workload bypass prevention.
No actual legacy runtime attack execution or production deployment is claimed.
