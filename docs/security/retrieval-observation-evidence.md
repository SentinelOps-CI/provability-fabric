# Disposable retrieval HTTP observation evidence

The PostgreSQL isolation campaign executes real loopback HTTP requests against
the seeded disposable pgvector instance. Four retained cases capture decoded
responses, sanitized requests and SHA-256 commitments to the test bearer
credentials: tenant A public, tenant B public, private denied, and tenant A
repeat before fixture mutation. No bearer token or private key is retained.

The observer signs the evidence trace using a separate temporary Ed25519 key.
The gateway receipt key is independent of that observer key and the JWT issuer.
The archive contains a bundle and separately selected verifier policy and receipt
public key. The verifier checks the signed trace reference, internal trace
digest, expected fixture outcomes, exact receipt commitments and receipt
signatures. A repeated request checks equality of the signed result commitment,
not timestamps or receipt IDs. Corruption and repacking controls run against
temporary copies. This is not KIT execution replay.

To verify the retained archive from the corresponding checkout:

```bash
(cd core/cli/pf && go build -o /tmp/pf-observation .)
python3 scripts/retrieval_observation_evidence.py /path/to/archive /tmp/pf-observation \
  --trust-dir /independently/selected/verifier
(cd /path/to/archive && sha256sum -c SHA256SUMS)
```

Trust the observer key, expected run/digest and receipt public key only if
obtained through an independently authenticated channel. Merely downloading the
archive is not independent trust provisioning. The CLI requires explicit
selection of a trust directory; the archived verifier directory is a copy of
the disposable campaign inputs, not a public trust anchor. The test observer is trusted to
capture truthful HTTP observations; denied status is an observer assertion,
not a gateway-signed denial. Credential hashes do not prove issuance or token
validity to an offline verifier. The test uses synthetic data only; it does
not prove complete mediation, absence of unobserved side effects, production
issuer governance, ledger persistence, or full execution replay.

## Bounded formal correspondence

The semantic checker also invokes the finite status/document-set/receipt
projection in `scripts/retrieval_observation_contract.py`. The Lean reference
in `core/lean-libs/Runtime/RetrievalObservation.lean` states exact authorized
and forbidden observation properties and repeated document-set equality.
CI enumerates 450 rows (five case indices, five status codes, nine masks,
two receipt flags) and compares every row with the Python predicate. The
reference is not a proof of the receipt cryptography, the parser, issuer,
full runtime, or equivalence beyond that finite correspondence domain.
