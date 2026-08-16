# AVA-A0 Agent Handoff — Mission 3 Frozen Formal Contract

Canonical owner: Desk #534 — Ariadne 001 — Verified Research-to-Silicon Pipeline
Algorithm: AVA v0.1
Standard: RUST-FIRST-DEVELOPMENT-V1
Paper: IACR-ePrint-2026-1469
Frozen Rust lineage: qoosmo/mlp@3f391f86da7cfef10890b8d7922d234f693d9a0a

## Objective

Draft the smallest Lean trusted contract needed to prove:

`eval_circuit(coeffs,r) = eval_naive(coeffs,r)`

and thereby realize the A0 paper-level claim:

`TreeEval(Tree(f),r)=f(r)`.

## Proposed trusted files

```text
Ariadne/PilotA/Trusted/
Field.lean
CanonicalPolynomial.lean
Fold.lean
EvaluationContract.lean
```

## Freeze requirements

1. Field parameter only; do not specialize the theorem to BN254.
2. Coefficient vector length exactly `2^n`.
3. Freeze bit order: bit 0 ↔ `x₁` ↔ `r[0]`.
4. Define direct canonical semantics from coefficient bits.
5. Define one pair fold `v[2t] + a*v[2t+1]`.
6. Define repeated folds in Rust order `r[0], r[1], …`.
7. State one-fold preservation lemma.
8. State final evaluation-correctness theorem.
9. State Rust-facing correspondence theorem names, but do not claim them PROVED yet.
10. No tactics in `Trusted/`; no `sorry`; no `admit`; no extra axioms.

## Human-review gate

Before hashing/freeze, confirm the variable/index convention explicitly. This is the only open contract question carried from Mission 2.

## Non-goals

- no Boolean-hypercube sum
- no Sumcheck rounds
- no explicit heap/tree datatype unless required by the proof
- no M31/RTL
- no cleanup of historical Clippy debt
