# AVA-A0 Mission 2 — Minimal Claim Graph

- Tool: `AVA-A0-M2-CLAIM-GRAPH-RUST-V0.1.0`
- Standard: `RUST-FIRST-DEVELOPMENT-V1`
- Owner: Desk #534 — Ariadne 001 — Verified Research-to-Silicon Pipeline
- Paper: `IACR-ePrint-2026-1469`
- Repository: `qoosmo/mlp`
- Frozen commit: `3f391f86da7cfef10890b8d7922d234f693d9a0a`
- Historical modern-Clippy cleanliness: **NONBLOCKING COMPATIBILITY DEBT**
- Derived source `cargo check --locked`: **PASS**
- Derived source `cargo test --locked`: **PASS**

## A0 theorem boundary

Paper-level statement:

`TreeEval(Tree(f), r) = f(r)`

Minimal executable/formal statement for this slice:

`eval_circuit(coeffs, r) = eval_naive(coeffs, r)`

The formal contract should **not require an explicit heap/tree datatype yet**. For A0, the paper tree evaluation is represented by the repeated pair-fold semantics implemented by `eval_circuit`. An explicit tree object can be added later only if another claim needs it.

## Critical index convention

- `coeffs[j] = α_j`.
- Bit `0` of `j` is the exponent of `x₁` and corresponds to `r[0]`.
- Bit `1` corresponds to `x₂` / `r[1]`, etc.
- Therefore splitting `j = 2t + b` isolates the `x₁` exponent `b`.
- The first fold is exactly `α_{2t} + r[0]·α_{2t+1}`.

## Proof spine

```text
D0 Field
 ↓
D1 coefficient vector |α|=2^n
 ↓
D2 bit-index monomial encoding ──→ L1 j=2t+b split
 ↓                                  ↓
D3 direct EvalCanonical ─────────→ L2 one-fold preservation ←── D4 Fold
                                      ↓
                                  T1 repeated-fold correctness
                                      ↓
                 R1 eval_naive ───→ T2 ←─── R2 eval_circuit
                                      ↑
                                E1 TESTED only
```

## Claim nodes

| ID | Kind | Statement | Source | Status |
|---|---|---|---|---|
| `D0` | `DEFINITION` | F is a field. | Paper ambient algebra + Rust ark_ff::Field bound | **ASSUMED** |
| `D1` | `DEFINITION` | A canonical n-variable polynomial is represented by coeffs α[0..2^n), with coeff vector length a positive power of two. | Rust src/poly/canonical.rs::CanonicalPoly::new | **SOURCE_IDENTIFIED** |
| `D2` | `DEFINITION` | Coefficient index j encodes monomial m_j by bits: bit k of j is the exponent of x_{k+1}. | Paper canonical basis; Rust eval_naive bit test ((j >> k) & 1) | **SOURCE_IDENTIFIED** |
| `D3` | `DEFINITION` | EvalCanonical(α,r) = Σ_j α_j · ∏_{k: bit_k(j)=1} r_k. | Rust CanonicalPoly::eval_naive + paper polynomial semantics | **SOURCE_IDENTIFIED** |
| `D4` | `DEFINITION` | For even-length v, Fold(a,v)[t] = v[2t] + a·v[2t+1]. | Paper §3.3/§3.4 recurrence; Rust CanonicalPoly::eval_circuit | **SOURCE_IDENTIFIED** |
| `L1` | `LEMMA` | Index split: every j in [0,2^n) is uniquely j=2t+b with b∈{0,1}; bit 0 is b and bits k+1 of j are bits k of t. | Integer/bit decomposition required by D2 and D4 | **TO_PROVE** |
| `L2` | `LEMMA` | One-fold preservation: EvalCanonical_n(v,[a]++r_tail) = EvalCanonical_{n-1}(Fold(a,v),r_tail). | Derived from D2,D3,D4 by L1; mathematical core of A0 | **TO_PROVE** |
| `D5` | `DEFINITION` | RepeatedFold(α,r) applies Fold(r_0), then Fold(r_1), …, Fold(r_{n-1}); after each fold the vector length halves. | Rust eval_circuit loop; paper bottom-up evaluation | **SOURCE_IDENTIFIED** |
| `L3` | `LEMMA` | Length invariant: starting from |α|=2^n, after k repeated folds the buffer length is 2^(n-k), so the final buffer has length 1. | D1,D4,D5 | **TO_PROVE** |
| `T1` | `THEOREM` | Evaluation correctness: RepeatedFold(α,r)[0] = EvalCanonical(α,r). | Induction on n using L2 and L3; paper tree-evaluation claim | **TO_PROVE** |
| `R1` | `RUST_MAPPING` | CanonicalPoly::eval_naive implements EvalCanonical. | Frozen Rust commit src/poly/canonical.rs | **IDENTIFIED_NOT_PROVED** |
| `R2` | `RUST_MAPPING` | CanonicalPoly::eval_circuit implements RepeatedFold and returns its unique final element. | Frozen Rust commit src/poly/canonical.rs | **IDENTIFIED_NOT_PROVED** |
| `T2` | `CORRESPONDENCE_TARGET` | For valid CanonicalPoly and r of matching length: eval_circuit(r) = eval_naive(r). | T1 + R1 + R2 | **UNVERIFIED** |
| `E1` | `TEST_EVIDENCE` | Repository tests compare eval_naive and eval_circuit on Boolean and non-Boolean points for small n. | Frozen Rust commit src/poly/canonical.rs tests | **TESTED** |
| `Q1` | `OPEN_CONTRACT_QUESTION` | Formal contract must freeze variable order: coefficient bit 0 ↔ x₁ ↔ r[0], then bit 1 ↔ x₂ ↔ r[1], etc. | Paper/Rust notation alignment requirement | **HUMAN_REVIEW_REQUIRED** |

## Dependency edges

| From | To | Relation |
|---|---|---|
| `D0` | `D3` | `algebraic_carrier` |
| `D1` | `D2` | `representation_supports` |
| `D2` | `D3` | `defines_monomial_indexing` |
| `D2` | `L1` | `requires_bit_split` |
| `D3` | `L2` | `semantic_side` |
| `D4` | `L2` | `fold_side` |
| `L1` | `L2` | `index_rewrite` |
| `D1` | `L3` | `initial_length` |
| `D4` | `L3` | `halves_length` |
| `D5` | `L3` | `iteration` |
| `L2` | `T1` | `induction_step` |
| `L3` | `T1` | `termination_shape` |
| `D3` | `R1` | `semantic_mapping` |
| `D5` | `R2` | `algorithm_mapping` |
| `T1` | `T2` | `mathematical_correctness` |
| `R1` | `T2` | `reference_implementation_mapping` |
| `R2` | `T2` | `optimized_implementation_mapping` |
| `E1` | `T2` | `nonproof_regression_evidence` |
| `Q1` | `D2` | `must_freeze_before_contract` |
| `Q1` | `D5` | `must_freeze_before_contract` |

## Mission-3 contract obligations

Mission 3 must freeze only the definitions needed for `D0–D5`, the exact variable/index convention `Q1`, and theorem statements for `L1–L3`, `T1`, and `T2`. Proof tactics belong outside `Trusted/`. Repository tests remain `TESTED`; they must never be upgraded to `PROVED`.
