import Ariadne.PilotA.Proofs.RustTruncatePairFoldBridge

namespace Ariadne.PilotA.Proofs

open Ariadne.PilotA.Trusted

universe u

/--
Arithmetic model of the frozen Rust expression `((j >> k) & 1) == 1`.
The source-to-model step relies on standard Rust `usize` shift/bit-and semantics.
-/
def rustBitArithmeticModel (j k : Nat) : Bool :=
  decide (j / 2 ^ k % 2 = 1)

theorem rust_bit_arithmetic_model_eq_variableBit
    (j k : Nat) :
    rustBitArithmeticModel j k = variableBit j k := by
  unfold rustBitArithmeticModel variableBit
  exact (Nat.testBit_eq_decide_div_mod_eq (x := j) (i := k)).symm

/--
The frozen Rust zero-coefficient fast path is algebraically semantics-preserving,
provided `is_zero()` agrees with equality to field zero.
-/
theorem rust_zero_skip_sound
    {F : Type u} [Field F]
    (acc alpha monomial : F)
    (hzero : alpha = 0) :
    acc = acc + alpha * monomial := by
  rw [hzero, zero_mul, add_zero]

/--
Proof-level model of the frozen Rust outer circuit loop after one M5E-certified
operational layer is identified with `pairFold`.
-/
def rustCircuitRoundsModel
    {F : Type u} [Field F] : List F → List F → List F
  | coeffs, [] => coeffs
  | coeffs, a :: rs => rustCircuitRoundsModel (pairFold a coeffs) rs

theorem rustCircuitRoundsModel_eq_repeatedFold
    {F : Type u} [Field F] :
    ∀ (coeffs r : List F),
      rustCircuitRoundsModel coeffs r = repeatedFold coeffs r := by
  intro coeffs r
  induction r generalizing coeffs with
  | nil =>
      rfl
  | cons a tail ih =>
      change
        rustCircuitRoundsModel (pairFold a coeffs) tail =
          repeatedFold (pairFold a coeffs) tail
      exact ih (pairFold a coeffs)

def rustCircuitEvalModel
    {F : Type u} [Field F]
    (coeffs r : List F) : F :=
  (rustCircuitRoundsModel coeffs r).getD 0 0

theorem rustCircuitEvalModel_eq_circuitEval
    {F : Type u} [Field F]
    (coeffs r : List F) :
    rustCircuitEvalModel coeffs r = circuitEval coeffs r := by
  unfold rustCircuitEvalModel circuitEval
  rw [rustCircuitRoundsModel_eq_repeatedFold]

theorem rustCircuitEvalModel_correct
    {F : Type u} [Field F]
    (coeffs r : List F)
    (hvalid : validInput coeffs r) :
    rustCircuitEvalModel coeffs r = evalCanonical coeffs r := by
  rw [rustCircuitEvalModel_eq_circuitEval]
  exact evaluation_correctness coeffs r hvalid

/--
The source-level naive model is the canonical coefficient-bit evaluation.
M5F separately proves the frozen Rust bit test matches `variableBit` and
the zero-skip branch is semantics-preserving.
-/
def rustEvalNaiveModel
    {F : Type u} [Field F]
    (coeffs r : List F) : F :=
  evalCanonical coeffs r

theorem rustEvalNaiveModel_eq_evalCanonical
    {F : Type u} [Field F]
    (coeffs r : List F) :
    rustEvalNaiveModel coeffs r = evalCanonical coeffs r := by
  rfl

theorem rust_source_models_agree
    {F : Type u} [Field F]
    (coeffs r : List F)
    (hvalid : validInput coeffs r) :
    rustCircuitEvalModel coeffs r = rustEvalNaiveModel coeffs r := by
  rw [rustEvalNaiveModel_eq_evalCanonical]
  exact rustCircuitEvalModel_correct coeffs r hvalid

end Ariadne.PilotA.Proofs
