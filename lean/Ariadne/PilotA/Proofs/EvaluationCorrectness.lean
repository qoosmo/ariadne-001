import Ariadne.PilotA.Proofs.RepeatedFoldLength

namespace Ariadne.PilotA.Proofs

open Ariadne.PilotA.Trusted

universe u

private theorem evalCanonical_nil_vars_of_length_one
    {F : Type u} [Field F]
    (coeffs : List F)
    (hlen : coeffs.length = 1) :
    coeffs.getD 0 0 = evalCanonical coeffs [] := by
  cases coeffs with
  | nil =>
      cases hlen
  | cons x xs =>
      cases xs with
      | nil =>
          change x = 0 + x * 1
          rw [mul_one, zero_add]
      | cons y ys =>
          cases hlen

theorem evaluation_correctness
    {F : Type u} [Field F] :
    evaluationCorrectnessStatement (F := F) := by
  intro coeffs r hvalid
  induction r generalizing coeffs with
  | nil =>
      unfold circuitEval
      simp only [repeatedFold]
      unfold validInput at hvalid
      simp only [List.length_nil, pow_zero] at hvalid
      exact evalCanonical_nil_vars_of_length_one coeffs hvalid
  | cons a tail ih =>
      have hnext :
          validInput (pairFold a coeffs) tail :=
        pair_fold_preserves_valid_input a tail coeffs hvalid
      have hfold :
          evalCanonical coeffs (a :: tail) =
            evalCanonical (pairFold a coeffs) tail := by
        exact one_fold_preservation a tail coeffs hvalid
      unfold circuitEval
      change
        (repeatedFold (pairFold a coeffs) tail).getD 0 0 =
          evalCanonical coeffs (a :: tail)
      calc
        (repeatedFold (pairFold a coeffs) tail).getD 0 0 =
            evalCanonical (pairFold a coeffs) tail := by
              exact ih (pairFold a coeffs) hnext
        _ = evalCanonical coeffs (a :: tail) := hfold.symm

end Ariadne.PilotA.Proofs
