import Ariadne.PilotA.Proofs.PairFoldLength

namespace Ariadne.PilotA.Proofs

open Ariadne.PilotA.Trusted

universe u

theorem repeated_fold_length_invariant
    {F : Type u} [Field F] :
    lengthInvariantStatement (F := F) := by
  intro coeffs r hvalid
  induction r generalizing coeffs with
  | nil =>
      unfold validInput at hvalid
      simp only [List.length_nil, pow_zero] at hvalid
      simp [repeatedFold, hvalid]
  | cons a tail ih =>
      have hnext :
          validInput (pairFold a coeffs) tail :=
        pair_fold_preserves_valid_input a tail coeffs hvalid
      change (repeatedFold (pairFold a coeffs) tail).length = 1
      exact ih (pairFold a coeffs) hnext

end Ariadne.PilotA.Proofs
