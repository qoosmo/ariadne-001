import Ariadne.PilotA.Proofs.OneFold

namespace Ariadne.PilotA.Proofs

open Ariadne.PilotA.Trusted

universe u

private theorem pairFold_length_half_m4c
    {F : Type u} [Field F] (a : F) :
    ∀ coeffs : List F,
      (pairFold a coeffs).length = coeffs.length / 2
  | [] => by
      simp [pairFold]
  | [x] => by
      simp [pairFold]
  | x :: y :: xs => by
      rw [pairFold]
      simp only [List.length_cons]
      rw [pairFold_length_half_m4c a xs]
      simpa [Nat.add_assoc] using
        (Nat.add_mul_div_left xs.length 1 (y := 2) (by decide : 0 < 2)).symm

theorem pair_fold_length_transition
    {F : Type u} [Field F]
    (a : F) (tail coeffs : List F)
    (hlen : coeffs.length = 2 ^ (tail.length + 1)) :
    (pairFold a coeffs).length = 2 ^ tail.length := by
  rw [pairFold_length_half_m4c, hlen, Nat.pow_succ']
  exact Nat.mul_div_cancel_left (2 ^ tail.length) (by decide : 0 < 2)

theorem pair_fold_preserves_valid_input
    {F : Type u} [Field F]
    (a : F) (tail coeffs : List F)
    (hvalid : validInput coeffs (a :: tail)) :
    validInput (pairFold a coeffs) tail := by
  unfold validInput at hvalid ⊢
  simp only [List.length_cons] at hvalid
  exact pair_fold_length_transition a tail coeffs hvalid

end Ariadne.PilotA.Proofs
