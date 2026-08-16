import Ariadne.PilotA.Proofs.RustOperationalPairFold

namespace Ariadne.PilotA.Proofs

open Ariadne.PilotA.Trusted

universe u

theorem pairFold_length_of_even_length
    {F : Type u} [Field F]
    (a : F) :
    ∀ (half : Nat) (coeffs : List F),
      coeffs.length = 2 * half →
      (pairFold a coeffs).length = half := by
  intro half
  induction half with
  | zero =>
      intro coeffs hlen
      cases coeffs with
      | nil =>
          rfl
      | cons x xs =>
          cases hlen
  | succ half ih =>
      intro coeffs hlen
      cases coeffs with
      | nil =>
          cases hlen
      | cons x xs =>
          cases xs with
          | nil =>
              cases hlen
          | cons y ys =>
              have hlen' : ys.length + 2 = 2 * half + 2 := by
                simpa [Nat.mul_succ] using hlen
              have hys : ys.length = 2 * half :=
                Nat.add_right_cancel hlen'
              simp [pairFold, ih ys hys]

theorem pairFold_getD_of_even_length
    {F : Type u} [Field F]
    (a : F) :
    ∀ (half : Nat) (coeffs : List F),
      coeffs.length = 2 * half →
      ∀ (t : Nat), t < half →
        (pairFold a coeffs).getD t 0 =
          coeffs.getD (2 * t) 0 +
            a * coeffs.getD (2 * t + 1) 0 := by
  intro half
  induction half with
  | zero =>
      intro coeffs hlen t ht
      exact False.elim (Nat.not_lt_zero t ht)
  | succ half ih =>
      intro coeffs hlen t ht
      cases coeffs with
      | nil =>
          cases hlen
      | cons x xs =>
          cases xs with
          | nil =>
              cases hlen
          | cons y ys =>
              have hlen' : ys.length + 2 = 2 * half + 2 := by
                simpa [Nat.mul_succ] using hlen
              have hys : ys.length = 2 * half :=
                Nat.add_right_cancel hlen'
              cases t with
              | zero =>
                  simp [pairFold]
              | succ t =>
                  have ht' : t < half :=
                    Nat.lt_of_succ_lt_succ ht
                  simpa [pairFold, Nat.mul_succ, Nat.add_assoc] using
                    ih ys hys t ht'

def rustTruncateMatchesPairFold
    {F : Type u} [Field F]
    (a : F) (coeffs : List F) (half : Nat) : Prop :=
  (pairFold a coeffs).length = half ∧
    ∀ t : Nat, t < half →
      rustPairLoop a half (fun j => coeffs.getD j 0) t =
        (pairFold a coeffs).getD t 0

theorem rust_truncate_pairFold_bridge
    {F : Type u} [Field F]
    (a : F) (coeffs : List F) (half : Nat)
    (hlen : coeffs.length = 2 * half) :
    rustTruncateMatchesPairFold a coeffs half := by
  constructor
  · exact pairFold_length_of_even_length a half coeffs hlen
  · intro t ht
    rw [rustPairLoop_getD_correspondence a coeffs half t ht]
    exact (pairFold_getD_of_even_length a half coeffs hlen t ht).symm

end Ariadne.PilotA.Proofs
