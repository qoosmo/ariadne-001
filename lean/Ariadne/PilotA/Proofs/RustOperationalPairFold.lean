import Ariadne.PilotA.Proofs.RustInplaceSafety

namespace Ariadne.PilotA.Proofs

universe u

def rustPairWrite
    {F : Type u} [Field F]
    (a : F) (buf : Nat → F) (t : Nat) : Nat → F :=
  fun j =>
    if j = t then
      buf (2 * t) + a * buf (2 * t + 1)
    else
      buf j

def rustPairLoop
    {F : Type u} [Field F]
    (a : F) : Nat → (Nat → F) → (Nat → F)
  | 0, buf => buf
  | n + 1, buf => rustPairWrite a (rustPairLoop a n buf) n

theorem rust_self_le_left_read (n : Nat) :
    n ≤ 2 * n := by
  have htwo : 2 * n = n + n := by
    rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
  rw [htwo]
  exact Nat.le_add_right n n

theorem rust_self_le_right_read (n : Nat) :
    n ≤ 2 * n + 1 := by
  exact Nat.le_trans
    (rust_self_le_left_read n)
    (Nat.le_succ (2 * n))

theorem rustPairLoop_suffix
    {F : Type u} [Field F]
    (a : F) (buf : Nat → F) :
    ∀ n j : Nat, n ≤ j →
      rustPairLoop a n buf j = buf j := by
  intro n
  induction n with
  | zero =>
      intro j h
      rfl
  | succ n ih =>
      intro j h
      have hne : j ≠ n := by
        intro heq
        subst j
        exact (Nat.not_succ_le_self n) h
      change rustPairWrite a (rustPairLoop a n buf) n j = buf j
      rw [rustPairWrite]
      simp only [if_neg hne]
      exact ih j (Nat.le_trans (Nat.le_succ n) h)

theorem rustPairLoop_step_at
    {F : Type u} [Field F]
    (a : F) (buf : Nat → F) (n : Nat) :
    rustPairLoop a (n + 1) buf n =
      buf (2 * n) + a * buf (2 * n + 1) := by
  change rustPairWrite a (rustPairLoop a n buf) n n =
    buf (2 * n) + a * buf (2 * n + 1)
  rw [rustPairWrite]
  rw [if_pos rfl]
  rw [
    rustPairLoop_suffix a buf n (2 * n) (rust_self_le_left_read n),
    rustPairLoop_suffix a buf n (2 * n + 1) (rust_self_le_right_read n)
  ]

theorem rustPairLoop_step_other
    {F : Type u} [Field F]
    (a : F) (buf : Nat → F) (n t : Nat)
    (hne : t ≠ n) :
    rustPairLoop a (n + 1) buf t =
      rustPairLoop a n buf t := by
  change rustPairWrite a (rustPairLoop a n buf) n t =
    rustPairLoop a n buf t
  rw [rustPairWrite]
  simp only [if_neg hne]

theorem rustPairLoop_pair_value
    {F : Type u} [Field F]
    (a : F) (buf : Nat → F) :
    ∀ n t : Nat, t < n →
      rustPairLoop a n buf t =
        buf (2 * t) + a * buf (2 * t + 1) := by
  intro n
  induction n with
  | zero =>
      intro t h
      exact False.elim (Nat.not_lt_zero t h)
  | succ n ih =>
      intro t h
      by_cases htn : t = n
      · subst t
        exact rustPairLoop_step_at a buf n
      · rw [rustPairLoop_step_other a buf n t htn]
        exact ih t (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) htn)

theorem rustPairLoop_getD_correspondence
    {F : Type u} [Field F]
    (a : F) (coeffs : List F) (half t : Nat)
    (ht : t < half) :
    rustPairLoop a half (fun j => coeffs.getD j 0) t =
      coeffs.getD (2 * t) 0 +
        a * coeffs.getD (2 * t + 1) 0 := by
  exact rustPairLoop_pair_value
    a (fun j => coeffs.getD j 0) half t ht

end Ariadne.PilotA.Proofs
