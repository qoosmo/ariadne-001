import Ariadne.PilotA.Trusted.EvaluationContract
import Ariadne.PilotA.Proofs.IndexSplit
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Nat.Range

namespace Ariadne.PilotA.Proofs

open Ariadne.PilotA.Trusted

universe u

private def monomialStep {F : Type u} [Field F]
    (r : List F) (j : Nat) (acc : F) (k : Nat) : F :=
  if variableBit j k then acc * r.getD k 0 else acc

private theorem foldl_map_local
    {α β γ : Type*} (f : α → β → α) (g : γ → β) :
    ∀ (xs : List γ) (z : α),
      (xs.map g).foldl f z = xs.foldl (fun acc x => f acc (g x)) z
  | [], _ => rfl
  | x :: xs, z => by
      simpa using foldl_map_local f g xs (f z (g x))

private theorem foldl_append_local
    {α β : Type*} (f : α → β → α) :
    ∀ (xs ys : List β) (z : α),
      (xs ++ ys).foldl f z = ys.foldl f (xs.foldl f z)
  | [], _, _ => rfl
  | x :: xs, ys, z => by
      simpa using foldl_append_local f xs ys (f z x)

private theorem fold_monomialStep_scale
    {F : Type u} [Field F]
    (r : List F) (j : Nat) (ks : List Nat) (z : F) :
    ks.foldl (monomialStep r j) z =
      z * ks.foldl (monomialStep r j) 1 := by
  induction ks generalizing z with
  | nil =>
      simp
  | cons k ks ih =>
      cases hbit : variableBit j k with
      | false =>
          rw [List.foldl_cons, List.foldl_cons]
          simp only [monomialStep, hbit, Bool.false_eq_true, ↓reduceIte]
          exact ih z
      | true =>
          rw [List.foldl_cons, List.foldl_cons]
          simp only [monomialStep, hbit, ↓reduceIte]
          rw [ih (z * r.getD k 0), ih (1 * r.getD k 0)]
          simp only [one_mul, mul_assoc]

private theorem variableBit_even_zero (t : Nat) :
    variableBit (2 * t) 0 = false := by
  simp [variableBit, Nat.testBit_zero]

private theorem variableBit_odd_zero (t : Nat) :
    variableBit (2 * t + 1) 0 = true := by
  simp [variableBit, Nat.testBit_zero]

private theorem variableBit_even_succ (t k : Nat) :
    variableBit (2 * t) (Nat.succ k) = variableBit t k := by
  simp [variableBit, Nat.testBit_succ]

private theorem odd_div_two (t : Nat) :
    (2 * t + 1) / 2 = t := by
  simpa [Nat.add_comm] using
    (Nat.add_mul_div_left 1 t (y := 2) (by decide : 0 < 2))

private theorem variableBit_odd_succ (t k : Nat) :
    variableBit (2 * t + 1) (Nat.succ k) = variableBit t k := by
  simp [variableBit, Nat.testBit_succ, odd_div_two]

private theorem range_succ_zero_cons_succ :
    ∀ n : Nat,
      List.range (n + 1) = 0 :: (List.range n).map Nat.succ
  | 0 => rfl
  | n + 1 => by
      have ih := range_succ_zero_cons_succ n
      calc
        List.range ((n + 1) + 1) =
            List.range (n + 1) ++ [n + 1] := by
              exact List.range_succ
        _ =
            (0 :: (List.range n).map Nat.succ) ++ [n + 1] := by
              rw [ih]
        _ =
            0 :: ((List.range n).map Nat.succ ++ [n + 1]) := rfl
        _ =
            0 :: (List.range n ++ [n]).map Nat.succ := by
              rw [List.map_append]
              rfl
        _ =
            0 :: (List.range (n + 1)).map Nat.succ := by
              rw [List.range_succ]

private theorem fold_monomialStep_even_shift
    {F : Type u} [Field F] (a : F) (tail : List F) (t : Nat) :
    ∀ (ks : List Nat) (z : F),
      ks.foldl
          (fun acc k =>
            monomialStep (a :: tail) (2 * t) acc (Nat.succ k))
          z =
        ks.foldl (monomialStep tail t) z
  | [], _ => rfl
  | k :: ks, z => by
      rw [List.foldl_cons, List.foldl_cons]
      have hstep :
          monomialStep (a :: tail) (2 * t) z (Nat.succ k) =
            monomialStep tail t z k := by
        simp [monomialStep, variableBit_even_succ]
      rw [hstep]
      exact fold_monomialStep_even_shift a tail t ks _

private theorem fold_monomialStep_odd_shift
    {F : Type u} [Field F] (a : F) (tail : List F) (t : Nat) :
    ∀ (ks : List Nat) (z : F),
      ks.foldl
          (fun acc k =>
            monomialStep (a :: tail) (2 * t + 1) acc (Nat.succ k))
          z =
        ks.foldl (monomialStep tail t) z
  | [], _ => rfl
  | k :: ks, z => by
      rw [List.foldl_cons, List.foldl_cons]
      have hstep :
          monomialStep (a :: tail) (2 * t + 1) z (Nat.succ k) =
            monomialStep tail t z k := by
        simp [monomialStep, variableBit_odd_succ]
      rw [hstep]
      exact fold_monomialStep_odd_shift a tail t ks _

private theorem monomialAt_even
    {F : Type u} [Field F] (a : F) (tail : List F) (t : Nat) :
    monomialAt (a :: tail) (2 * t) = monomialAt tail t := by
  change
    (List.range (a :: tail).length).foldl
        (monomialStep (a :: tail) (2 * t)) 1 =
      (List.range tail.length).foldl (monomialStep tail t) 1
  simp only [List.length_cons]
  rw [range_succ_zero_cons_succ]
  simp only [List.foldl_cons]
  rw [foldl_map_local]
  have h0 : monomialStep (a :: tail) (2 * t) 1 0 = 1 := by
    simp [monomialStep, variableBit_even_zero]
  rw [h0]
  exact
    fold_monomialStep_even_shift
      a tail t (List.range tail.length) 1

private theorem monomialAt_odd
    {F : Type u} [Field F] (a : F) (tail : List F) (t : Nat) :
    monomialAt (a :: tail) (2 * t + 1) =
      a * monomialAt tail t := by
  change
    (List.range (a :: tail).length).foldl
        (monomialStep (a :: tail) (2 * t + 1)) 1 =
      a * (List.range tail.length).foldl (monomialStep tail t) 1
  simp only [List.length_cons]
  rw [range_succ_zero_cons_succ]
  simp only [List.foldl_cons]
  rw [foldl_map_local]
  have h0 : monomialStep (a :: tail) (2 * t + 1) 1 0 = a := by
    simp [monomialStep, variableBit_odd_zero]
  rw [h0]
  calc
    (List.range tail.length).foldl
        (fun acc k =>
          monomialStep (a :: tail) (2 * t + 1) acc (Nat.succ k))
        a =
      (List.range tail.length).foldl (monomialStep tail t) a := by
        exact
          fold_monomialStep_odd_shift
            a tail t (List.range tail.length) a
    _ =
      a * (List.range tail.length).foldl (monomialStep tail t) 1 := by
        exact fold_monomialStep_scale tail t (List.range tail.length) a

private theorem pairFold_length_half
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
      rw [pairFold_length_half a xs]
      simpa [Nat.add_assoc] using
        (Nat.add_mul_div_left xs.length 1 (y := 2) (by decide : 0 < 2)).symm

private theorem pairFold_getD_of_lt
    {F : Type u} [Field F] (a : F) :
    ∀ (coeffs : List F) (n : Nat),
      n < (pairFold a coeffs).length →
      (pairFold a coeffs).getD n 0 =
        coeffs.getD (2 * n) 0 + a * coeffs.getD (2 * n + 1) 0
  | [], n, h => by
      simp [pairFold] at h
  | [x], n, h => by
      simp [pairFold] at h
  | x :: y :: xs, 0, h => by
      simp [pairFold]
  | x :: y :: xs, n + 1, h => by
      have ht : n < (pairFold a xs).length := by
        simpa [pairFold] using h
      have ih := pairFold_getD_of_lt a xs n ht
      simpa [pairFold, Nat.mul_succ, Nat.add_assoc] using ih

private def evalPrefix
    {F : Type u} [Field F] (coeffs r : List F) (n : Nat) : F :=
  (List.range n).foldl
    (fun acc j => acc + coeffs.getD j 0 * monomialAt r j)
    0

private theorem evalPrefix_succ
    {F : Type u} [Field F]
    (coeffs r : List F) (n : Nat) :
    evalPrefix coeffs r (n + 1) =
      evalPrefix coeffs r n + coeffs.getD n 0 * monomialAt r n := by
  unfold evalPrefix
  rw [List.range_succ, foldl_append_local]
  rfl

private theorem evalPrefix_pair
    {F : Type u} [Field F]
    (a : F) (tail coeffs : List F) :
    ∀ (n : Nat),
      n ≤ (pairFold a coeffs).length →
      evalPrefix coeffs (a :: tail) (2 * n) =
        evalPrefix (pairFold a coeffs) tail n
  | 0, _ => by
      simp [evalPrefix]
  | n + 1, h => by
      have hprev : n ≤ (pairFold a coeffs).length :=
        Nat.le_trans (Nat.le_succ n) h
      have hlt : n < (pairFold a coeffs).length :=
        Nat.lt_of_succ_le h
      have ih := evalPrefix_pair a tail coeffs n hprev
      have hget := pairFold_getD_of_lt a coeffs n hlt
      have hmul :
          coeffs.getD (2 * n + 1) 0 *
              (a * monomialAt tail n) =
            (a * coeffs.getD (2 * n + 1) 0) *
              monomialAt tail n := by
        calc
          coeffs.getD (2 * n + 1) 0 *
                (a * monomialAt tail n) =
              (coeffs.getD (2 * n + 1) 0 * a) *
                monomialAt tail n := by
                  rw [mul_assoc]
          _ =
              (a * coeffs.getD (2 * n + 1) 0) *
                monomialAt tail n := by
                  rw [mul_comm (coeffs.getD (2 * n + 1) 0) a]
      calc
        evalPrefix coeffs (a :: tail) (2 * (n + 1)) =
            evalPrefix coeffs (a :: tail) (2 * n + 1) +
              coeffs.getD (2 * n + 1) 0 *
                monomialAt (a :: tail) (2 * n + 1) := by
                  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by
                    simp [Nat.mul_succ, Nat.add_assoc]]
                  exact evalPrefix_succ coeffs (a :: tail) (2 * n + 1)
        _ =
            (evalPrefix coeffs (a :: tail) (2 * n) +
              coeffs.getD (2 * n) 0 *
                monomialAt (a :: tail) (2 * n)) +
              coeffs.getD (2 * n + 1) 0 *
                monomialAt (a :: tail) (2 * n + 1) := by
                  rw [evalPrefix_succ]
        _ =
            (evalPrefix (pairFold a coeffs) tail n +
              coeffs.getD (2 * n) 0 * monomialAt tail n) +
              coeffs.getD (2 * n + 1) 0 *
                (a * monomialAt tail n) := by
                  rw [ih, monomialAt_even, monomialAt_odd]
        _ =
            (evalPrefix (pairFold a coeffs) tail n +
              coeffs.getD (2 * n) 0 * monomialAt tail n) +
              (a * coeffs.getD (2 * n + 1) 0) *
                monomialAt tail n := by
                  rw [hmul]
        _ =
            evalPrefix (pairFold a coeffs) tail n +
              (coeffs.getD (2 * n) 0 +
                a * coeffs.getD (2 * n + 1) 0) *
                monomialAt tail n := by
                  rw [add_assoc, add_mul]
        _ =
            evalPrefix (pairFold a coeffs) tail n +
              (pairFold a coeffs).getD n 0 *
                monomialAt tail n := by
                  rw [hget]
        _ =
            evalPrefix (pairFold a coeffs) tail (n + 1) := by
                  symm
                  exact evalPrefix_succ (pairFold a coeffs) tail n

theorem one_fold_preservation
    {F : Type u} [Field F] :
    oneFoldPreservationStatement (F := F) := by
  unfold oneFoldPreservationStatement
  intro a tail coeffs hlen
  change
    evalPrefix coeffs (a :: tail) coeffs.length =
      evalPrefix (pairFold a coeffs) tail (pairFold a coeffs).length
  have hcoeff :
      coeffs.length = 2 * (2 ^ tail.length) := by
    simpa [Nat.pow_succ'] using hlen
  have hpair :
      (pairFold a coeffs).length = 2 ^ tail.length := by
    rw [pairFold_length_half, hlen, Nat.pow_succ']
    exact Nat.mul_div_cancel_left (2 ^ tail.length) (by decide : 0 < 2)
  rw [hcoeff, hpair]
  exact
    evalPrefix_pair a tail coeffs (2 ^ tail.length)
      (by
        rw [hpair]
        exact Nat.le_refl _)

end Ariadne.PilotA.Proofs
