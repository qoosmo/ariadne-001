import Ariadne.PilotA.Proofs.EvaluationCorrectness

namespace Ariadne.PilotA.Proofs

theorem rust_prior_write_before_left_read
    (i t : Nat) (h : i < t) :
    i < 2 * t := by
  have hsum : i < t + t :=
    Nat.lt_of_lt_of_le h (Nat.le_add_right t t)
  have htwo : 2 * t = t + t := by
    rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
  rw [htwo]
  exact hsum

theorem rust_prior_write_before_right_read
    (i t : Nat) (h : i < t) :
    i < 2 * t + 1 := by
  exact Nat.lt_trans
    (rust_prior_write_before_left_read i t h)
    (Nat.lt_succ_self (2 * t))

theorem rust_prior_write_disjoint_from_pair_reads
    (i t : Nat) (h : i < t) :
    i ≠ 2 * t ∧ i ≠ 2 * t + 1 := by
  exact ⟨
    Nat.ne_of_lt (rust_prior_write_before_left_read i t h),
    Nat.ne_of_lt (rust_prior_write_before_right_read i t h)
  ⟩

end Ariadne.PilotA.Proofs
