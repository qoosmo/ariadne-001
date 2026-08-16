import Ariadne.PilotA.Trusted.EvaluationContract

namespace Ariadne.PilotA.Proofs

theorem index_split_exists (j : Nat) :
    ∃ t b : Nat, b < 2 ∧ j = 2 * t + b := by
  refine ⟨j / 2, j % 2, Nat.mod_lt _ (Nat.succ_pos 1), ?_⟩
  exact (Nat.div_add_mod j 2).symm

theorem index_split_unique
    (j t b t' b' : Nat)
    (hb : b < 2)
    (hb' : b' < 2)
    (h : j = 2 * t + b)
    (h' : j = 2 * t' + b') :
    t = t' ∧ b = b' := by
  have hb_from_j : j % 2 = b := by
    rw [h, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb]
  have hb'_from_j : j % 2 = b' := by
    rw [h', Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb']
  have hbb : b = b' := hb_from_j.symm.trans hb'_from_j
  have hsum : 2 * t + b = 2 * t' + b := by
    calc
      2 * t + b = j := h.symm
      _ = 2 * t' + b' := h'
      _ = 2 * t' + b := by rw [← hbb]
  have hmul : 2 * t = 2 * t' := Nat.add_right_cancel hsum
  have htt : t = t' := Nat.mul_left_cancel (Nat.succ_pos 1) hmul
  exact ⟨htt, hbb⟩

end Ariadne.PilotA.Proofs
