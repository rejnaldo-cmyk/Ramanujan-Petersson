import RP.Challenge

set_option warningAsError true

namespace RP.Solution

theorem scalarBound : RP.Challenge.ScalarBound := by
  intro a d ha hd
  calc
    ‖a + d * a⁻¹‖ ≤ ‖a‖ + ‖d * a⁻¹‖ := norm_add_le _ _
    _ = 2 := by
      rw [norm_mul, norm_inv, ha, hd]
      norm_num

theorem eigenvalueCancellation : RP.Challenge.EigenvalueCancellation := by
  intro x b t ht h
  by_contra! hx
  have hp := mul_pos (sub_pos.mpr hx) ht
  nlinarith only [hp, h]

theorem limitRemoval : RP.Challenge.LimitRemoval := by
  intro x h
  by_contra! hx
  have hb : 1 < (x + 2) / 4 := by linarith
  have hh := h ((x + 2) / 4) hb
  linarith

end RP.Solution
