import Mathlib

namespace RP.Challenge

/-- Scalar step of the simultaneous-triangularization argument:
    unimodular diagonal entries of the two commuting operators. -/
def ScalarBound : Prop :=
  ∀ a d : ℂ, ‖a‖ = 1 → ‖d‖ = 1 → ‖a + d * a⁻¹‖ ≤ 2

/-- Cancellation of the positive eigenvector norm in operatorial extraction. -/
def EigenvalueCancellation : Prop :=
  ∀ x b t : ℝ, 0 < t → x * t ≤ 2 * b * t → x ≤ 2 * b

/-- Removal of the metric regularization parameter b > 1. -/
def LimitRemoval : Prop :=
  ∀ x : ℝ, (∀ b : ℝ, 1 < b → x ≤ 2 * b) → x ≤ 2

end RP.Challenge
