import RP.OperatorChallenge
import RP.Solution

set_option warningAsError true

universe u

namespace RP.Solution

theorem gaugeEigenvalueBound : RP.Challenge.GaugeEigenvalueBound.{u} := by
  intro V _ _ A D b q l v hq hv he
  obtain ⟨hA, hInv, hD⟩ := hq
  have h : ‖l‖ * q.value v ≤ 2 * b * q.value v := by
    calc
      ‖l‖ * q.value v = q.value (l • v) := (q.smul_eq l v).symm
      _ = q.value (A v + D (A.symm v)) := congrArg q.value he.symm
      _ ≤ q.value (A v) + q.value (D (A.symm v)) :=
        q.add_le (A v) (D (A.symm v))
      _ = q.value (A v) + q.value (A.symm v) := by
        rw [hD (A.symm v)]
      _ ≤ b * q.value v + b * q.value v := add_le_add (hA v) (hInv v)
      _ = 2 * b * q.value v := by ring
  exact eigenvalueCancellation ‖l‖ b (q.value v) (q.positive v hv) h

theorem metricEigenvalueBound : RP.Challenge.MetricEigenvalueBound.{u} := by
  intro V _ _ A D l v hv he hmetric
  apply limitRemoval
  intro b hb
  obtain ⟨q, hq⟩ := hmetric b hb
  exact gaugeEigenvalueBound V A D b q l v hq hv he

end RP.Solution
