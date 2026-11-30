import RP.Challenge

universe u

namespace RP.Challenge

/-- Only the three norm properties used in the eigenvalue extraction.
    No existence assertion for an adapted Hermitian metric is made here. -/
structure PositiveGauge (V : Type u) [AddCommGroup V] [Module ℂ V] where
  value : V → ℝ
  positive : ∀ v, v ≠ 0 → 0 < value v
  add_le : ∀ v w, value (v + w) ≤ value v + value w
  smul_eq : ∀ (a : ℂ) v, value (a • v) = ‖a‖ * value v

/-- Fixed-metric hypotheses used in the proof of manuscript theorem op. -/
def AdaptedGauge {V : Type u} [AddCommGroup V] [Module ℂ V]
    (A : V ≃ₗ[ℂ] V) (D : V →ₗ[ℂ] V) (b : ℝ)
    (q : PositiveGauge V) : Prop :=
  (∀ v, q.value (A v) ≤ b * q.value v) ∧
  (∀ v, q.value (A.symm v) ≤ b * q.value v) ∧
  (∀ v, q.value (D v) = q.value v)

/-- An adapted gauge gives the fixed-parameter eigenvalue bound. -/
def GaugeEigenvalueBound : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
    (A : V ≃ₗ[ℂ] V) (D : V →ₗ[ℂ] V)
    (b : ℝ) (q : PositiveGauge V) (l : ℂ) (v : V),
    AdaptedGauge A D b q →
    v ≠ 0 → A v + D (A.symm v) = l • v → ‖l‖ ≤ 2 * b

/-- Conditional operatorial extraction: the adapted gauge may vary with b.
    Metric existence from the spectral hypotheses is a separate obligation. -/
def MetricEigenvalueBound : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
    (A : V ≃ₗ[ℂ] V) (D : V →ₗ[ℂ] V) (l : ℂ) (v : V),
    v ≠ 0 → A v + D (A.symm v) = l • v →
    (∀ b : ℝ, 1 < b → ∃ q : PositiveGauge V, AdaptedGauge A D b q) →
    ‖l‖ ≤ 2

end RP.Challenge
