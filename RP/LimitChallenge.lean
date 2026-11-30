import RP.OrbitChallenge

open Filter
open scoped Topology BigOperators

universe u

namespace RP.Challenge

/-- Geometric decay dominates a fixed polynomial on the natural numbers. -/
def PolynomialTail : Prop :=
  ∀ (r C : ℝ) (k : ℕ), 0 < r → r < 1 →
    Tendsto (fun L : ℕ => r ^ L * (C * (L : ℝ) ^ k)) atTop (𝓝 0)

/-- Remove both regularization parameters, assuming the common squared
    boundary bound B has a vanishing weighted tail for every 0 < r < 1. -/
def OrbitLimitBound : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A D : V ≃ₗ[ℂ] V) (B : ℕ → ℝ) (a : ℂ) (v : V),
    Commute A D → (∀ x, ‖D x‖ = ‖x‖) →
    (∀ L : ℕ, 1 ≤ L → 0 ≤ B L) →
    (∀ (L : ℕ), 1 ≤ L → ∀ x, ‖(A ^ ((L : ℤ) + 1)) x‖ ^ 2 ≤ B L * ‖x‖ ^ 2) →
    (∀ (L : ℕ), 1 ≤ L → ∀ x, ‖(A ^ (-(L : ℤ) - 1)) x‖ ^ 2 ≤ B L * ‖x‖ ^ 2) →
    (∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun L : ℕ => r ^ L * B L) atTop (𝓝 0)) →
    v ≠ 0 → A v + D (A.symm v) = a • v → ‖a‖ ≤ 2

/-- Both squared boundary powers are assumed polynomially bounded;
    the conclusion uses actual eigenpairs, not a spectral-radius definition. -/
def OrbitPolynomialBound : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A D : V ≃ₗ[ℂ] V) (C : ℝ) (k : ℕ) (a : ℂ) (v : V),
    Commute A D → (∀ x, ‖D x‖ = ‖x‖) → 0 ≤ C →
    (∀ L : ℕ, 1 ≤ L → ∀ x,
      ‖(A ^ ((L : ℤ) + 1)) x‖ ^ 2 ≤ (C * (L : ℝ) ^ k) * ‖x‖ ^ 2) →
    (∀ L : ℕ, 1 ≤ L → ∀ x,
      ‖(A ^ (-(L : ℤ) - 1)) x‖ ^ 2 ≤ (C * (L : ℝ) ^ k) * ‖x‖ ^ 2) →
    v ≠ 0 → A v + D (A.symm v) = a • v → ‖a‖ ≤ 2

/-- The precise scalar envelope S_d(n,B) appearing in the manuscript. -/
def schurEnvelope (d n : ℕ) (B : ℝ) : ℝ :=
  ∑ j ∈ Finset.range d, (n.choose j : ℝ) * (B + 1) ^ j

/-- A polynomial majorant for the squared scalar Schur envelope. -/
def SchurEnvelopePolynomial : Prop :=
  ∀ (d : ℕ) (B : ℝ), 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ L : ℕ, 1 ≤ L →
      schurEnvelope d (L + 1) B ^ 2 ≤ C * (L : ℝ) ^ (d * 2)

/-- The finite-to-asymptotic conclusion from the manuscript's exact
    Schur estimates, still conditional on those estimates and D-invariance. -/
def OrbitSchurBound : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A D : V ≃ₗ[ℂ] V) (d : ℕ) (B : ℝ) (a : ℂ) (v : V),
    Commute A D → (∀ x, ‖D x‖ = ‖x‖) → 0 ≤ B →
    (∀ L : ℕ, 1 ≤ L → ∀ x,
      ‖(A ^ ((L : ℤ) + 1)) x‖ ^ 2 ≤ schurEnvelope d (L + 1) B ^ 2 * ‖x‖ ^ 2) →
    (∀ L : ℕ, 1 ≤ L → ∀ x,
      ‖(A ^ (-(L : ℤ) - 1)) x‖ ^ 2 ≤ schurEnvelope d (L + 1) B ^ 2 * ‖x‖ ^ 2) →
    v ≠ 0 → A v + D (A.symm v) = a • v → ‖a‖ ≤ 2

end RP.Challenge
