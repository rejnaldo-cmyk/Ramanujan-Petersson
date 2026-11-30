import RP.LimitChallenge

open scoped BigOperators Topology
open Filter

universe u

namespace RP.Challenge

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Unnormalized finite cyclic average of a real-valued function. -/
def cyclicSum (q : ℕ) (D : V ≃ₗ[ℂ] V) (f : V → ℝ) (v : V) : ℝ :=
  ∑ j ∈ Finset.range q, f ((D ^ j) v)

/-- Exact cyclic invariance, without any isometry assumption on D. -/
def CyclicInvariant : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (q : ℕ) (D : V ≃ₗ[ℂ] V) (f : V → ℝ) (v : V),
    D ^ q = 1 → cyclicSum q D f (D v) = cyclicSum q D f v

/-- Positivity of the zero-index summand. -/
def CyclicCenter : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (q : ℕ) (D : V ≃ₗ[ℂ] V) (f : V → ℝ) (v : V),
    0 < q → (∀ x, 0 ≤ f x) → f v ≤ cyclicSum q D f v

/-- Averaging transfers an inequality for a commuting automorphism. -/
def CyclicLiftBound : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (q : ℕ) (D T : V ≃ₗ[ℂ] V) (f : V → ℝ) (c : ℝ),
    Commute T D → (∀ x, f (T x) ≤ c * f x) →
    ∀ v, cyclicSum q D f (T v) ≤ c * cyclicSum q D f v

/-- Direct and inverse steps of the unaveraged finite energy.
    Boundary power estimates are explicit hypotheses. -/
def OrbitStepBounds : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : ℝ) (L : ℕ) (A : V ≃ₗ[ℂ] V) (B : ℝ),
    0 < r → r ≤ 1 → 0 ≤ B →
    (∀ x, ‖(A ^ ((L : ℤ) + 1)) x‖ ^ 2 ≤ B * ‖x‖ ^ 2) →
    (∀ x, ‖(A ^ (-(L : ℤ) - 1)) x‖ ^ 2 ≤ B * ‖x‖ ^ 2) →
    ∀ v, (orbitEnergy r L A (A v) ≤ (r⁻¹ + r ^ L * B) * orbitEnergy r L A v) ∧
      (orbitEnergy r L A (A.symm v) ≤ (r⁻¹ + r ^ L * B) * orbitEnergy r L A v)

/-- Finite eigenpair certificate from finite order and commutation of D.
    No D-invariant reference norm is assumed. -/
def CyclicFiniteBound : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : ℝ) (L q : ℕ) (A D : V ≃ₗ[ℂ] V) (B : ℝ) (a : ℂ) (v : V),
    0 < r → r ≤ 1 → 0 ≤ B → 0 < q → D ^ q = 1 → Commute A D →
    (∀ x, ‖(A ^ ((L : ℤ) + 1)) x‖ ^ 2 ≤ B * ‖x‖ ^ 2) →
    (∀ x, ‖(A ^ (-(L : ℤ) - 1)) x‖ ^ 2 ≤ B * ‖x‖ ^ 2) →
    v ≠ 0 → A v + D (A.symm v) = a • v →
    ‖a‖ ^ 2 ≤ 4 * (r⁻¹ + r ^ L * B)

/-- Exact extraction with finite order D and the scalar Schur bounds.
    Only the actual matrix power growth hypothesis remains to be discharged. -/
def CyclicSchurBound : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A D : V ≃ₗ[ℂ] V) (d q : ℕ) (B : ℝ) (a : ℂ) (v : V),
    Commute A D → 0 < q → D ^ q = 1 → 0 ≤ B →
    (∀ L : ℕ, 1 ≤ L → ∀ x,
      ‖(A ^ ((L : ℤ) + 1)) x‖ ^ 2 ≤ schurEnvelope d (L + 1) B ^ 2 * ‖x‖ ^ 2) →
    (∀ L : ℕ, 1 ≤ L → ∀ x,
      ‖(A ^ (-(L : ℤ) - 1)) x‖ ^ 2 ≤ schurEnvelope d (L + 1) B ^ 2 * ‖x‖ ^ 2) →
    v ≠ 0 → A v + D (A.symm v) = a • v → ‖a‖ ≤ 2

end RP.Challenge
