import RP.EnergyChallenge

open scoped BigOperators

universe u

namespace RP.Challenge

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The actual squared-norm orbit of an invertible linear operator. -/
def orbitData (A : V ≃ₗ[ℂ] V) (v : V) (n : ℤ) : ℝ :=
  ‖(A ^ n) v‖ ^ 2

/-- Finite weighted squared-norm energy, at the center zero. -/
def orbitEnergy (r : ℝ) (L : ℕ) (A : V ≃ₗ[ℂ] V) (v : V) : ℝ :=
  finiteEnergy r L (orbitData A v) 0

def OrbitShift : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : ℝ) (L : ℕ) (A : V ≃ₗ[ℂ] V) (v : V) (s : ℤ),
    orbitEnergy r L A ((A ^ s) v) = finiteEnergy r L (orbitData A v) s

def OrbitCenter : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : ℝ) (L : ℕ) (A : V ≃ₗ[ℂ] V) (v : V),
    0 ≤ r → ‖v‖ ^ 2 ≤ orbitEnergy r L A v

def OrbitInvariant : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : ℝ) (L : ℕ) (A D : V ≃ₗ[ℂ] V),
    Commute A D → (∀ v, ‖D v‖ = ‖v‖) →
    ∀ v, orbitEnergy r L A (D v) = orbitEnergy r L A v

def OrbitHomogeneity : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : ℝ) (L : ℕ) (A : V ≃ₗ[ℂ] V) (a : ℂ) (v : V),
    orbitEnergy r L A (a • v) = ‖a‖ ^ 2 * orbitEnergy r L A v

/-- Squared triangle estimate suffices for the symmetric two-operator bound. -/
def OrbitAddBound : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : ℝ) (L : ℕ) (A : V ≃ₗ[ℂ] V) (v w : V),
    0 ≤ r → orbitEnergy r L A (v + w) ≤
      2 * (orbitEnergy r L A v + orbitEnergy r L A w)

/-- The finite certificate with a supplied bound B on both squared boundary powers.
    The parameter r equals b⁻². This does not assume or prove Schur growth. -/
def OrbitFiniteBound : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : ℝ) (L : ℕ) (A D : V ≃ₗ[ℂ] V) (B : ℝ) (a : ℂ) (v : V),
    0 < r → r ≤ 1 → 0 ≤ B →
    Commute A D → (∀ x, ‖D x‖ = ‖x‖) →
    (∀ x, ‖(A ^ ((L : ℤ) + 1)) x‖ ^ 2 ≤ B * ‖x‖ ^ 2) →
    (∀ x, ‖(A ^ (-(L : ℤ) - 1)) x‖ ^ 2 ≤ B * ‖x‖ ^ 2) →
    v ≠ 0 → A v + D (A.symm v) = a • v →
    ‖a‖ ^ 2 ≤ 4 * (r⁻¹ + r ^ L * B)

end RP.Challenge
