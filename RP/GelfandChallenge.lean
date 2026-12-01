import RP.CyclicChallenge

open Filter
open scoped Topology

universe u

namespace RP.Challenge

/-- An eventual exponential majorant, obtained from the Banach algebra
    spectral radius formula. No polynomial or Schur estimate is assumed. -/
def GelfandPowerBound : Prop :=
  ∀ (R : Type u) [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (T : R) (c : ℝ), spectralRadius ℂ T ≤ 1 → 1 < c →
    ∀ᶠ n : ℕ in atTop, ‖T ^ n‖ ≤ c ^ n

/-- Identify actual natural powers of a linear automorphism with
    those of a continuous linear representative. -/
def ContinuousPowerBridge : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : V ≃ₗ[ℂ] V) (T : V →L[ℂ] V),
    (∀ x, T x = A x) →
    ∀ (n : ℕ) (x : V), (T ^ n) x = (A ^ n) x

/-- Eventual common squared boundary estimate from the spectral radii
    of the continuous representatives of A and its inverse. -/
def GelfandBoundaryBound : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (A : V ≃ₗ[ℂ] V) (T S : V →L[ℂ] V) (c : ℝ),
    (∀ x, T x = A x) → (∀ x, S x = A.symm x) →
    spectralRadius ℂ T ≤ 1 → spectralRadius ℂ S ≤ 1 → 1 < c →
    ∀ᶠ L : ℕ in atTop, ∀ x : V,
      (‖(A ^ ((L : ℤ) + 1)) x‖ ^ 2 ≤ (c ^ (L + 1)) ^ 2 * ‖x‖ ^ 2) ∧
      (‖(A ^ (-(L : ℤ) - 1)) x‖ ^ 2 ≤ (c ^ (L + 1)) ^ 2 * ‖x‖ ^ 2)

/-- The finite cyclic energy route with a Gelfand boundary majorant.
    Applies to eigenpairs on complex Banach spaces; no Schur estimate,
    D-invariant reference norm, or diagonalizability hypothesis. -/
def CyclicGelfandBound : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (A D : V ≃ₗ[ℂ] V) (T S : V →L[ℂ] V) (q : ℕ) (a : ℂ) (v : V),
    (∀ x, T x = A x) → (∀ x, S x = A.symm x) →
    spectralRadius ℂ T ≤ 1 → spectralRadius ℂ S ≤ 1 →
    Commute A D → 0 < q → D ^ q = 1 →
    v ≠ 0 → A v + D (A.symm v) = a • v → ‖a‖ ≤ 2

end RP.Challenge
