import RP.GelfandChallenge

open scoped ENNReal

universe u

namespace RP.Challenge

/-- Convert a pointwise spectral bound to a bound on the actual spectral radius. -/
def SpectrumRadiusBound : Prop :=
  ∀ (R : Type u) [Ring R] [Algebra ℂ R] (T : R) (c : ℝ),
    0 ≤ c → (∀ z ∈ spectrum ℂ T, ‖z‖ ≤ c) →
    spectralRadius ℂ T ≤ ENNReal.ofReal c

/-- In finite dimensions an invertible linear map with unimodular spectrum
    has an inverse with unimodular spectrum as well. -/
def InverseUnimodular : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : V ≃ₗ[ℂ] V),
    (∀ z ∈ spectrum ℂ A.toLinearMap, ‖z‖ = 1) →
    ∀ z ∈ spectrum ℂ A.symm.toLinearMap, ‖z‖ = 1

/-- The actual algebraic operator in the manuscript. -/
def extractedOperator {V : Type u} [AddCommGroup V] [Module ℂ V]
    (A D : V ≃ₗ[ℂ] V) : Module.End ℂ V :=
  A.toLinearMap + D.toLinearMap.comp A.symm.toLinearMap

/-- Finite-dimensional spectral-radius formulation of manuscript theorem op.
    The ambient norm is arbitrary. No power-growth or invariant-norm
    hypothesis is made. -/
def FiniteDimensionalExtraction : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (A D : V ≃ₗ[ℂ] V) (q : ℕ),
    Commute A D → 0 < q → D ^ q = 1 →
    (∀ z ∈ spectrum ℂ A.toLinearMap, ‖z‖ = 1) →
    spectralRadius ℂ (extractedOperator A D) ≤ 2

end RP.Challenge
