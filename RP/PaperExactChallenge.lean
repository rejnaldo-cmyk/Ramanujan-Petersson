import RP.SpectralChallenge

open scoped ENNReal

universe u

namespace RP.Challenge

/-- The spectral hypotheses in manuscript equation hypA are equivalent
    to unimodularity for an actual invertible finite-dimensional endomorphism. -/
def SpectralRadiiIffUnimodular : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : V ≃ₗ[ℂ] V),
    (spectralRadius ℂ A.toLinearMap ≤ 1 ∧
      spectralRadius ℂ A.symm.toLinearMap ≤ 1) ↔
      (∀ z ∈ spectrum ℂ A.toLinearMap, ‖z‖ = 1)

/-- Manuscript theorem op with its original spectral-radius hypotheses.
    A norm is present only as ambient structure, without any restriction on it.
    Includes dimension zero, hence also the manuscript's positive dimensions.
    This is the alternative finite-energy/Gelfand proof, not metric existence. -/
def OperatorialExtractionPaperExact : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (A D : V ≃ₗ[ℂ] V) (q : ℕ),
    spectralRadius ℂ A.toLinearMap ≤ 1 →
    spectralRadius ℂ A.symm.toLinearMap ≤ 1 →
    Commute A D → 0 < q → D ^ q = 1 →
    spectralRadius ℂ (extractedOperator A D) ≤ 2

end RP.Challenge
