import RP.SpectralChallenge

universe u

namespace RP.Challenge

/-- Scalar normalization of an actual linear automorphism and its inverse. -/
def ScaleAutomorphism : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
    (F : V ≃ₗ[ℂ] V) (s : ℂ), s ≠ 0 →
    ∃ A : V ≃ₗ[ℂ] V, (∀ x, A x = s⁻¹ • F x) ∧
      (∀ x, A.symm x = s • F.symm x)

/-- Algebraic consequence of F V = s² I. -/
def CongruenceInverse : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module ℂ W]
    (F : W ≃ₗ[ℂ] W) (V : Module.End ℂ W) (s : ℂ),
    (∀ x, F (V x) = s ^ 2 • x) →
    ∀ x, V x = s ^ 2 • F.symm x

/-- Transport the purity hypothesis through scalar normalization. -/
def NormalizedPurity : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (F A : W ≃ₗ[ℂ] W) (s : ℂ), s ≠ 0 →
    (∀ x, A x = s⁻¹ • F x) →
    (∀ z ∈ spectrum ℂ F.toLinearMap, ‖z‖ = ‖s‖) →
    ∀ z ∈ spectrum ℂ A.toLinearMap, ‖z‖ = 1

/-- Conditional algebraic Hecke estimate. The two congruence identities,
    purity, finite order, commutation and Hecke eigenpair are explicit inputs,
    NOT a formalization of their arithmetic/cohomological realization. -/
def HeckeFromCongruence : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (F D : W ≃ₗ[ℂ] W) (V T : Module.End ℂ W)
    (s a : ℂ) (q : ℕ) (v : W),
    s ≠ 0 → 0 < q → D ^ q = 1 → Commute F D →
    (∀ x, F (V x) = s ^ 2 • x) →
    (∀ x, T x = F x + D (V x)) →
    (∀ z ∈ spectrum ℂ F.toLinearMap, ‖z‖ = ‖s‖) →
    v ≠ 0 → T v = a • v → ‖a‖ ≤ 2 * ‖s‖

/-- Specialization to the real positive Frobenius weight r in the manuscript. -/
def HeckeRealWeightBound : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (F D : W ≃ₗ[ℂ] W) (V T : Module.End ℂ W)
    (r : ℝ) (a : ℂ) (q : ℕ) (v : W),
    0 < r → 0 < q → D ^ q = 1 → Commute F D →
    (∀ x, F (V x) = (r : ℂ) ^ 2 • x) →
    (∀ x, T x = F x + D (V x)) →
    (∀ z ∈ spectrum ℂ F.toLinearMap, ‖z‖ = r) →
    v ≠ 0 → T v = a • v → ‖a‖ ≤ 2 * r

end RP.Challenge
