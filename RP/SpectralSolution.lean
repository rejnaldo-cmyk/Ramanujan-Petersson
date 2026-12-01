import RP.SpectralChallenge
import RP.GelfandSolution

open scoped ENNReal

set_option warningAsError true

universe u

namespace RP.Solution

open RP.Challenge

theorem spectrumRadiusBound : SpectrumRadiusBound.{u} := by
  intro R _ _ T c _ h
  unfold spectralRadius
  refine iSup₂_le fun z hz => ?_
  rw [ENNReal.coe_nnreal_eq]
  exact ENNReal.ofReal_le_ofReal (h z hz)

theorem inverseUnimodular : InverseUnimodular.{u} := by
  intro V _ _ _ A hA z hz
  have heig := Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz
  obtain ⟨x, hx⟩ := heig.exists_hasEigenvector
  have hx0 : x ≠ 0 := (Module.End.hasEigenvector_iff.mp hx).2
  have he : A.symm x = z • x := hx.apply_eq_smul
  have hmul : x = z • A x := by
    calc
      x = A (A.symm x) := (A.apply_symm_apply x).symm
      _ = A (z • x) := congrArg (fun y : V => A y) he
      _ = z • A x := map_smul A z x
  have hz0 : z ≠ 0 := by
    intro hz'
    apply hx0
    simpa only [hz', zero_smul] using hmul
  have hinv : A x = z⁻¹ • x := by
    calc
      A x = (z⁻¹ * z) • A x := by rw [inv_mul_cancel₀ hz0, one_smul]
      _ = z⁻¹ • x := by rw [mul_smul, ← hmul]
  have hx' : Module.End.HasEigenvector A.toLinearMap z⁻¹ x :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hinv, hx0⟩
  have hs : z⁻¹ ∈ spectrum ℂ A.toLinearMap :=
    Module.End.HasEigenvalue.mem_spectrum (Module.End.hasEigenvalue_of_hasEigenvector hx')
  have hn := hA z⁻¹ hs
  rw [norm_inv] at hn
  have hh := congrArg (fun t : ℝ => t⁻¹) hn
  simpa only [inv_inv, inv_one] using hh

theorem finiteDimensionalExtraction : FiniteDimensionalExtraction.{u} := by
  intro V _ _ _ A D q hc hq hD hA
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  let e : Module.End ℂ V ≃ₐ[ℂ] (V →L[ℂ] V) :=
    Module.End.toContinuousLinearMap (𝕜 := ℂ) V
  let T := e A.toLinearMap
  let S := e A.symm.toLinearMap
  have hT (x : V) : T x = A x := rfl
  have hS (x : V) : S x = A.symm x := rfl
  have hTS : spectrum ℂ T = spectrum ℂ A.toLinearMap :=
    AlgEquiv.spectrum_eq e _
  have hSS : spectrum ℂ S = spectrum ℂ A.symm.toLinearMap :=
    AlgEquiv.spectrum_eq e _
  have hrT : spectralRadius ℂ T ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply spectrumRadiusBound (V →L[ℂ] V) T 1 zero_le_one
    intro z hz
    rw [hTS] at hz
    exact (hA z hz).le
  have hrS : spectralRadius ℂ S ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply spectrumRadiusBound (V →L[ℂ] V) S 1 zero_le_one
    intro z hz
    rw [hSS] at hz
    exact (inverseUnimodular V A hA z hz).le
  have hH : spectralRadius ℂ (extractedOperator A D) ≤ ENNReal.ofReal 2 := by
    apply spectrumRadiusBound (Module.End ℂ V) (extractedOperator A D) 2 (by norm_num)
    intro z hz
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
    have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
    have he : A v + D (A.symm v) = z • v := hv.apply_eq_smul
    exact cyclicGelfandBound V A D T S q z v hT hS hrT hrS hc hq hD hv0 he
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  rw [htwo] at hH
  exact hH

end RP.Solution
