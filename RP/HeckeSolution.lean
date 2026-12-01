import RP.HeckeChallenge
import RP.SpectralSolution

open scoped ENNReal

set_option warningAsError true

universe u

namespace RP.Solution

open RP.Challenge

theorem scaleAutomorphism : ScaleAutomorphism.{u} := by
  intro V _ _ F s hs
  let f : Module.End ℂ V := s⁻¹ • F.toLinearMap
  let g : Module.End ℂ V := s • F.symm.toLinearMap
  have hfg : f.comp g = LinearMap.id := by
    ext x
    change s⁻¹ • F (s • F.symm x) = x
    rw [map_smul, F.apply_symm_apply, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hgf : g.comp f = LinearMap.id := by
    ext x
    change s • F.symm (s⁻¹ • F x) = x
    rw [map_smul, F.symm_apply_apply, smul_smul, mul_inv_cancel₀ hs, one_smul]
  let A : V ≃ₗ[ℂ] V := LinearEquiv.ofLinear f g hfg hgf
  exact ⟨A, fun _ => rfl, fun _ => rfl⟩

theorem congruenceInverse : CongruenceInverse.{u} := by
  intro W _ _ F V s h x
  apply F.injective
  rw [h x, map_smul, F.apply_symm_apply]

theorem normalizedPurity : NormalizedPurity.{u} := by
  intro W _ _ _ F A s hs hA hF z hz
  obtain ⟨x, hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
  have hx0 : x ≠ 0 := (Module.End.hasEigenvector_iff.mp hx).2
  have he : A x = z • x := hx.apply_eq_smul
  have hf : F x = s • A x := by
    rw [hA x, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hfz : F x = (s * z) • x := by
    rw [hf, he, smul_smul]
  have hx' : Module.End.HasEigenvector F.toLinearMap (s * z) x :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hfz, hx0⟩
  have hz' : s * z ∈ spectrum ℂ F.toLinearMap :=
    Module.End.HasEigenvalue.mem_spectrum (Module.End.hasEigenvalue_of_hasEigenvector hx')
  have hn := hF (s * z) hz'
  rw [norm_mul] at hn
  have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  apply mul_left_cancel₀ hsn
  simpa only [mul_one] using hn

theorem heckeFromCongruence : HeckeFromCongruence.{u} := by
  intro W _ _ _ F D V T s a q v hs hq hD hc hFV hT hF hv he
  obtain ⟨A, hA, hAs⟩ := scaleAutomorphism W F s hs
  have hV := congruenceInverse W F V s hFV
  have hcomm : Commute A D := by
    show A * D = D * A
    ext x
    change A (D x) = D (A x)
    rw [hA (D x), hA x, map_smul]
    have h := congrArg (fun E : W ≃ₗ[ℂ] W => E x) hc.eq
    change F (D x) = D (F x) at h
    exact congrArg (fun y : W => s⁻¹ • y) h
  have hpur := normalizedPurity W F A s hs hA hF
  have hr := finiteDimensionalExtraction W A D q hcomm hq hD hpur
  let H := extractedOperator A D
  have hscale (x : W) : T x = s • H x := by
    have hf : F x = s • A x := by
      rw [hA x, smul_smul, mul_inv_cancel₀ hs, one_smul]
    have hd : V x = s • A.symm x := by
      rw [hV x, hAs x, smul_smul, pow_two]
    calc
      T x = F x + D (V x) := hT x
      _ = s • A x + s • D (A.symm x) := by rw [hf, hd, map_smul]
      _ = s • H x := by
        change s • A x + s • D (A.symm x) = s • (A x + D (A.symm x))
        rw [smul_add]
  have hnorm : H v = (s⁻¹ * a) • v := by
    calc
      H v = s⁻¹ • (s • H v) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
      _ = s⁻¹ • T v := by rw [← hscale v]
      _ = (s⁻¹ * a) • v := by rw [he, smul_smul]
  have hx : Module.End.HasEigenvector H (s⁻¹ * a) v :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hnorm, hv⟩
  have hspec : s⁻¹ * a ∈ spectrum ℂ H :=
    Module.End.HasEigenvalue.mem_spectrum (Module.End.hasEigenvalue_of_hasEigenvector hx)
  have hle : (↑‖s⁻¹ * a‖₊ : ENNReal) ≤ spectralRadius ℂ H :=
    le_iSup₂ (α := ENNReal) (s⁻¹ * a) hspec
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  have hh : ENNReal.ofReal ‖s⁻¹ * a‖ ≤ ENNReal.ofReal 2 := by
    calc
      ENNReal.ofReal ‖s⁻¹ * a‖ = (↑‖s⁻¹ * a‖₊ : ENNReal) :=
        (ENNReal.coe_nnreal_eq ‖s⁻¹ * a‖₊).symm
      _ ≤ spectralRadius ℂ H := hle
      _ ≤ 2 := hr
      _ = ENNReal.ofReal 2 := htwo.symm
  have hbound := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp hh
  have ha : a = s * (s⁻¹ * a) := by rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  calc
    ‖a‖ = ‖s‖ * ‖s⁻¹ * a‖ := by rw [← norm_mul, ← ha]
    _ ≤ ‖s‖ * 2 := mul_le_mul_of_nonneg_left hbound (norm_nonneg s)
    _ = _ := mul_comm _ _

theorem heckeRealWeightBound : HeckeRealWeightBound.{u} := by
  intro W _ _ _ F D V T r a q v hr hq hD hc hFV hT hF hv he
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hs : (r : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    linarith
  have hF' (z : ℂ) (hz : z ∈ spectrum ℂ F.toLinearMap) : ‖z‖ = ‖(r : ℂ)‖ := by
    rw [hn]
    exact hF z hz
  have h := heckeFromCongruence W F D V T (r : ℂ) a q v hs hq hD hc hFV hT hF' hv he
  rw [hn] at h
  exact h

end RP.Solution
