import RP.PaperExactChallenge
import RP.SpectralSolution

open scoped ENNReal

set_option warningAsError true

universe u

namespace RP.Solution

open RP.Challenge

theorem spectralRadiiIffUnimodular : SpectralRadiiIffUnimodular.{u} := by
  intro V _ _ _ A
  constructor
  · intro h z hz
    obtain ⟨hA, hInv⟩ := h
    have normLeOne (T : Module.End ℂ V) (w : ℂ)
        (hw : w ∈ spectrum ℂ T) (hT : spectralRadius ℂ T ≤ 1) : ‖w‖ ≤ 1 := by
      apply (ENNReal.ofReal_le_ofReal_iff (show (0 : ℝ) ≤ 1 from zero_le_one)).mp
      calc
        ENNReal.ofReal ‖w‖ = (↑‖w‖₊ : ENNReal) :=
          (ENNReal.coe_nnreal_eq ‖w‖₊).symm
        _ ≤ spectralRadius ℂ T := le_iSup₂ (α := ENNReal) w hw
        _ ≤ 1 := hT
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    have hup : ‖z‖ ≤ 1 := normLeOne A.toLinearMap z hz hA
    obtain ⟨x, hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
    have hx0 : x ≠ 0 := (Module.End.hasEigenvector_iff.mp hx).2
    have he : A x = z • x := hx.apply_eq_smul
    have hmul : x = z • A.symm x := by
      calc
        x = A.symm (A x) := (A.symm_apply_apply x).symm
        _ = A.symm (z • x) := congrArg (fun y : V => A.symm y) he
        _ = z • A.symm x := map_smul A.symm z x
    have hz0 : z ≠ 0 := by
      intro hz'
      apply hx0
      simpa only [hz', zero_smul] using hmul
    have hinv : A.symm x = z⁻¹ • x := by
      calc
        A.symm x = (z⁻¹ * z) • A.symm x := by rw [inv_mul_cancel₀ hz0, one_smul]
        _ = z⁻¹ • x := by rw [mul_smul, ← hmul]
    have hx' : Module.End.HasEigenvector A.symm.toLinearMap z⁻¹ x :=
      Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hinv, hx0⟩
    have hz' : z⁻¹ ∈ spectrum ℂ A.symm.toLinearMap :=
      Module.End.HasEigenvalue.mem_spectrum (Module.End.hasEigenvalue_of_hasEigenvector hx')
    have hlow := normLeOne A.symm.toLinearMap z⁻¹ hz' hInv
    rw [norm_inv] at hlow
    have hprod := mul_le_mul_of_nonneg_right hlow (norm_nonneg z)
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0), one_mul] at hprod
    exact le_antisymm hup hprod
  · intro h
    constructor
    · rw [← ENNReal.ofReal_one]
      exact spectrumRadiusBound (Module.End ℂ V) A.toLinearMap 1 zero_le_one
        (fun z hz => (h z hz).le)
    · rw [← ENNReal.ofReal_one]
      exact spectrumRadiusBound (Module.End ℂ V) A.symm.toLinearMap 1 zero_le_one
        (fun z hz => (inverseUnimodular V A h z hz).le)

theorem operatorialExtractionPaperExact : OperatorialExtractionPaperExact.{u} := by
  intro V _ _ _ A D q hA hInv hc hq hD
  have h := (spectralRadiiIffUnimodular V A).mp ⟨hA, hInv⟩
  exact finiteDimensionalExtraction V A D q hc hq hD h

end RP.Solution
