import RP.SchurBasisChallenge
import RP.SchurSolution

open scoped BigOperators

set_option warningAsError true

universe u

namespace RP.Solution

open RP.Challenge

theorem gramSchmidtFlag : GramSchmidtFlag.{u} := by
  intro E _ _ _ d b hd
  classical
  let g := gramSchmidtOrthonormalBasis hd (b : Fin d → E)
  have he (i : Fin d) : g i = gramSchmidtNormed ℂ (b : Fin d → E) i := by
    apply gramSchmidtOrthonormalBasis_apply
    have hn := gramSchmidtNormed_unit_length i b.linearIndependent
    intro hz
    rw [hz, norm_zero] at hn
    norm_num at hn
  refine ⟨g, ?_⟩
  intro j
  have hfun : (g : Fin d → E) = gramSchmidtNormed ℂ (b : Fin d → E) :=
    funext he
  rw [hfun, span_gramSchmidtNormed, span_gramSchmidt_Iic]

theorem triangularDiagonalSpectrum : TriangularDiagonalSpectrum := by
  intro d M hM i
  classical
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  let Q : Matrix (Fin d) (Fin d) ℂ := algebraMap ℂ _ (M i i) - M
  change ¬ IsUnit Q.det
  have hQ : Q.BlockTriangular id := by
    intro a b hab
    have hlt : b < a := hab
    have hne : a ≠ b := ne_of_gt hlt
    have hval : b.val < a.val := hlt
    have hz : M a b = 0 := hM a b (by simpa only [add_zero] using hval)
    simp [Q, Matrix.sub_apply, Matrix.algebraMap_matrix_apply, hne, hz]
  have hdiag : Q i i = 0 := by
    simp [Q, Matrix.sub_apply, Matrix.algebraMap_matrix_apply]
  have hprod : (∏ j : Fin d, Q j j) = 0 :=
    Finset.prod_eq_zero (f := fun j : Fin d => Q j j) (Finset.mem_univ i) hdiag
  rw [Matrix.det_of_upperTriangular hQ, hprod]
  exact not_isUnit_zero

theorem triangularRemainder : TriangularRemainder := by
  intro d M hM
  classical
  constructor
  · intro a b hab
    have hne : a ≠ b := by
      intro h
      subst b
      omega
    exact Matrix.diagonal_apply_ne _ hne
  · intro a b hab
    by_cases h : a = b
    · subst b
      simp
    · have hlt : b.val < a.val := by
        have hn : a.val ≠ b.val := fun he => h (Fin.ext he)
        omega
      have hz := hM a b (by simpa only [add_zero] using hlt)
      simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ h, hz]

theorem orthonormalDiagonalNorm : OrthonormalDiagonalNorm.{u} := by
  intro E _ _ _ d b z hz
  classical
  let T := orthonormalMatrixOperator b (Matrix.diagonal z)
  have hentry (x : E) (i : Fin d) :
      b.repr (T x) i = z i * b.repr x i := by
    rw [← b.coe_toBasis_repr_apply, ← b.coe_toBasis_repr_apply]
    change b.toBasis.repr (Matrix.toLinAlgEquiv b.toBasis (Matrix.diagonal z) x) i =
      z i * b.toBasis.repr x i
    rw [Matrix.toLinAlgEquiv_apply]
    simp [Matrix.mulVec_diagonal, Finsupp.single_apply]
  change ‖T‖ ≤ 1
  apply ContinuousLinearMap.opNorm_le_bound T zero_le_one
  intro x
  rw [one_mul]
  have hparse (y : E) : (∑ i, ‖b.repr y i‖ ^ 2) = ‖y‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner y
  have hs : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← hparse (T x), ← hparse x]
    apply Finset.sum_le_sum
    intro i _
    rw [hentry, norm_mul]
    have hm : ‖z i‖ * ‖b.repr x i‖ ≤ ‖b.repr x i‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hz i) (norm_nonneg (b.repr x i))
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm 2
  nlinarith only [hs, norm_nonneg (T x), norm_nonneg x]

theorem orthonormalSchurBound : OrthonormalSchurBound.{u} := by
  intro E _ _ _ k b T B htri hspec hB hB0 n
  classical
  let f := orthonormalMatrixOperator b
  let M := f.symm T
  let X := Matrix.diagonal (fun i => M i i)
  let Y := M - X
  have hMT : f M = T := f.apply_symm_apply T
  have htriM : matrixOffset 0 M := htri
  have hparts := triangularRemainder (k + 1) M htriM
  have hdiag (i : Fin (k + 1)) : ‖M i i‖ ≤ 1 := by
    have hi := triangularDiagonalSpectrum (k + 1) M htriM i
    have hspecEq : spectrum ℂ T = spectrum ℂ M := by
      calc
        spectrum ℂ T = spectrum ℂ (f M) := congrArg (spectrum ℂ) hMT.symm
        _ = spectrum ℂ M := AlgEquiv.spectrum_eq f M
    have hiT : M i i ∈ spectrum ℂ T := by rw [hspecEq]; exact hi
    exact (hspec _ hiT).le
  have hNX : ‖f X‖ ≤ 1 := orthonormalDiagonalNorm E (k + 1) b _ hdiag
  have hNY : ‖f Y‖ ≤ B + 1 := by
    change ‖f (M - X)‖ ≤ B + 1
    rw [map_sub]
    have hNM : ‖f M‖ ≤ B := by rw [hMT]; exact hB
    exact (norm_sub_le _ _).trans (add_le_add hNM hNX)
  have hone : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hs : X + Y = M := by
    dsimp [Y]
    abel
  have h := schurMatrixTransport (E →L[ℂ] E) k f.toRingHom X Y B
    hparts.1 hparts.2 hone hNX hNY hB0 n
  change ‖(f (X + Y)) ^ n‖ ≤ schurEnvelope (k + 1) n B at h
  rwa [hs, hMT] at h

end RP.Solution
