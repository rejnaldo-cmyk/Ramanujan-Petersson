import RP.SchurChallenge

open scoped BigOperators

set_option warningAsError true

universe u v

namespace RP.Solution

open RP.Challenge

theorem matrixOffsetProduct : MatrixOffsetProduct := by
  intro d p q X Y hX hY a b hab
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : (i : ℕ) < (a : ℕ) + p
  · rw [hX a i h, zero_mul]
  · have hi : (b : ℕ) < (i : ℕ) + q := by omega
    rw [hY i b hi, mul_zero]

theorem schurCoeffOffset : SchurCoeffOffset := by
  intro d X Y hX hY n
  induction n with
  | zero =>
    intro j a b h
    cases j with
    | zero =>
      have hne : a ≠ b := by
        intro he
        subst b
        omega
      simp [schurCoeff, Matrix.one_apply, hne]
    | succ j =>
      rfl
  | succ n ih =>
    intro j
    cases j with
    | zero =>
      change matrixOffset 0 (X * schurCoeff X Y n 0)
      exact matrixOffsetProduct d 0 0 X _ hX (ih 0)
    | succ j =>
      intro a b hab
      have h1 : matrixOffset (j + 1) (X * schurCoeff X Y n (j + 1)) := by
        simpa only [zero_add] using
          matrixOffsetProduct d 0 (j + 1) X _ hX (ih (j + 1))
      have h2 : matrixOffset (j + 1) (Y * schurCoeff X Y n j) := by
        simpa only [Nat.add_comm 1 j] using
          matrixOffsetProduct d 1 j Y _ hY (ih j)
      change (X * schurCoeff X Y n (j + 1)) a b +
        (Y * schurCoeff X Y n j) a b = 0
      rw [h1 a b hab, h2 a b hab, add_zero]

theorem schurTopWordVanishes : SchurTopWordVanishes := by
  intro k X Y hX hY n
  have h := matrixOffsetProduct (k + 1) 1 k Y _ hY
    (schurCoeffOffset (k + 1) X Y hX hY n k)
  ext a b
  have hab : (b : ℕ) < (a : ℕ) + (1 + k) := by
    have hb := b.isLt
    omega
  exact h a b hab

theorem schurTruncatedExpansion : SchurTruncatedExpansion.{u} := by
  intro R _ X Y k htop n
  induction n with
  | zero =>
    rw [pow_zero, Finset.sum_range_succ']
    simp [schurCoeff]
  | succ n ih =>
    have hsplit :
        (∑ j ∈ Finset.range (k + 1), schurCoeff X Y (n + 1) j) =
          (∑ j ∈ Finset.range k,
            (X * schurCoeff X Y n (j + 1) + Y * schurCoeff X Y n j)) +
            X * schurCoeff X Y n 0 := by
      rw [Finset.sum_range_succ' (fun j => schurCoeff X Y (n + 1) j) k]
      simp only [schurCoeff]
    have hhead :
        (∑ j ∈ Finset.range (k + 1), schurCoeff X Y n j) =
          (∑ j ∈ Finset.range k, schurCoeff X Y n (j + 1)) +
            schurCoeff X Y n 0 := Finset.sum_range_succ' _ _
    have htail :
        Y * (∑ j ∈ Finset.range (k + 1), schurCoeff X Y n j) =
          Y * (∑ j ∈ Finset.range k, schurCoeff X Y n j) := by
      rw [Finset.sum_range_succ, mul_add, htop n, add_zero]
    rw [pow_succ', ih, hsplit, add_mul, htail, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hhead, mul_add]
    abel

theorem schurCoefficientNorm : SchurCoefficientNorm.{u} := by
  intro R _ X Y C hone hX hY _ n
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => simpa [schurCoeff] using hone
    | succ j => simp [schurCoeff]
  | succ n ih =>
    intro j
    cases j with
    | zero =>
      change ‖X * schurCoeff X Y n 0‖ ≤ ((n + 1).choose 0 : ℝ) * C ^ 0
      calc
        _ ≤ 1 * (n.choose 0 : ℝ) * C ^ 0 := by
          simpa only [one_mul] using norm_mul_le_of_le hX (ih 0)
        _ = _ := by simp
    | succ j =>
      change ‖X * schurCoeff X Y n (j + 1) + Y * schurCoeff X Y n j‖ ≤
        ((n + 1).choose (j + 1) : ℝ) * C ^ (j + 1)
      calc
        _ ≤ 1 * ((n.choose (j + 1) : ℝ) * C ^ (j + 1)) +
          C * ((n.choose j : ℝ) * C ^ j) :=
          (norm_add_le _ _).trans
            (add_le_add (norm_mul_le_of_le hX (ih (j + 1))) (norm_mul_le_of_le hY (ih j)))
        _ = _ := by
          rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]
          ring

theorem schurTruncatedNorm : SchurTruncatedNorm.{u} := by
  intro R _ X Y B k hone hX hY hB htop n
  rw [schurTruncatedExpansion R X Y k htop n]
  unfold schurEnvelope
  calc
    _ ≤ ∑ j ∈ Finset.range (k + 1), ‖schurCoeff X Y n j‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      schurCoefficientNorm R X Y (B + 1) hone hX hY (by linarith) n j

theorem schurCoeffMap : SchurCoeffMap.{u,v} := by
  intro R S _ _ f X Y n
  induction n with
  | zero =>
    intro j
    cases j <;> simp [schurCoeff]
  | succ n ih =>
    intro j
    cases j <;> simp [schurCoeff, ih]

theorem schurMatrixTransport : SchurMatrixTransport.{u} := by
  intro R _ k f X Y B hX hY hone hNX hNY hB n
  have htop (m : ℕ) : f Y * schurCoeff (f X) (f Y) m k = 0 := by
    rw [← schurCoeffMap _ _ f X Y m k, ← map_mul,
      schurTopWordVanishes k X Y hX hY m, map_zero]
  rw [map_add]
  exact schurTruncatedNorm R (f X) (f Y) B k hone hNX hNY hB htop n

end RP.Solution
