import RP.EnergyChallenge

open scoped BigOperators

set_option warningAsError true

namespace RP.Solution

open RP.Challenge

theorem windowForward : WindowForward := by
  intro r n w u hw hu ha
  have hs : (∑ i ∈ Finset.range n, r * (w i * u (i + 1))) ≤
      ∑ i ∈ Finset.range n, w (i + 1) * u (i + 1) := by
    apply Finset.sum_le_sum
    intro i _
    calc
      r * (w i * u (i + 1)) = (r * w i) * u (i + 1) := by ring
      _ ≤ w (i + 1) * u (i + 1) :=
        mul_le_mul_of_nonneg_right (ha i) (hu (i + 1))
  rw [← Finset.mul_sum] at hs
  unfold window
  rw [Finset.sum_range_succ (fun i => w i * u (i + 1)) n,
    Finset.sum_range_succ' (fun i => w i * u i) n]
  have h0 := mul_nonneg (hw 0) (hu 0)
  linarith only [hs, h0]

theorem windowBackward : WindowBackward := by
  intro r n w u hw hu ha
  have hs : (∑ i ∈ Finset.range n, r * (w (i + 1) * u (i + 1))) ≤
      ∑ i ∈ Finset.range n, w i * u (i + 1) := by
    apply Finset.sum_le_sum
    intro i _
    calc
      r * (w (i + 1) * u (i + 1)) =
          (r * w (i + 1)) * u (i + 1) := by ring
      _ ≤ w i * u (i + 1) := mul_le_mul_of_nonneg_right (ha i) (hu (i + 1))
  rw [← Finset.mul_sum] at hs
  unfold window
  rw [Finset.sum_range_succ' (fun i => w i * u i) n,
    Finset.sum_range_succ (fun i => w i * u (i + 1)) n]
  have h0 := mul_nonneg (hw n) (hu (n + 1))
  linarith only [hs, h0]

theorem weightAdjacency : WeightAdjacency := by
  intro r L i hr hr1
  have h0 : 0 ≤ bilateralWeight r L i :=
    mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _)
  have h1 : 0 ≤ bilateralWeight r L (i + 1) :=
    mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _)
  have hl : r * bilateralWeight r L i ≤ bilateralWeight r L i := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 h0
  have hnext : r * bilateralWeight r L (i + 1) ≤ bilateralWeight r L (i + 1) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 h1
  by_cases hi : i < L
  · have hA : L - i = (L - (i + 1)) + 1 := by omega
    have hB : i - L = 0 := by omega
    have hC : i + 1 - L = 0 := by omega
    have he : bilateralWeight r L i = r * bilateralWeight r L (i + 1) := by
      unfold bilateralWeight
      rw [hA, hB, hC, pow_succ, pow_zero, mul_one, mul_one]
      ring
    exact ⟨hl.trans (he.trans_le hnext), he.ge⟩
  · have hA : L - i = 0 := by omega
    have hB : L - (i + 1) = 0 := by omega
    have hC : i + 1 - L = (i - L) + 1 := by omega
    have he : bilateralWeight r L (i + 1) = r * bilateralWeight r L i := by
      unfold bilateralWeight
      rw [hA, hB, hC, pow_zero, one_mul, one_mul, pow_succ]
      ring
    exact ⟨he.ge, hnext.trans (he.trans_le hl)⟩

theorem energyCenter : EnergyCenter := by
  intro r L u s hr hu
  unfold finiteEnergy window
  have hmem : L ∈ Finset.range (2 * L + 1) := by
    apply Finset.mem_range.mpr
    omega
  have hterm : bilateralWeight r L L * u (s + (L : ℤ) - (L : ℤ)) ≤
      ∑ i ∈ Finset.range (2 * L + 1),
        bilateralWeight r L i * u (s + (i : ℤ) - (L : ℤ)) := by
    apply Finset.single_le_sum (f := fun i =>
      bilateralWeight r L i * u (s + (i : ℤ) - (L : ℤ))) _ hmem
    intro i _
    exact mul_nonneg (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _)) (hu _)
  simpa [bilateralWeight] using hterm

theorem energyShifts : EnergyShifts := by
  intro r L u s hr hr1 hu
  let w := bilateralWeight r L
  have hw (i : ℕ) : 0 ≤ w i := mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _)
  have hf (i : ℕ) : r * w i ≤ w (i + 1) := (weightAdjacency r L i hr hr1).1
  have hb (i : ℕ) : r * w (i + 1) ≤ w i := (weightAdjacency r L i hr hr1).2
  have hleft : w 0 = r ^ L := by simp [w, bilateralWeight]
  have hright : w (2 * L) = r ^ L := by
    have ha : L - 2 * L = 0 := by omega
    have hc : 2 * L - L = L := by omega
    simp [w, bilateralWeight, ha, hc]
  constructor
  · let v : ℕ → ℝ := fun i => u (s + (i : ℤ) - (L : ℤ))
    have h := windowForward r (2 * L) w v hw (fun i => hu _) hf
    have hshift : window (2 * L) w (fun i => v (i + 1)) =
        finiteEnergy r L u (s + 1) := by
      unfold finiteEnergy window
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w, v]
      congr 2
      push_cast
      ring
    have hboundary : v (2 * L + 1) = u (s + (L : ℤ) + 1) := by
      dsimp [v]
      congr 1
      push_cast
      ring
    rw [hshift, hright, hboundary] at h
    exact h
  · let v : ℕ → ℝ := fun i => u (s - 1 + (i : ℤ) - (L : ℤ))
    have h := windowBackward r (2 * L) w v hw (fun i => hu _) hb
    have hshift : window (2 * L) w (fun i => v (i + 1)) =
        finiteEnergy r L u s := by
      unfold finiteEnergy window
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w, v]
      congr 2
      push_cast
      ring
    have hboundary : v 0 = u (s - (L : ℤ) - 1) := by
      dsimp [v]
      congr 1
      push_cast
      ring
    rw [hshift, hleft, hboundary] at h
    exact h

end RP.Solution
