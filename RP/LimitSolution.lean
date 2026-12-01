import RP.LimitChallenge
import RP.OrbitSolution
import RP.Solution

open Filter
open scoped Topology BigOperators

set_option warningAsError true

universe u

namespace RP.Solution

open RP.Challenge

theorem polynomialTail : PolynomialTail := by
  intro r C k hr hr1
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one k hr.le hr1).const_mul C
  have h' : Tendsto (fun L : ℕ => C * ((L : ℝ) ^ k * r ^ L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h
  apply h'.congr
  intro L
  ring

theorem orbitLimitBound : OrbitLimitBound.{u} := by
  intro V _ _ A D B a v hc hd hB hp hm htail hv he
  apply limitRemoval
  intro b hb
  have hb2 : 1 < b ^ 2 := by nlinarith only [hb, sq_nonneg (b - 1)]
  have hbpos : 0 < b ^ 2 := lt_trans zero_lt_one hb2
  let r : ℝ := 1 / b ^ 2
  have hr : 0 < r := div_pos zero_lt_one hbpos
  have hr1 : r < 1 := by
    change 1 / b ^ 2 < 1
    apply (div_lt_iff₀ hbpos).2
    simpa only [one_mul] using hb2
  have hri : r⁻¹ = b ^ 2 := by simp [r, one_div]
  have hconst : Tendsto (fun _ : ℕ => r⁻¹) atTop (𝓝 (r⁻¹)) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun L : ℕ => 4 * (r⁻¹ + r ^ L * B L)) atTop
      (𝓝 (4 * r⁻¹)) := by
    simpa only [add_zero] using (hconst.add (htail r hr hr1)).const_mul 4
  have hsq : ‖a‖ ^ 2 ≤ 4 * r⁻¹ := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    exact orbitFiniteBound V r L A D (B L) a v hr hr1.le
      (hB L hL) hc hd (hp L hL) (hm L hL) hv he
  rw [hri] at hsq
  by_contra! hbad
  have hpos : 0 < ‖a‖ + 2 * b := by linarith [norm_nonneg a]
  have hprod := mul_pos (sub_pos.mpr hbad) hpos
  nlinarith only [hprod, hsq]

theorem orbitPolynomialBound : OrbitPolynomialBound.{u} := by
  intro V _ _ A D C k a v hc hd hC hp hm hv he
  exact orbitLimitBound V A D (fun L => C * (L : ℝ) ^ k) a v hc hd
    (fun L _ => mul_nonneg hC (pow_nonneg (Nat.cast_nonneg L) k))
    hp hm (fun r hr hr1 => polynomialTail r C k hr hr1) hv he

theorem schurEnvelopePolynomial : SchurEnvelopePolynomial := by
  intro d B hB
  let K : ℝ := ∑ j ∈ Finset.range d, (2 * (B + 1)) ^ j
  have hB1 : 0 ≤ B + 1 := by linarith
  refine ⟨K ^ 2, sq_nonneg K, ?_⟩
  intro L hL
  have hLreal : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hS0 : 0 ≤ schurEnvelope d (L + 1) B := by
    unfold schurEnvelope
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB1 j)
  have hS : schurEnvelope d (L + 1) B ≤ K * (L : ℝ) ^ d := by
    unfold schurEnvelope K
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hjd : j ≤ d := (Finset.mem_range.mp hj).le
    have hc : ((L + 1).choose j : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ j := by
      exact_mod_cast Nat.choose_le_pow (L + 1) j
    have hbase : ((L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
      push_cast
      linarith
    have hp : ((L + 1 : ℕ) : ℝ) ^ j ≤ (2 * (L : ℝ)) ^ j :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hbase j
    have hLp : (L : ℝ) ^ j ≤ (L : ℝ) ^ d :=
      pow_le_pow_right₀ hLreal hjd
    calc
      _ ≤ (2 * (L : ℝ)) ^ j * (B + 1) ^ j :=
        mul_le_mul_of_nonneg_right (hc.trans hp) (pow_nonneg hB1 j)
      _ = (2 * (B + 1)) ^ j * (L : ℝ) ^ j := by
        simp only [mul_pow]
        ring
      _ ≤ (2 * (B + 1)) ^ j * (L : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left hLp (pow_nonneg (mul_nonneg (by norm_num) hB1) j)
  calc
    _ ≤ (K * (L : ℝ) ^ d) ^ 2 := pow_le_pow_left₀ hS0 hS 2
    _ = _ := by rw [mul_pow, ← pow_mul]

theorem orbitSchurBound : OrbitSchurBound.{u} := by
  intro V _ _ A D d B a v hc hd hB hp hm hv he
  obtain ⟨C, hC, hmajor⟩ := schurEnvelopePolynomial d B hB
  apply orbitPolynomialBound V A D C (d * 2) a v hc hd hC _ _ hv he
  · intro L hL x
    exact (hp L hL x).trans
      (mul_le_mul_of_nonneg_right (hmajor L hL) (sq_nonneg ‖x‖))
  · intro L hL x
    exact (hm L hL x).trans
      (mul_le_mul_of_nonneg_right (hmajor L hL) (sq_nonneg ‖x‖))

end RP.Solution
