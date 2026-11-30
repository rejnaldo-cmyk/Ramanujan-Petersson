import RP.GelfandChallenge
import RP.CyclicSolution

open Filter
open scoped Topology

set_option warningAsError true

universe u

namespace RP.Solution

open RP.Challenge

theorem gelfandPowerBound : GelfandPowerBound.{u} := by
  intro R _ _ _ T c hT hc
  have hcpos : 0 < c := lt_trans zero_lt_one hc
  have hco : (1 : ENNReal) < ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hcpos).2 hc
  have hev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T).eventually_lt_const
    (hT.trans_lt hco)
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hroot := (ENNReal.ofReal_lt_ofReal_iff hcpos).1 hn
  have hp := Real.rpow_le_rpow
    (Real.rpow_nonneg (norm_nonneg (T ^ n)) (1 / (n : ℝ)))
    hroot.le hnpos.le
  rw [← Real.rpow_mul (norm_nonneg (T ^ n))] at hp
  have he : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp
  rw [he, Real.rpow_one, Real.rpow_natCast] at hp
  exact hp

theorem continuousPowerBridge : ContinuousPowerBridge.{u} := by
  intro V _ _ A T hT n
  induction n with
  | zero =>
      intro x
      rfl
  | succ n ih =>
      intro x
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply,
        LinearEquiv.mul_apply, hT, ih]

theorem gelfandBoundaryBound : GelfandBoundaryBound.{u} := by
  intro V _ _ _ A T S c hT hS hrT hrS hc
  have hp := gelfandPowerBound (V →L[ℂ] V) T c hrT hc
  have hm := gelfandPowerBound (V →L[ℂ] V) S c hrS hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.and hm)
  filter_upwards [eventually_ge_atTop N] with L hL x
  have hLn : N ≤ L + 1 := by omega
  have h := hN (L + 1) hLn
  have hplus : (T ^ (L + 1)) x = (A ^ ((L : ℤ) + 1)) x := by
    rw [continuousPowerBridge V A T hT]
    have hcast : ((L + 1 : ℕ) : ℤ) = (L : ℤ) + 1 := by omega
    have he : (A ^ (L + 1 : ℕ)) = A ^ ((L : ℤ) + 1) := by
      calc
        _ = A ^ ((L + 1 : ℕ) : ℤ) := (zpow_natCast A (L + 1)).symm
        _ = _ := congrArg (fun n : ℤ => A ^ n) hcast
    rw [he]
  have hminus : (S ^ (L + 1)) x = (A ^ (-(L : ℤ) - 1)) x := by
    rw [continuousPowerBridge V A.symm S hS]
    have he : -(L : ℤ) - 1 = -((L + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he, zpow_neg, zpow_natCast]
    change (A⁻¹ ^ (L + 1 : ℕ)) x = ((A ^ (L + 1 : ℕ))⁻¹) x
    rw [inv_pow]
  constructor
  · have hb := ((T ^ (L + 1)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right h.1 (norm_nonneg x))
    rw [hplus] at hb
    calc
      _ ≤ (c ^ (L + 1) * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = _ := by rw [mul_pow]
  · have hb := ((S ^ (L + 1)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right h.2 (norm_nonneg x))
    rw [hminus] at hb
    calc
      _ ≤ (c ^ (L + 1) * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = _ := by rw [mul_pow]

theorem cyclicGelfandBound : CyclicGelfandBound.{u} := by
  intro V _ _ _ A D T S q a v hT hS hrT hrS hc hq hD hv he
  apply limitRemoval
  intro b hb
  let c : ℝ := (1 + b) / 2
  have hc1 : 1 < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hcpos : 0 < c := lt_trans zero_lt_one hc1
  have hb2 : 1 < b ^ 2 := by nlinarith only [hb, sq_nonneg (b - 1)]
  have hbpos : 0 < b ^ 2 := lt_trans zero_lt_one hb2
  let r : ℝ := 1 / b ^ 2
  have hr : 0 < r := div_pos zero_lt_one hbpos
  have hr1 : r < 1 := by
    change 1 / b ^ 2 < 1
    apply (div_lt_iff₀ hbpos).2
    simpa only [one_mul] using hb2
  have hri : r⁻¹ = b ^ 2 := by simp [r, one_div]
  have hratio : r * c ^ 2 < 1 := by
    change 1 / b ^ 2 * c ^ 2 < 1
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_lt_iff₀ hbpos).2
    have hh := mul_pos (sub_pos.mpr hcb) (show 0 < b + c by linarith)
    nlinarith only [hh]
  have hratio0 : 0 ≤ r * c ^ 2 := mul_nonneg hr.le (sq_nonneg c)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hratio0 hratio).const_mul (c ^ 2)
  have ht' : Tendsto (fun L : ℕ => r ^ L * (c ^ (L + 1)) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun L : ℕ => c ^ 2 * (r * c ^ 2) ^ L) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht
    apply h0.congr
    intro L
    calc
      c ^ 2 * (r * c ^ 2) ^ L = c ^ 2 * (r ^ L * (c ^ L) ^ 2) := by
        have hpow : (c ^ 2) ^ L = (c ^ L) ^ 2 := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 L]
        rw [mul_pow, hpow]
      _ = r ^ L * (c ^ (L + 1)) ^ 2 := by
        rw [pow_succ c L, mul_pow]
        ring
  have hconst : Tendsto (fun _ : ℕ => r⁻¹) atTop (𝓝 (r⁻¹)) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun L : ℕ => 4 * (r⁻¹ + r ^ L * (c ^ (L + 1)) ^ 2)) atTop
      (𝓝 (4 * r⁻¹)) := by
    simpa only [add_zero] using (hconst.add ht').const_mul 4
  have hsq : ‖a‖ ^ 2 ≤ 4 * r⁻¹ := by
    apply ge_of_tendsto hlim
    filter_upwards [gelfandBoundaryBound V A T S c hT hS hrT hrS hc1] with L hL
    exact cyclicFiniteBound V r L q A D ((c ^ (L + 1)) ^ 2) a v hr hr1.le
      (sq_nonneg _) hq hD hc (fun x => (hL x).1) (fun x => (hL x).2) hv he
  rw [hri] at hsq
  by_contra! hbad
  have hpos : 0 < ‖a‖ + 2 * b := by linarith [norm_nonneg a]
  have hprod := mul_pos (sub_pos.mpr hbad) hpos
  nlinarith only [hprod, hsq]

end RP.Solution
