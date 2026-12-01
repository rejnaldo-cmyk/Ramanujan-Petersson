import RP.OrbitChallenge
import RP.EnergySolution

open scoped BigOperators

set_option warningAsError true

universe u

namespace RP.Solution

open RP.Challenge

theorem orbitShift : OrbitShift.{u} := by
  intro V _ _ r L A v s
  unfold orbitEnergy finiteEnergy window orbitData
  apply Finset.sum_congr rfl
  intro i _
  change bilateralWeight r L i * ‖(A ^ ((0 : ℤ) + (i : ℤ) - (L : ℤ))) ((A ^ s) v)‖ ^ 2 =
    bilateralWeight r L i * ‖(A ^ (s + (i : ℤ) - (L : ℤ))) v‖ ^ 2
  rw [← LinearEquiv.mul_apply, ← zpow_add]
  have h : (0 : ℤ) + (i : ℤ) - (L : ℤ) + s =
      s + (i : ℤ) - (L : ℤ) := by omega
  rw [h]

theorem orbitCenter : OrbitCenter.{u} := by
  intro V _ _ r L A v hr
  have h := energyCenter r L (orbitData A v) 0 hr
    (fun n => sq_nonneg (‖(A ^ n) v‖))
  simpa [orbitEnergy, orbitData] using h

theorem orbitInvariant : OrbitInvariant.{u} := by
  intro V _ _ r L A D hc hd v
  unfold orbitEnergy finiteEnergy window orbitData
  apply Finset.sum_congr rfl
  intro i _
  change bilateralWeight r L i * ‖(A ^ ((0 : ℤ) + (i : ℤ) - (L : ℤ))) (D v)‖ ^ 2 =
    bilateralWeight r L i * ‖(A ^ ((0 : ℤ) + (i : ℤ) - (L : ℤ))) v‖ ^ 2
  rw [← LinearEquiv.mul_apply, (hc.zpow_left _).eq, LinearEquiv.mul_apply, hd]

theorem orbitHomogeneity : OrbitHomogeneity.{u} := by
  intro V _ _ r L A a v
  unfold orbitEnergy finiteEnergy window orbitData
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change bilateralWeight r L i * ‖(A ^ ((0 : ℤ) + (i : ℤ) - (L : ℤ))) (a • v)‖ ^ 2 =
    ‖a‖ ^ 2 * (bilateralWeight r L i * ‖(A ^ ((0 : ℤ) + (i : ℤ) - (L : ℤ))) v‖ ^ 2)
  rw [map_smul, norm_smul, mul_pow]
  ring

theorem orbitAddBound : OrbitAddBound.{u} := by
  intro V _ _ r L A v w hr
  unfold orbitEnergy finiteEnergy window orbitData
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let T := A ^ ((0 : ℤ) + (i : ℤ) - (L : ℤ))
  have h := norm_add_le (T v) (T w)
  have hn : 0 ≤ ‖T v + T w‖ := norm_nonneg _
  have hs : ‖T v + T w‖ ^ 2 ≤ (‖T v‖ + ‖T w‖) ^ 2 := by
    exact pow_le_pow_left₀ hn h 2
  have hq : (‖T v‖ + ‖T w‖) ^ 2 ≤ 2 * (‖T v‖ ^ 2 + ‖T w‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖T v‖ - ‖T w‖)]
  have hw : 0 ≤ bilateralWeight r L i :=
    mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _)
  change bilateralWeight r L i * ‖T (v + w)‖ ^ 2 ≤
    2 * (bilateralWeight r L i * ‖T v‖ ^ 2 +
      bilateralWeight r L i * ‖T w‖ ^ 2)
  rw [map_add]
  calc
    _ ≤ bilateralWeight r L i * (2 * (‖T v‖ ^ 2 + ‖T w‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (hs.trans hq) hw
    _ = _ := by ring

theorem orbitFiniteBound : OrbitFiniteBound.{u} := by
  intro V _ _ r L A D B a v hr hr1 hB hc hd hplus hminus hv he
  let E := orbitEnergy r L A
  have hcenter : ‖v‖ ^ 2 ≤ E v := orbitCenter V r L A v hr.le
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hpos : 0 < E v := lt_of_lt_of_le (pow_pos hnorm _) hcenter
  have hs := energyShifts r L (orbitData A v) 0 hr.le hr1
    (fun n => sq_nonneg (‖(A ^ n) v‖))
  have hf : E (A v) = finiteEnergy r L (orbitData A v) 1 := by
    simpa only [zpow_one] using orbitShift V r L A v 1
  have hb : E (A.symm v) = finiteEnergy r L (orbitData A v) (-1) := by
    simpa only [zpow_neg_one] using orbitShift V r L A v (-1)
  have hp : r * E (A v) ≤ E v + r * (r ^ L * ‖(A ^ ((L : ℤ) + 1)) v‖ ^ 2) := by
    rw [hf]
    simpa [E, orbitEnergy, orbitData] using hs.1
  have hm : r * E (A.symm v) ≤ E v + r * (r ^ L * ‖(A ^ (-(L : ℤ) - 1)) v‖ ^ 2) := by
    rw [hb]
    simpa [E, orbitEnergy, orbitData] using hs.2
  have hw : 0 ≤ r ^ L := pow_nonneg hr.le _
  have hbp := (hplus v).trans (mul_le_mul_of_nonneg_left hcenter hB)
  have hbm := (hminus v).trans (mul_le_mul_of_nonneg_left hcenter hB)
  have hp' : r * E (A v) ≤ E v + r * (r ^ L * (B * E v)) := by
    exact hp.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbp hw) hr.le) _)
  have hm' : r * E (A.symm v) ≤ E v + r * (r ^ L * (B * E v)) := by
    exact hm.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbm hw) hr.le) _)
  have hadd := orbitAddBound V r L A (A v) (D (A.symm v)) hr.le
  change E (A v + D (A.symm v)) ≤ 2 * (E (A v) + E (D (A.symm v))) at hadd
  have hinv : E (D (A.symm v)) = E (A.symm v) :=
    orbitInvariant V r L A D hc hd (A.symm v)
  have hhom : E (a • v) = ‖a‖ ^ 2 * E v :=
    orbitHomogeneity V r L A a v
  rw [he, hhom, hinv] at hadd
  have hscaled := mul_le_mul_of_nonneg_left hadd hr.le
  have hmain : r * (‖a‖ ^ 2 * E v) ≤
      r * (4 * (r⁻¹ + r ^ L * B) * E v) := by
    have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    calc
      _ ≤ 4 * (E v + r * (r ^ L * (B * E v))) := by
        nlinarith only [hscaled, hp', hm']
      _ = _ := by
        calc
          _ = 4 * (r * r⁻¹ * E v + r * (r ^ L * (B * E v))) := by rw [hri, one_mul]
          _ = _ := by ring
  exact (mul_le_mul_right hpos).mp ((mul_le_mul_left hr).mp hmain)

end RP.Solution
