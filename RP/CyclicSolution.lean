import RP.CyclicChallenge
import RP.LimitSolution

open scoped BigOperators Topology
open Filter

set_option warningAsError true

universe u

namespace RP.Solution

open RP.Challenge

theorem cyclicInvariant : CyclicInvariant.{u} := by
  intro V _ _ q D f v hq
  unfold cyclicSum
  calc
    _ = ∑ j ∈ Finset.range q, f ((D ^ (j + 1)) v) := by
      apply Finset.sum_congr rfl
      intro j _
      change f ((D ^ j) (D v)) = f ((D ^ (j + 1)) v)
      rw [pow_succ, LinearEquiv.mul_apply]
    _ = _ := by
      cases q with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ (fun j => f ((D ^ (j + 1)) v)) n,
          Finset.sum_range_succ' (fun j => f ((D ^ j) v)) n]
        have hend : f ((D ^ (n + 1)) v) = f ((D ^ (0 : ℕ)) v) := by
          rw [show D ^ (n + 1) = 1 from hq, pow_zero]
        simpa only [hend]

theorem cyclicCenter : CyclicCenter.{u} := by
  intro V _ _ q D f v hq hf
  unfold cyclicSum
  have hm : 0 ∈ Finset.range q := Finset.mem_range.mpr hq
  have h := Finset.single_le_sum (f := fun j => f ((D ^ j) v))
    (fun j _ => hf ((D ^ j) v)) hm
  simpa using h

theorem cyclicLiftBound : CyclicLiftBound.{u} := by
  intro V _ _ q D T f c hc hf v
  unfold cyclicSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change f ((D ^ j) (T v)) ≤ c * f ((D ^ j) v)
  rw [← LinearEquiv.mul_apply, (hc.symm.pow_left j).eq, LinearEquiv.mul_apply]
  exact hf ((D ^ j) v)

theorem orbitStepBounds : OrbitStepBounds.{u} := by
  intro V _ _ r L A B hr hr1 hB hp hm v
  let E := orbitEnergy r L A
  have hcenter : ‖v‖ ^ 2 ≤ E v := orbitCenter V r L A v hr.le
  have hs := energyShifts r L (orbitData A v) 0 hr.le hr1
    (fun n => sq_nonneg (‖(A ^ n) v‖))
  have hf : E (A v) = finiteEnergy r L (orbitData A v) 1 := by
    simpa only [zpow_one] using orbitShift V r L A v 1
  have hb : E (A.symm v) = finiteEnergy r L (orbitData A v) (-1) := by
    simpa only [zpow_neg_one] using orbitShift V r L A v (-1)
  have hp0 : r * E (A v) ≤ E v + r * (r ^ L * ‖(A ^ ((L : ℤ) + 1)) v‖ ^ 2) := by
    rw [hf]
    simpa [E, orbitEnergy, orbitData] using hs.1
  have hm0 : r * E (A.symm v) ≤ E v + r * (r ^ L * ‖(A ^ (-(L : ℤ) - 1)) v‖ ^ 2) := by
    rw [hb]
    simpa [E, orbitEnergy, orbitData] using hs.2
  have hw : 0 ≤ r ^ L := pow_nonneg hr.le _
  have hbp := (hp v).trans (mul_le_mul_of_nonneg_left hcenter hB)
  have hbm := (hm v).trans (mul_le_mul_of_nonneg_left hcenter hB)
  have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have heq : E v + r * (r ^ L * (B * E v)) =
      r * ((r⁻¹ + r ^ L * B) * E v) := by
    calc
      _ = r * r⁻¹ * E v + r * (r ^ L * (B * E v)) := by rw [hri, one_mul]
      _ = _ := by ring
  constructor
  · apply (mul_le_mul_left hr).mp
    calc
      _ ≤ E v + r * (r ^ L * (B * E v)) := hp0.trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbp hw) hr.le) _)
      _ = _ := heq
  · apply (mul_le_mul_left hr).mp
    calc
      _ ≤ E v + r * (r ^ L * (B * E v)) := hm0.trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbm hw) hr.le) _)
      _ = _ := heq

theorem cyclicFiniteBound : CyclicFiniteBound.{u} := by
  intro V _ _ r L q A D B a v hr hr1 hB hq hD hc hp hm hv he
  let F := orbitEnergy r L A
  let E := cyclicSum q D F
  let c := r⁻¹ + r ^ L * B
  have hcenter (x : V) : ‖x‖ ^ 2 ≤ F x := orbitCenter V r L A x hr.le
  have hnonneg (x : V) : 0 ≤ F x := (sq_nonneg ‖x‖).trans (hcenter x)
  have hpos : 0 < E v := (pow_pos (norm_pos_iff.mpr hv) 2).trans_le
    ((hcenter v).trans (cyclicCenter V q D F v hq hnonneg))
  have hstep := orbitStepBounds V r L A B hr hr1 hB hp hm
  have hfa : E (A v) ≤ c * E v :=
    cyclicLiftBound V q D A F c hc (fun x => (hstep x).1) v
  have hci : Commute A.symm D := by
    exact hc.inv_left
  have hfb : E (A.symm v) ≤ c * E v :=
    cyclicLiftBound V q D A.symm F c hci (fun x => (hstep x).2) v
  have hDinv : E (D (A.symm v)) = E (A.symm v) :=
    cyclicInvariant V q D F (A.symm v) hD
  have hhom : E (a • v) = ‖a‖ ^ 2 * E v := by
    unfold E cyclicSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change F ((D ^ j) (a • v)) = ‖a‖ ^ 2 * F ((D ^ j) v)
    rw [map_smul]
    exact orbitHomogeneity V r L A a ((D ^ j) v)
  have hadd (x y : V) : E (x + y) ≤ 2 * (E x + E y) := by
    unfold E cyclicSum
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    change F ((D ^ j) (x + y)) ≤ 2 * (F ((D ^ j) x) + F ((D ^ j) y))
    rw [map_add]
    exact orbitAddBound V r L A ((D ^ j) x) ((D ^ j) y) hr.le
  have h := hadd (A v) (D (A.symm v))
  rw [he, hhom, hDinv] at h
  have hmain : ‖a‖ ^ 2 * E v ≤ (4 * c) * E v := by
    calc
      _ ≤ 2 * (c * E v + c * E v) :=
        h.trans (mul_le_mul_of_nonneg_left (add_le_add hfa hfb) (by norm_num))
      _ = _ := by ring
  exact (mul_le_mul_right hpos).mp hmain

theorem cyclicSchurBound : CyclicSchurBound.{u} := by
  intro V _ _ A D d q B a v hc hq hD hB hp hm hv he
  obtain ⟨C, hC, hmajor⟩ := schurEnvelopePolynomial d B hB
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
  have hlim : Tendsto (fun L : ℕ => 4 * (r⁻¹ + r ^ L * (C * (L : ℝ) ^ (d * 2)))) atTop
      (𝓝 (4 * r⁻¹)) := by
    simpa only [add_zero] using (hconst.add (polynomialTail r C (d * 2) hr hr1)).const_mul 4
  have hsq : ‖a‖ ^ 2 ≤ 4 * r⁻¹ := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    have hcoef : 0 ≤ C * (L : ℝ) ^ (d * 2) :=
      mul_nonneg hC (pow_nonneg (Nat.cast_nonneg L) _)
    apply cyclicFiniteBound V r L q A D _ a v hr hr1.le hcoef hq hD hc _ _ hv he
    · intro x
      exact (hp L hL x).trans (mul_le_mul_of_nonneg_right (hmajor L hL) (sq_nonneg ‖x‖))
    · intro x
      exact (hm L hL x).trans (mul_le_mul_of_nonneg_right (hmajor L hL) (sq_nonneg ‖x‖))
  rw [hri] at hsq
  by_contra! hbad
  have hpos : 0 < ‖a‖ + 2 * b := by linarith [norm_nonneg a]
  have hprod := mul_pos (sub_pos.mpr hbad) hpos
  nlinarith only [hprod, hsq]

end RP.Solution
