module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPterm
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatAssembly

/-! # A5 step (3b): abstract combination of the comb side and the hat side

* `lg_integrable`: `u · g(v)` is interval integrable across the point `v = 0`, where `g(v) = √π (2^{2/3} v)^{-1/2} 1_{v>0}` has the integrable
  singularity `(x - x_0)^{-1/2}` (same technique as `UpperA5HatPterm.dv_integrable`).
* `comb_abstract`: pure bookkeeping.  With `R' = hX - Lg + T` (the remainder of `window_remainder_window`), the sum `Σ`, and the four estimates
  `∫_lo^hi R'`, `∫_lo^{x_1} T`, `∫_{x_1}^hi (Gx - T)`, `Σ - ∫_{x_1}^hi Gx`:
  `|Σ + ∫_lo^hi hX - ∫_lo^hi Lg| ≤ B_1 + B_2 + B_3 + B_4`.
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatComb

open UpperDesign FormalResearch.Special UpperA5HatPterm UpperA5HatAssembly

theorem measurable_gfin : Measurable gfin := by
  unfold gfin
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

theorem lg_integrable {lo x0 hi : ℝ} (hl : lo ≤ x0) (hh : x0 ≤ hi) {v u : ℝ → ℝ} {m0 Bu : ℝ} (hm0 : 0 < m0)
    (hvc : ContinuousOn v (Icc lo hi)) (huc : ContinuousOn u (Icc lo hi))
    (hlow : ∀ x ∈ Icc x0 hi, m0 * (x - x0) ≤ v x) (hneg : ∀ x ∈ Icc lo x0, v x ≤ 0)
    (hu : ∀ x ∈ Icc lo hi, |u x| ≤ Bu) :
    IntervalIntegrable (fun x => u x * gfin (v x)) volume lo hi := by
  have hab : lo ≤ hi := hl.trans hh
  have hBu : 0 ≤ Bu := (abs_nonneg _).trans (hu lo ⟨le_rfl, hab⟩)
  have hmeas : AEStronglyMeasurable (fun x => u x * gfin (v x)) (volume.restrict (Icc lo hi)) :=
    (huc.aestronglyMeasurable measurableSet_Icc).mul
      ((measurable_gfin.comp_aemeasurable (hvc.aemeasurable measurableSet_Icc)).aestronglyMeasurable)
  have hleft : IntervalIntegrable (fun x => u x * gfin (v x)) volume lo x0 := by
    refine intInt_of_dom hl (g := fun _ => 0) intervalIntegrable_const (hmeas.mono_set (Icc_subset_Icc le_rfl hh))
      fun x hx => ?_
    have := hneg x ⟨hx.1.le, hx.2⟩
    simp [gfin, not_lt.mpr this]
  have hright : IntervalIntegrable (fun x => u x * gfin (v x)) volume x0 hi := by
    set A : ℝ := √π * ((2 : ℝ) ^ (2 / 3 : ℝ) * m0) ^ (-(1 / 2) : ℝ) with hA
    have hg : IntervalIntegrable (fun x : ℝ => Bu * (A * (x - x0) ^ (-(1 / 2) : ℝ))) volume x0 hi :=
      ((integrable_sub_rpow_half x0 hi).const_mul A).const_mul Bu
    refine intInt_of_dom hh hg (hmeas.mono_set (Icc_subset_Icc hl le_rfl)) fun x hx => ?_
    have hxI : x ∈ Icc lo hi := ⟨hl.trans hx.1.le, hx.2⟩
    have hxp : 0 < x - x0 := sub_pos.mpr hx.1
    have hvx : m0 * (x - x0) ≤ v x := hlow x ⟨hx.1.le, hx.2⟩
    have hvp : 0 < v x := lt_of_lt_of_le (by positivity) hvx
    have hβ : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have e : ((2 : ℝ) ^ (2 / 3 : ℝ) * v x) ^ (-(1 / 2) : ℝ) ≤
        ((2 : ℝ) ^ (2 / 3 : ℝ) * (m0 * (x - x0))) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith only [hvx, hβ]) (by norm_num)
    rw [← mul_assoc, Real.mul_rpow (by positivity) hxp.le] at e
    have hgv : gfin (v x) ≤ A * (x - x0) ^ (-(1 / 2) : ℝ) := by
      simp only [gfin, hvp, ite_true, hA]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)
    have hg0 : 0 ≤ gfin (v x) := by simp only [gfin, hvp, ite_true]; positivity
    rw [abs_mul, abs_of_nonneg hg0]
    exact mul_le_mul (hu x hxI) hgv hg0 hBu
  exact hleft.trans hright

theorem comb_abstract {lo x1 hi : ℝ} (hlx : lo ≤ x1) (hxh : x1 ≤ hi) {hX Lg Tf Rp Gx : ℝ → ℝ} {S B1 B2 B3 B4 : ℝ}
    (hRp : ∀ x ∈ Icc lo hi, Rp x = hX x - Lg x + Tf x)
    (hhX : IntervalIntegrable hX volume lo hi) (hLg : IntervalIntegrable Lg volume lo hi)
    (hT : IntervalIntegrable Tf volume lo hi) (hGx : IntervalIntegrable Gx volume x1 hi)
    (hR : |∫ x in lo..hi, Rp x| ≤ B1) (hTs : |∫ x in lo..x1, Tf x| ≤ B2)
    (hGT : |∫ x in x1..hi, (Gx x - Tf x)| ≤ B3) (hS : |S - ∫ x in x1..hi, Gx x| ≤ B4) :
    |S + (∫ x in lo..hi, hX x) - ∫ x in lo..hi, Lg x| ≤ B1 + B2 + B3 + B4 := by
  have hlh : lo ≤ hi := hlx.trans hxh
  have hRi : ∫ x in lo..hi, Rp x = (∫ x in lo..hi, hX x) - (∫ x in lo..hi, Lg x) + ∫ x in lo..hi, Tf x := by
    rw [← intervalIntegral.integral_sub hhX hLg, ← intervalIntegral.integral_add (hhX.sub hLg) hT]
    exact intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hlh] at hx; exact hRp x hx
  have hT1 : IntervalIntegrable Tf volume lo x1 :=
    hT.mono_set (by rw [uIcc_of_le hlx, uIcc_of_le hlh]; exact Icc_subset_Icc le_rfl hxh)
  have hT2 : IntervalIntegrable Tf volume x1 hi :=
    hT.mono_set (by rw [uIcc_of_le hxh, uIcc_of_le hlh]; exact Icc_subset_Icc hlx le_rfl)
  have hsplit := integral_add_adjacent_intervals hT1 hT2
  have hGT' : ∫ x in x1..hi, (Gx x - Tf x) = (∫ x in x1..hi, Gx x) - ∫ x in x1..hi, Tf x :=
    intervalIntegral.integral_sub hGx hT2
  have key : S + (∫ x in lo..hi, hX x) - ∫ x in lo..hi, Lg x =
      (∫ x in lo..hi, Rp x) - (∫ x in lo..x1, Tf x) + (S - ∫ x in x1..hi, Gx x) +
        ∫ x in x1..hi, (Gx x - Tf x) := by
    rw [hGT']; linarith only [hRi, hsplit]
  rw [key]
  have := abs_add_le ((∫ x in lo..hi, Rp x) - (∫ x in lo..x1, Tf x) + (S - ∫ x in x1..hi, Gx x))
    (∫ x in x1..hi, (Gx x - Tf x))
  have h2 := abs_add_le ((∫ x in lo..hi, Rp x) - (∫ x in lo..x1, Tf x)) (S - ∫ x in x1..hi, Gx x)
  have h3 := abs_sub (∫ x in lo..hi, Rp x) (∫ x in lo..x1, Tf x)
  linarith only [this, h2, h3, hR, hTs, hGT, hS]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatComb.lg_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lg_integrable

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatComb.comb_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb_abstract

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatComb
