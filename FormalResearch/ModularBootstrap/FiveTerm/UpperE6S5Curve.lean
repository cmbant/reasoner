module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6S5Abs

/-!
# FIVE-U package E6, S5: distance of a site curve to a point

For a curve `s` with `s' ≥ κ m(a)` on `[a - ρ₀, a + ρ₀]` for every `a ∈ [a₀, a₁]`, and a point `x`,
`curve_dist_cases` produces `ã` (a zero of `s - x` if `s - x` has one in `[a₀-ρ₀, a₁+ρ₀]`, otherwise a point
outside `[a₀,a₁]`) with `κ m(a) min(|a - ã|, ρ₀) ≤ |s(a) - x|` on `[a₀,a₁]`; this is the distance hypothesis of
`log_shift`.  Class: proved.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb

lemma slope_ge {s s1 : ℝ → ℝ} {lo hi u v c : ℝ} (hd : ∀ ξ, lo ≤ ξ → ξ ≤ hi → HasDerivAt s (s1 ξ) ξ) (hu : lo ≤ u)
    (huv : u ≤ v) (hv : v ≤ hi) (hs : ∀ ξ ∈ Icc u v, c ≤ s1 ξ) : c * (v - u) ≤ s v - s u := by
  rcases eq_or_lt_of_le huv with h | h
  · subst h; simp
  obtain ⟨ξ, hξ, hd'⟩ := exists_hasDerivAt_eq_slope s s1 h
    (fun x hx => (hd x (hu.trans hx.1) (hx.2.trans hv)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (hu.trans hx.1.le) (hx.2.le.trans hv))
  have := hs ξ ⟨hξ.1.le, hξ.2.le⟩
  have e : s v - s u = s1 ξ * (v - u) := by rw [hd']; field_simp [(sub_pos.mpr h).ne']
  rw [e]
  exact mul_le_mul_of_nonneg_right this (by linarith)

theorem curve_dist_cases {s s1 m : ℝ → ℝ} {a0 a1 ρ0 κ x : ℝ} (hρ0 : 0 < ρ0) (hab : a0 ≤ a1) (hκ : 0 ≤ κ)
    (hm0 : ∀ a ∈ Icc a0 a1, 0 ≤ m a)
    (hd : ∀ ξ, a0 - ρ0 ≤ ξ → ξ ≤ a1 + ρ0 → HasDerivAt s (s1 ξ) ξ)
    (hslope : ∀ a ∈ Icc a0 a1, ∀ ξ ∈ Icc (a - ρ0) (a + ρ0), κ * m a ≤ s1 ξ) :
    ∃ ã, (ã ∈ Icc a0 a1 → s ã = x) ∧ ∀ a ∈ Icc a0 a1, κ * m a * min |a - ã| ρ0 ≤ |s a - x| := by
  have hnn : ∀ ξ ∈ Icc (a0 - ρ0) (a1 + ρ0), 0 ≤ s1 ξ := by
    intro ξ hξ
    have key : ∀ a ∈ Icc a0 a1, ξ ∈ Icc (a - ρ0) (a + ρ0) → 0 ≤ s1 ξ := fun a ha h =>
      le_trans (mul_nonneg hκ (hm0 a ha)) (hslope a ha ξ h)
    rcases le_total ξ a0 with h | h
    · exact key a0 ⟨le_rfl, hab⟩ ⟨hξ.1, by linarith⟩
    rcases le_total ξ a1 with h2 | h2
    · exact key ξ ⟨h, h2⟩ ⟨by linarith, by linarith⟩
    · exact key a1 ⟨hab, le_rfl⟩ ⟨by linarith, hξ.2⟩
  have hmono : ∀ u v, a0 - ρ0 ≤ u → u ≤ v → v ≤ a1 + ρ0 → s u ≤ s v := by
    intro u v hu huv hv
    have := slope_ge hd hu huv hv (c := 0) (fun ξ hξ => hnn ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
    linarith
  have hcont : ContinuousOn s (Icc (a0 - ρ0) (a1 + ρ0)) :=
    fun ξ hξ => (hd ξ hξ.1 hξ.2).continuousAt.continuousWithinAt
  have hb : a0 - ρ0 ≤ a1 + ρ0 := by linarith
  -- one-step slope bound of length ρ0 and of length `d ≤ ρ0`
  have step : ∀ a ∈ Icc a0 a1, κ * m a * ρ0 ≤ s (a + ρ0) - s a := by
    intro a ha
    have := slope_ge hd (u := a) (v := a + ρ0) (c := κ * m a) (by linarith [ha.1]) (by linarith) (by linarith [ha.2])
      (fun ξ hξ => hslope a ha ξ ⟨by linarith [hξ.1], hξ.2⟩)
    nlinarith only [this]
  have stepl : ∀ a ∈ Icc a0 a1, κ * m a * ρ0 ≤ s a - s (a - ρ0) := by
    intro a ha
    have := slope_ge hd (u := a - ρ0) (v := a) (c := κ * m a) (by linarith [ha.1]) (by linarith) (by linarith [ha.2])
      (fun ξ hξ => hslope a ha ξ ⟨hξ.1, by linarith [hξ.2]⟩)
    nlinarith only [this]
  by_cases hr : ∃ y ∈ Icc (a0 - ρ0) (a1 + ρ0), s y = x
  · obtain ⟨y, hy, hyx⟩ := hr
    refine ⟨y, fun _ => hyx, fun a ha => ?_⟩
    have hma : 0 ≤ κ * m a := mul_nonneg hκ (hm0 a ha)
    rw [← hyx]
    by_cases hc : |a - y| ≤ ρ0
    · rw [min_eq_left hc]
      have hc' := abs_le.mp hc
      rcases lt_trichotomy a y with h | h | h
      · have := slope_ge hd (u := a) (v := y) (c := κ * m a) (by linarith [ha.1])
          h.le (by linarith [hy.2]) (fun ξ hξ => hslope a ha ξ ⟨by linarith [hξ.1], by linarith [hξ.2, hc'.1]⟩)
        have hp : 0 ≤ κ * m a * (y - a) := mul_nonneg hma (by linarith)
        rw [abs_of_neg (sub_neg.mpr h), abs_of_nonpos (by linarith : s a - s y ≤ 0)]
        linarith
      · subst h; simp
      · have := slope_ge hd (u := y) (v := a) (c := κ * m a) hy.1
          h.le (by linarith [ha.2]) (fun ξ hξ => hslope a ha ξ ⟨by linarith [hξ.1, hc'.2], by linarith [hξ.2]⟩)
        have hp : 0 ≤ κ * m a * (a - y) := mul_nonneg hma (by linarith)
        rw [abs_of_pos (sub_pos.mpr h), abs_of_nonneg (by linarith : 0 ≤ s a - s y)]
        linarith
    · push Not at hc
      rw [min_eq_right hc.le]
      rcases lt_or_gt_of_ne (show a - y ≠ 0 by intro h; rw [h] at hc; simp at hc; linarith) with h | h
      · -- y > a + ρ0
        have h1 : a + ρ0 < y := by
          rw [abs_of_neg h] at hc; linarith
        have := step a ha
        have h2 := hmono (a + ρ0) y (by linarith [ha.1]) h1.le hy.2
        rw [abs_of_nonpos (by linarith [hmono a (a + ρ0) (by linarith [ha.1]) (by linarith) (by linarith [ha.2])] : s a - s y ≤ 0)]
        linarith
      · have h1 : y < a - ρ0 := by
          rw [abs_of_pos h] at hc; linarith
        have := stepl a ha
        have h2 := hmono y (a - ρ0) hy.1 h1.le (by linarith [ha.2])
        have hp0 : 0 ≤ κ * m a * ρ0 := mul_nonneg hma hρ0.le
        rw [abs_of_nonneg (by linarith : 0 ≤ s a - s y)]
        linarith
  · push Not at hr
    by_cases h1 : s (a0 - ρ0) ≤ x
    · have hxs : s (a1 + ρ0) < x := by
        by_contra hcon
        push Not at hcon
        have hx : x ∈ Icc (s (a0 - ρ0)) (s (a1 + ρ0)) := ⟨h1, hcon⟩
        obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc hb hcont hx
        exact hr y hy hyx
      refine ⟨a1 + ρ0 + 1, fun h => by linarith [h.2], fun a ha => ?_⟩
      have hma : 0 ≤ κ * m a := mul_nonneg hκ (hm0 a ha)
      have h1' : min |a - (a1 + ρ0 + 1)| ρ0 ≤ ρ0 := min_le_right _ _
      have h2 := step a ha
      have h3 := hmono (a + ρ0) (a1 + ρ0) (by linarith [ha.1]) (by linarith [ha.2]) le_rfl
      have h4 := hmono a (a + ρ0) (by linarith [ha.1]) (by linarith) (by linarith [ha.2])
      rw [abs_of_nonpos (by linarith : s a - x ≤ 0)]
      nlinarith only [mul_le_mul_of_nonneg_left h1' hma, h2, h3, hxs]
    · push Not at h1
      refine ⟨a0 - ρ0 - 1, fun h => by linarith [h.1], fun a ha => ?_⟩
      have hma : 0 ≤ κ * m a := mul_nonneg hκ (hm0 a ha)
      have h1' : min |a - (a0 - ρ0 - 1)| ρ0 ≤ ρ0 := min_le_right _ _
      have h2 := stepl a ha
      have h3 := hmono (a0 - ρ0) (a - ρ0) le_rfl (by linarith [ha.1]) (by linarith [ha.2])
      have hp0 : 0 ≤ κ * m a * ρ0 := mul_nonneg hma hρ0.le
      rw [abs_of_nonneg (by linarith : 0 ≤ s a - x)]
      nlinarith only [mul_le_mul_of_nonneg_left h1' hma, h2, h3, h1]

lemma strictMonoOn_of_slope {s s1 m : ℝ → ℝ} {a0 a1 ρ0 κ m0 : ℝ} (hρ0 : 0 < ρ0) (hκ : 0 < κ) (hm0 : 0 < m0)
    (hm : ∀ a ∈ Icc a0 a1, m0 ≤ m a)
    (hd : ∀ ξ, a0 - ρ0 ≤ ξ → ξ ≤ a1 + ρ0 → HasDerivAt s (s1 ξ) ξ)
    (hslope : ∀ a ∈ Icc a0 a1, ∀ ξ ∈ Icc (a - ρ0) (a + ρ0), κ * m a ≤ s1 ξ) :
    StrictMonoOn s (Icc a0 a1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a0 a1) (fun ξ hξ =>
    (hd ξ (by linarith [hξ.1]) (by linarith [hξ.2])).continuousAt.continuousWithinAt) ?_
  intro ξ hξ
  rw [interior_Icc] at hξ
  rw [(hd ξ (by linarith [hξ.1]) (by linarith [hξ.2])).deriv]
  have h1 := hslope ξ ⟨hξ.1.le, hξ.2.le⟩ ξ ⟨by linarith, by linarith⟩
  have h2 : 0 < κ * m ξ := mul_pos hκ (lt_of_lt_of_le hm0 (hm ξ ⟨hξ.1.le, hξ.2.le⟩))
  linarith

/-- The logarithm of the distance to `x` is integrable, given the distance bound of `curve_dist_cases`. -/
lemma intervalIntegrable_log_dist {p : ℝ → ℝ} {x ã a0 a1 ρ0 κ m0 : ℝ} (hρ0 : 0 < ρ0) (hκ : 0 < κ) (hm0 : 0 < m0)
    (hab : a0 ≤ a1) (hpc : ContinuousOn p (Icc a0 a1))
    (hp : ∀ a ∈ Icc a0 a1, κ * m0 * min |a - ã| ρ0 ≤ |p a - x|) (hroot : ã ∈ Icc a0 a1 → p ã = x) :
    IntervalIntegrable (fun a => Real.log (|p a - x|)) volume a0 a1 := by
  have hc : ContinuousOn (fun a => |p a - x|) (Icc a0 a1) := (hpc.sub continuousOn_const).abs
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a0) (b := a1)).exists_bound_of_continuousOn hc
  set B' : ℝ := |Real.log (max B 1)| + |Real.log (κ * m0)| + |Real.log ρ0| with hB'
  have hg : IntervalIntegrable (fun a : ℝ => B' + |Real.log (|a - ã|)|) volume a0 a1 :=
    intervalIntegrable_const.add (abs_log_ii ã a0 a1)
  refine hg.mono_fun' ?_ ?_
  · have h1 : AEMeasurable p (volume.restrict (Ι a0 a1)) := by
      rw [uIoc_of_le hab]
      exact (hpc.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
    have h2 : AEMeasurable (fun a => |p a - x|) (volume.restrict (Ι a0 a1)) :=
      continuous_abs.measurable.comp_aemeasurable (h1.sub_const x)
    exact (Real.measurable_log.comp_aemeasurable h2).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ (fun a ha => ?_))
    rw [uIoc_of_le hab] at ha
    have haI : a ∈ Icc a0 a1 := Ioc_subset_Icc_self ha
    have hy0 : 0 ≤ |p a - x| := abs_nonneg _
    have hya := hp a haI
    have hBa : |p a - x| ≤ B := by
      have := hB a haI
      rwa [Real.norm_eq_abs, abs_of_nonneg hy0] at this
    simp only [Real.norm_eq_abs]
    have hA : 0 ≤ |Real.log (|a - ã|)| := abs_nonneg _
    have hA1 : 0 ≤ |Real.log (max B 1)| := abs_nonneg _
    have hA2 : 0 ≤ |Real.log (κ * m0)| := abs_nonneg _
    have hA3 : 0 ≤ |Real.log ρ0| := abs_nonneg _
    by_cases h1 : 1 ≤ |p a - x|
    · have hl : 0 ≤ Real.log (|p a - x|) := Real.log_nonneg h1
      rw [abs_of_nonneg hl]
      have : Real.log (|p a - x|) ≤ Real.log (max B 1) :=
        Real.log_le_log (by linarith) (hBa.trans (le_max_left _ _))
      linarith [le_abs_self (Real.log (max B 1))]
    · push Not at h1
      by_cases hz : |p a - x| = 0
      · rw [hz, Real.log_zero]; simp only [abs_zero]; linarith
      have hypos : 0 < |p a - x| := lt_of_le_of_ne hy0 (Ne.symm hz)
      rw [abs_of_neg (Real.log_neg hypos h1)]
      have hu : 0 < min |a - ã| ρ0 := by
        refine lt_min (abs_pos.mpr ?_) hρ0
        intro h
        have : a = ã := sub_eq_zero.mp (abs_eq_zero.mp (by simpa using h))
        subst this
        apply hz
        rw [hroot haI]; simp
      have h2 : Real.log (κ * m0 * min |a - ã| ρ0) ≤ Real.log (|p a - x|) := Real.log_le_log (by positivity) hya
      rw [Real.log_mul (by positivity) hu.ne', Real.log_mul hκ.ne' hm0.ne'] at h2
      have h3 : |Real.log (min |a - ã| ρ0)| ≤ |Real.log (|a - ã|)| + |Real.log ρ0| := by
        rcases min_choice |a - ã| ρ0 with h | h
        · rw [h]; linarith
        · rw [h]; linarith
      have h4 := neg_abs_le (Real.log κ + Real.log m0)
      have h5 := neg_le_abs (Real.log (min |a - ã| ρ0))
      have h6 := neg_abs_le (Real.log (κ * m0))
      rw [Real.log_mul hκ.ne' hm0.ne'] at h6 hB'
      linarith [le_abs_self (Real.log (min |a - ã| ρ0)), le_abs_self (Real.log κ + Real.log m0)]

lemma intervalIntegrable_realLogT {p : ℝ → ℝ} {x a0 a1 : ℝ} (hx : xiStar ≤ x) (hab : a0 ≤ a1)
    (hpm : StrictMonoOn p (Icc a0 a1)) (hpc : ContinuousOn p (Icc a0 a1)) (hp0 : ∀ a ∈ Icc a0 a1, 0 ≤ p a)
    (hlog : IntervalIntegrable (fun a => Real.log (|p a - x|)) volume a0 a1) :
    IntervalIntegrable (fun a => realLogT x (p a)) volume a0 a1 := by
  obtain ⟨G, hGl, hGe⟩ := hfun_ext hx
  have hL0 : 0 ≤ π + xiStar⁻¹ := by have := xiStar_pos; positivity
  have hGc : Continuous G := lipG_continuous hL0 hGl
  have hGp : IntervalIntegrable (fun a => G (p a)) volume a0 a1 :=
    (hGc.comp_continuousOn hpc).intervalIntegrable_of_Icc hab
  refine (hlog.add hGp).congr_ae ?_
  have haeP := ae_ne_of_strictMono x hpm
  have hae : ∀ᵐ a ∂(volume.restrict (Icc a0 a1)), p a ≠ x ∧ a ∈ Icc a0 a1 := by
    have hae' : ∀ᵐ a ∂(volume.restrict (Icc a0 a1)), a ∈ Icc a0 a1 :=
      (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall (fun a ha => ha))
    filter_upwards [haeP, hae'] with a h1 h2 using ⟨h1, h2⟩
  rw [uIoc_of_le hab]
  have := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self (a := a0) (b := a1)) hae
  filter_upwards [this] with a h
  show Real.log (|p a - x|) + G (p a) = realLogT x (p a)
  rw [hGe _ (hp0 a h.2) h.1]; unfold hfun; rw [abs_sub_comm]; ring

/-- **S5 for two site curves with slope control** (assembly of `s5_abstract` with `curve_dist_cases`).
`p, q` have derivatives `p1, q1 ≥ κ m(a)` on `[a - ρ₀, a + ρ₀]` for each `a ∈ [a₀, a₁]`; `m₀ ≤ m ≤ 1`;
`|p - q| ≤ e m` on `[a₀, a₁]` with `3e ≤ κρ₀`, `3e ≤ κ`, `e ≤ 1/4`; `x ≥ ξ_*` is arbitrary.
Integrability of the potentials is derived (no hypothesis). -/
theorem s5_curves {p q p1 q1 m : ℝ → ℝ} {x a0 a1 ρ0 κ e m0 D : ℝ} (hx : xiStar ≤ x)
    (hρ0 : 0 < ρ0) (hκ : 0 < κ) (he : 0 < e) (he4 : e ≤ 1 / 4) (he3 : 3 * e ≤ κ * ρ0) (he3' : 3 * e ≤ κ)
    (hm0 : 0 < m0) (hab : a0 ≤ a1)
    (hd : ∀ ξ, a0 - ρ0 ≤ ξ → ξ ≤ a1 + ρ0 → HasDerivAt p (p1 ξ) ξ ∧ HasDerivAt q (q1 ξ) ξ)
    (hm : ∀ a ∈ Icc a0 a1, m0 ≤ m a ∧ m a ≤ 1)
    (hslope : ∀ a ∈ Icc a0 a1, ∀ ξ ∈ Icc (a - ρ0) (a + ρ0), κ * m a ≤ p1 ξ ∧ κ * m a ≤ q1 ξ)
    (hpq : ∀ a ∈ Icc a0 a1, |p a - q a| ≤ e * m a)
    (hp0 : ∀ a ∈ Icc a0 a1, 0 ≤ p a) (hq0 : ∀ a ∈ Icc a0 a1, 0 ≤ q a)
    (hD : ∫ a in a0..a1, |p a - q a| ≤ D) :
    |∫ a in a0..a1, (realLogT x (p a) - realLogT x (q a))| ≤
      4 * (2 * e / κ) * Real.log (1 + (a1 - a0) / (2 * e / κ)) + 2 * (2 * e / κ) * (a1 - a0) / ρ0 +
      2 * (2 * e / κ) * (|Real.log (κ * m0)| + 1 + |Real.log (2 * e / κ)|) +
      2 * (3 * e / κ) * (|Real.log (κ * m0)| + 1 + |Real.log (3 * e / κ)|) + (π + xiStar⁻¹) * D := by
  have hm0' : ∀ a ∈ Icc a0 a1, 0 ≤ m a := fun a ha => (hm0.le.trans (hm a ha).1)
  obtain ⟨ã, hr1, hpd⟩ := curve_dist_cases (s := p) (s1 := p1) (m := m) hρ0 hab hκ.le hm0'
    (fun ξ h1 h2 => (hd ξ h1 h2).1) (fun a ha ξ hξ => (hslope a ha ξ hξ).1)
  obtain ⟨ã', hr2, hqd⟩ := curve_dist_cases (s := q) (s1 := q1) (m := m) hρ0 hab hκ.le hm0'
    (fun ξ h1 h2 => (hd ξ h1 h2).2) (fun a ha ξ hξ => (hslope a ha ξ hξ).2)
  have hpm := strictMonoOn_of_slope (s := p) (s1 := p1) (m := m) (m0 := m0) hρ0 hκ hm0 (fun a ha => (hm a ha).1)
    (fun ξ h1 h2 => (hd ξ h1 h2).1) (fun a ha ξ hξ => (hslope a ha ξ hξ).1)
  have hqm := strictMonoOn_of_slope (s := q) (s1 := q1) (m := m) (m0 := m0) hρ0 hκ hm0 (fun a ha => (hm a ha).1)
    (fun ξ h1 h2 => (hd ξ h1 h2).2) (fun a ha ξ hξ => (hslope a ha ξ hξ).2)
  have hpc : ContinuousOn p (Icc a0 a1) := fun ξ hξ =>
    (hd ξ (by linarith [hξ.1]) (by linarith [hξ.2])).1.continuousAt.continuousWithinAt
  have hqc : ContinuousOn q (Icc a0 a1) := fun ξ hξ =>
    (hd ξ (by linarith [hξ.1]) (by linarith [hξ.2])).2.continuousAt.continuousWithinAt
  have hDi : IntervalIntegrable (fun a => |p a - q a|) volume a0 a1 :=
    (hpc.sub hqc).abs.intervalIntegrable_of_Icc hab
  have hpd' : ∀ a ∈ Icc a0 a1, κ * m0 * min |a - ã| ρ0 ≤ |p a - x| := fun a ha =>
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm a ha).1 hκ.le)
      (le_min (abs_nonneg _) hρ0.le)) (hpd a ha)
  have hqd' : ∀ a ∈ Icc a0 a1, κ * m0 * min |a - ã'| ρ0 ≤ |q a - x| := fun a ha =>
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm a ha).1 hκ.le)
      (le_min (abs_nonneg _) hρ0.le)) (hqd a ha)
  have hFp := intervalIntegrable_realLogT hx hab hpm hpc hp0
    (intervalIntegrable_log_dist hρ0 hκ hm0 hab hpc hpd' hr1)
  have hFq := intervalIntegrable_realLogT hx hab hqm hqc hq0
    (intervalIntegrable_log_dist hρ0 hκ hm0 hab hqc hqd' hr2)
  have e1 : 2 * e = κ * (2 * e / κ) := by field_simp
  have e2 : 3 * e = κ * (3 * e / κ) := by field_simp
  have r2ρ : 3 * e / κ ≤ ρ0 := by rw [div_le_iff₀ hκ]; linarith
  have r21 : 3 * e / κ ≤ 1 := by rw [div_le_iff₀ hκ]; linarith
  exact s5_abstract hx hκ he he4 hm0 e1 e2 r2ρ r21 hab hm hpd hqd hr1 hr2 hpq hpm hqm hpc hqc hp0 hq0 hFp hFq hDi hD

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.s5_curves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s5_curves

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
