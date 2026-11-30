module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Tails
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Decay

/-!
# Instantiating `slit_two_saddle` for the Hankel amplitude (`E3`, `cts:SDV-upper`): amplitude facts

`Aamp δ F k b = (1 - (1-δ) ζ_D b)^{-1/2} · smoothAmp F k b` (the Hankel amplitude of `upperCfu_hankel_of_e1_e2` for
`Im b < 1/2 + η_δ`).  Local, growth and analyticity hypotheses of `slit_two_saddle`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Design

/-- The Hankel amplitude (analytic form, valid on the contour region). -/
noncomputable def Aamp (δ : ℝ) (F : ℂ → ℂ) (k : ℝ) (b : ℂ) : ℂ := gSlit (1 - δ) b * smoothAmp F k b

/-- `LocalAmp` of the full amplitude on a set `S` in the half-region `Re ≥ ρ`, `|Im - 1/2| ≤ 1/20`. -/
lemma localAmp_Aamp {δ B k Mh Mh' ρ : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hρ : 0 < ρ)
    {S : Set ℂ} (hS : ∀ z ∈ S, |z.im - 1 / 2| ≤ 1 / 20 ∧ ρ ≤ z.re)
    (hsm : LocalAmp bandS (Mh + B) (Mh' + B) (smoothAmp F k)) :
    LocalAmp S (1 / 2 * (3 / (1 / 128)) / min (1 / 8) (ρ / 16) + (Mh + B))
      (1 / 2 * ((3 / (1 / 128) / (1 / 128)) / min (1 / 8) (ρ / 16) +
        (3 / (1 / 128)) ^ 2 / min (1 / 8) (ρ / 16) ^ 2) + (Mh' + B)) (Aamp δ F k) := by
  have hcG : 0 < min (1 / 8 : ℝ) (ρ / 16) := lt_min (by norm_num) (by positivity)
  have hS16 : ∀ z ∈ S, |z.im - 1 / 2| ≤ 1 / 16 := fun z hz => (hS z hz).1.trans (by norm_num)
  have hg := localAmp_gSlit (a := 1 - δ) (c := min (1 / 8 : ℝ) (ρ / 16)) (by linarith) (by linarith) hcG hS16
    (fun z hz => norm_one_sub_mul_zetaD_ge (by linarith) (by linarith) hρ (hS z hz).2 (hS16 z hz))
    (fun z hz => one_sub_mul_zetaD_mem_slitPlane (by linarith)
      (mem_imStrip_of_abs_le (ε := 1 / 16) (by norm_num) (hS16 z hz)) (hρ.trans_le (hS z hz).2).ne')
  have hsmS : LocalAmp S (Mh + B) (Mh' + B) (smoothAmp F k) :=
    hsm.mono fun z hz => (hS z hz).1
  exact hg.mul hsmS

/-- Lower bound for `‖1 - (1-δ) ζ_D‖` on the growth region (dip strip or right half-region). -/
lemma norm_G_ge_growth {δ c₀ ρ ud v₁ u₀ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 40) (hc₀ : 0 < c₀)
    (hdip : ∀ b : ℂ, 7 / 16 < b.im → b.im ≤ 1 / 2 + etaDelta δ / 2 →
      c₀ * (min 1 ‖b - Complex.I / 2‖ + δ) ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b‖)
    (hρ : 0 < ρ) (hρv : ρ ≤ v₁) (hud : ud ≤ etaDelta δ / 2) (hu₀ : u₀ ≤ 1 / 32) {w : ℂ}
    (hw : |w.im - 1 / 2| ≤ u₀) (hcase : w.im ≤ 1 / 2 + ud ∨ v₁ ≤ w.re) :
    min c₀ (min (1 / 8) (ρ / 16)) * δ ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD w‖ := by
  have hw' := abs_le.mp hw
  have hmin_pos : 0 < min c₀ (min (1 / 8) (ρ / 16)) := lt_min hc₀ (lt_min (by norm_num) (by positivity))
  rcases hcase with h | h
  · have := hdip w (by linarith) (by linarith)
    calc min c₀ (min (1 / 8) (ρ / 16)) * δ ≤ c₀ * δ := by
          gcongr; exact min_le_left _ _
      _ ≤ c₀ * (min 1 ‖w - Complex.I / 2‖ + δ) := by
          have : 0 ≤ min 1 ‖w - Complex.I / 2‖ := le_min zero_le_one (norm_nonneg _)
          nlinarith
      _ ≤ _ := this
  · have h16 : |w.im - 1 / 2| ≤ 1 / 16 := hw.trans (hu₀.trans (by norm_num))
    have := norm_one_sub_mul_zetaD_ge (a := 1 - δ) (r := ρ) (by linarith) (by linarith) hρ (hρv.trans h) h16
    calc min c₀ (min (1 / 8) (ρ / 16)) * δ ≤ min c₀ (min (1 / 8) (ρ / 16)) * 1 := by
          gcongr; linarith
      _ ≤ min (1 / 8) (ρ / 16) := by rw [mul_one]; exact min_le_right _ _
      _ ≤ _ := this

/-- **Growth of the amplitude on the contour region** (`GrowthHyp` of `slit_two_saddle`), constant `K = 2 (c₁ δ)^{-1/2}`. -/
lemma growth_Aamp {δ B k Mh Mh' c₀ ρ ud v₁ u₀ : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 40) (hc₀ : 0 < c₀)
    (hdip : ∀ b : ℂ, 7 / 16 < b.im → b.im ≤ 1 / 2 + etaDelta δ / 2 →
      c₀ * (min 1 ‖b - Complex.I / 2‖ + δ) ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b‖)
    (hρ : 0 < ρ) (hρv : ρ ≤ v₁) (hud : ud ≤ etaDelta δ / 2) (hu₀ : u₀ ≤ 1 / 32)
    (hsm : LocalAmp bandS (Mh + B) (Mh' + B) (smoothAmp F k)) {b₀ : ℂ} (hb₀ : |b₀.im - 1 / 2| ≤ 1 / 20)
    (hb₀re : ρ ≤ b₀.re) {w : ℂ} (hw : |w.im - 1 / 2| ≤ u₀) (hcase : w.im ≤ 1 / 2 + ud ∨ v₁ ≤ w.re) :
    ‖Aamp δ F k w‖ ≤ 2 * (min c₀ (min (1 / 8) (ρ / 16)) * δ) ^ (-(1 / 2 : ℝ)) * ‖Aamp δ F k b₀‖ *
      Real.exp ((Mh + B) * ‖w - b₀‖) := by
  have hc₁ : 0 < min c₀ (min (1 / 8) (ρ / 16)) * δ :=
    mul_pos (lt_min hc₀ (lt_min (by norm_num) (by positivity))) hδ0
  have hwG := norm_G_ge_growth hδ0 hδ1 hc₀ hdip hρ hρv hud hu₀ hw hcase
  have hgw : ‖gSlit (1 - δ) w‖ ≤ (min c₀ (min (1 / 8) (ρ / 16)) * δ) ^ (-(1 / 2 : ℝ)) :=
    norm_gSlit_le hc₁ hwG
  -- lower bound of `‖g b₀‖`
  have hb₀16 : |b₀.im - 1 / 2| ≤ 1 / 16 := hb₀.trans (by norm_num)
  have hb₀G : ρ ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b₀‖ ∨ True := Or.inr trivial
  have hG0 := norm_one_sub_mul_zetaD_ge (a := 1 - δ) (r := ρ) (by linarith) (by linarith) hρ hb₀re hb₀16
  have hGpos : 0 < ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b₀‖ :=
    lt_of_lt_of_le (lt_min (by norm_num) (by positivity)) hG0
  have hz3 : ‖zetaD b₀‖ ≤ 3 := norm_zetaD_le_three (lt_of_le_of_lt hb₀ (by norm_num))
  have hG4 : ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b₀‖ ≤ 4 := by
    calc ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b₀‖ ≤ ‖(1 : ℂ)‖ + ‖((1 - δ : ℝ) : ℂ) * zetaD b₀‖ := norm_sub_le _ _
      _ ≤ 1 + 3 := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          nlinarith [norm_nonneg (zetaD b₀)]
      _ = 4 := by norm_num
  have hg0 : (1 / 2 : ℝ) ≤ ‖gSlit (1 - δ) b₀‖ := by
    rw [norm_gSlit (norm_pos_iff.mp hGpos)]
    have : (4 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b₀‖ ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hGpos hG4 (by norm_num)
    have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hgne : gSlit (1 - δ) b₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hg0)
  -- growth of the smooth factor
  have hwS : w ∈ bandS := by
    show |w.im - 1 / 2| ≤ 1 / 20
    exact hw.trans (hu₀.trans (by norm_num))
  have hh := amplitude_growth_le_S bandS_convex hsm (b₀ := b₀) (b := w) hb₀ hwS
  have hAb : ‖Aamp δ F k b₀‖ = ‖gSlit (1 - δ) b₀‖ * ‖smoothAmp F k b₀‖ := by
    unfold Aamp; rw [norm_mul]
  have hsmb : ‖smoothAmp F k b₀‖ ≤ 2 * ‖Aamp δ F k b₀‖ := by
    rw [hAb]
    have : 0 ≤ ‖smoothAmp F k b₀‖ := norm_nonneg _
    nlinarith
  unfold Aamp
  rw [norm_mul]
  calc ‖gSlit (1 - δ) w‖ * ‖smoothAmp F k w‖
      ≤ (min c₀ (min (1 / 8) (ρ / 16)) * δ) ^ (-(1 / 2 : ℝ)) *
        (‖smoothAmp F k b₀‖ * Real.exp ((Mh + B) * ‖w - b₀‖)) :=
        mul_le_mul hgw hh (norm_nonneg _) (Real.rpow_nonneg hc₁.le _)
    _ ≤ (min c₀ (min (1 / 8) (ρ / 16)) * δ) ^ (-(1 / 2 : ℝ)) *
        ((2 * ‖gSlit (1 - δ) b₀ * smoothAmp F k b₀‖) * Real.exp ((Mh + B) * ‖w - b₀‖)) := by
        gcongr
        rw [norm_mul, ← hAb] at *
        exact hsmb
    _ = _ := by ring

lemma analyticAt_Aamp {δ B k Mh Mh' : ℝ} {F : ℂ → ℂ}
    (hsm : LocalAmp bandS (Mh + B) (Mh' + B) (smoothAmp F k)) {z : ℂ} (hz : |z.im - 1 / 2| ≤ 1 / 20)
    (hs : 1 - ((1 - δ : ℝ) : ℂ) * zetaD z ∈ Complex.slitPlane) : AnalyticAt ℂ (Aamp δ F k) z :=
  (analyticAt_gSlit (mem_imStrip_of_abs_le (ε := 1 / 20) (by norm_num) hz) hs).mul (hsm.holo z hz)

/-- Slit-plane membership of `1 - (1-δ) ζ_D` on the dip strip. -/
lemma slit_mem_dip {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {z : ℂ} (hz0 : 0 < z.im)
    (hz1 : z.im < 1 / 2 + etaDelta δ) : 1 - ((1 - δ : ℝ) : ℂ) * zetaD z ∈ Complex.slitPlane :=
  one_sub_one_sub_delta_zetaD_mem_slitPlane hδ0 hδ1 hz0 hz1

/-- Decay of the amplitude on and below the edge. -/
lemma norm_Aamp_decay {δ B k Mh Mh' c₀ K₀ : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 40) (hc₀ : 0 < c₀)
    (hdip : ∀ b : ℂ, 7 / 16 < b.im → b.im ≤ 1 / 2 + etaDelta δ / 2 →
      c₀ * (min 1 ‖b - Complex.I / 2‖ + δ) ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b‖)
    (hk : 0 < k) (hF : ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → ‖F b‖ ≤ B)
    (hK₀ : ∀ {F : ℂ → ℂ} {B k : ℝ}, 0 < k → (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → ‖F b‖ ≤ B) →
      ∀ b ∈ bandUpper (1 / 16), ‖smoothAmp F k b‖ ≤ K₀ * Real.exp B * Real.exp (-(2 * π * |b.re|)))
    {b : ℂ} (hb : |b.im - 1 / 2| ≤ 1 / 32) (hb2 : b.im ≤ 1 / 2) :
    ‖Aamp δ F k b‖ ≤ (c₀ * δ) ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B) * Real.exp (-(2 * π * |b.re|)) := by
  have hb' := abs_le.mp hb
  have hG : c₀ * δ ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b‖ := by
    have := hdip b (by linarith) (by linarith [etaDelta_mem hδ0 (by linarith : δ < 1 / 4)])
    have h0 : 0 ≤ min 1 ‖b - Complex.I / 2‖ := le_min zero_le_one (norm_nonneg _)
    nlinarith
  have hg := norm_gSlit_le (mul_pos hc₀ hδ0) hG
  have hs := hK₀ hk hF b (show |b.im - 1 / 2| < 1 / 16 by
    exact lt_of_le_of_lt hb (by norm_num))
  unfold Aamp
  rw [norm_mul]
  calc ‖gSlit (1 - δ) b‖ * ‖smoothAmp F k b‖
      ≤ (c₀ * δ) ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B * Real.exp (-(2 * π * |b.re|))) :=
        mul_le_mul hg hs (norm_nonneg _) (Real.rpow_nonneg (mul_pos hc₀ hδ0).le _)
    _ = _ := by ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
