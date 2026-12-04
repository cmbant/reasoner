module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Tails
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Decay
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuHermitian
public import FormalResearch.ModularBootstrap.Upper.Hankel.HankelOrderPSymm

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
lemma norm_Aamp_decay {δ B k c₀ K₀ : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 40) (hc₀ : 0 < c₀)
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

/-- The amplitude agrees with `upperAmp` (the Hankel amplitude) on `bandUpper (1/16)` below the branch height. -/
lemma Aamp_eq_upperAmp {δ k : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) {b : ℂ}
    (hb : b ∈ bandUpper (1 / 16)) (hlt : b.im < 1 / 2 + etaDelta δ) :
    Aamp δ F k b = upperAmp δ F k b := by
  rw [upperAmp_eq hδ0 hδ1 F k hb hlt]
  rfl

/-- Edge reflection `A(-b̄) = i conj A(b)` of the amplitude. -/
lemma Aamp_reflect {δ k : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) (hk : 0 < k)
    (hF : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) (v : ℝ) :
    Aamp δ F k ((-v : ℂ) + Complex.I / 2) =
      Complex.I * starRingEnd ℂ (Aamp δ F k ((v : ℂ) + Complex.I / 2)) := by
  have hη := (etaDelta_mem hδ0 (by linarith : δ < 1 / 4)).1
  have hb : ((v : ℂ) + Complex.I / 2) ∈ bandUpper (1 / 16) := by
    change |((v : ℂ) + Complex.I / 2).im - 1 / 2| < 1 / 16; simp
  have hb' : ((-v : ℂ) + Complex.I / 2) ∈ bandUpper (1 / 16) := by
    change |(((-v : ℂ) + Complex.I / 2)).im - 1 / 2| < 1 / 16; simp
  have e : (-v : ℂ) + Complex.I / 2 = -starRingEnd ℂ ((v : ℂ) + Complex.I / 2) := by
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.conj_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re,
        Complex.I_re, zero_div, add_zero]
    · simp only [Complex.neg_im, Complex.conj_im, Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im,
        Complex.I_im, neg_neg, zero_add, neg_zero]
  have hlt : ((v : ℂ) + Complex.I / 2).im < 1 / 2 + etaDelta δ := by simp; linarith
  have hlt' : ((-v : ℂ) + Complex.I / 2).im < 1 / 2 + etaDelta δ := by simp; linarith
  rw [Aamp_eq_upperAmp hδ0 hδ1 hb' hlt', Aamp_eq_upperAmp hδ0 hδ1 hb hlt, e]
  exact upperAmp_neg_conj hδ0 hδ1 hk (b := (v : ℂ) + Complex.I / 2) (by simp)
    (by rw [abs_of_pos (by simp)]; simp; linarith) (hF _ (by simp))

/-- Integrability on the edge and vanishing of the closing vertical segments from the decay bound. -/
lemma edge_tails_Aamp {δ B k Mh Mh' C₃ C₄ x n u₀ Cd : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hsm : LocalAmp bandS (Mh + B) (Mh' + B) (smoothAmp F k))
    (hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke) (hx : xiStar < x) (hn : 0 < n)
    (hu₀ : 0 ≤ u₀) (hu₀1 : u₀ ≤ 1 / 32)
    (hdec : ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 32 → b.im ≤ 1 / 2 →
      ‖Aamp δ F k b‖ ≤ Cd * Real.exp (-(2 * π * |b.re|))) :
    Integrable (fun v : ℝ => saddleIntegrand edgePhi0Blaschke x n (Aamp δ F k) ((v : ℂ) + Complex.I / 2)) ∧
    Tendsto (fun R : ℝ => ∫ t in (1 / 2 - u₀ : ℝ)..(1 / 2),
      saddleIntegrand edgePhi0Blaschke x n (Aamp δ F k) ((R : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hη := (etaDelta_mem hδ0 hδ1).1
  have hCd : 0 ≤ Cd := by
    have h0 := hdec (Complex.I / 2) (by simp) (by simp)
    have hre : (Complex.I / 2).re = 0 := by simp
    rw [hre, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  refine ⟨?_, ?_⟩
  · have hAcont : Continuous (fun v : ℝ => Aamp δ F k ((v : ℂ) + Complex.I / 2)) := by
      refine continuous_iff_continuousAt.mpr fun v => ?_
      have han := analyticAt_Aamp (δ := δ) hsm (z := (v : ℂ) + Complex.I / 2) (by simp)
        (slit_mem_dip hδ0 hδ1 (by simp) (by simp; linarith))
      exact han.continuousAt.comp (f := fun v : ℝ => (v : ℂ) + Complex.I / 2) (by fun_prop)
    have hφcont : Continuous (fun v : ℝ => phiX edgePhi0Blaschke x ((v : ℂ) + Complex.I / 2)) :=
      (phiX_analyticOnNhd hΦ x).continuousOn.comp_continuous (by fun_prop)
        fun v => mem_edgeStrip_edge (by norm_num) v
    have hcont : Continuous (fun v : ℝ => saddleIntegrand edgePhi0Blaschke x n (Aamp δ F k)
        ((v : ℂ) + Complex.I / 2)) := by
      unfold saddleIntegrand
      exact (continuous_const.mul hAcont).mul (Complex.continuous_exp.comp (continuous_const.mul hφcont))
    refine (integrable_exp_neg_abs.const_mul Cd).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [saddleIntegrand_norm, phiX_re_edge hΦ x v, mul_zero, Real.exp_zero, mul_one]
    refine (hdec _ (by simp) (by simp)).trans ?_
    simp only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re, zero_div, add_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCd
    have : |v| ≤ 2 * π * |v| := by nlinarith [abs_nonneg v, Real.pi_gt_three]
    linarith
  · refine vert_tendsto (E := Cd * Real.exp (n * ((4 * Real.pi / 3) * (1 / 32) * x + C₃ * (1 / 32) ^ 3 / 6)))
      hu₀ (fun R t hR ht1 ht2 => ?_)
    rw [saddleIntegrand_norm]
    have hA := hdec ((R : ℂ) + (t : ℂ) * Complex.I) (by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, mul_one, mul_zero, zero_add]
      rw [abs_le]; constructor <;> linarith) (by simpa using ht2)
    have hφ := phiX_re_strip_le (by norm_num : (0 : ℝ) < 1 / 32) hΦ hx R t (by linarith) ht2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, sub_zero, mul_one, add_zero, abs_of_nonneg hR] at hA
    calc ‖Aamp δ F k ((R : ℂ) + (t : ℂ) * Complex.I)‖ *
          Real.exp (n * (phiX edgePhi0Blaschke x ((R : ℂ) + (t : ℂ) * Complex.I)).re)
        ≤ (Cd * Real.exp (-(2 * π * R))) *
          Real.exp (n * ((4 * Real.pi / 3) * (1 / 32) * x + C₃ * (1 / 32) ^ 3 / 6)) :=
          mul_le_mul hA (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hφ hn.le)) (Real.exp_pos _).le
            (by positivity)
      _ ≤ (Cd * Real.exp (-R)) * Real.exp (n * ((4 * Real.pi / 3) * (1 / 32) * x + C₃ * (1 / 32) ^ 3 / 6)) := by
          gcongr
          nlinarith [Real.pi_gt_three]
      _ = _ := by ring

/-- Data of the comb remainder `F` used by the amplitude. -/
structure CombData (B : ℝ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F (bandUpper (1 / 8))
  bd : ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → ‖F b‖ ≤ B ∧ ‖deriv F b‖ ≤ B ∧ ‖deriv (deriv F) b‖ ≤ B
  herm : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)

/-- `m_x ≥ c_r` for `x ≥ ξ_* + r`. -/
lemma mX_ge {cm r x : ℝ} (hr : 0 < r) (hcm : 0 ≤ cm) (hmcube : ∀ x : ℝ, xiStar < x → cm * min 1 ((x - xiStar) ^ (3 / 2 : ℝ)) ≤ mX x ^ 3)
    (hx : xiStar + r ≤ x) : cm * min 1 (r ^ (3 / 2 : ℝ)) ≤ mX x := by
  have hx' : xiStar < x := by linarith
  have hm := mX_pos hx'
  have hm1 := mX_le_one x
  have h1 := hmcube x hx'
  have h2 : r ^ (3 / 2 : ℝ) ≤ (x - xiStar) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hr.le (by linarith) (by norm_num)
  calc cm * min 1 (r ^ (3 / 2 : ℝ)) ≤ cm * min 1 ((x - xiStar) ^ (3 / 2 : ℝ)) := by
        gcongr
    _ ≤ mX x ^ 3 := h1
    _ ≤ mX x := by
        have : mX x ^ 3 ≤ mX x * 1 := by nlinarith [mul_pos hm hm, sq_nonneg (mX x)]
        linarith

set_option maxHeartbeats 2000000 in
/-- **Descent for the Hankel amplitude.**  `slit_two_saddle` instantiated for `Aamp δ F k`, with explicit constants
(depending on the separation `r` of `x` from `ξ_*` and on the bound `B` of the comb remainder only), `ud = η_δ/4`. -/
theorem e3_descent (r B : ℝ) (hr : 0 < r) (hB : 0 ≤ B) :
    ∃ C₃ M M' N₀ C c₁ K₀ : ℝ, 0 ≤ C₃ ∧ 0 ≤ M ∧ 0 ≤ M' ∧ 1 ≤ N₀ ∧ 0 ≤ C ∧ 0 < c₁ ∧ 0 < K₀ ∧
    ∀ {δ n x k : ℝ} {F : ℂ → ℂ}, 0 < δ → δ < 1 / 40 → xiStar + r ≤ x → 0 < n → k = 4 * π * n * x / 3 →
      8 ≤ k → CombData B F → N₀ ≤ n * mX x ^ 3 → 8 * M ≤ n * (etaDelta δ / 4) * mX x →
      etaDelta δ / 4 ≤ saddleU₀ (1 / 32) C₃ M M' x →
      ∃ err : ℝ,
        |err| ≤ C / (n * mX x ^ 3) +
          (2 * (c₁ * δ) ^ (-(1 / 2 : ℝ))) *
            (2 * (Real.exp (-(π / 2 * n * (etaDelta δ / 4) * slopeX x) * saddleU₀ (1 / 32) C₃ M M' x) /
                (π / 2 * n * (etaDelta δ / 4) * slopeX x)) +
              saddleU₀ (1 / 32) C₃ M M' x *
                Real.exp (-(π / 2 * n * (etaDelta δ / 4) * slopeX x) * saddleU₀ (1 / 32) C₃ M M' x) +
              Real.exp (-(1 / 2 * n * alphaX x * saddleU₀ (1 / 32) C₃ M M' x) * saddleU₀ (1 / 32) C₃ M M' x) /
                (1 / 2 * n * alphaX x * saddleU₀ (1 / 32) C₃ M M' x)) /
            √(2 * π / (n * alphaX x)) ∧
        edgeIntegral edgePhi0Blaschke x n (Aamp δ F k) =
          ((2 * ‖Aamp δ F k (bX x)‖ * √(2 * π / (n * alphaX x)) *
            (Real.cos (n * (edgePhi0Blaschke (bX x)).im + k * edgeV x - π / 2 +
              Complex.arg (Aamp δ F k (bX x))) + err) : ℝ) : ℂ) := by
  obtain ⟨C₃, C₄, hΦall⟩ := edgePhaseData_blaschke
  have hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke := hΦall _ (by norm_num) (by norm_num)
  have hI : (Complex.I / 2 : ℂ) ∈ edgeStrip (1 / 32) := by
    show |(Complex.I / 2 : ℂ).im - 1 / 2| ≤ 1 / 32
    norm_num
  have hC₃ : 0 ≤ C₃ := (norm_nonneg _).trans (hΦ.deriv3_bound _ hI)
  have hC₄ : 0 ≤ C₄ := (norm_nonneg _).trans (hΦ.deriv4_bound _ hI)
  obtain ⟨Mh, Mh', hMh, hMh', hsmall⟩ := localAmp_smoothAmp
  obtain ⟨c₀, hc₀, hdipall⟩ := norm_one_sub_one_sub_delta_zetaD_ge
  obtain ⟨cm, hcm, hmcube⟩ := sdv_uniform_mX_cubed
  obtain ⟨K₀, hK₀pos, hK₀⟩ := norm_smoothAmp_le
  set cr : ℝ := cm * min 1 (r ^ (3 / 2 : ℝ)) with hcr
  have hcrpos : 0 < cr := mul_pos hcm (lt_min one_pos (Real.rpow_pos_of_pos hr _))
  set ρ : ℝ := cr / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  set cG : ℝ := min (1 / 8) (ρ / 16) with hcG
  have hcGpos : 0 < cG := lt_min (by norm_num) (by positivity)
  set Mg : ℝ := 1 / 2 * (3 / (1 / 128)) / cG with hMg
  set Mg' : ℝ := 1 / 2 * ((3 / (1 / 128) / (1 / 128)) / cG + (3 / (1 / 128)) ^ 2 / cG ^ 2) with hMg'
  have hMg0 : 0 ≤ Mg := by positivity
  have hMg'0 : 0 ≤ Mg' := by positivity
  set M : ℝ := Mg + (Mh + B) with hM
  set M' : ℝ := Mg' + (Mh' + B) with hM'
  have hM0 : 0 ≤ M := by positivity
  have hM'0 : 0 ≤ M' := by positivity
  obtain ⟨N₀, C, hN₀, hC, hslit⟩ := slit_two_saddle (δ := 1 / 32) (C₃ := C₃) (C₄ := C₄) (M := M) (M' := M')
    (by norm_num) hC₃ hC₄ hM0 hM'0
  set c₁ : ℝ := min c₀ cG with hc₁
  have hc₁pos : 0 < c₁ := lt_min hc₀ hcGpos
  refine ⟨C₃, M, M', N₀, C, c₁, K₀, hC₃, hM0, hM'0, hN₀, hC, hc₁pos, hK₀pos, ?_⟩
  intro δ n x k F hδ0 hδ1 hrx hn hk hk8 hF hN hlarge hudu
  have hx : xiStar < x := by linarith
  have hη := etaDelta_mem hδ0 (by linarith : δ < 1 / 4)
  have hη16 : etaDelta δ < 1 / 16 := etaDelta_lt_one_sixteenth hδ0 (by linarith)
  have hk0 : 0 < k := by linarith
  have hsm : LocalAmp bandS (Mh + B) (Mh' + B) (smoothAmp F k) :=
    hsmall hB hk8 hF.diff (fun b hb => ⟨(hF.bd b hb).2.1, (hF.bd b hb).2.2⟩)
  have hmx : cr ≤ mX x := mX_ge hr hcm.le hmcube hrx
  have hvx : cr ≤ edgeV x := hmx.trans (mX_le_edgeV x)
  have hρv : ρ ≤ edgeV x / 2 := by rw [hρ]; linarith
  have hu₀pos := saddleU₀_pos (C₃ := C₃) (M := M) (M' := M') (by norm_num : (0 : ℝ) < 1 / 32) hx
  have hu₀δ : saddleU₀ (1 / 32) C₃ M M' x ≤ 1 / 32 := saddleU₀_le_delta (by norm_num) hx
  have hℓ20 : saddleLength (1 / 32) C₃ M M' x ≤ 1 / 20 := by
    have h1 := saddleLength_le_sqrt2_mul_delta (δ := 1 / 32) (C₃ := C₃) (M := M) (M' := M') (x := x)
      (by norm_num) hx
    have h2 : √2 ≤ 8 / 5 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    nlinarith
  have hℓv : saddleLength (1 / 32) C₃ M M' x ≤ edgeV x / 2 := by
    unfold saddleLength
    have hd := saddleScaleD_le_half (1 / 32) C₃ M M'
    have hd0 := (saddleScaleD_pos (δ := 1 / 32) C₃ M M' (by norm_num)).le
    have hm := mX_le_edgeV x
    have hm0 := (mX_pos hx).le
    calc saddleScaleD (1 / 32) C₃ M M' * mX x ≤ (1 / 2) * edgeV x := mul_le_mul hd hm hm0 (by norm_num)
      _ = edgeV x / 2 := by ring
  -- the ball
  set S : Set ℂ := closedBall (bX x) (saddleLength (1 / 32) C₃ M M' x) with hSdef
  have hS : ∀ z ∈ S, |z.im - 1 / 2| ≤ 1 / 20 ∧ ρ ≤ z.re := by
    intro z hz
    have hz' : ‖z - bX x‖ ≤ saddleLength (1 / 32) C₃ M M' x := by simpa [hSdef, dist_eq_norm] using hz
    have him : |z.im - 1 / 2| ≤ ‖z - bX x‖ := by
      have := Complex.abs_im_le_norm (z - bX x)
      simpa [bX] using this
    have hre : |z.re - edgeV x| ≤ ‖z - bX x‖ := by
      have := Complex.abs_re_le_norm (z - bX x)
      simpa [bX] using this
    refine ⟨him.trans (hz'.trans hℓ20), ?_⟩
    have := (abs_le.mp (hre.trans hz')).1
    linarith
  have hLA : LocalAmp S M M' (Aamp δ F k) :=
    localAmp_Aamp hδ0 (by linarith) hρpos hS hsm
  have hdipall' : ∀ b : ℂ, 7 / 16 < b.im → b.im ≤ 1 / 2 + etaDelta δ / 2 →
      c₀ * (min 1 ‖b - Complex.I / 2‖ + δ) ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b‖ :=
    fun b h1 h2 => hdipall δ hδ0 hδ1 b h1 h2
  have hb₀ : |(bX x).im - 1 / 2| ≤ 1 / 20 := by simp [bX]
  have hb₀re : ρ ≤ (bX x).re := by simp [bX]; linarith
  have hG : GrowthHyp (1 / 32) C₃ M M' (2 * (c₁ * δ) ^ (-(1 / 2 : ℝ))) x (etaDelta δ / 4) (Aamp δ F k) := by
    intro w hw0 hwim hcase
    have h := growth_Aamp hδ0 hδ1 hc₀ hdipall' hρpos hρv (by linarith) hu₀δ hsm hb₀ hb₀re hwim hcase
    refine h.trans ?_
    gcongr
    rw [hM]; linarith
  subst hk
  -- edge facts
  have hdec : ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 32 → b.im ≤ 1 / 2 →
      ‖Aamp δ F (4 * π * n * x / 3) b‖ ≤
        ((c₀ * δ) ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B)) * Real.exp (-(2 * π * |b.re|)) := fun b hb hb2 =>
    norm_Aamp_decay hδ0 hδ1 hc₀ hdipall' hk0 (fun b hb => (hF.bd b hb).1) hK₀ hb hb2
  obtain ⟨hint, hvert⟩ := edge_tails_Aamp hδ0 (by linarith) hsm hΦ hx hn hu₀pos.le hu₀δ hdec
  have hrefl : ∀ v : ℝ, saddleIntegrand edgePhi0Blaschke x n (Aamp δ F (4 * π * n * x / 3)) ((-v : ℂ) + Complex.I / 2) =
      starRingEnd ℂ (saddleIntegrand edgePhi0Blaschke x n (Aamp δ F (4 * π * n * x / 3)) ((v : ℂ) + Complex.I / 2)) :=
    fun v => saddleIntegrand_reflect hΦ (fun v => phiX_edge_neg hΦ (by norm_num) x v)
      (fun v => Aamp_reflect hδ0 (by linarith) hk0 hF.herm v) v
  have hdip : ∀ z : ℂ, |z.im - 1 / 2| < etaDelta δ / 2 → AnalyticAt ℂ (Aamp δ F (4 * π * n * x / 3)) z := by
    intro z hz
    have h := abs_lt.mp hz
    have hz20 : |z.im - 1 / 2| ≤ 1 / 20 := by
      rw [abs_le]; constructor <;> linarith
    have hs : 1 - ((1 - δ : ℝ) : ℂ) * zetaD z ∈ Complex.slitPlane :=
      slit_mem_dip hδ0 (by linarith) (by linarith) (by linarith)
    exact analyticAt_Aamp (B := B) hsm hz20 hs
  have hright : ∀ z : ℂ, edgeV x / 2 ≤ z.re → |z.im - 1 / 2| ≤ saddleU₀ (1 / 32) C₃ M M' x →
      AnalyticAt ℂ (Aamp δ F (4 * π * n * x / 3)) z := by
    intro z hz1 hz2
    have hz16 : |z.im - 1 / 2| ≤ 1 / 16 := hz2.trans (hu₀δ.trans (by norm_num))
    have hz20 : |z.im - 1 / 2| ≤ 1 / 20 := hz2.trans (hu₀δ.trans (by linarith))
    have hre : z.re ≠ 0 := by
      have := hρpos; have := hρv; intro h0; rw [h0] at hz1; linarith
    have hs : 1 - ((1 - δ : ℝ) : ℂ) * zetaD z ∈ Complex.slitPlane :=
      one_sub_mul_zetaD_mem_slitPlane (by linarith) (mem_imStrip_of_abs_le (ε := 1 / 16) (by norm_num) hz16) hre
    exact analyticAt_Aamp (B := B) hsm hz20 hs
  have hdiag : ∀ t : ℝ, |t| ≤ saddleLength (1 / 32) C₃ M M' x →
      bX x + (t : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) ∈ S := by
    intro t ht
    rw [hSdef, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have : ‖Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))‖ = 1 := by
      rw [show -Complex.I * (Real.pi / 4 : ℂ) = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [this, mul_one]; exact ht
  obtain ⟨err, herr, hedge⟩ := hslit (Φ₀ := edgePhi0Blaschke) (x := x) (n := n)
    (K := 2 * (c₁ * δ) ^ (-(1 / 2 : ℝ))) (ud := etaDelta δ / 4) (h := etaDelta δ / 2)
    (A := Aamp δ F (4 * π * n * x / 3)) (S := S) hx hn hN hΦ (by linarith) hudu (by linarith) (by linarith)
    hlarge hdip hright hG hint hvert hrefl (convex_closedBall _ _) (mem_closedBall_self (by
      have := saddleLength_eq (δ := 1 / 32) (C₃ := C₃) (M := M) (M' := M') (x := x)
      rw [this]; positivity)) hdiag hLA
  exact ⟨err, herr, hedge⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_descent

/-! ### General-weight Hankel amplitude and descent (`D : UpperDatum`) -/

open FormalResearch.ModularBootstrap.Upper.Hankel FormalResearch.ConjSymmetry

/-- General-weight Hankel amplitude (envelope-product form on the edge) (`ctu:strip`, `ctu:smooth-env`). -/
noncomputable def upperAmpOf (D : UpperDatum) (δ : ℝ) (F : ℂ → ℂ) (k : ℝ) (b : ℂ) : ℂ :=
  D.EeExt δ b * Complex.exp (D.DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b) *
    (-Complex.I * b) ^ (D.prob.w - 1) * b ^ (1 / 2 : ℂ) * ampF4Ord (D.prob.w - 1) k b

/-- General-weight Hankel amplitude (analytic form on the contour region). -/
noncomputable def AampOf (D : UpperDatum) (δ : ℝ) (F : ℂ → ℂ) (k : ℝ) (b : ℂ) : ℂ :=
  gSlit (1 - δ) b * smoothAmpOf D F k b

/-- Agreement `AampOf D = upperAmpOf D` on `bandUpper (1/16)` below the branch height `1/2 + η_δ`. -/
lemma AampOf_eq_upperAmpOf (D : UpperDatum) {δ k : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    {b : ℂ} (hb : b ∈ bandUpper (1 / 16)) (hlt : b.im < 1 / 2 + etaDelta δ) :
    AampOf D δ F k b = upperAmpOf D δ F k b := by
  have hfac := D.hEeExt_factor hδ0 hδ1 hb hlt
  unfold AampOf smoothAmpOf upperAmpOf gSlit
  have hexp : Complex.exp (D.DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b) =
      Complex.exp (D.DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b) * Complex.exp (F b) :=
    Complex.exp_add _ _
  rw [hexp]
  calc (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ)) *
        (D.ampFix b * Complex.exp (F b) * (-Complex.I * b) ^ (D.prob.w - 1) *
          b ^ (1 / 2 : ℂ) * ampF4Ord (D.prob.w - 1) k b)
      = ((1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ)) * D.ampFix b) *
          Complex.exp (F b) * (-Complex.I * b) ^ (D.prob.w - 1) *
          b ^ (1 / 2 : ℂ) * ampF4Ord (D.prob.w - 1) k b := by ring
    _ = (D.EeExt δ b * Complex.exp (D.DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b)) *
          Complex.exp (F b) * (-Complex.I * b) ^ (D.prob.w - 1) *
          b ^ (1 / 2 : ℂ) * ampF4Ord (D.prob.w - 1) k b := by rw [← hfac]
    _ = _ := by ring

/-- `D.DeltaPhi δ (-b̄) = conj (D.DeltaPhi δ b)` for any `D : OuterStripDatum`. -/
lemma DeltaPhiOf_neg_conj (D : OuterStripDatum) (δ : ℝ) (b : ℂ) :
    D.DeltaPhi δ (-starRingEnd ℂ b) = starRingEnd ℂ (D.DeltaPhi δ b) := by
  unfold OuterStripDatum.DeltaPhi
  rw [map_mul, ← integral_conj]
  congr 1
  · simp
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [phiY_neg_conj, map_mul, Complex.conj_ofReal]

/-- `1 + ε_p(-z̄) = conj (1 + ε_p(z))` for `Im z > 0` and any order `p : ℕ`. -/
lemma one_add_hankelEpsOrd_neg_conj (p : ℕ) {z : ℂ} (hz : 0 < z.im) :
    1 + hankelEpsOrd p (-starRingEnd ℂ z) = starRingEnd ℂ (1 + hankelEpsOrd p z) := by
  rw [one_add_hankelEpsOrd, one_add_hankelEpsOrd, map_div₀, Complex.conj_ofReal]
  congr 1
  have h1 : -Complex.I * (-starRingEnd ℂ z) = starRingEnd ℂ (-Complex.I * z) := by
    simp only [map_mul, map_neg, Complex.conj_I]; ring
  rw [h1]
  unfold hankelRp
  have hw : 0 < (-Complex.I * z).re := by simpa using hz
  have hslit : (2 * (-Complex.I * z)) ∈ Complex.slitPlane := two_mul_mem_slitPlane hw
  have hcp : (starRingEnd ℂ (2 * (-Complex.I * z))) ^ (1 / 2 : ℂ) =
      starRingEnd ℂ ((2 * (-Complex.I * z)) ^ (1 / 2 : ℂ)) := by
    have h12 : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
    have h := Complex.conj_cpow (2 * (-Complex.I * z)) (1 / 2 : ℂ) (Complex.mem_slitPlane_iff_arg.mp hslit).1
    rwa [h12] at h
  rw [besselKP_conj, Complex.exp_conj,
    show 2 * starRingEnd ℂ (-Complex.I * z) = starRingEnd ℂ (2 * (-Complex.I * z)) by
      simp only [map_mul, map_ofNat], hcp]
  simp only [map_mul]

/-- `D.EeExt δ (-conj b) = conj (D.EeExt δ b)` on `|Im b| < 1/2 + η_δ`. -/
lemma EeExtOf_neg_conj (D : UpperDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) {b : ℂ}
    (hb : |b.im| < 1 / 2 + etaDelta δ) :
    D.EeExt δ (-starRingEnd ℂ b) = starRingEnd ℂ (D.EeExt δ b) := by
  have hδ4 : δ < 1 / 4 := hδ1.trans (by norm_num)
  rw [D.hEeExt_neg hδ0 hδ4]
  set S : Set ℂ := {z : ℂ | |z.im| < 1 / 2 + etaDelta δ} with hS
  have hSo : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hSconv : Convex ℝ S := by
    have : S = Complex.imLm ⁻¹' Ioo (-(1 / 2 + etaDelta δ)) (1 / 2 + etaDelta δ) := by
      ext z; simp [hS, abs_lt]
    rw [this]; exact (convex_Ioo _ _).linear_preimage _
  have heta : 0 < etaDelta δ := (etaDelta_mem hδ0 hδ4).1
  have h0 : (0 : ℂ) ∈ S := by
    change |(0 : ℂ).im| < 1 / 2 + etaDelta δ
    simp only [Complex.zero_im, abs_zero]; linarith
  have hd := D.hEeExt_diff hδ0 hδ1
  have hsymm : ∀ z ∈ S, starRingEnd ℂ z ∈ S := fun z hz => by simpa [hS] using hz
  have hg : DifferentiableOn ℂ (fun w => starRingEnd ℂ (D.EeExt δ (starRingEnd ℂ w))) S := fun u hu =>
    (differentiableAt_conj_conj (g := D.EeExt δ) (hd.differentiableAt (hSo.mem_nhds (hsymm u hu)))).differentiableWithinAt
  have heq := eqOn_of_eq_on_real hSconv.isPreconnected hSo h0 hd hg fun x _ => by
    have him := (D.hEeExt_real hδ0 hδ4 x).2
    simp only [Complex.conj_ofReal]
    exact (Complex.conj_eq_iff_im.mpr him).symm
  have h := heq (hsymm b hb)
  simp only [Complex.conj_conj] at h
  rw [h]

/-- Reflection law `upperAmpOf D δ F k (-b̄) = i · conj (upperAmpOf D δ F k b)`. -/
lemma upperAmpOf_neg_conj (D : UpperDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    {F : ℂ → ℂ} {k : ℝ} (hk0 : 0 < k) {b : ℂ} (hb0 : 0 < b.im)
    (hb : |b.im| < 1 / 2 + etaDelta δ) (hF : F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) :
    upperAmpOf D δ F k (-starRingEnd ℂ b) = Complex.I * starRingEnd ℂ (upperAmpOf D δ F k b) := by
  unfold upperAmpOf ampF4Ord
  have hk : (k : ℂ) * (-starRingEnd ℂ b) = -starRingEnd ℂ ((k : ℂ) * b) := by
    rw [map_mul, Complex.conj_ofReal]; ring
  have hkim : 0 < ((k : ℂ) * b).im := by rw [Complex.im_ofReal_mul]; exact mul_pos hk0 hb0
  have hpow : (-Complex.I * (-starRingEnd ℂ b)) ^ (D.prob.w - 1) =
      starRingEnd ℂ ((-Complex.I * b) ^ (D.prob.w - 1)) := by
    rw [map_pow, map_mul, map_neg, Complex.conj_I]; ring
  rw [hk, one_add_hankelEpsOrd_neg_conj (D.prob.w - 1) hkim, EeExtOf_neg_conj D hδ0 hδ1 hb,
    neg_conj_cpow_half hb0, DeltaPhiOf_neg_conj, phiY_neg_conj, hF, hpow]
  simp only [map_mul, map_add, map_sub, map_div₀, map_ofNat, ← Complex.exp_conj, map_one]
  ring

/-- Edge reflection `AampOf D (-b̄) = i · conj (AampOf D b)` on `E_+`. -/
lemma AampOf_reflect (D : UpperDatum) {δ k : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hk : 0 < k) (hF : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → F (-starRingEnd ℂ b) = starRingEnd ℂ (F b))
    (v : ℝ) :
    AampOf D δ F k ((-v : ℂ) + Complex.I / 2) =
      Complex.I * starRingEnd ℂ (AampOf D δ F k ((v : ℂ) + Complex.I / 2)) := by
  have hη := (etaDelta_mem hδ0 (by linarith : δ < 1 / 4)).1
  have hb : ((v : ℂ) + Complex.I / 2) ∈ bandUpper (1 / 16) := by
    change |((v : ℂ) + Complex.I / 2).im - 1 / 2| < 1 / 16; simp
  have hb' : ((-v : ℂ) + Complex.I / 2) ∈ bandUpper (1 / 16) := by
    change |(((-v : ℂ) + Complex.I / 2)).im - 1 / 2| < 1 / 16; simp
  have e : (-v : ℂ) + Complex.I / 2 = -starRingEnd ℂ ((v : ℂ) + Complex.I / 2) := by
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.conj_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re,
        Complex.I_re, zero_div, add_zero]
    · simp only [Complex.neg_im, Complex.conj_im, Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im,
        Complex.I_im, neg_neg, zero_add, neg_zero]
  have hlt : ((v : ℂ) + Complex.I / 2).im < 1 / 2 + etaDelta δ := by simp; linarith
  have hlt' : ((-v : ℂ) + Complex.I / 2).im < 1 / 2 + etaDelta δ := by simp; linarith
  rw [AampOf_eq_upperAmpOf D hδ0 hδ1 hb' hlt', AampOf_eq_upperAmpOf D hδ0 hδ1 hb hlt, e]
  exact upperAmpOf_neg_conj D hδ0 hδ1 hk (b := (v : ℂ) + Complex.I / 2) (by simp)
    (by rw [abs_of_pos (by simp)]; simp; linarith) (hF _ (by simp))

lemma localAmp_AampOf (D : UpperDatum) {δ B k Mh Mh' ρ : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hρ : 0 < ρ) {S : Set ℂ} (hS : ∀ z ∈ S, |z.im - 1 / 2| ≤ 1 / 20 ∧ ρ ≤ z.re)
    (hsm : LocalAmp bandS (Mh + B) (Mh' + B) (smoothAmpOf D F k)) :
    LocalAmp S (1 / 2 * (3 / (1 / 128)) / min (1 / 8) (ρ / 16) + (Mh + B))
      (1 / 2 * ((3 / (1 / 128) / (1 / 128)) / min (1 / 8) (ρ / 16) +
        (3 / (1 / 128)) ^ 2 / min (1 / 8) (ρ / 16) ^ 2) + (Mh' + B)) (AampOf D δ F k) := by
  have hcG : 0 < min (1 / 8 : ℝ) (ρ / 16) := lt_min (by norm_num) (by positivity)
  have hS16 : ∀ z ∈ S, |z.im - 1 / 2| ≤ 1 / 16 := fun z hz => (hS z hz).1.trans (by norm_num)
  have hg := localAmp_gSlit (a := 1 - δ) (c := min (1 / 8 : ℝ) (ρ / 16)) (by linarith) (by linarith) hcG hS16
    (fun z hz => norm_one_sub_mul_zetaD_ge (by linarith) (by linarith) hρ (hS z hz).2 (hS16 z hz))
    (fun z hz => one_sub_mul_zetaD_mem_slitPlane (by linarith)
      (mem_imStrip_of_abs_le (ε := 1 / 16) (by norm_num) (hS16 z hz)) (hρ.trans_le (hS z hz).2).ne')
  exact hg.mul (hsm.mono fun z hz => (hS z hz).1)

lemma growth_AampOf (D : UpperDatum) {δ B k Mh Mh' c₀ ρ ud v₁ u₀ : ℝ} {F : ℂ → ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 40) (hc₀ : 0 < c₀)
    (hdip : ∀ b : ℂ, 7 / 16 < b.im → b.im ≤ 1 / 2 + etaDelta δ / 2 →
      c₀ * (min 1 ‖b - Complex.I / 2‖ + δ) ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b‖)
    (hρ : 0 < ρ) (hρv : ρ ≤ v₁) (hud : ud ≤ etaDelta δ / 2) (hu₀ : u₀ ≤ 1 / 32)
    (hsm : LocalAmp bandS (Mh + B) (Mh' + B) (smoothAmpOf D F k)) {b₀ : ℂ} (hb₀ : |b₀.im - 1 / 2| ≤ 1 / 20)
    (hb₀re : ρ ≤ b₀.re) {w : ℂ} (hw : |w.im - 1 / 2| ≤ u₀) (hcase : w.im ≤ 1 / 2 + ud ∨ v₁ ≤ w.re) :
    ‖AampOf D δ F k w‖ ≤ 2 * (min c₀ (min (1 / 8) (ρ / 16)) * δ) ^ (-(1 / 2 : ℝ)) * ‖AampOf D δ F k b₀‖ *
      Real.exp ((Mh + B) * ‖w - b₀‖) := by
  have hc₁ : 0 < min c₀ (min (1 / 8) (ρ / 16)) * δ :=
    mul_pos (lt_min hc₀ (lt_min (by norm_num) (by positivity))) hδ0
  have hwG := norm_G_ge_growth hδ0 hδ1 hc₀ hdip hρ hρv hud hu₀ hw hcase
  have hgw : ‖gSlit (1 - δ) w‖ ≤ (min c₀ (min (1 / 8) (ρ / 16)) * δ) ^ (-(1 / 2 : ℝ)) :=
    norm_gSlit_le hc₁ hwG
  have hb₀16 : |b₀.im - 1 / 2| ≤ 1 / 16 := hb₀.trans (by norm_num)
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
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hwS : w ∈ bandS := by
    show |w.im - 1 / 2| ≤ 1 / 20
    exact hw.trans (hu₀.trans (by norm_num))
  have hh := amplitude_growth_le_S bandS_convex hsm (b₀ := b₀) (b := w) hb₀ hwS
  have hAb : ‖AampOf D δ F k b₀‖ = ‖gSlit (1 - δ) b₀‖ * ‖smoothAmpOf D F k b₀‖ := by
    unfold AampOf; rw [norm_mul]
  have hsmb : ‖smoothAmpOf D F k b₀‖ ≤ 2 * ‖AampOf D δ F k b₀‖ := by
    rw [hAb]; nlinarith [norm_nonneg (smoothAmpOf D F k b₀)]
  unfold AampOf
  rw [norm_mul]
  calc ‖gSlit (1 - δ) w‖ * ‖smoothAmpOf D F k w‖
      ≤ (min c₀ (min (1 / 8) (ρ / 16)) * δ) ^ (-(1 / 2 : ℝ)) *
        (‖smoothAmpOf D F k b₀‖ * Real.exp ((Mh + B) * ‖w - b₀‖)) :=
        mul_le_mul hgw hh (norm_nonneg _) (Real.rpow_nonneg hc₁.le _)
    _ ≤ (min c₀ (min (1 / 8) (ρ / 16)) * δ) ^ (-(1 / 2 : ℝ)) *
        ((2 * ‖gSlit (1 - δ) b₀ * smoothAmpOf D F k b₀‖) * Real.exp ((Mh + B) * ‖w - b₀‖)) := by
        gcongr; rw [norm_mul, ← hAb] at *; exact hsmb
    _ = _ := by ring

lemma analyticAt_AampOf (D : UpperDatum) {δ B k Mh Mh' : ℝ} {F : ℂ → ℂ}
    (hsm : LocalAmp bandS (Mh + B) (Mh' + B) (smoothAmpOf D F k)) {z : ℂ} (hz : |z.im - 1 / 2| ≤ 1 / 20)
    (hs : 1 - ((1 - δ : ℝ) : ℂ) * zetaD z ∈ Complex.slitPlane) : AnalyticAt ℂ (AampOf D δ F k) z :=
  (analyticAt_gSlit (mem_imStrip_of_abs_le (ε := 1 / 20) (by norm_num) hz) hs).mul (hsm.holo z hz)

lemma norm_AampOf_decay (D : UpperDatum) {δ B k k₀ c₀ K₀ : ℝ} {F : ℂ → ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 40) (hc₀ : 0 < c₀)
    (hdip : ∀ b : ℂ, 7 / 16 < b.im → b.im ≤ 1 / 2 + etaDelta δ / 2 →
      c₀ * (min 1 ‖b - Complex.I / 2‖ + δ) ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b‖)
    (hk : k₀ ≤ k) (hF : ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → ‖F b‖ ≤ B)
    (hK₀ : ∀ {F : ℂ → ℂ} {B k : ℝ}, k₀ ≤ k → (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → ‖F b‖ ≤ B) →
      ∀ b ∈ bandUpper (1 / 16), ‖smoothAmpOf D F k b‖ ≤ K₀ * Real.exp B * Real.exp (-(2 * π * |b.re|)))
    {b : ℂ} (hb : |b.im - 1 / 2| ≤ 1 / 32) (hb2 : b.im ≤ 1 / 2) :
    ‖AampOf D δ F k b‖ ≤ (c₀ * δ) ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B) * Real.exp (-(2 * π * |b.re|)) := by
  have hb' := abs_le.mp hb
  have hG : c₀ * δ ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b‖ := by
    have := hdip b (by linarith) (by linarith [etaDelta_mem hδ0 (by linarith : δ < 1 / 4)])
    have h0 : 0 ≤ min 1 ‖b - Complex.I / 2‖ := le_min zero_le_one (norm_nonneg _)
    nlinarith
  have hg := norm_gSlit_le (mul_pos hc₀ hδ0) hG
  have hs := hK₀ hk hF b (show |b.im - 1 / 2| < 1 / 16 by exact lt_of_le_of_lt hb (by norm_num))
  unfold AampOf
  rw [norm_mul]
  calc ‖gSlit (1 - δ) b‖ * ‖smoothAmpOf D F k b‖
      ≤ (c₀ * δ) ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B * Real.exp (-(2 * π * |b.re|))) :=
        mul_le_mul hg hs (norm_nonneg _) (Real.rpow_nonneg (mul_pos hc₀ hδ0).le _)
    _ = _ := by ring

lemma edge_tails_AampOf (D : UpperDatum) {δ B k Mh Mh' C₃ C₄ x n u₀ Cd : ℝ} {F : ℂ → ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hsm : LocalAmp bandS (Mh + B) (Mh' + B) (smoothAmpOf D F k))
    (hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke) (hx : xiStar < x) (hn : 0 < n)
    (hu₀ : 0 ≤ u₀) (hu₀1 : u₀ ≤ 1 / 32)
    (hdec : ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 32 → b.im ≤ 1 / 2 →
      ‖AampOf D δ F k b‖ ≤ Cd * Real.exp (-(2 * π * |b.re|))) :
    Integrable (fun v : ℝ => saddleIntegrand edgePhi0Blaschke x n (AampOf D δ F k) ((v : ℂ) + Complex.I / 2)) ∧
    Tendsto (fun R : ℝ => ∫ t in (1 / 2 - u₀ : ℝ)..(1 / 2),
      saddleIntegrand edgePhi0Blaschke x n (AampOf D δ F k) ((R : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hη := (etaDelta_mem hδ0 hδ1).1
  have hCd : 0 ≤ Cd := by
    have h0 := hdec (Complex.I / 2) (by simp) (by simp)
    have hre : (Complex.I / 2).re = 0 := by simp
    rw [hre, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  refine ⟨?_, ?_⟩
  · have hAcont : Continuous (fun v : ℝ => AampOf D δ F k ((v : ℂ) + Complex.I / 2)) := by
      refine continuous_iff_continuousAt.mpr fun v => ?_
      have han := analyticAt_AampOf D (δ := δ) hsm (z := (v : ℂ) + Complex.I / 2) (by simp)
        (slit_mem_dip hδ0 hδ1 (by simp) (by simp; linarith))
      exact han.continuousAt.comp (f := fun v : ℝ => (v : ℂ) + Complex.I / 2) (by fun_prop)
    have hφcont : Continuous (fun v : ℝ => phiX edgePhi0Blaschke x ((v : ℂ) + Complex.I / 2)) :=
      (phiX_analyticOnNhd hΦ x).continuousOn.comp_continuous (by fun_prop)
        fun v => mem_edgeStrip_edge (by norm_num) v
    have hcont : Continuous (fun v : ℝ => saddleIntegrand edgePhi0Blaschke x n (AampOf D δ F k)
        ((v : ℂ) + Complex.I / 2)) := by
      unfold saddleIntegrand
      exact (continuous_const.mul hAcont).mul (Complex.continuous_exp.comp (continuous_const.mul hφcont))
    refine (integrable_exp_neg_abs.const_mul Cd).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [saddleIntegrand_norm, phiX_re_edge hΦ x v, mul_zero, Real.exp_zero, mul_one]
    refine (hdec _ (by simp) (by simp)).trans ?_
    simp only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re, zero_div, add_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCd
    have : |v| ≤ 2 * π * |v| := by nlinarith [abs_nonneg v, Real.pi_gt_three]
    linarith
  · refine vert_tendsto (E := Cd * Real.exp (n * ((4 * Real.pi / 3) * (1 / 32) * x + C₃ * (1 / 32) ^ 3 / 6)))
      hu₀ (fun R t hR ht1 ht2 => ?_)
    rw [saddleIntegrand_norm]
    have hA := hdec ((R : ℂ) + (t : ℂ) * Complex.I) (by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, mul_one, mul_zero, zero_add]
      rw [abs_le]; constructor <;> linarith) (by simpa using ht2)
    have hφ := phiX_re_strip_le (by norm_num : (0 : ℝ) < 1 / 32) hΦ hx R t (by linarith) ht2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, sub_zero, mul_one, add_zero, abs_of_nonneg hR] at hA
    calc ‖AampOf D δ F k ((R : ℂ) + (t : ℂ) * Complex.I)‖ *
          Real.exp (n * (phiX edgePhi0Blaschke x ((R : ℂ) + (t : ℂ) * Complex.I)).re)
        ≤ (Cd * Real.exp (-(2 * π * R))) *
          Real.exp (n * ((4 * Real.pi / 3) * (1 / 32) * x + C₃ * (1 / 32) ^ 3 / 6)) :=
          mul_le_mul hA (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hφ hn.le)) (Real.exp_pos _).le
            (by positivity)
      _ ≤ (Cd * Real.exp (-R)) * Real.exp (n * ((4 * Real.pi / 3) * (1 / 32) * x + C₃ * (1 / 32) ^ 3 / 6)) := by
          gcongr; nlinarith [Real.pi_gt_three]
      _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- **General-weight descent for the Hankel amplitude** (`cts:SDV-upper`, `ctu:upper-transfer`):
`slit_two_saddle` instantiated for `AampOf D δ F k`, with explicit constants depending on `D`,
the gap `r`, and the comb remainder bound `B`. -/
theorem e3_descentOf (D : UpperDatum) (r B : ℝ) (hr : 0 < r) (hB : 0 ≤ B) :
    ∃ k₀ C₃ M M' N₀ C c₁ K₀ : ℝ, 8 ≤ k₀ ∧ 0 ≤ C₃ ∧ 0 ≤ M ∧ 0 ≤ M' ∧ 1 ≤ N₀ ∧ 0 ≤ C ∧ 0 < c₁ ∧ 0 < K₀ ∧
    ∀ {δ n x k : ℝ} {F : ℂ → ℂ}, 0 < δ → δ < 1 / 40 → xiStar + r ≤ x → 0 < n → k = 4 * π * n * x / 3 →
      k₀ ≤ k → CombData B F → N₀ ≤ n * mX x ^ 3 → 8 * M ≤ n * (etaDelta δ / 4) * mX x →
      etaDelta δ / 4 ≤ saddleU₀ (1 / 32) C₃ M M' x →
      ∃ err : ℝ,
        |err| ≤ C / (n * mX x ^ 3) +
          (2 * (c₁ * δ) ^ (-(1 / 2 : ℝ))) *
            (2 * (Real.exp (-(π / 2 * n * (etaDelta δ / 4) * slopeX x) * saddleU₀ (1 / 32) C₃ M M' x) /
                (π / 2 * n * (etaDelta δ / 4) * slopeX x)) +
              saddleU₀ (1 / 32) C₃ M M' x *
                Real.exp (-(π / 2 * n * (etaDelta δ / 4) * slopeX x) * saddleU₀ (1 / 32) C₃ M M' x) +
              Real.exp (-(1 / 2 * n * alphaX x * saddleU₀ (1 / 32) C₃ M M' x) * saddleU₀ (1 / 32) C₃ M M' x) /
                (1 / 2 * n * alphaX x * saddleU₀ (1 / 32) C₃ M M' x)) /
            √(2 * π / (n * alphaX x)) ∧
        edgeIntegral edgePhi0Blaschke x n (AampOf D δ F k) =
          ((2 * ‖AampOf D δ F k (bX x)‖ * √(2 * π / (n * alphaX x)) *
            (Real.cos (n * (edgePhi0Blaschke (bX x)).im + k * edgeV x - π / 2 +
              Complex.arg (AampOf D δ F k (bX x))) + err) : ℝ) : ℂ) := by
  obtain ⟨C₃, C₄, hΦall⟩ := edgePhaseData_blaschke
  have hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke := hΦall _ (by norm_num) (by norm_num)
  have hI : (Complex.I / 2 : ℂ) ∈ edgeStrip (1 / 32) := by
    show |(Complex.I / 2 : ℂ).im - 1 / 2| ≤ 1 / 32; norm_num
  have hC₃ : 0 ≤ C₃ := (norm_nonneg _).trans (hΦ.deriv3_bound _ hI)
  have hC₄ : 0 ≤ C₄ := (norm_nonneg _).trans (hΦ.deriv4_bound _ hI)
  obtain ⟨k₁, Mh, Mh', hk₁, hMh, hMh', hsmall⟩ := localAmp_smoothAmpOf D
  obtain ⟨c₀, hc₀, hdipall⟩ := norm_one_sub_one_sub_delta_zetaD_ge
  obtain ⟨cm, hcm, hmcube⟩ := sdv_uniform_mX_cubed
  obtain ⟨k₂, K₀, hk₂, hK₀pos, hK₀⟩ := norm_smoothAmpOf_le D
  set k₀ : ℝ := max k₁ k₂ with hk₀def
  have hk₀8 : 8 ≤ k₀ := hk₁.trans (le_max_left _ _)
  set cr : ℝ := cm * min 1 (r ^ (3 / 2 : ℝ)) with hcr
  have hcrpos : 0 < cr := mul_pos hcm (lt_min one_pos (Real.rpow_pos_of_pos hr _))
  set ρ : ℝ := cr / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  set cG : ℝ := min (1 / 8) (ρ / 16) with hcG
  have hcGpos : 0 < cG := lt_min (by norm_num) (by positivity)
  set Mg : ℝ := 1 / 2 * (3 / (1 / 128)) / cG with hMg
  set Mg' : ℝ := 1 / 2 * ((3 / (1 / 128) / (1 / 128)) / cG + (3 / (1 / 128)) ^ 2 / cG ^ 2) with hMg'
  have hMg0 : 0 ≤ Mg := by positivity
  have hMg'0 : 0 ≤ Mg' := by positivity
  set M : ℝ := Mg + (Mh + B) with hM
  set M' : ℝ := Mg' + (Mh' + B) with hM'
  have hM0 : 0 ≤ M := by positivity
  have hM'0 : 0 ≤ M' := by positivity
  obtain ⟨N₀, C, hN₀, hC, hslit⟩ := slit_two_saddle (δ := 1 / 32) (C₃ := C₃) (C₄ := C₄) (M := M) (M' := M')
    (by norm_num) hC₃ hC₄ hM0 hM'0
  set c₁ : ℝ := min c₀ cG with hc₁
  have hc₁pos : 0 < c₁ := lt_min hc₀ hcGpos
  refine ⟨k₀, C₃, M, M', N₀, C, c₁, K₀, hk₀8, hC₃, hM0, hM'0, hN₀, hC, hc₁pos, hK₀pos, ?_⟩
  intro δ n x k F hδ0 hδ1 hrx hn hk hk0' hF hN hlarge hudu
  have hx : xiStar < x := by linarith
  have hη := etaDelta_mem hδ0 (by linarith : δ < 1 / 4)
  have hη16 : etaDelta δ < 1 / 16 := etaDelta_lt_one_sixteenth hδ0 (by linarith)
  have hk_k₁ : k₁ ≤ k := (le_max_left _ _).trans hk0'
  have hk_k₂ : k₂ ≤ k := (le_max_right _ _).trans hk0'
  have hkpos : 0 < k := by linarith
  have hsm : LocalAmp bandS (Mh + B) (Mh' + B) (smoothAmpOf D F k) :=
    hsmall hB hk_k₁ hF.diff (fun b hb => ⟨(hF.bd b hb).2.1, (hF.bd b hb).2.2⟩)
  have hmx : cr ≤ mX x := mX_ge hr hcm.le hmcube hrx
  have hvx : cr ≤ edgeV x := hmx.trans (mX_le_edgeV x)
  have hρv : ρ ≤ edgeV x / 2 := by rw [hρ]; linarith
  have hu₀pos := saddleU₀_pos (C₃ := C₃) (M := M) (M' := M') (by norm_num : (0 : ℝ) < 1 / 32) hx
  have hu₀δ : saddleU₀ (1 / 32) C₃ M M' x ≤ 1 / 32 := saddleU₀_le_delta (by norm_num) hx
  have hℓ20 : saddleLength (1 / 32) C₃ M M' x ≤ 1 / 20 := by
    have h1 := saddleLength_le_sqrt2_mul_delta (δ := 1 / 32) (C₃ := C₃) (M := M) (M' := M') (x := x)
      (by norm_num) hx
    have h2 : √2 ≤ 8 / 5 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    nlinarith
  have hℓv : saddleLength (1 / 32) C₃ M M' x ≤ edgeV x / 2 := by
    unfold saddleLength
    have hd := saddleScaleD_le_half (1 / 32) C₃ M M'
    have hd0 := (saddleScaleD_pos (δ := 1 / 32) C₃ M M' (by norm_num)).le
    have hm := mX_le_edgeV x
    have hm0 := (mX_pos hx).le
    calc saddleScaleD (1 / 32) C₃ M M' * mX x ≤ (1 / 2) * edgeV x := mul_le_mul hd hm hm0 (by norm_num)
      _ = edgeV x / 2 := by ring
  set S : Set ℂ := closedBall (bX x) (saddleLength (1 / 32) C₃ M M' x) with hSdef
  have hS : ∀ z ∈ S, |z.im - 1 / 2| ≤ 1 / 20 ∧ ρ ≤ z.re := by
    intro z hz
    have hz' : ‖z - bX x‖ ≤ saddleLength (1 / 32) C₃ M M' x := by simpa [hSdef, dist_eq_norm] using hz
    have him : |z.im - 1 / 2| ≤ ‖z - bX x‖ := by
      have := Complex.abs_im_le_norm (z - bX x); simpa [bX] using this
    have hre : |z.re - edgeV x| ≤ ‖z - bX x‖ := by
      have := Complex.abs_re_le_norm (z - bX x); simpa [bX] using this
    refine ⟨him.trans (hz'.trans hℓ20), ?_⟩
    have := (abs_le.mp (hre.trans hz')).1
    linarith
  have hLA : LocalAmp S M M' (AampOf D δ F k) :=
    localAmp_AampOf D hδ0 (by linarith) hρpos hS hsm
  have hdipall' : ∀ b : ℂ, 7 / 16 < b.im → b.im ≤ 1 / 2 + etaDelta δ / 2 →
      c₀ * (min 1 ‖b - Complex.I / 2‖ + δ) ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b‖ :=
    fun b h1 h2 => hdipall δ hδ0 hδ1 b h1 h2
  have hb₀ : |(bX x).im - 1 / 2| ≤ 1 / 20 := by simp [bX]
  have hb₀re : ρ ≤ (bX x).re := by simp [bX]; linarith
  have hG : GrowthHyp (1 / 32) C₃ M M' (2 * (c₁ * δ) ^ (-(1 / 2 : ℝ))) x (etaDelta δ / 4) (AampOf D δ F k) := by
    intro w hw0 hwim hcase
    have h := growth_AampOf D hδ0 hδ1 hc₀ hdipall' hρpos hρv (by linarith) hu₀δ hsm hb₀ hb₀re hwim hcase
    refine h.trans ?_
    gcongr; rw [hM]; linarith
  subst hk
  have hdec : ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 32 → b.im ≤ 1 / 2 →
      ‖AampOf D δ F (4 * π * n * x / 3) b‖ ≤
        ((c₀ * δ) ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B)) * Real.exp (-(2 * π * |b.re|)) := fun b hb hb2 =>
    norm_AampOf_decay D hδ0 hδ1 hc₀ hdipall' hk_k₂ (fun b hb => (hF.bd b hb).1) hK₀ hb hb2
  obtain ⟨hint, hvert⟩ := edge_tails_AampOf D hδ0 (by linarith) hsm hΦ hx hn hu₀pos.le hu₀δ hdec
  have hrefl : ∀ v : ℝ, saddleIntegrand edgePhi0Blaschke x n (AampOf D δ F (4 * π * n * x / 3)) ((-v : ℂ) + Complex.I / 2) =
      starRingEnd ℂ (saddleIntegrand edgePhi0Blaschke x n (AampOf D δ F (4 * π * n * x / 3)) ((v : ℂ) + Complex.I / 2)) :=
    fun v => saddleIntegrand_reflect hΦ (fun v => phiX_edge_neg hΦ (by norm_num) x v)
      (fun v => AampOf_reflect D hδ0 (by linarith) hkpos hF.herm v) v
  have hdip : ∀ z : ℂ, |z.im - 1 / 2| < etaDelta δ / 2 → AnalyticAt ℂ (AampOf D δ F (4 * π * n * x / 3)) z := by
    intro z hz
    have h := abs_lt.mp hz
    have hz20 : |z.im - 1 / 2| ≤ 1 / 20 := by rw [abs_le]; constructor <;> linarith
    have hs : 1 - ((1 - δ : ℝ) : ℂ) * zetaD z ∈ Complex.slitPlane :=
      slit_mem_dip hδ0 (by linarith) (by linarith) (by linarith)
    exact analyticAt_AampOf D (B := B) hsm hz20 hs
  have hright : ∀ z : ℂ, edgeV x / 2 ≤ z.re → |z.im - 1 / 2| ≤ saddleU₀ (1 / 32) C₃ M M' x →
      AnalyticAt ℂ (AampOf D δ F (4 * π * n * x / 3)) z := by
    intro z hz1 hz2
    have hz16 : |z.im - 1 / 2| ≤ 1 / 16 := hz2.trans (hu₀δ.trans (by norm_num))
    have hz20 : |z.im - 1 / 2| ≤ 1 / 20 := hz2.trans (hu₀δ.trans (by linarith))
    have hre : z.re ≠ 0 := by intro h0; rw [h0] at hz1; linarith
    have hs : 1 - ((1 - δ : ℝ) : ℂ) * zetaD z ∈ Complex.slitPlane :=
      one_sub_mul_zetaD_mem_slitPlane (by linarith) (mem_imStrip_of_abs_le (ε := 1 / 16) (by norm_num) hz16) hre
    exact analyticAt_AampOf D (B := B) hsm hz20 hs
  have hdiag : ∀ t : ℝ, |t| ≤ saddleLength (1 / 32) C₃ M M' x →
      bX x + (t : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) ∈ S := by
    intro t ht
    rw [hSdef, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have : ‖Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))‖ = 1 := by
      rw [show -Complex.I * (Real.pi / 4 : ℂ) = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [this, mul_one]; exact ht
  obtain ⟨err, herr, hedge⟩ := hslit (Φ₀ := edgePhi0Blaschke) (x := x) (n := n)
    (K := 2 * (c₁ * δ) ^ (-(1 / 2 : ℝ))) (ud := etaDelta δ / 4) (h := etaDelta δ / 2)
    (A := AampOf D δ F (4 * π * n * x / 3)) (S := S) hx hn hN hΦ (by linarith) hudu (by linarith) (by linarith)
    hlarge hdip hright hG hint hvert hrefl (convex_closedBall _ _) (mem_closedBall_self (by
      have := saddleLength_eq (δ := 1 / 32) (C₃ := C₃) (M := M) (M' := M') (x := x)
      rw [this]; positivity)) hdiag hLA
  exact ⟨err, herr, hedge⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_descentOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_descentOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
