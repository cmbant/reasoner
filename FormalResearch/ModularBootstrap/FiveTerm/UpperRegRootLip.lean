module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperRegRoot

/-!
# The explicit regulariser root at `δ = 0`, and its Lipschitz dependence on `δ` (`cts:regI-vdC`; Lemma BC, step L1)

`regRoot_explicit` (`UpperRegRoot`) is stated for `0 < δ`.  The definitions `regQ`, `regR` make sense for `δ = 0`
(`β = δ/(2-δ) = 0`, `z₀ = -iσ̃(a, 0) = 0`), and the same proof works.  Here:

* `regRoot_lip`: for `0 ≤ δ < δ₀` and `‖s‖, ‖a‖ < r`: the conclusions of `regRoot_explicit`, with `Im q < -κ/2`, and
  `‖R_δ - R_0‖ ≤ L δ` (`R_0` is the `δ = 0` root, jointly `C¹` and bounded by `C`).
  Class: proved.

Ingredients: `σ̃(a, 0) = 0` and `‖σ̃(a, β)‖ ≤ L_σ ‖β‖` (`C¹`), Lipschitz `regDp` on a small ball, the segment integral
`Dq_β - Dq_0 = ∫ (regDp(z₀ + t(s - z₀)) - regDp(t s)) dt`, and Lipschitz continuity of `z ↦ z^{-1/2}` on `{Im z < -m}`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.SignUncertainty.CtChart

/-- `regDp` is Lipschitz on a small ball. -/
lemma exists_regDp_lip : ∃ R Lp : ℝ, 0 < R ∧ 0 ≤ Lp ∧ ∀ p p' : ℂ × ℂ, ‖p‖ < R → ‖p'‖ < R →
    ‖regDp p - regDp p'‖ ≤ Lp * ‖p - p'‖ := by
  have hfd : ContinuousAt (fun p : ℂ × ℂ => fderiv ℂ regDp p) (0, 0) :=
    (contDiffAt_regDp.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
  have h1 : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ‖fderiv ℂ regDp p‖ < ‖fderiv ℂ regDp (0, 0)‖ + 1 :=
    hfd.norm.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and eventually_contDiffAt_one_regDp)
  have hb : ∀ p : ℂ × ℂ, ‖p‖ < R → ‖fderiv ℂ regDp p‖ < ‖fderiv ℂ regDp (0, 0)‖ + 1 ∧ ContDiffAt ℂ 1 regDp p :=
    fun p hp => hball p (by rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl]; exact mem_ball_zero_iff.mpr hp)
  refine ⟨R, ‖fderiv ℂ regDp (0, 0)‖ + 1, hR, by positivity, fun p p' hp hp' => ?_⟩
  exact (convex_ball (0 : ℂ × ℂ) R).norm_image_sub_le_of_norm_fderiv_le (f := regDp)
    (fun x hx => (hb x (mem_ball_zero_iff.mp hx)).2.differentiableAt (by simp))
    (fun x hx => (hb x (mem_ball_zero_iff.mp hx)).1.le) (mem_ball_zero_iff.mpr hp') (mem_ball_zero_iff.mpr hp)

/-- `σ̃(a, 0) = 0` and `σ̃` is Lipschitz in `β` near `(0, 0)`. -/
lemma exists_sigmaHol_lip : ∃ ε Ls : ℝ, 0 < ε ∧ 0 ≤ Ls ∧ ∀ a β : ℂ, ‖a‖ < ε → ‖β‖ < ε →
    sigmaHol (a, 0) = 0 ∧ ‖sigmaHol (a, β)‖ ≤ Ls * ‖β‖ := by
  have hfd : ContinuousAt (fun p : ℂ × ℂ => fderiv ℂ sigmaHol p) (0, 0) :=
    (contDiffAt_sigmaHol.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
  have h1 : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ‖fderiv ℂ sigmaHol p‖ < ‖fderiv ℂ sigmaHol (0, 0)‖ + 1 :=
    hfd.norm.eventually_lt continuousAt_const (lt_add_one _)
  have h2 : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ContDiffAt ℂ 1 sigmaHol p :=
    (contDiffAt_sigmaHol.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and h2)
  have hb : ∀ p : ℂ × ℂ, ‖p‖ < R → ‖fderiv ℂ sigmaHol p‖ < ‖fderiv ℂ sigmaHol (0, 0)‖ + 1 ∧
      ContDiffAt ℂ 1 sigmaHol p :=
    fun p hp => hball p (by rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl]; exact mem_ball_zero_iff.mpr hp)
  obtain ⟨U, hU, V, hV, huniq⟩ := sigmaHol_unique
  obtain ⟨ρV, hρV, hVb⟩ := Metric.mem_nhds_iff.mp hV
  have hU0 : (0 : ℂ) ∈ U := mem_of_mem_nhds hU
  refine ⟨min R ρV, ‖fderiv ℂ sigmaHol (0, 0)‖ + 1, lt_min hR hρV, by positivity, fun a β ha hβ => ?_⟩
  have haR : ‖a‖ < R := ha.trans_le (min_le_left _ _)
  have haρ : ‖a‖ < ρV := ha.trans_le (min_le_right _ _)
  have hβR : ‖β‖ < R := hβ.trans_le (min_le_left _ _)
  have h00 : sigmaHol (a, 0) = 0 := by
    have hmem : (a, (0 : ℂ)) ∈ V := hVb (by
      rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, mem_ball_zero_iff, Prod.norm_def, norm_zero, max_lt_iff]
      exact ⟨haρ, hρV⟩)
    have := huniq (a, 0) hmem 0 hU0 (by unfold sigmaEq; simp)
    exact this.symm
  refine ⟨h00, ?_⟩
  have hpa : ‖(a, (0 : ℂ))‖ < R := by rw [Prod.norm_def, norm_zero, max_lt_iff]; exact ⟨haR, hR⟩
  have hpb : ‖(a, β)‖ < R := by rw [Prod.norm_def, max_lt_iff]; exact ⟨haR, hβR⟩
  have := (convex_ball (0 : ℂ × ℂ) R).norm_image_sub_le_of_norm_fderiv_le (f := sigmaHol)
    (fun x hx => (hb x (mem_ball_zero_iff.mp hx)).2.differentiableAt (by simp))
    (fun x hx => (hb x (mem_ball_zero_iff.mp hx)).1.le) (mem_ball_zero_iff.mpr hpa) (mem_ball_zero_iff.mpr hpb)
  rw [h00, sub_zero] at this
  have hn : ‖(a, β) - (a, (0 : ℂ))‖ = ‖β‖ := by
    rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  rw [hn] at this
  exact this

/-- Segment-integral Lipschitz bound: `‖Dq_β - Dq_0‖ ≤ L_p ‖z₀‖` when `σ̃(a, 0) = 0`. -/
lemma norm_regDq_sub_le {R Lp : ℝ} (hLp0 : 0 ≤ Lp)
    (hLp : ∀ p p' : ℂ × ℂ, ‖p‖ < R → ‖p'‖ < R → ‖regDp p - regDp p'‖ ≤ Lp * ‖p - p'‖)
    (hch : ∀ p : ℂ × ℂ, ‖p‖ < R → ContDiffAt ℂ 1 regDp p) {β s a : ℂ} (hσ0 : sigmaHol (a, 0) = 0)
    (hs : ‖(s, a)‖ < R) (hz : ‖(regZ0 β a, a)‖ < R) :
    ‖regDq β s a - regDq 0 s a‖ ≤ Lp * ‖regZ0 β a‖ := by
  have hz00 : regZ0 0 a = 0 := by unfold regZ0; rw [hσ0]; simp
  have h0 : ‖((0 : ℂ), a)‖ < R := by
    have := lt_of_le_of_lt (norm_snd_le (regZ0 β a, a)) hz
    rw [Prod.norm_def, norm_zero, max_lt_iff]
    exact ⟨lt_of_le_of_lt (norm_nonneg _) this, this⟩
  have hi1 := regDp_segment_integrable hch hs hz
  have hi2 := regDp_segment_integrable hch hs (z₀ := regZ0 0 a) (by rw [hz00]; exact h0)
  unfold regDq
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t : ℝ => regDp (regZ0 β a + (t : ℂ) * (s - regZ0 β a), a) -
      regDp (regZ0 0 a + (t : ℂ) * (s - regZ0 0 a), a)) (C := Lp * ‖regZ0 β a‖)
    (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have h1 := hLp _ _ (norm_segment_lt hs hz ht') (norm_segment_lt hs (z₀ := regZ0 0 a) (by rw [hz00]; exact h0) ht')
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hLp0)
      rw [hz00, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      have e : regZ0 β a + (t : ℂ) * (s - regZ0 β a) - (0 + (t : ℂ) * (s - 0)) = (1 - (t : ℂ)) * regZ0 β a := by ring
      rw [e, norm_mul]
      have : ‖(1 - (t : ℂ))‖ ≤ 1 := by
        have : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
        linarith [ht.1]
      calc ‖(1 - (t : ℂ))‖ * ‖regZ0 β a‖ ≤ 1 * ‖regZ0 β a‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = ‖regZ0 β a‖ := one_mul _)
  simpa using this

/-- `z ↦ z^{-1/2}` is Lipschitz on the half plane `Im z < -m`. -/
lemma cpow_neg_half_lip {m : ℝ} (hm : 0 < m) {z w : ℂ} (hz : z.im < -m) (hw : w.im < -m) :
    ‖z ^ (-(1 / 2 : ℂ)) - w ^ (-(1 / 2 : ℂ))‖ ≤ (1 / 2) * m ^ (-(3 / 2) : ℝ) * ‖z - w‖ := by
  have hconv : Convex ℝ {z : ℂ | z.im < -m} := convex_halfSpace_im_lt _
  have hslit : ∀ x : ℂ, x.im < -m → x ∈ slitPlane := fun x hx =>
    Complex.mem_slitPlane_iff.mpr (Or.inr (by linarith : x.im ≠ 0))
  have hd : ∀ x ∈ {z : ℂ | z.im < -m}, DifferentiableAt ℂ (fun z : ℂ => z ^ (-(1 / 2 : ℂ))) x :=
    fun x hx => differentiableAt_id.cpow_const (hslit x hx)
  have hb : ∀ x ∈ {z : ℂ | z.im < -m}, ‖deriv (fun z : ℂ => z ^ (-(1 / 2 : ℂ))) x‖ ≤ (1 / 2) * m ^ (-(3 / 2) : ℝ) := by
    intro x hx
    have hx' : x.im < -m := hx
    have hxne : x ≠ 0 := slitPlane_ne_zero (hslit x hx')
    have hder := (Complex.hasStrictDerivAt_cpow_const (c := (-(1 / 2 : ℂ))) (hslit x hx')).hasDerivAt
    rw [hder.deriv, norm_mul, Complex.norm_cpow_of_ne_zero hxne]
    have hre : (-(1 / 2 : ℂ) - 1).re = -(3 / 2) := by norm_num
    have him : (-(1 / 2 : ℂ) - 1).im = 0 := by norm_num
    rw [hre, him, mul_zero, Real.exp_zero, div_one]
    have hn : m < ‖x‖ := by
      have := Complex.abs_im_le_norm x
      rw [abs_of_neg (by linarith)] at this
      linarith
    have h1 : ‖x‖ ^ (-(3 / 2) : ℝ) ≤ m ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hm hn.le (by norm_num)
    have h2 : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  exact hconv.norm_image_sub_le_of_norm_deriv_le hd hb hw hz

/-- **The explicit regulariser root on `0 ≤ δ < δ₀`, Lipschitz in `δ`.**  There are `r, δ₀, C, L > 0` such that for all
`0 ≤ δ < δ₀` and complex `‖s‖, ‖a‖ < r`: `q = regQ δ s a` lies in `{Im q < -κ/2}`, `R = q^{-1/2}` is `C¹` jointly with
`0 ≠ ‖R‖ ≤ C`, `(1 - (1-δ) ζ_D^refl(V(s; a))) R² = s + iσ̃(a, δ/(2-δ))`, and `‖R_δ - R_0‖ ≤ L δ`.  Class: proved. -/
theorem regRoot_lip : ∃ r δ₀ C L : ℝ, 0 < r ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 < C ∧ 0 < L ∧ ∀ δ : ℝ, 0 ≤ δ → δ < δ₀ →
    ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r →
      regQ δ s a ∈ slitPlane ∧ (regQ δ s a).im < -(regKappa / 2) ∧ ‖regR δ s a‖ ≤ C ∧ regR δ s a ≠ 0 ∧
      1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s a) =
        (s + sigmaHol (a, (((δ / (2 - δ) : ℝ)) : ℂ)) * Complex.I) * regQ δ s a ∧
      (1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s a)) * regR δ s a ^ 2 =
        s + sigmaHol (a, (((δ / (2 - δ) : ℝ)) : ℂ)) * Complex.I ∧
      ContDiffAt ℂ 1 (fun p : ℂ × ℂ => regR δ p.1 p.2) (s, a) ∧
      ‖regR δ s a - regR 0 s a‖ ≤ L * δ := by
  obtain ⟨R₀', ρ, hR₀', hρ, hchart, hR'⟩ := exists_regChart
  obtain ⟨Rl, Lp, hRl, hLp0, hLp⟩ := exists_regDp_lip
  obtain ⟨ε₁, Ls, hε₁, hLs0, hσlip⟩ := exists_sigmaHol_lip
  set R₀ : ℝ := min R₀' Rl with hR₀def
  have hR₀ : 0 < R₀ := lt_min hR₀' hRl
  have hR : ∀ p : ℂ × ℂ, ‖p‖ < R₀ → ContDiffAt ℂ 1 slitSlope p ∧ ContDiffAt ℂ 1 regDp p ∧
      ‖regDp p - (regKappa : ℂ)‖ < regKappa / 32 ∧ ‖virV p.1 p.2‖ < ρ :=
    fun p hp => hR' p (hp.trans_le (min_le_left _ _))
  obtain ⟨ε₂, hε₂, hσs'⟩ := exists_sigmaHol_small (R := R₀ / 2) (half_pos hR₀)
  have hκ := regKappa_pos
  set ε : ℝ := min ε₁ ε₂ with hεdef
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hσs : ∀ a β : ℂ, ‖a‖ < ε → ‖β‖ < ε →
      ‖sigmaHol (a, β)‖ < R₀ / 2 ∧ ContDiffAt ℂ 1 sigmaHol (a, β) ∧ sigmaEq (sigmaHol (a, β), (a, β)) = 0 :=
    fun a β ha hβ => hσs' a β (ha.trans_le (min_le_right _ _)) (hβ.trans_le (min_le_right _ _))
  set r : ℝ := min (R₀ / 2) ε with hr
  have hrpos : 0 < r := lt_min (half_pos hR₀) hε
  -- the core: all the facts for a single `δ ∈ [0, min 1 ε)`
  have core : ∀ δ : ℝ, 0 ≤ δ → δ < min 1 ε → ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r →
      regQ δ s a ∈ slitPlane ∧ (regQ δ s a).im < -(regKappa / 2) ∧ ‖regR δ s a‖ ≤ (regKappa / 2) ^ (-(1 / 2 : ℝ)) ∧
      regR δ s a ≠ 0 ∧
      1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s a) =
        (s + sigmaHol (a, (((δ / (2 - δ) : ℝ)) : ℂ)) * Complex.I) * regQ δ s a ∧
      (1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s a)) * regR δ s a ^ 2 =
        s + sigmaHol (a, (((δ / (2 - δ) : ℝ)) : ℂ)) * Complex.I ∧
      ContDiffAt ℂ 1 (fun p : ℂ × ℂ => regR δ p.1 p.2) (s, a) ∧
      ‖regDq (((δ / (2 - δ) : ℝ)) : ℂ) s a - (regKappa : ℂ)‖ ≤ regKappa / 32 ∧
      ‖(regZ0 (((δ / (2 - δ) : ℝ)) : ℂ) a, a)‖ < R₀ ∧ ‖s * slitSlope (s, a)‖ < 1 / 16 ∧ ‖(s, a)‖ < R₀ := by
    intro δ hδ hδ0 s a hs ha
    have hδ1 : δ < 1 := hδ0.trans_le (min_le_left _ _)
    have hδε : δ < ε := hδ0.trans_le (min_le_right _ _)
    set β : ℂ := (((δ / (2 - δ) : ℝ)) : ℂ) with hβ
    have h2δ : 0 < 2 - δ := by linarith
    have hβ0 : 0 ≤ δ / (2 - δ) := div_nonneg hδ h2δ.le
    have hβδ : δ / (2 - δ) < ε := by
      rw [div_lt_iff₀ h2δ]; nlinarith only [hδε, hδ1, hδ, hε]
    have hβn : ‖β‖ < ε := by
      rw [hβ, Complex.norm_real, Real.norm_of_nonneg hβ0]; exact hβδ
    have hrR : r ≤ R₀ / 2 := min_le_left _ _
    have hrε : r ≤ ε := min_le_right _ _
    have han : ‖a‖ < ε := lt_of_lt_of_le ha hrε
    obtain ⟨hσn, hσcd, hσeq⟩ := hσs a β han hβn
    set σ : ℂ := sigmaHol (a, β) with hσ
    have hz0 : ‖(regZ0 β a, a)‖ < R₀ := by
      rw [Prod.norm_def, max_lt_iff]
      refine ⟨?_, by linarith⟩
      change ‖-(Complex.I * σ)‖ < R₀
      rw [norm_neg, norm_mul, Complex.norm_I, one_mul]; linarith
    have hsa : ‖(s, a)‖ < R₀ := by
      rw [Prod.norm_def, max_lt_iff]; exact ⟨by linarith, by linarith⟩
    have hch1 : ∀ p : ℂ × ℂ, ‖p‖ < R₀ → ContDiffAt ℂ 1 slitSlope p ∧ ContDiffAt ℂ 1 regDp p :=
      fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩
    have hch2 : ∀ p : ℂ × ℂ, ‖p‖ < R₀ → ContDiffAt ℂ 1 regDp p ∧ ‖regDp p - (regKappa : ℂ)‖ < regKappa / 32 :=
      fun p hp => ⟨(hR p hp).2.1, (hR p hp).2.2.1⟩
    -- the chart data at `(s, a)`
    have hV := hchart _ (hR (s, a) hsa).2.2.2
    have hyfs : yVirC (virV s a) = s * slitSlope (s, a) := (slitSlope_mul s a).symm
    have hy16 : ‖s * slitSlope (s, a)‖ < 1 / 16 := by rw [← hyfs]; exact hV.2.2
    -- `D = s f + iβ = (s - z₀) Dq`
    have hD0 : regZ0 β a * slitSlope (regZ0 β a, a) = -(Complex.I * β) := by
      have h := hσeq
      unfold sigmaEq at h
      simp only at h
      have h' : σ * slitSlope (-(Complex.I * σ), a) = β := sub_eq_zero.mp h
      unfold regZ0
      rw [← hσ]
      linear_combination (-Complex.I) * h'
    have hftc := regDq_ftc hch1 hsa hz0
    rw [hD0] at hftc
    -- bounds for `Dq`
    have hDq := regDq_sub_kappa_le hch2 β hsa hz0
    have hDq16 : ‖regDq β s a - (regKappa : ℂ)‖ < regKappa / 16 := by
      have : regKappa / 32 < regKappa / 16 := by linarith
      linarith
    obtain ⟨hne, hre, hnorm⟩ := regulariser_quotient_bounds hκ (W := 1) hDq16 (by simp) hy16
    rw [one_mul] at hne hre hnorm
    -- the quotient `q`
    set X : ℂ := regDq β s a / (1 - Complex.I * (s * slitSlope (s, a))) with hX
    have hq_eq : regQ δ s a = -(Complex.I * ((2 - δ : ℝ) : ℂ)) * X := by
      unfold regQ
      rw [← hβ, hX]; ring
    have hq_im' : (regQ δ s a).im < -(regKappa / 2) := by
      rw [hq_eq]
      have : (-(Complex.I * ((2 - δ : ℝ) : ℂ)) * X).im = -(2 - δ) * X.re := by
        simp [Complex.mul_im, Complex.mul_re]; ring
      rw [this]
      nlinarith only [hre, h2δ, hκ, hδ1, mul_nonneg (sub_nonneg.mpr hδ1.le) (by linarith : (0 : ℝ) ≤ X.re)]
    have hq_im : (regQ δ s a).im < 0 := by linarith only [hq_im', hκ]
    have hq_slit : regQ δ s a ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hq_im.ne)
    have hq_ne : regQ δ s a ≠ 0 := slitPlane_ne_zero hq_slit
    have hq_norm : regKappa / 2 < ‖regQ δ s a‖ := by
      rw [hq_eq, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg h2δ.le]
      nlinarith only [hnorm, h2δ, hδ1, norm_nonneg X]
    -- the regulariser identity
    have hz1 : 1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s a) = (s - regZ0 β a) * regQ δ s a := by
      have hftc' : s * slitSlope (s, a) + Complex.I * β = (s - regZ0 β a) * regDq β s a := by
        unfold regDq; linear_combination hftc
      have h2c : (2 - (δ : ℂ)) ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
        norm_num at this
        linarith
      have hβ2 : (2 - (δ : ℂ)) * β = (δ : ℂ) := by
        rw [hβ]; push_cast; field_simp
      rw [zetaDRefl_chart hV.1 hV.2.1 (by linarith [hV.2.2]), hyfs]
      unfold regQ
      rw [← hβ]
      push_cast
      generalize s * slitSlope (s, a) = y at hftc' hne ⊢
      field_simp
      linear_combination (-(Complex.I * (2 - (δ : ℂ)))) * hftc' - hβ2 + ((2 - (δ : ℂ)) * β) * Complex.I_sq
    have hRsq : regR δ s a ^ 2 = (regQ δ s a)⁻¹ := by
      have h := Complex.cpow_nat_mul (regQ δ s a) 2 (-(1 / 2 : ℂ))
      rw [show ((2 : ℕ) : ℂ) * (-(1 / 2 : ℂ)) = -1 by norm_num, Complex.cpow_neg_one] at h
      exact h.symm
    have hz1' : 1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s a) = (s + σ * Complex.I) * regQ δ s a := by
      rw [hz1]; unfold regZ0; rw [← hσ]; ring
    refine ⟨hq_slit, hq_im', ?_, ?_, hz1', ?_, ?_, hDq, hz0, hy16, hsa⟩
    · unfold regR
      rw [Complex.norm_cpow_of_ne_zero hq_ne]
      have hre : (-(1 / 2 : ℂ)).re = -(1 / 2) := by norm_num
      have him : (-(1 / 2 : ℂ)).im = 0 := by norm_num
      rw [hre, him, mul_zero, Real.exp_zero, div_one]
      exact Real.rpow_le_rpow_of_nonpos (half_pos hκ) hq_norm.le (by norm_num)
    · exact fun h => hq_ne ((Complex.cpow_eq_zero_iff _ _).mp h).1
    · rw [hz1', hRsq, mul_assoc, mul_inv_cancel₀ hq_ne, mul_one]
    · have hdq := contDiffAt_regDq (fun p hp => (hch1 p hp).2) hσcd hsa hz0
      have hsl : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => slitSlope p) (s, a) := (hch1 _ hsa).1
      have hden : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => 1 - Complex.I * (p.1 * slitSlope p)) (s, a) :=
        contDiffAt_const.sub (contDiffAt_const.mul (contDiff_fst.contDiffAt.mul hsl))
      have hQ : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => regQ δ p.1 p.2) (s, a) := by
        unfold regQ
        rw [← hβ]
        exact (contDiffAt_const.mul hdq).div hden hne
      have hG : ContDiffAt ℂ 1 (fun z : ℂ => z ^ (-(1 / 2 : ℂ))) (regQ δ s a) :=
        ((analyticAt_id (𝕜 := ℂ)).cpow (analyticAt_const (v := (-(1 / 2 : ℂ)))) hq_slit).contDiffAt
      exact ContDiffAt.comp (g := fun z : ℂ => z ^ (-(1 / 2 : ℂ))) (f := fun p : ℂ × ℂ => regQ δ p.1 p.2) (s, a) hG hQ

  set L : ℝ := (1 / 2) * (regKappa / 2) ^ (-(3 / 2) : ℝ) * (16 / 15) * ((33 / 32) * regKappa + 2 * Lp * Ls) + 1 with hLdef
  have hLpos : 0 < L := by
    have : 0 ≤ (1 / 2) * (regKappa / 2) ^ (-(3 / 2) : ℝ) * (16 / 15) * ((33 / 32) * regKappa + 2 * Lp * Ls) := by
      have := Real.rpow_pos_of_pos (half_pos hκ) (-(3 / 2) : ℝ)
      positivity
    linarith
  refine ⟨r, min 1 ε, (regKappa / 2) ^ (-(1 / 2 : ℝ)), L, hrpos, lt_min one_pos hε, min_le_left _ _,
    Real.rpow_pos_of_pos (half_pos hκ) _, hLpos, ?_⟩
  intro δ hδ hδ0 s a hs ha
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := core δ hδ hδ0 s a hs ha
  obtain ⟨g1, g2, -, -, -, -, -, -, -, -, -⟩ := core 0 le_rfl (lt_min one_pos hε) s a hs ha
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  have hδ1 : δ < 1 := hδ0.trans_le (min_le_left _ _)
  have hδε : δ < ε := hδ0.trans_le (min_le_right _ _)
  set β : ℂ := (((δ / (2 - δ) : ℝ)) : ℂ) with hβ
  have h2δ : 0 < 2 - δ := by linarith
  have hβ0 : 0 ≤ δ / (2 - δ) := div_nonneg hδ h2δ.le
  have hβle : δ / (2 - δ) ≤ δ := by rw [div_le_iff₀ h2δ]; nlinarith only [hδ, hδ1]
  have hβn : ‖β‖ ≤ δ := by rw [hβ, Complex.norm_real, Real.norm_of_nonneg hβ0]; exact hβle
  have hβε : ‖β‖ < ε := lt_of_le_of_lt hβn hδε
  have haε : ‖a‖ < ε := ha.trans_le (min_le_right _ _)
  obtain ⟨hσ0, hσb⟩ := hσlip a β (haε.trans_le (min_le_left _ _)) (hβε.trans_le (min_le_left _ _))
  have hDqdiff := norm_regDq_sub_le hLp0 (fun p p' hp hp' => hLp p p' (hp.trans_le (min_le_right _ _))
    (hp'.trans_le (min_le_right _ _))) (fun p hp => (hR p hp).2.1) (β := β) hσ0 h11 h9
  have hz : ‖regZ0 β a‖ ≤ Ls * δ := by
    unfold regZ0
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
    exact hσb.trans (mul_le_mul_of_nonneg_left hβn hLs0)
  have hdq : ‖regDq β s a - regDq 0 s a‖ ≤ Lp * (Ls * δ) := hDqdiff.trans (mul_le_mul_of_nonneg_left hz hLp0)
  have hDqn : ‖regDq β s a‖ ≤ (33 / 32) * regKappa := by
    have h := norm_le_norm_add_norm_sub' (regDq β s a) (regKappa : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hκ.le] at h
    linarith
  -- the denominator
  set D : ℂ := 1 - Complex.I * (s * slitSlope (s, a)) with hD
  have hDn : 15 / 16 ≤ ‖D‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (Complex.I * (s * slitSlope (s, a)))
    rw [norm_one, norm_mul, Complex.norm_I, one_mul] at h
    linarith
  have hD0 : D ≠ 0 := norm_pos_iff.mp (by linarith)
  have e0 : (((0 / (2 - 0) : ℝ)) : ℂ) = 0 := by simp
  have hq0 : regQ 0 s a = -(Complex.I * 2) * regDq 0 s a / D := by
    unfold regQ; rw [e0]; simp [hD]
  have hqδ : regQ δ s a = -(Complex.I * ((2 - δ : ℝ) : ℂ)) * regDq β s a / D := by
    unfold regQ; rw [← hβ]
  have hqd : regQ δ s a - regQ 0 s a =
      -Complex.I * (-(δ : ℂ) * regDq β s a + 2 * (regDq β s a - regDq 0 s a)) / D := by
    rw [hq0, hqδ]; push_cast; ring
  have hqn : ‖regQ δ s a - regQ 0 s a‖ ≤ (16 / 15) * ((33 / 32) * regKappa + 2 * Lp * Ls) * δ := by
    rw [hqd, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, div_le_iff₀ (by linarith : 0 < ‖D‖)]
    have hin : ‖-(δ : ℂ) * regDq β s a + 2 * (regDq β s a - regDq 0 s a)‖ ≤
        δ * ((33 / 32) * regKappa) + 2 * (Lp * (Ls * δ)) := by
      calc ‖-(δ : ℂ) * regDq β s a + 2 * (regDq β s a - regDq 0 s a)‖
          ≤ ‖-(δ : ℂ) * regDq β s a‖ + ‖2 * (regDq β s a - regDq 0 s a)‖ := norm_add_le _ _
        _ = δ * ‖regDq β s a‖ + 2 * ‖regDq β s a - regDq 0 s a‖ := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ, norm_mul]; simp
        _ ≤ δ * ((33 / 32) * regKappa) + 2 * (Lp * (Ls * δ)) := by
            gcongr
    have hpos : 0 ≤ δ * ((33 / 32) * regKappa) + 2 * (Lp * (Ls * δ)) := by positivity
    nlinarith only [hin, hDn, hpos, mul_nonneg hpos (by linarith : (0 : ℝ) ≤ ‖D‖ - 15 / 16)]
  have hlip := cpow_neg_half_lip (half_pos hκ) h2 g2
  unfold regR
  calc ‖regQ δ s a ^ (-(1 / 2 : ℂ)) - regQ 0 s a ^ (-(1 / 2 : ℂ))‖
      ≤ (1 / 2) * (regKappa / 2) ^ (-(3 / 2) : ℝ) * ‖regQ δ s a - regQ 0 s a‖ := hlip
    _ ≤ (1 / 2) * (regKappa / 2) ^ (-(3 / 2) : ℝ) * ((16 / 15) * ((33 / 32) * regKappa + 2 * Lp * Ls) * δ) := by
        gcongr
    _ ≤ L * δ := by
        have h0 : 0 ≤ (1 / 2) * (regKappa / 2) ^ (-(3 / 2) : ℝ) * (16 / 15) * ((33 / 32) * regKappa + 2 * Lp * Ls) := by
          have := Real.rpow_pos_of_pos (half_pos hκ) (-(3 / 2) : ℝ)
          positivity
        nlinarith only [h0, hδ, hLdef]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.regRoot_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regRoot_lip

end FormalResearch.ModularBootstrap.FiveTerm
