module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Fexact
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton
public import FormalResearch.ModularBootstrap.Upper.Ramped.RampedVacuumWeight
public import FormalResearch.ModularBootstrap.Upper.Ramped.LangerKernelBounds
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Bdry

/-!
# FIVE-U assembly A4, step (β) closed: `PrefA4 ≥ c_* c` on a window `[lo, hi] ⊂ (ξ_*, ∞)`

For `x > ξ_*`: `τ(x) ≥ 0`, so `Fexact = ‖F_δ(ζ_D(x))‖` (the `Ψ_δ` factor is `exp 0`).

The `δ`-independence of `F_δ` up to a factor `√‖1-z‖` is now proved from `mEps` alone:
`‖m_δ(z)‖ √‖1-(1-δ)z‖ = √‖1-z‖` on the unit disc, so `phiG G δ z = √‖1-z‖ ‖F^*_G(z)‖` for every `G`.  This replaces the
`Gout`-specific `fDelta_factor` (plan item `PrefLower`); the general statements need only continuity of `F_δ` on the closed
half-disc minus the singular points (`D.hfDelta_cont`, `δ < 1/4`) and `G 0 = 1`.  The window lower bound is proved once for an
arbitrary value `F` (`a4Pref_gen`), and `a4PrefLower` (Virasoro) and `a4PrefLowerOf D` (general) are its instances.  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref FormalResearch.ModularBootstrap.FiveTerm.UpperE7
  FormalResearch.ModularBootstrap.FiveTerm.StripOuter

/-- The `δ`-twisted modulus `‖F_δ^G(z)‖ √‖1-(1-δ)z‖` for an arbitrary outer function `G`. -/
noncomputable def phiG (G : ℂ → ℂ) (δ : ℝ) (z : ℂ) : ℝ :=
  ‖fDelta G δ z‖ * Real.sqrt ‖(1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * z‖

/-- The Virasoro `δ`-twisted modulus `‖F_δ(z)‖ √‖1-(1-δ)z‖` (`Gout`). -/
noncomputable def phi (δ : ℝ) (z : ℂ) : ℝ := phiG Gout δ z

lemma norm_cpow_neg_half {w : ℂ} : ‖w ^ (-(1 / 2 : ℂ))‖ = (Real.sqrt ‖w‖)⁻¹ := by
  have : (-(1 / 2 : ℂ)) = (((-(1 / 2) : ℝ)) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_cpow_real, Real.rpow_neg (norm_nonneg _), Real.sqrt_eq_rpow]

lemma one_sub_ne_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * z ≠ 0 := by
  intro h
  have hn : ‖(((1 - δ : ℝ)) : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt 0 (1 - δ) with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith only [norm_nonneg z, hz, hδ0]
    · rw [abs_of_neg h0]; nlinarith only [norm_nonneg z, hz, hδ1]
  have : (((1 - δ : ℝ)) : ℂ) * z = 1 := by linear_combination -h
  rw [this] at hn; simp at hn

lemma one_sub_z_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : (1 : ℂ) - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  rw [this] at hz; simp at hz

/-- On the unit disc, `‖m_δ(z)‖ √‖1-(1-δ)z‖ = √‖1-z‖`: the `δ`-dependence of the regulariser is exactly the
factor `√‖1-(1-δ)z‖`. -/
lemma norm_mEps_mul_sqrt {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖mEps δ z‖ * Real.sqrt ‖(1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * z‖ = Real.sqrt ‖(1 : ℂ) - z‖ := by
  have hA : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.2 (one_sub_z_ne_zero hz)
  have hB : 0 < ‖(1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * z‖ := norm_pos_iff.2 (one_sub_ne_zero hδ0 hδ1 hz)
  have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hw : ((1 / 2 : ℂ) * (Complex.log (1 - z) - Complex.log (1 - (((1 - δ : ℝ)) : ℂ) * z))).re =
      1 / 2 * (Real.log ‖(1 : ℂ) - z‖ - Real.log ‖(1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * z‖) := by
    rw [h2, Complex.re_ofReal_mul, Complex.sub_re, Complex.log_re, Complex.log_re]
  have hmod : ‖mEps δ z‖ = Real.sqrt ‖(1 : ℂ) - z‖ / Real.sqrt ‖(1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * z‖ := by
    unfold mEps
    rw [Complex.norm_exp, hw, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hA,
      Real.rpow_def_of_pos hB, ← Real.exp_sub]
    congr 1; ring
  rw [hmod, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 hB)]

/-- **Modulus identity**: `phiG G δ z = √‖1-z‖ · ‖F^*_G(z)‖` on the unit disc, for every `G` and `δ ∈ (0,1)`. -/
lemma phiG_eq_mod (G : ℂ → ℂ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    phiG G δ z = Real.sqrt ‖(1 : ℂ) - z‖ * ‖fStar G z‖ := by
  have := norm_mEps_mul_sqrt hδ0 hδ1 hz
  unfold phiG fDelta
  rw [norm_mul]
  linear_combination (‖fStar G z‖) * this

lemma phiG_halfDisc_eq (G : ℂ → ℂ) {δ δ0 : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ0 : 0 < δ0) (hδ01 : δ0 < 1)
    {z : ℂ} (hz : z ∈ halfDisc) : phiG G δ z = phiG G δ0 z := by
  rw [phiG_eq_mod G hδ hδ1 hz.1, phiG_eq_mod G hδ0 hδ01 hz.1]

lemma halfDisc_sub_diff : halfDisc ⊆ closure halfDisc \ singPts := by
  intro z hz
  refine ⟨subset_closure hz, fun h => ?_⟩
  have h1 := hz.1
  simp only [singPts, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h <;> rw [h] at h1 <;> simp at h1

/-- `phiG G δ` is continuous on `closure halfDisc \ singPts` once `F_δ^G` is. -/
lemma continuousOn_phiG {G : ℂ → ℂ} {δ : ℝ} (hf : ContinuousOn (fDelta G δ) (closure halfDisc \ singPts)) :
    ContinuousOn (phiG G δ) (closure halfDisc \ singPts) := by
  unfold phiG
  exact hf.norm.mul (Real.continuous_sqrt.comp_continuousOn (Continuous.continuousOn (by fun_prop)))

lemma continuousOn_phi {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ContinuousOn (phi δ) (closure halfDisc \ singPts) :=
  continuousOn_phiG (fDelta_hAdm gout_outerDatum_g1Out hδ0 hδ1).cont

/-- `phiG G δ` is `δ`-independent on the closure of the half-disc, given continuity of both sides there. -/
lemma phiG_eq_closure (G : ℂ → ℂ) {δ δ0 : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ0 : 0 < δ0) (hδ01 : δ0 < 1)
    (hc : ContinuousOn (phiG G δ) (closure halfDisc \ singPts))
    (hc0 : ContinuousOn (phiG G δ0) (closure halfDisc \ singPts))
    {w : ℂ} (hw : w ∈ closure halfDisc \ singPts) : phiG G δ w = phiG G δ0 w := by
  have : (𝓝[halfDisc] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw.1
  have t1 : Tendsto (phiG G δ) (𝓝[halfDisc] w) (𝓝 (phiG G δ w)) :=
    ((hc w hw).mono halfDisc_sub_diff).tendsto
  have t2 : Tendsto (phiG G δ0) (𝓝[halfDisc] w) (𝓝 (phiG G δ0 w)) :=
    ((hc0 w hw).mono halfDisc_sub_diff).tendsto
  have he : phiG G δ =ᶠ[𝓝[halfDisc] w] phiG G δ0 :=
    eventually_nhdsWithin_of_forall fun z hz => phiG_halfDisc_eq G hδ hδ1 hδ0 hδ01 hz
  exact tendsto_nhds_unique_of_eventuallyEq t1 t2 he

/-- Virasoro `phi` is `δ`-independent on the closure of the half-disc. -/
lemma phi_eq_closure {δ δ0 : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ0 : 0 < δ0) (hδ01 : δ0 < 1) {w : ℂ}
    (hw : w ∈ closure halfDisc \ singPts) : phi δ w = phi δ0 w :=
  phiG_eq_closure Gout hδ hδ1 hδ0 hδ01 (continuousOn_phi hδ hδ1) (continuousOn_phi hδ0 hδ01) hw

/-- `phi δ` is `δ`-independent on the open half-disc (Virasoro). -/
lemma phi_eq_halfDisc {δ δ0 : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ0 : 0 < δ0) (hδ01 : δ0 < 1) {z : ℂ}
    (hz : z ∈ halfDisc) : phi δ z = phi δ0 z :=
  phiG_halfDisc_eq Gout hδ hδ1 hδ0 hδ01 hz

/-- On the slit, `‖F_δ^G(iy)‖ ≥ ½ ‖F_{δ0}^G(iy)‖` for `δ, δ0 ∈ (0,1)`, `y ∈ (0,1)`, given continuity. -/
lemma fnorm_slit_geG {G : ℂ → ℂ} {δ δ0 : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ0 : 0 < δ0) (hδ01 : δ0 < 1)
    (hc : ContinuousOn (phiG G δ) (closure halfDisc \ singPts))
    (hc0 : ContinuousOn (phiG G δ0) (closure halfDisc \ singPts)) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    1 / 2 * ‖fDelta G δ0 (Complex.I * y)‖ ≤ ‖fDelta G δ (Complex.I * y)‖ := by
  have h := phiG_eq_closure G hδ hδ1 hδ0 hδ01 hc hc0 (slit_mem_diff hy)
  unfold phiG at h
  have hlo : ∀ e : ℝ, 0 < e → e < 1 → 1 ≤ ‖(1 : ℂ) - (((1 - e : ℝ)) : ℂ) * (Complex.I * y)‖ := by
    intro e he he1
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have : ((1 : ℂ) - (((1 - e : ℝ)) : ℂ) * (Complex.I * y)).re = 1 := by simp
    rw [this]; simp
  have hhi : ‖(1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * (Complex.I * y)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hy.1, abs_of_pos (by linarith)]
    nlinarith only [hy.1, hy.2, hδ]
  have hs1 : 1 ≤ Real.sqrt ‖(1 : ℂ) - (((1 - δ0 : ℝ)) : ℂ) * (Complex.I * y)‖ := by
    rw [Real.one_le_sqrt]; exact hlo δ0 hδ0 hδ01
  have hs2 : Real.sqrt ‖(1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * (Complex.I * y)‖ ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [hhi]
  have hp := norm_nonneg (fDelta G δ (Complex.I * y))
  have hp0 := norm_nonneg (fDelta G δ0 (Complex.I * y))
  have hsp : 0 ≤ Real.sqrt ‖(1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * (Complex.I * y)‖ := Real.sqrt_nonneg _
  nlinarith only [h, hs1, hs2, hp, hp0, hsp, mul_le_mul_of_nonneg_left hs2 hp, mul_le_mul_of_nonneg_left hs1 hp0]

/-- Virasoro slit bound (`Gout`). -/
lemma fnorm_slit_ge {δ δ0 : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ0 : 0 < δ0) (hδ01 : δ0 < 1) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    1 / 2 * ‖fDelta Gout δ0 (Complex.I * y)‖ ≤ ‖fDelta Gout δ (Complex.I * y)‖ :=
  fnorm_slit_geG hδ hδ1 hδ0 hδ01 (continuousOn_phi hδ hδ1) (continuousOn_phi hδ0 hδ01) hy

/-- General-`D` slit bound (`D.hfDelta_cont`, `δ, δ0 < 1/4`). -/
lemma fnorm_slit_geOf (D : UpperDatum) {δ δ0 : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 4) (hδ0 : 0 < δ0)
    (hδ01 : δ0 < 1 / 4) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    1 / 2 * ‖fDelta D.Gout δ0 (Complex.I * y)‖ ≤ ‖fDelta D.Gout δ (Complex.I * y)‖ :=
  fnorm_slit_geG hδ (by linarith) hδ0 (by linarith) (continuousOn_phiG (D.hfDelta_cont hδ hδ1))
    (continuousOn_phiG (D.hfDelta_cont hδ0 hδ01)) hy

/-- `F_δ^G(0) = 1` from `G 0 = 1` (`mEps_zero`). -/
lemma fDelta_zero_of_G {G : ℂ → ℂ} (hG0 : G 0 = 1) (δ : ℝ) : fDelta G δ 0 = 1 := by
  simp [fDelta, fStar, mEps_zero, hG0]

/-- `G(0) = 1` for the general outer tip datum (as `gout_zeroOf`, the Virasoro copy being private). -/
lemma gout_zero_of (D : OuterTipDatum) : D.Gout 0 = 1 := by
  have h0 : (0 : ℂ) ∈ closure halfDisc := mem_closure_halfDisc (by simp) (by simp)
  have hnorm : ‖(0 : ℂ)‖ < D.ρLog := by simpa only [norm_zero] using D.hρLog_pos
  rw [D.hlogG_exp 0 h0 hnorm, D.hlogG_0, Complex.exp_zero]

/-- `ζ_D(x) = i y(x)` on `x ≥ ξ_*`, and `F_even^exact = ‖F_δ(ζ_D)‖` there (the `Ψ` factor is `exp 0`). -/
lemma Fexact_eq_norm_ge (P0 : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    Fexact P0 c x = ‖fDelta Gout (delta P0 c) (zetaD (x : ℂ))‖ := by
  have hτ : 0 ≤ langerTau x := by
    rcases hx.eq_or_lt with he | hl
    · rw [← he, langerTau_xiStar]
    · exact (langerTau_pos_of_gt hl).le
  unfold Fexact
  have hmx : max (-(langerTau x)) 0 = 0 := max_eq_right (by linarith)
  rw [hmx, Real.zero_rpow (by norm_num)]
  simp

lemma FexactOf_eq_norm_ge (D : OuterTipDatum) (P0 : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    UpperE10.FexactOf D P0 c x = ‖fDelta D.Gout (delta P0 c) (zetaD (x : ℂ))‖ := by
  have hτ : 0 ≤ langerTau x := by
    rcases hx.eq_or_lt with he | hl
    · rw [← he, langerTau_xiStar]
    · exact (langerTau_pos_of_gt hl).le
  unfold UpperE10.FexactOf
  have hmx : max (-(langerTau x)) 0 = 0 := max_eq_right (by linarith)
  rw [hmx, Real.zero_rpow (by norm_num)]
  simp

/-- **Lower bound for the value `‖F_δ^G(ζ_D(x))‖` on `[lo, hi] ⊂ [ξ_*, ∞)`**, uniformly in `δ ∈ (0, 1/4)`, from the
`δ = 1/8` lower bound `m0` and the slit comparison. -/
lemma fnorm_ge_gen {G : ℂ → ℂ} (hG0 : ∀ e : ℝ, 0 < e → e < 1 / 4 → fDelta G e 0 = 1)
    (hslit : ∀ e e0 : ℝ, 0 < e → e < 1 / 4 → 0 < e0 → e0 < 1 / 4 → ∀ y : ℝ, y ∈ Ioo (0 : ℝ) 1 →
      1 / 2 * ‖fDelta G e0 (Complex.I * y)‖ ≤ ‖fDelta G e (Complex.I * y)‖)
    {lo hi m0 : ℝ} (hlo : xiStar ≤ lo) (hm : ∀ x ∈ Icc lo hi, m0 ≤ ‖fDelta G (1 / 8) (zetaD (x : ℂ))‖)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {x : ℝ} (hx : x ∈ Icc lo hi) :
    1 / 2 * m0 ≤ ‖fDelta G δ (zetaD (x : ℂ))‖ := by
  have hxs' : xiStar ≤ x := le_trans hlo hx.1
  have := hm x hx
  rcases hxs'.eq_or_lt with he | hxs
  · have hz : zetaD ((x : ℝ) : ℂ) = 0 := by
      rw [zetaD_ge hxs', ← he, yOfX_xiStar]; simp
    rw [hz] at this ⊢
    rw [hG0 δ hδ0 hδ1, norm_one]
    rw [hG0 (1 / 8) (by norm_num) (by norm_num), norm_one] at this
    linarith only [this]
  · rw [zetaD_ge hxs']
    rw [zetaD_ge hxs'] at this
    have h := hslit δ (1 / 8) hδ0 hδ1 (by norm_num) (by norm_num) (yOfX x) (yOfX_mem hxs)
    linarith only [h, this]

/-- **`Fexact ≥ m0/2` on `[lo, hi] ⊂ (ξ_*, ∞)`, uniformly in `δ ∈ (0, 1/4)`** (Virasoro). -/
lemma fexact_ge {lo hi : ℝ} (hlo : xiStar ≤ lo) {m0 : ℝ}
    (hm : ∀ x ∈ Icc lo hi, m0 ≤ ‖fDelta Gout (1 / 8) (zetaD (x : ℂ))‖) (P0 : CutoffParams) {c : ℝ}
    (hc : (16 * P0.Kδ) ^ 2 + 1 ≤ c) {x : ℝ} (hx : x ∈ Icc lo hi) : 1 / 2 * m0 ≤ Fexact P0 c x := by
  have hKd := P0.Kδ_pos
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P0.Kδ)]
  have hδ0 := UpperE1.delta_pos P0 hc1
  have hδ1 := UpperE1.delta_lt_quarter P0 hc
  rw [Fexact_eq_norm_ge P0 c (le_trans hlo hx.1)]
  exact fnorm_ge_gen (fun e he he' => fDelta_zero gout_outerDatum_g1Out he (by linarith))
    (fun e e0 h1 h2 h3 h4 y hy => fnorm_slit_ge h1 (by linarith) h3 (by linarith) hy) hlo hm hδ0 hδ1 hx

/-- **`F_even^exact ≥ m0/2` on `[lo, hi]` over `D : UpperDatum`** (general-weight form of `fexact_ge`). -/
lemma fexact_geOf (D : UpperDatum) {lo hi : ℝ} (hlo : xiStar ≤ lo) {m0 : ℝ}
    (hm : ∀ x ∈ Icc lo hi, m0 ≤ ‖fDelta D.Gout (1 / 8) (zetaD (x : ℂ))‖) (P0 : CutoffParams) {c : ℝ}
    (hc : (16 * P0.Kδ) ^ 2 + 1 ≤ c) {x : ℝ} (hx : x ∈ Icc lo hi) :
    1 / 2 * m0 ≤ UpperE10.FexactOf D.toOuterTipDatum P0 c x := by
  have hKd := P0.Kδ_pos
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P0.Kδ)]
  have hδ0 := UpperE1.delta_pos P0 hc1
  have hδ1 := UpperE1.delta_lt_quarter P0 hc
  rw [FexactOf_eq_norm_ge D.toOuterTipDatum P0 c (le_trans hlo hx.1)]
  exact fnorm_ge_gen (fun e _ _ => fDelta_zero_of_G (gout_zero_of D.toOuterTipDatum) e)
    (fun e e0 h1 h2 h3 h4 y hy => fnorm_slit_geOf D h1 h2 h3 h4 hy) hlo hm hδ0 hδ1 hx

lemma exists_fnorm_lower {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ m0 : ℝ, 0 < m0 ∧ ∀ x ∈ Icc lo hi, m0 ≤ ‖fDelta Gout (1 / 8) (zetaD (x : ℂ))‖ := by
  rcases (Icc lo hi).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (continuousOn_fnorm (δ := 1 / 8) (by norm_num) (by norm_num) hlo)
  exact ⟨_, fnorm_pos (by norm_num) (by norm_num) (lt_of_lt_of_le hlo hx0.1), fun x hx => hmin hx⟩

lemma exists_fnorm_lowerOf (D : UpperDatum) {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ m0 : ℝ, 0 < m0 ∧ ∀ x ∈ Icc lo hi, m0 ≤ ‖fDelta D.Gout (1 / 8) (zetaD (x : ℂ))‖ := by
  rcases (Icc lo hi).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (UpperE7.continuousOn_fnormOf D (δ := 1 / 8) (by norm_num) (by norm_num) hlo)
  exact ⟨_, UpperE7.fnorm_posOf D (by norm_num) (by norm_num) (lt_of_lt_of_le hlo hx0.1), fun x hx => hmin hx⟩

/-- The window lower bound for the Virasoro `Fexact`: `m0` and an `F`-threshold uniform in `P0`. -/
lemma fexact_window_lower (lo hi : ℝ) (hlo : xiStar ≤ lo) :
    ∃ m0 : ℝ, 0 < m0 ∧ ∀ P0 : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      ∀ x ∈ Icc lo hi, 1 / 2 * m0 ≤ Fexact P0 c x := by
  obtain ⟨m0, hm0, hm⟩ := exists_fnorm_lower (hi := hi) (lt_of_lt_of_le xiStar_pos hlo)
  exact ⟨m0, hm0, fun P0 => ⟨max 1 ((16 * P0.Kδ) ^ 2 + 1), le_max_left _ _,
    fun c hc x hx => fexact_ge hlo hm P0 ((le_max_right _ _).trans hc) hx⟩⟩

/-- The window lower bound for `FexactOf D`. -/
lemma fexact_window_lowerOf (D : UpperDatum) (lo hi : ℝ) (hlo : xiStar ≤ lo) :
    ∃ m0 : ℝ, 0 < m0 ∧ ∀ P0 : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      ∀ x ∈ Icc lo hi, 1 / 2 * m0 ≤ UpperE10.FexactOf D.toOuterTipDatum P0 c x := by
  obtain ⟨m0, hm0, hm⟩ := exists_fnorm_lowerOf D (hi := hi) (lt_of_lt_of_le xiStar_pos hlo)
  exact ⟨m0, hm0, fun P0 => ⟨max 1 ((16 * P0.Kδ) ^ 2 + 1), le_max_left _ _,
    fun c hc x hx => fexact_geOf D hlo hm P0 ((le_max_right _ _).trans hc) hx⟩⟩

lemma t1_eq {c : ℝ} (hc : 0 < c) :
    (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) = (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * kTip * c := by
  have hk := kTip_pos
  rw [UpperE1.lam_eq hc]
  have e : 2 * Real.sqrt 2 / (π * (kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ))) =
      (2 * Real.sqrt 2 / π) * (kTip ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ)) := by
    have e1 : kTip ^ (-(2 / 3) : ℝ) = (kTip ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg hk.le _
    have e2 : c ^ (-(2 / 3) : ℝ) = (c ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg hc.le _
    have p1 : 0 < kTip ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hk _
    have p2 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
    rw [e1, e2]; field_simp
  rw [e, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (Real.rpow_nonneg hk.le _)
    (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hk.le, ← Real.rpow_mul hc.le]
  norm_num; ring

lemma ks_bound {lo hi : ℝ} (hlo : 0 < lo) : ∃ M : ℝ, ∀ x ∈ Icc lo hi, |Ks x| ≤ M := by
  have hc : ContinuousOn Ks (Icc lo hi) := by
    unfold Ks
    exact (contDiffOn_langerK_xiStar.continuousOn.mono
      (fun x (hx : x ∈ Icc lo hi) => (lt_of_lt_of_le hlo hx.1 : 0 < x))).sub continuousOn_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨M, fun x hx => by simpa using hM x hx⟩

lemma dk_bound {lo hi : ℝ} (hlo : xiStar ≤ lo) :
    ∃ M : ℝ, ∀ x ∈ Icc lo hi, |deriv (fun y => langerK x y) xiStar| ≤ M := by
  have hξ := xiStar_pos
  obtain ⟨C, hC, hb⟩ := langerK_deriv_bounds (max (hi - xiStar) 1) (lt_max_of_lt_right one_pos)
  refine ⟨C / (1 + xiStar), fun x hx => ?_⟩
  have hmem : x ∈ langerX (max (hi - xiStar) 1) :=
    ⟨by linarith [hx.1], by linarith [hx.2, le_max_left (hi - xiStar) 1]⟩
  exact (hb x hmem xiStar le_rfl).1

/-- **The window lower bound for an arbitrary value `F` of `F_even^exact`**: if `F P0 c x ≥ m0/2` on `[lo, hi]` for
`c ≥ c_1(P0)`, then `prefOf c x (F P0 c x) ≥ c_* c` there, uniformly in `P0`.  Both `a4PrefLower` and `a4PrefLowerOf`
are instances. -/
theorem a4Pref_gen {F : CutoffParams → ℝ → ℝ → ℝ} {lo hi : ℝ} (hlo : xiStar ≤ lo) {m0 : ℝ} (hm0 : 0 < m0)
    (hF : ∀ P0 : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc lo hi, 1 / 2 * m0 ≤ F P0 c x) :
    ∃ cStar : ℝ, 0 < cStar ∧ ∀ P0 : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      ∀ x : ℝ, lo ≤ x → x ≤ hi → cStar * c ≤ prefOf c x (F P0 c x) := by
  have hξ := xiStar_pos
  have hlo0 : 0 < lo := by linarith
  obtain ⟨MK, hMK⟩ := ks_bound (hi := hi) hlo0
  obtain ⟨MD0, hMD0⟩ := dk_bound (hi := hi) hlo
  set MD : ℝ := max MD0 0 with hMD
  have hMD0' : 0 ≤ MD := le_max_right _ _
  have hk := kTip_pos
  have hkap := kappaComb_pos
  have hZ : 0 < |airyZero 1| := abs_pos.2 (airyZero_neg 1).ne
  have hk1 : 0 < (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * kTip := by positivity
  refine ⟨(2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * kTip * Real.exp (-(3 / 2 * MK)) * (4 * π * Real.sqrt kappaComb) *
    kappaComb * (1 / 2 * m0) * Real.exp (-1), by positivity, fun P0 => ?_⟩
  obtain ⟨cl, hcl, hL⟩ := UpperE1.lam_le_of_large (ε := kappaComb / (|airyZero 1| * MD + 1)) (by positivity)
  obtain ⟨cF, hcF, hFb⟩ := hF P0
  refine ⟨max cl cF, le_trans hcl (le_max_left _ _), fun c hc x hx1 hx2 => ?_⟩
  have hcl' : cl ≤ c := (le_max_left _ _).trans hc
  have hcF' : cF ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hcF, hcF']
  have hxm : x ∈ Icc lo hi := ⟨hx1, hx2⟩
  have hF' := hFb c hcF' x hxm
  have hlam := hL c hcl'
  have hl0 : 0 < lam c := UpperE7.lam_pos' hc0
  have hKs : -(3 / 2 * MK) ≤ -(3 / 2 * Ks x) := by
    have := (le_abs_self (Ks x)).trans (hMK x hxm)
    linarith only [this]
  have hE1 : Real.exp (-(3 / 2 * MK)) ≤ Real.exp (-(3 / 2 * Ks x)) := Real.exp_le_exp.mpr hKs
  have hD : |airyZero 1| * lam c / kappaComb * |deriv (fun y => langerK x y) xiStar| ≤ 1 := by
    have hDx : |deriv (fun y => langerK x y) xiStar| ≤ MD := (hMD0 x hxm).trans (le_max_left _ _)
    have h1 : |airyZero 1| * lam c / kappaComb * |deriv (fun y => langerK x y) xiStar| ≤
        |airyZero 1| * lam c / kappaComb * MD := mul_le_mul_of_nonneg_left hDx (by positivity)
    refine h1.trans ?_
    have h2 : lam c * (|airyZero 1| * MD + 1) ≤ kappaComb := by
      have := mul_le_mul_of_nonneg_right hlam (by positivity : (0 : ℝ) ≤ |airyZero 1| * MD + 1)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    rw [div_mul_eq_mul_div, div_le_one hkap]
    nlinarith only [h2, hl0, mul_nonneg hZ.le hMD0']
  have hE3 : Real.exp (-1) ≤
      Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)) := by
    refine Real.exp_le_exp.mpr ?_
    have := (neg_abs_le (deriv (fun y => langerK x y) xiStar))
    have h3 : |airyZero 1| * lam c / kappaComb * |deriv (fun y => langerK x y) xiStar| ≥
        |airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    linarith only [hD, h3]
  unfold prefOf
  rw [t1_eq hc0]
  have hF0 : 0 ≤ 1 / 2 * m0 := by positivity
  have hFn : 0 ≤ F P0 c x := hF0.trans hF'
  calc _ = ((2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * kTip * c) * Real.exp (-(3 / 2 * MK)) *
        (4 * π * Real.sqrt kappaComb) * kappaComb * (1 / 2 * m0) * Real.exp (-1) := by ring
    _ ≤ _ := by gcongr

/-- The window lower bound `A4PrefLower` for the general datum: `PrefA4Of D ≥ c_* c` on compact windows. -/
def A4PrefLowerOf (D : UpperDatum) : Prop :=
  ∀ lo hi : ℝ, xiStar ≤ lo → ∃ cStar : ℝ, 0 < cStar ∧ ∀ P0 : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ x : ℝ, lo ≤ x → x ≤ hi → cStar * c ≤ PrefA4Of D.toOuterTipDatum P0 c x

/-- **`PrefA4 ≥ c_* c'` on `[lo, hi] ⊂ (ξ_*, ∞)`, uniformly in `δ`** (Virasoro; instance of `a4Pref_gen`). -/
theorem a4PrefLower : A4PrefLower := by
  intro lo hi hlo
  obtain ⟨m0, hm0, hb⟩ := fexact_window_lower lo hi hlo
  exact a4Pref_gen (F := fun P0 c x => Fexact P0 c x) hlo hm0 hb

/-- **General-`D` window lower bound**: `A4PrefLowerOf D` (instance of `a4Pref_gen` at `FexactOf`). -/
theorem a4PrefLowerOf_thm (D : UpperDatum) : A4PrefLowerOf D := by
  intro lo hi hlo
  obtain ⟨m0, hm0, hb⟩ := fexact_window_lowerOf D lo hi hlo
  exact a4Pref_gen (F := fun P0 c x => UpperE10.FexactOf D.toOuterTipDatum P0 c x) hlo hm0 hb

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.a4PrefLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4PrefLower

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.one_sub_z_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_sub_z_ne_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.norm_mEps_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_mEps_mul_sqrt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.phiG_eq_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phiG_eq_mod

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.phiG_halfDisc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phiG_halfDisc_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.continuousOn_phiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_phiG

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.phiG_eq_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phiG_eq_closure

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.phi_eq_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phi_eq_closure

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.phi_eq_halfDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phi_eq_halfDisc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.fnorm_slit_geG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fnorm_slit_geG

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.fnorm_slit_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fnorm_slit_ge

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.fnorm_slit_geOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fnorm_slit_geOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.fDelta_zero_of_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fDelta_zero_of_G

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.gout_zero_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gout_zero_of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.Fexact_eq_norm_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fexact_eq_norm_ge

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.FexactOf_eq_norm_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FexactOf_eq_norm_ge

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.fnorm_ge_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fnorm_ge_gen

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.fexact_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fexact_ge

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.fexact_geOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fexact_geOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.exists_fnorm_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_fnorm_lower

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.exists_fnorm_lowerOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_fnorm_lowerOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.fexact_window_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fexact_window_lower

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.fexact_window_lowerOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fexact_window_lowerOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.a4Pref_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4Pref_gen

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.a4PrefLowerOf_thm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4PrefLowerOf_thm

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower
