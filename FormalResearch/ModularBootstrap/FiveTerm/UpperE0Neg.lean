module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Real

/-!
# FIVE-U package E0: the analytic continuation of the band relation across the tip, and the negative side

The slit ratio `yy(a) = (cosh πx'(a) - √2)/(cosh πx'(a) + √2)` of the saddle frequency `x'(a) = virXPrime a` is holomorphic near `a = 0`
and equals `τ Y_0(τ)` (`τ = -a/K`) for real `a < 0` (band relation), hence on a disc (identity theorem).  For `a > 0` this gives
`(cosh πx - √2)/(cosh πx + √2) = τ Y_r(τ)` at the tip-side point `x = x'(a)`, `langerTau x = τ < 0`.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.SignUncertainty.CtChart

/-- `K = 2^{2/3} β_tip`. -/
noncomputable def Kt : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip

lemma Kt_pos : 0 < Kt := by unfold Kt; have := betaTip_pos; positivity

/-- The complex slit ratio at the saddle frequency. -/
noncomputable def yyC (a : ℂ) : ℂ :=
  (Complex.cosh ((π : ℂ) * virXPrime a) - (√2 : ℝ)) / (Complex.cosh ((π : ℂ) * virXPrime a) + (√2 : ℝ))

/-- `τ Y_0(τ)` at `τ = -a/K`. -/
noncomputable def zC (a : ℂ) : ℂ := (-a / (Kt : ℂ)) * psiBase.Y0 (-a / (Kt : ℂ))

lemma yyC_analyticAt : AnalyticAt ℂ yyC 0 := by
  have hX : AnalyticAt ℂ virXPrime 0 := analyticAt_of_cd contDiffAt_virXPrime
  have hc : AnalyticAt ℂ (fun a => Complex.cosh ((π : ℂ) * virXPrime a)) 0 :=
    analyticAt_cosh.comp (analyticAt_const.mul hX)
  have hch : Real.cosh (π * xiStar) = √2 := by
    have := Real.cosh_sq (π * xiStar)
    rw [sinh_pi_mul_xiStar] at this
    have hpos := Real.cosh_pos (π * xiStar)
    rw [← Real.sqrt_sq hpos.le, this]; norm_num
  have hcosh : Complex.cosh ((π : ℂ) * virXPrime 0) = ((√2 : ℝ) : ℂ) := by
    rw [virXPrime_zero, show (π : ℂ) * (xiStar : ℂ) = ((π * xiStar : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cosh, hch]
  unfold yyC
  refine (hc.sub analyticAt_const).div (hc.add analyticAt_const) ?_
  rw [hcosh]
  have : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : ((√2 : ℝ) : ℂ) + ((√2 : ℝ) : ℂ) = ((2 * √2 : ℝ) : ℂ) := by push_cast; ring
  rw [h2]
  exact_mod_cast (by positivity : (2 * √2 : ℝ) ≠ 0)

lemma zC_analyticAt : AnalyticAt ℂ zC 0 := by
  have hY : AnalyticAt ℂ psiBase.Y0 (-(0 : ℂ) / (Kt : ℂ)) := by
    have h0 : (-(0 : ℂ) / (Kt : ℂ)) = 0 := by simp
    rw [h0]
    exact psiBase.hY0_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self psiBase.hrY_pos))
  have hl : AnalyticAt ℂ (fun a : ℂ => -a / (Kt : ℂ)) 0 := (analyticAt_id.neg).div_const
  unfold zC
  exact hl.mul (hY.comp_of_eq hl rfl)

lemma ofReal_cosh_pi (x : ℝ) : Complex.cosh ((π : ℂ) * (x : ℂ)) = ((Real.cosh (π * x) : ℝ) : ℂ) := by
  rw [show (π : ℂ) * (x : ℂ) = ((π * x : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cosh]

/-- On a real `a` with `x'(a)` real, `yy(a)` is the real slit ratio. -/
lemma yyC_ofReal {a : ℝ} (him : (virXPrime (a : ℂ)).im = 0) :
    yyC (a : ℂ) = (((Real.cosh (π * (virXPrime (a : ℂ)).re) - √2) /
      (Real.cosh (π * (virXPrime (a : ℂ)).re) + √2) : ℝ) : ℂ) := by
  have hx : virXPrime (a : ℂ) = (((virXPrime (a : ℂ)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  unfold yyC
  rw [hx, ofReal_cosh_pi]
  simp only [Complex.ofReal_re]
  push_cast
  rfl

lemma zC_ofReal {τ : ℝ} (hτ : |τ| < psiBase.rY) :
    zC ((-(Kt * τ) : ℝ) : ℂ) = ((τ * Yr τ : ℝ) : ℂ) := by
  have h1 : -(((-(Kt * τ) : ℝ) : ℂ)) / (Kt : ℂ) = (τ : ℂ) := by
    have hK : (Kt : ℂ) ≠ 0 := by exact_mod_cast Kt_pos.ne'
    push_cast
    field_simp
  unfold zC
  rw [h1, Y0_real hτ]
  push_cast
  rfl

/-- The band relation for real `a < 0`: `yy(a) = τ Y_0(τ)`. -/
lemma yy_eq_zC_real : ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, -ε < a → a < 0 → yyC (a : ℂ) = zC (a : ℂ) := by
  obtain ⟨Y, hY, hev⟩ := saddle_phase_data
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp
    ((hev.and virV_saddle_real).and virXPrime_real_eventually)
  refine ⟨min ε (Kt * psiBase.rY), lt_min hε (mul_pos Kt_pos psiBase.hrY_pos), fun a ha1 ha2 => ?_⟩
  have haε : -ε < a := lt_of_le_of_lt (by linarith [min_le_left ε (Kt * psiBase.rY)]) ha1
  have haK : -(Kt * psiBase.rY) < a := lt_of_le_of_lt (by linarith [min_le_right ε (Kt * psiBase.rY)]) ha1
  have hsa : dist a 0 < ε := by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨haε, by linarith⟩
  obtain ⟨⟨h1, h2⟩, him⟩ := H hsa
  obtain ⟨v, hv0, hx, -, -⟩ := h1 ha2
  obtain ⟨-, -, -, htau⟩ := h2 ha2
  set x : ℝ := (virXPrime (a : ℂ)).re with hxdef
  have hxξ : xiStar < x := by
    rw [hx, ← edgeF_zero]; exact edgeF_strictMonoOn le_rfl hv0.le hv0
  set τ : ℝ := -a / Kt with hτdef
  have hKp := Kt_pos
  have hτ0 : 0 < τ := div_pos (by linarith) hKp
  have hτY : τ < psiBase.rY := by
    rw [hτdef, div_lt_iff₀ hKp]; linarith
  have htau' : tauPhase x = τ := htau
  obtain ⟨hr0, -, -, hband, hyI, hyY⟩ := psiBase.hY0_band τ hτ0 hτY
  set x1 : ℝ := xiStar + (psiBase.rC (τ : ℂ)).re with hx1def
  have hx1 : xiStar < x1 := by rw [hx1def]; linarith
  have hxx1 : x = x1 :=
    tauPhase_strictMonoOn.injOn (mem_Ici.mpr hxξ.le) (mem_Ici.mpr hx1.le) (htau'.trans hband.symm)
  rw [← hxx1] at hyI hyY
  have hr : 0 < (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) := by
    have := hyI.1
    unfold lowerYVal at this
    exact Real.sqrt_pos.mp this
  have hsq : lowerYVal x ^ 2 = (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) := by
    unfold lowerYVal; exact Real.sq_sqrt hr.le
  have haτ : a = -(Kt * τ) := by rw [hτdef]; field_simp
  have hzC : zC (a : ℂ) = ((τ * Yr τ : ℝ) : ℂ) := by
    rw [haτ]; exact zC_ofReal (by rw [abs_of_pos hτ0]; exact hτY)
  rw [hzC, yyC_ofReal him]
  congr 1
  rw [← hsq]
  exact hyY.symm

/-- **The band relation near `0`** (identity theorem): `yy(a) = zC(a)` on a complex disc. -/
lemma yy_eq_zC_ball : ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℂ, ‖a‖ < ε → yyC a = zC a := by
  obtain ⟨ε, hε, hreal⟩ := yy_eq_zC_real
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), yyC z = zC z := by
    have h1 : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[<] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        simpa using ne_of_lt ha
    refine h1.frequently ?_
    have : ∀ᶠ a : ℝ in 𝓝[<] (0 : ℝ), yyC (a : ℂ) = zC (a : ℂ) := by
      filter_upwards [Ioo_mem_nhdsLT (show -ε < 0 by linarith)] with a ha
      exact hreal a ha.1 ha.2
    exact this.frequently
  have hev := (yyC_analyticAt.frequently_eq_iff_eventually_eq zC_analyticAt).mp hfreq
  obtain ⟨ε2, hε2, H2⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε2, hε2, fun a ha => H2 (by rwa [dist_zero_right])⟩

/-- **The negative-side point.**  There is `ρ₁ > 0` such that for real `τ ∈ (-ρ₁, 0)` there is `x ∈ (0, ξ_*)` with `langerTau x = τ` and
`(cosh πx - √2)/(cosh πx + √2) = τ Y_r(τ)`. -/
lemma neg_data : ∃ ρ1 : ℝ, 0 < ρ1 ∧ ∀ τ : ℝ, -ρ1 < τ → τ < 0 →
    ∃ x : ℝ, 0 < x ∧ x < xiStar ∧ langerTau x = τ ∧
      (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) = τ * Yr τ := by
  obtain ⟨ε, hε, H⟩ := yy_eq_zC_ball
  obtain ⟨ε3, hε3, H3⟩ := Metric.eventually_nhds_iff.mp
    (langerTau_virXPrime_pos.and virXPrime_real_eventually)
  have hKp := Kt_pos
  refine ⟨min (min (ε / Kt) (ε3 / Kt)) psiBase.rY, lt_min (lt_min (div_pos hε hKp) (div_pos hε3 hKp)) psiBase.hrY_pos,
    fun τ hτ1 hτ2 => ?_⟩
  set m : ℝ := min (min (ε / Kt) (ε3 / Kt)) psiBase.rY with hm
  have hm1 : m ≤ ε / Kt := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ ε3 / Kt := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ psiBase.rY := min_le_right _ _
  -- the parameter
  set a : ℝ := -(Kt * τ) with hadef
  have ha0 : 0 < a := by rw [hadef]; nlinarith only [hKp, hτ2]
  have key : ∀ e : ℝ, -(e / Kt) < τ → -(Kt * τ) < e := fun e h => by
    have h1 := mul_lt_mul_of_pos_left h hKp
    have e1 : Kt * (e / Kt) = e := by field_simp
    rw [mul_neg, e1] at h1
    linarith only [h1]
  have haε : a < ε := key ε (by linarith only [hτ1, hm1])
  have haε3 : dist a 0 < ε3 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha0]
    exact key ε3 (by linarith only [hτ1, hm2])
  have hτY : |τ| < psiBase.rY := by
    rw [abs_of_neg hτ2]; linarith only [hτ1, hm3]
  obtain ⟨h3, him⟩ := H3 haε3
  obtain ⟨-, hxξ, hlt⟩ := h3 ha0
  obtain ⟨hx0, -, -⟩ := h3 ha0
  refine ⟨(virXPrime (a : ℂ)).re, hx0, hxξ, ?_, ?_⟩
  · rw [hlt, hadef]
    unfold Kt
    have h1 := betaTip_pos.ne'
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := by positivity
    field_simp
  · have hyz := H (a : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]; exact haε)
    rw [yyC_ofReal him, hadef, zC_ofReal hτY] at hyz
    exact_mod_cast hyz

/-- `xOfTauNeg τ = x` when `langerTau x = τ`, `0 < x < ξ_*`. -/
lemma xOfTauNeg_eq {τ x : ℝ} (hx0 : 0 < x) (hxξ : x < xiStar) (hl : langerTau x = τ) : xOfTauNeg τ = x := by
  unfold xOfTauNeg
  apply IsLeast.csInf_eq
  refine ⟨⟨hx0, hxξ.le, hl.ge⟩, fun x' hx' => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hx'
  by_contra hlt
  push Not at hlt
  have := langerTau_strictMonoOn (mem_Ioi.mpr h0) (mem_Ioi.mpr hx0) hlt
  linarith

lemma re_log_mEps {δ u : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu : |u| < 1) :
    (Complex.log (mEps δ (u : ℂ))).re = (Real.log (1 - u) - Real.log (1 - (1 - δ) * u)) / 2 := by
  have hu' := abs_lt.mp hu
  have h1 : 0 < 1 - u := by linarith [hu'.2]
  have h2 : 0 < 1 - (1 - δ) * u := by
    have : (1 - δ) * u ≤ 1 * |u| := by
      calc (1 - δ) * u ≤ (1 - δ) * |u| := mul_le_mul_of_nonneg_left (le_abs_self u) (by linarith)
        _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg u)
    linarith
  unfold mEps
  rw [Complex.log_re, Complex.norm_exp, Real.log_exp]
  have e1 : (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
  have e2 : (1 : ℂ) - (((1 - δ : ℝ) : ℂ)) * (u : ℂ) = ((1 - (1 - δ) * u : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
    Complex.sub_re, Complex.log_ofReal_re, Complex.log_ofReal_re]
  ring

/-- `oddLogF` in terms of `A_δ`. -/
lemma oddLogF_eq {δ u : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu : |u| < 1) :
    oddLogF δ u = -(u / 2) * aArcR δ (-u ^ 2) - u * (psiBase.Tout ((-u ^ 2 : ℝ) : ℂ)).re := by
  unfold oddLogF
  have hmu : |-u| < 1 := by rwa [abs_neg]
  have e : ((-u : ℝ) : ℂ) = -(u : ℂ) := by push_cast; ring
  rw [Complex.div_ofNat_re, Complex.sub_re, re_log_mEps hδ0 hδ1 hu, re_log_mEps hδ0 hδ1 hmu]
  have := log_sub_eq hδ0 hδ1 hu
  have e3 : (1 : ℝ) - -u = 1 + u := by ring
  have e4 : (1 : ℝ) - (1 - δ) * -u = 1 + (1 - δ) * u := by ring
  rw [e3, e4]
  linarith only [this]

/-- The real part of `ζ_D` on the tip side. -/
lemma zetaD_re {x : ℝ} (hq : 0 ≤ (√2 - Real.cosh (π * x)) / (√2 + Real.cosh (π * x))) :
    (zetaD (x : ℂ)).re = √((√2 - Real.cosh (π * x)) / (√2 + Real.cosh (π * x))) := by
  unfold zetaD
  rw [ofReal_cosh_pi]
  have e : (((√2 : ℝ) : ℂ) - ((Real.cosh (π * x) : ℝ) : ℂ)) / (((√2 : ℝ) : ℂ) + ((Real.cosh (π * x) : ℝ) : ℂ)) =
      (((√2 - Real.cosh (π * x)) / (√2 + Real.cosh (π * x)) : ℝ) : ℂ) := by push_cast; ring
  rw [e, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hq,
    Complex.ofReal_re]
  exact (Real.sqrt_eq_rpow _).symm

/-- **The real trace on `τ < 0`.**  The glue of the negative-side formula of `psiDelta` (odd part of `log F_δ(ζ_D(x(τ)))`) with the
holomorphic candidate: for `τ ∈ (-ρ₁, 0)` inside the radius, `psiDelta δ τ = realPsi δ τ`. -/
lemma psiDelta_neg {δ ρ0 MY ρ1 : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : Rad ρ0 MY)
    (hρ1 : ∀ τ : ℝ, -ρ1 < τ → τ < 0 →
      ∃ x : ℝ, 0 < x ∧ x < xiStar ∧ langerTau x = τ ∧
        (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) = τ * Yr τ)
    {τ : ℝ} (hτ1 : -ρ1 < τ) (hτ2 : τ < 0) (hτ : |τ| ≤ ρ0) : psiDelta δ τ = realPsi δ τ := by
  obtain ⟨x, hx0, hxξ, hlt, hrat⟩ := hρ1 τ hτ1 hτ2
  have hτr : |τ| < psiBase.rY := hτ.trans_lt h.ltY
  have hYp := Yr_pos hτr
  have hxN := xOfTauNeg_eq hx0 hxξ hlt
  obtain ⟨hw1, hw2⟩ := w_abs_le h hτ
  set w : ℝ := τ * Yr τ with hw
  have hwneg : w < 0 := mul_neg_of_neg_of_pos hτ2 hYp
  set u : ℝ := √(-w) with hu
  have hu2 : u ^ 2 = -w := Real.sq_sqrt (by linarith)
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hwu : -u ^ 2 = w := by rw [hu2]; ring
  have hulim : |u| < 1 := by
    rw [abs_of_pos hu0]
    by_contra hcon
    push Not at hcon
    have := abs_le.mp (hw2.trans (by norm_num : (1 / 16 : ℝ) ≤ 1))
    nlinarith only [hu2, hcon, hw2, abs_of_neg hwneg]
  have hc : 0 < Real.cosh (π * x) + √2 := by have := Real.cosh_pos (π * x); positivity
  have hq : (√2 - Real.cosh (π * x)) / (√2 + Real.cosh (π * x)) = -w := by
    rw [← hrat]
    have : √2 + Real.cosh (π * x) = Real.cosh (π * x) + √2 := by ring
    rw [this]
    have : Real.cosh (π * x) + √2 ≠ 0 := hc.ne'
    field_simp
    ring
  have hzeta : (zetaD (xOfTauNeg τ : ℂ)).re = u := by
    rw [hxN, zetaD_re (by rw [hq]; linarith)]
    rw [hq]
  have hst : 0 < √(-τ) := Real.sqrt_pos.mpr (by linarith)
  have hsq : u = √(-τ) * √(Yr τ) := by
    rw [hu, ← Real.sqrt_mul (by linarith)]
    congr 1
    rw [hw]; ring
  unfold psiDelta
  simp only [not_lt.mpr hτ2.le, hτ2, ↓reduceIte]
  rw [hzeta, oddLogF_eq hδ0 hδ1 hulim, hwu]
  unfold realPsi
  rw [← hw, hsq]
  have hC := tipC_pos
  have hk := kTip_pos
  unfold tipC at hC ⊢
  field_simp
  ring

/-! ### Parametrised negative-side trace over `D : OuterTipDatum` -/

lemma oddLogFOf_eq (D : OuterTipDatum) {δ u : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu : |u| < 1) :
    D.oddLogF δ u = -(u / 2) * aArcR δ (-u ^ 2) - u * (D.Tout ((-u ^ 2 : ℝ) : ℂ)).re := by
  unfold OuterTipDatum.oddLogF
  have hmu : |-u| < 1 := by rwa [abs_neg]
  rw [Complex.div_ofNat_re, Complex.sub_re, re_log_mEps hδ0 hδ1 hu, re_log_mEps hδ0 hδ1 hmu]
  have := log_sub_eq hδ0 hδ1 hu
  have e3 : (1 : ℝ) - -u = 1 + u := by ring
  have e4 : (1 : ℝ) - (1 - δ) * -u = 1 + (1 - δ) * u := by ring
  rw [e3, e4]
  linarith only [this]

/-- **The real trace on `τ < 0` for any `D : OuterTipDatum`.** -/
lemma psiDeltaOf_neg (D : OuterTipDatum) {δ ρ0 MY ρ1 : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : RadOf D ρ0 MY)
    (hρ1 : ∀ τ : ℝ, -ρ1 < τ → τ < 0 →
      ∃ x : ℝ, 0 < x ∧ x < xiStar ∧ langerTau x = τ ∧
        (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) = τ * Yr τ)
    {τ : ℝ} (hτ1 : -ρ1 < τ) (hτ2 : τ < 0) (hτ : |τ| ≤ ρ0) : psiDeltaOf D δ τ = realPsiOf D δ τ := by
  obtain ⟨x, hx0, hxξ, hlt, hrat⟩ := hρ1 τ hτ1 hτ2
  have hτr : |τ| < psiBase.rY := hτ.trans_lt h.ltY
  have hYp := Yr_pos hτr
  have hxN := xOfTauNeg_eq hx0 hxξ hlt
  obtain ⟨_, hw2⟩ := w_abs_leOf h hτ
  set w : ℝ := τ * Yr τ with hw
  have hwneg : w < 0 := mul_neg_of_neg_of_pos hτ2 hYp
  set u : ℝ := √(-w) with hu
  have hu2 : u ^ 2 = -w := Real.sq_sqrt (by linarith)
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hwu : -u ^ 2 = w := by rw [hu2]; ring
  have hulim : |u| < 1 := by
    rw [abs_of_pos hu0]
    by_contra hcon
    push Not at hcon
    nlinarith only [hu2, hcon, hw2, abs_of_neg hwneg]
  have hc : 0 < Real.cosh (π * x) + √2 := by have := Real.cosh_pos (π * x); positivity
  have hq : (√2 - Real.cosh (π * x)) / (√2 + Real.cosh (π * x)) = -w := by
    rw [← hrat]
    have : √2 + Real.cosh (π * x) = Real.cosh (π * x) + √2 := by ring
    rw [this]
    have : Real.cosh (π * x) + √2 ≠ 0 := hc.ne'
    field_simp
    ring
  have hzeta : (zetaD (xOfTauNeg τ : ℂ)).re = u := by
    rw [hxN, zetaD_re (by rw [hq]; linarith), hq]
  have hst : 0 < √(-τ) := Real.sqrt_pos.mpr (by linarith)
  have hsq : u = √(-τ) * √(Yr τ) := by
    rw [hu, ← Real.sqrt_mul (by linarith)]
    congr 1
    rw [hw]; ring
  unfold psiDeltaOf
  simp only [not_lt.mpr hτ2.le, hτ2, ↓reduceIte]
  rw [hzeta, oddLogFOf_eq D hδ0 hδ1 hulim, hwu]
  unfold realPsiOf
  rw [← hw, hsq]
  have hC := tipC_pos
  have hk := kTip_pos
  unfold tipC at hC ⊢
  field_simp
  ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
