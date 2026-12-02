module

public import FormalResearch.ModularBootstrap.Integrality.HBReserveDefs
public import FormalResearch.ModularBootstrap.Integrality.ReserveCore
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBLower

/-!
# Terminal window of the transported test density (`int:hb-reserve`, `bl:norm`(b) at `t_m`)

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`), proof of (a): by `bl:norm`(b) the transported densities
`Ψ̃_n = psiTildeSrc` converge to `G_N/‖G_N‖₁` in `C^1` near the terminal node `t_m`. For slack-feasible source tests at
a threshold `T_n` with `u_{c_n}(T_n) → t_m` (bounded `s`-threshold, prescribed sites), this gives the real-variable
slope window

  `-(1+δ) a (y - x) ≤ r_n(y) - r_n(x) ≤ -(1-δ) a (y - x)`, `x ≤ y` in `[t_m - ρ, t_m + ρ]`,

for `r_n(x) = Re Ψ̃_n(x)` and `a = |G_N'(t_m)|/‖G_N‖₁` (`hbSlope D`), together with `r_n(u_T) ≥ 0`.

* `hb_window_slope`: the window and the sign at the threshold chart point.
* `chart_eta_bounds`: `η = B - T` and the chart distance `u_T - u_B`: `η = (1 ± δ) c_* c^{1/3} (u_T - u_B)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.ModularBootstrap.Mixtures ConcreteBootstrap FixedWeightTip FixedWeightBand
  FormalResearch.ModularBootstrap.FixedWeight

/-- `deriv` of the `s`-variable density: `Ψ̃_S(s) = β Ψ̃(-β s)`. -/
lemma deriv_psiS_eq {ψ : ℝ → (ℝ → ℝ) → ℂ → ℂ} {c : ℝ} {g : ℝ → ℝ} {s : ℂ}
    (h : DifferentiableAt ℂ (ψ c g) (-((betaTip : ℝ) : ℂ) * s)) :
    deriv (psiS ψ c g) s = -((betaTip : ℝ) : ℂ) ^ 2 * deriv (ψ c g) (-((betaTip : ℝ) : ℂ) * s) := by
  have h1 : HasDerivAt (fun s : ℂ => -((betaTip : ℝ) : ℂ) * s) (-((betaTip : ℝ) : ℂ)) s := by
    simpa using (hasDerivAt_id s).const_mul (-((betaTip : ℝ) : ℂ))
  have h2 := h.hasDerivAt.comp s h1
  have h3 := h2.const_mul ((betaTip : ℝ) : ℂ)
  have : psiS ψ c g = fun s : ℂ => ((betaTip : ℝ) : ℂ) * (ψ c g ∘ fun s : ℂ => -((betaTip : ℝ) : ℂ) * s) s := by
    ext s; rfl
  rw [this, h3.deriv]
  ring

/-- Real points of the chart disc lie in the analyticity domain `psiDom`. -/
lemma ofReal_mem_psiDom {c x : ℝ} (hc : 0 < c) (hx : |x| ≤ virasoroAC c ^ 2) :
    ((x : ℝ) : ℂ) ∈ psiDom c := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_le_of_lt hx (virasoroAC_sq_lt_domain hc)
  · have hb_real := virasoroBChart_ofReal hc hx
    rw [hb_real.1, abs_zero]; norm_num

/-- The derivative of the real part of an analytic function along the real axis. -/
lemma hasDerivAt_re_ofReal {f : ℂ → ℂ} {x : ℝ} (h : DifferentiableAt ℂ f (x : ℂ)) :
    HasDerivAt (fun y : ℝ => (f (y : ℂ)).re) ((deriv f (x : ℂ)).re) x := by
  have hc := h.hasDerivAt.comp_ofReal
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc

/-- The derivative of the `s`-form profile `Φ_N(s) = β ‖G‖⁻¹ G(-β s)` at `s₀ = -t_m/β`:
real part `β² a` with `a = hbSlope D`. -/
lemma deriv_normProfileS_hb (D : ShellHBData) :
    deriv (normProfileS D.G) (((-D.tm / betaTip : ℝ)) : ℂ) =
      (((betaTip ^ 2 * hbSlope D : ℝ)) : ℂ) := by
  have hb := betaTip_pos
  have hpt : -((betaTip : ℝ) : ℂ) * (((-D.tm / betaTip : ℝ)) : ℂ) = ((D.tm : ℝ) : ℂ) := by
    push_cast; field_simp [hb.ne']
  have hG := (D.G_diff ((D.tm : ℝ) : ℂ)).hasDerivAt
  have h1 : HasDerivAt (fun s : ℂ => -((betaTip : ℝ) : ℂ) * s) (-((betaTip : ℝ) : ℂ))
      (((-D.tm / betaTip : ℝ)) : ℂ) := by
    simpa using (hasDerivAt_id (((-D.tm / betaTip : ℝ)) : ℂ)).const_mul (-((betaTip : ℝ) : ℂ))
  have h2 : HasDerivAt (fun s : ℂ => D.G (-((betaTip : ℝ) : ℂ) * s))
      (deriv D.G ((D.tm : ℝ) : ℂ) * (-((betaTip : ℝ) : ℂ))) (((-D.tm / betaTip : ℝ)) : ℂ) := by
    have := (hpt ▸ hG : HasDerivAt D.G (deriv D.G ((D.tm : ℝ) : ℂ))
      (-((betaTip : ℝ) : ℂ) * (((-D.tm / betaTip : ℝ)) : ℂ)))
    exact this.comp _ h1
  have h3 : HasDerivAt (normProfileS D.G)
      (((betaTip : ℝ) : ℂ) * (((profileMass D.G)⁻¹ : ℝ) : ℂ) *
        (deriv D.G ((D.tm : ℝ) : ℂ) * (-((betaTip : ℝ) : ℂ)))) (((-D.tm / betaTip : ℝ)) : ℂ) := by
    have := (h2.const_mul (((profileMass D.G)⁻¹ : ℝ) : ℂ)).const_mul ((betaTip : ℝ) : ℂ)
    unfold normProfileS normProfile
    convert this using 1
    ring
  rw [h3.deriv]
  have hre : deriv D.G ((D.tm : ℝ) : ℂ) = (((deriv D.G ((D.tm : ℝ) : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simpa using hb_G_deriv_im_zero D D.tm)
  rw [hre]
  unfold hbSlope hbMass profileMass
  have hm := (hbMass_pos D).ne'
  unfold hbMass at hm
  push_cast
  field_simp


/-- **Sign at the threshold chart point**: for slack-feasible source tests with bounded `s`-threshold,
`Re Ψ̃_n(u_{T_n}) ≥ 0` for large `n` (`g_n(T_n) ≥ 0`, sign transfer of Proposition P). -/
lemma hb_threshold_sign (C : CommonSource) (Q : LemmaQSrcData C)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ S_hi) :
    ∀ᶠ n in atTop, 0 ≤ (psiTildeSrc C.src (c' n) (g n) ((chartUT (c' n) (T n) : ℝ) : ℂ)).re := by
  obtain ⟨S_hi, hS'⟩ := hS
  obtain ⟨K, hK0, hK⟩ := sThresh_le_delta_of_eventually hc' hS'
  obtain ⟨c_S, C₀, C_gap, κ_gap, hcS, hC₀, hCg, hκ, key⟩ := (slackDensityHyp_src C Q).key
  have hKA : ∀ᶠ n in atTop, K < chartAC Q.r_1 (c' n) ^ 2 :=
    ((tendsto_chartAC_sq Q.hr1_pos).comp hc').eventually (eventually_gt_atTop K)
  filter_upwards [hc'.eventually_ge_atTop c_S, hc'.eventually_gt_atTop 0, hη.eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)), hη0, hsf, hK, hKA]
    with n hcn hc0 hη4 hη0n hsfn hKn hKAn
  have hint := interior_of_le_neg Q.hr1_pos hc0 hK0 hKAn hKn
  obtain ⟨-, -, -, hlo, hsign⟩ := key hcn hη0n hη4 hsfn hint
  obtain ⟨hmem, hΔu⟩ := FixedWeightTip.chartUT_mem_Icc_of_between Q.hr1_pos hc0 hlo.le hint.le
  have h1 := (hsign (chartUT (c' n) (T n)) (abs_le.2 hmem)).1
  rw [hΔu] at h1
  exact h1 (hsfn.2.2.2 (T n) le_rfl)


/-- **Slope window at the terminal node** (`bl:norm`(b), `C^1` part, source tests, prescribed sites): for
slack-feasible tests `g_n` with `s`-threshold bounded above and `limsup (T_n - ξ̄ c_n)/c_n^{1/3} ≤ -c_* t_m`, the real
part `r_n(x) = Re Ψ̃_n(x)` has increments with slope in `-[(1-δ) a, (1+δ) a]`, `a = |G_N'(t_m)|/‖G_N‖₁`, on a
fixed window around `t_m`; also `u_{c_n}(T_n) → t_m`. -/
theorem hb_window_slope (C : CommonSource) (Q : LemmaQSrcData C) (D : ShellHBData)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ S_hi)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i, Tendsto (fun n => uAiry (c' n) (s i n)) atTop (𝓝 i.1))
    (hg : ∀ i, ∀ᶠ n in atTop, 0 ≤ g n (s i n))
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ -cStar * D.tm + ε) :
    Tendsto (fun n => uAiry (c' n) (T n)) atTop (𝓝 D.tm) ∧
    ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop,
      (∀ x ∈ Icc (D.tm - ρ) (D.tm + ρ), ∀ y ∈ Icc (D.tm - ρ) (D.tm + ρ), x ≤ y →
        -((1 + δ) * hbSlope D * (y - x)) ≤
            (psiTildeSrc C.src (c' n) (g n) (y : ℂ)).re - (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re ∧
        (psiTildeSrc C.src (c' n) (g n) (y : ℂ)).re - (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re ≤
            -((1 - δ) * hbSlope D * (y - x))) ∧
      0 ≤ (psiTildeSrc C.src (c' n) (g n) ((chartUT (c' n) (T n) : ℝ) : ℂ)).re := by
  set H := shellHBToHermiteBiehlerData D with hH
  obtain ⟨-, hl2⟩ := hb_blnorm_s_src_sites C Q H hc' hη hη0 hsf hS hs hg
  have hb := betaTip_pos
  obtain ⟨-, huT, -, hderiv, -, -, -⟩ := hl2 hup
  have hsign := hb_threshold_sign C Q hc' hη hη0 hsf hS
  refine ⟨huT, fun δ hδ => ?_⟩
  set a : ℝ := hbSlope D with ha
  have ha_pos : 0 < a := hbSlope_pos D
  set s₀ : ℝ := -D.tm / betaTip with hs₀
  set slopeS : ℝ := betaTip ^ 2 * a with hslopeS
  have hslopeS_pos : 0 < slopeS := by positivity
  have hΦ' : deriv (normProfileS H.G) (s₀ : ℂ) = ((slopeS : ℝ) : ℂ) := deriv_normProfileS_hb D
  have hdiffΦ : Differentiable ℂ (normProfileS D.G) := fun z => by
    unfold normProfileS normProfile
    exact ((differentiableAt_const _).mul ((differentiableAt_const _).mul
      ((D.G_diff _).comp z ((differentiableAt_id).const_mul _))))
  have hcontΦ : ContinuousAt (deriv (normProfileS H.G)) (s₀ : ℂ) :=
    (((Complex.analyticOnNhd_univ_iff_differentiable.2 hdiffΦ).deriv) (s₀ : ℂ) (mem_univ _)).continuousAt
  obtain ⟨r_ball, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hcontΦ (slopeS * δ / 2) (by positivity)
  set ρ_s : ℝ := min 1 r_ball with hρ_s
  have hρ_s_pos : 0 < ρ_s := lt_min one_pos hr_pos
  set m_ball : ℕ := Nat.ceil (|s₀| + 2) with hm_ball
  have hm_ge : |s₀| + 2 ≤ (m_ball : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
  have hunif := Metric.tendstoUniformlyOn_iff.mp (hderiv m_ball) (slopeS * δ / 2) (by positivity)
  obtain ⟨c₀, hc₀_pos, -, han⟩ := psiTildeSrc_analyticOnNhd C
  set M_dom : ℝ := |D.tm| + betaTip + 1 with hM_dom
  have hac_ev : ∀ᶠ n in atTop, M_dom ≤ virasoroAC (c' n) ^ 2 := by
    have h1 : Tendsto (fun c : ℝ => virasoroAC c ^ 2) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
        (mul_pos two_pos (pow_pos virasoroBV_pos 2))).congr'
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc; rw [virasoroAC_sq c hc])
    exact (h1.comp hc').eventually_ge_atTop M_dom
  refine ⟨betaTip * ρ_s / 2, by positivity, ?_⟩
  filter_upwards [hc'.eventually_ge_atTop c₀, hc'.eventually_gt_atTop 0, hac_ev, hunif, hsf, hsign]
    with n hcn hc0 hac hu hsfn hsgn
  refine ⟨?_, hsgn⟩
  -- derivative bounds on the window
  have hder : ∀ x ∈ Icc (D.tm - betaTip * ρ_s / 2) (D.tm + betaTip * ρ_s / 2),
      HasDerivAt (fun z : ℝ => (psiTildeSrc C.src (c' n) (g n) (z : ℂ)).re)
        ((deriv (psiTildeSrc C.src (c' n) (g n)) (x : ℂ)).re) x ∧
      -((1 + δ) * a) ≤ (deriv (psiTildeSrc C.src (c' n) (g n)) (x : ℂ)).re ∧
      (deriv (psiTildeSrc C.src (c' n) (g n)) (x : ℂ)).re ≤ -((1 - δ) * a) := by
    intro x hx
    have hρ1 : ρ_s ≤ 1 := min_le_left _ _
    have hx_abs : |x| ≤ M_dom := by
      have h1 : betaTip * ρ_s / 2 ≤ betaTip := by nlinarith [hb, hρ1]
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, neg_abs_le D.tm, le_abs_self D.tm]
    have hx_dom := ofReal_mem_psiDom hc0 (hx_abs.trans hac)
    have h_an := han (hcn) hsfn.1 _ hx_dom
    have h_diff : DifferentiableAt ℂ (psiTildeSrc C.src (c' n) (g n)) (x : ℂ) := h_an.differentiableAt
    refine ⟨hasDerivAt_re_ofReal h_diff, ?_⟩
    -- the `s`-point
    set sx : ℝ := -x / betaTip with hsx
    have hpt : -((betaTip : ℝ) : ℂ) * ((sx : ℝ) : ℂ) = (x : ℂ) := by
      rw [hsx]; push_cast; field_simp [hb.ne']
    have hdS := deriv_psiS_eq (ψ := psiTildeSrc C.src) (c := c' n) (g := g n) (s := (sx : ℂ))
      (by rw [hpt]; exact h_diff)
    rw [hpt] at hdS
    have hsx_s0 : |sx - s₀| < ρ_s := by
      have : sx - s₀ = -(x - D.tm) / betaTip := by rw [hsx, hs₀]; field_simp; ring
      rw [this, abs_div, abs_neg, abs_of_pos hb, div_lt_iff₀ hb]
      have : |x - D.tm| ≤ betaTip * ρ_s / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      nlinarith [hρ_s_pos]
    have hsx_ball : (sx : ℂ) ∈ closedBall (0 : ℂ) ((m_ball : ℝ) + 1) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_abs_le_abs_sub sx s₀
      have hρ1 : ρ_s ≤ 1 := min_le_left _ _
      linarith
    have h1 := hr_ball (show dist (sx : ℂ) (s₀ : ℂ) < r_ball by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hsx_s0.trans_le (min_le_right _ _))
    have h2 := hu (sx : ℂ) hsx_ball
    rw [hΦ'] at h1
    have h_norm : ‖deriv (psiS (psiTildeSrc C.src) (c' n) (g n)) (sx : ℂ) - ((slopeS : ℝ) : ℂ)‖ <
        slopeS * δ := by
      rw [← Complex.dist_eq]
      calc dist (deriv (psiS (psiTildeSrc C.src) (c' n) (g n)) (sx : ℂ)) ((slopeS : ℝ) : ℂ)
          ≤ dist (deriv (psiS (psiTildeSrc C.src) (c' n) (g n)) (sx : ℂ))
              (deriv (normProfileS H.G) (sx : ℂ)) +
            dist (deriv (normProfileS H.G) (sx : ℂ)) ((slopeS : ℝ) : ℂ) := dist_triangle _ _ _
        _ = dist (deriv (normProfileS H.G) (sx : ℂ))
              (deriv (psiS (psiTildeSrc C.src) (c' n) (g n)) (sx : ℂ)) +
            dist (deriv (normProfileS H.G) (sx : ℂ)) ((slopeS : ℝ) : ℂ) := by rw [dist_comm]
        _ < slopeS * δ / 2 + slopeS * δ / 2 := add_lt_add h2 h1
        _ = slopeS * δ := by ring
    have hre : |(deriv (psiS (psiTildeSrc C.src) (c' n) (g n)) (sx : ℂ)).re - slopeS| < slopeS * δ := by
      have : (deriv (psiS (psiTildeSrc C.src) (c' n) (g n)) (sx : ℂ)).re - slopeS =
          (deriv (psiS (psiTildeSrc C.src) (c' n) (g n)) (sx : ℂ) - ((slopeS : ℝ) : ℂ)).re := by
        simp only [Complex.sub_re, Complex.ofReal_re]
      rw [this]; exact (abs_re_le_norm _).trans_lt h_norm
    -- `Re deriv Ψ̃ = - Re deriv Ψ̃_S / β²`
    have hre2 : (deriv (psiS (psiTildeSrc C.src) (c' n) (g n)) (sx : ℂ)).re =
        -(betaTip ^ 2) * (deriv (psiTildeSrc C.src (c' n) (g n)) (x : ℂ)).re := by
      rw [hdS]
      have : -((betaTip : ℝ) : ℂ) ^ 2 = (((-(betaTip ^ 2) : ℝ)) : ℂ) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [hre2] at hre
    have hb2 : 0 < betaTip ^ 2 := by positivity
    have hlow := (abs_lt.1 hre).1
    have hhigh := (abs_lt.1 hre).2
    have hsl : slopeS = betaTip ^ 2 * a := rfl
    constructor
    · by_contra hcon
      push Not at hcon
      nlinarith [mul_lt_mul_of_pos_left hcon hb2]
    · by_contra hcon
      push Not at hcon
      nlinarith [mul_lt_mul_of_pos_left hcon hb2]
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have hwin : ∀ z ∈ Icc x y, z ∈ Icc (D.tm - betaTip * ρ_s / 2) (D.tm + betaTip * ρ_s / 2) :=
      fun z hz => ⟨by linarith [hx.1, hz.1], by linarith [hy.2, hz.2]⟩
    have hcont : ContinuousOn (fun z : ℝ => (psiTildeSrc C.src (c' n) (g n) (z : ℂ)).re) (Icc x y) :=
      fun z hz => (hder z (hwin z hz)).1.continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun z : ℝ => (psiTildeSrc C.src (c' n) (g n) (z : ℂ)).re)
      (fun z => (deriv (psiTildeSrc C.src (c' n) (g n)) (z : ℂ)).re) hlt hcont
      (fun z hz => (hder z (hwin z (Ioo_subset_Icc_self hz))).1)
    obtain ⟨hd1, hd2⟩ := (hder ξ (hwin ξ (Ioo_subset_Icc_self hξ))).2
    have hne : y - x ≠ 0 := (sub_pos.2 hlt).ne'
    rw [eq_div_iff hne] at hslope
    have hpos : 0 < y - x := sub_pos.2 hlt
    constructor
    · rw [← hslope]; nlinarith [mul_le_mul_of_nonneg_right hd1 hpos.le]
    · rw [← hslope]; nlinarith [mul_le_mul_of_nonneg_right hd2 hpos.le]


/-- **`η` versus the chart distance** (Langer chart, bounded window): for `0 < T ≤ B` with
`|u_c(T)|, |u_c(B)| ≤ M`, `u_B := chartUT c B ≤ u_T := chartUT c T` and
`B - T = (1 ± δ) c_* c^{1/3} (u_T - u_B)`, eventually in `c`. -/
lemma chart_eta_bounds {M : ℝ} (hM : 0 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c : ℝ in atTop, ∀ T B : ℝ, 0 < T → T ≤ B → |uAiry c T| ≤ M → |uAiry c B| ≤ M →
      chartUT c B ≤ chartUT c T ∧
      (1 - δ) * (cStar * c ^ ((1 : ℝ) / 3)) * (chartUT c T - chartUT c B) ≤ B - T ∧
      B - T ≤ (1 + δ) * (cStar * c ^ ((1 : ℝ) / 3)) * (chartUT c T - chartUT c B) := by
  obtain ⟨C_ut, c_ut, _, _, hC_ut⟩ := chartUT_sub_uAiry_err hM
  have hac : ∀ᶠ c : ℝ in atTop, M + 1 ≤ virasoroAC c ^ 2 := by
    have h1 : Tendsto (fun c : ℝ => virasoroAC c ^ 2) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
        (mul_pos two_pos (pow_pos virasoroBV_pos 2))).congr'
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc; rw [virasoroAC_sq c hc])
    exact h1.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop c_ut, eventually_gt_atTop (0 : ℝ), hac,
    deriv_virasoroDeltaChart_div_tendsto (M + 1) (by linarith) δ hδ] with c hcut hc0 hacc hder T B hT hTB huT huB
  obtain ⟨huT_mem, hΔ_T, -⟩ := hC_ut hcut hT huT
  obtain ⟨huB_mem, hΔ_B, -⟩ := hC_ut hcut (hT.trans_le hTB) huB
  rcases hTB.eq_or_lt with rfl | hlt
  · simp
  have huT_vir : |chartUT c T| ≤ virasoroAC c ^ 2 := huT_mem.trans hacc
  have huB_vir : |chartUT c B| ≤ virasoroAC c ^ 2 := huB_mem.trans hacc
  have hu_lt : chartUT c B < chartUT c T := by
    by_contra hle; push Not at hle
    have hanti := (virasoroDeltaChart_strictAnti hc0).antitoneOn
      (abs_le.mp huT_vir) (abs_le.mp huB_vir) hle
    rw [hΔ_T, hΔ_B] at hanti
    linarith
  refine ⟨hu_lt.le, ?_⟩
  have hcS : 0 < cStar * c ^ ((1 : ℝ) / 3) := mul_pos cStar_pos (Real.rpow_pos_of_pos hc0 _)
  have hderiv_Δ : ∀ u ∈ Icc (chartUT c B) (chartUT c T),
      HasDerivAt (virasoroDeltaChart c) (deriv (virasoroDeltaChart c) u) u ∧
      (1 - δ) * (cStar * c ^ ((1 : ℝ) / 3)) ≤ -deriv (virasoroDeltaChart c) u ∧
      -deriv (virasoroDeltaChart c) u ≤ (1 + δ) * (cStar * c ^ ((1 : ℝ) / 3)) := by
    intro u hu
    have hu_dom : |u| ≤ M + 1 := abs_le.mpr
      ⟨by linarith [(abs_le.mp huB_mem).1, hu.1], by linarith [(abs_le.mp huT_mem).2, hu.2]⟩
    have hd := virasoroDeltaChart_hasDerivAt hc0 (hu_dom.trans hacc)
    have h_bd := abs_le.mp (hder u hu_dom)
    have hq : -deriv (virasoroDeltaChart c) u =
        (-deriv (virasoroDeltaChart c) u / (cStar * c ^ ((1 : ℝ) / 3))) * (cStar * c ^ ((1 : ℝ) / 3)) :=
      (div_mul_cancel₀ _ hcS.ne').symm
    refine ⟨hd.deriv ▸ hd, ?_, ?_⟩
    · rw [hq]; nlinarith [h_bd.1]
    · rw [hq]; nlinarith [h_bd.2]
  have hcont : ContinuousOn (virasoroDeltaChart c) (Icc (chartUT c B) (chartUT c T)) := fun u hu =>
    (hderiv_Δ u hu).1.continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (virasoroDeltaChart c)
    (fun u => deriv (virasoroDeltaChart c) u) hu_lt hcont
    fun u hu => (hderiv_Δ u (Ioo_subset_Icc_self hu)).1
  have hne : chartUT c T - chartUT c B ≠ 0 := (sub_pos.mpr hu_lt).ne'
  rw [eq_div_iff hne, hΔ_T, hΔ_B] at hslope
  have hBT : B - T = (-deriv (virasoroDeltaChart c) ξ) * (chartUT c T - chartUT c B) := by
    linarith
  obtain ⟨-, h1, h2⟩ := hderiv_Δ ξ (Ioo_subset_Icc_self hξ)
  have hpos := sub_pos.mpr hu_lt
  rw [hBT]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h1 hpos.le]
  · nlinarith [mul_le_mul_of_nonneg_right h2 hpos.le]

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_window_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_window_slope

/-- info: 'FormalResearch.ModularBootstrap.Integrality.chart_eta_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_eta_bounds

end FormalResearch.ModularBootstrap.Integrality
