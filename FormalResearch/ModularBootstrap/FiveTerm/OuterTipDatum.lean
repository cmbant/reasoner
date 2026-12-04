module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterDphi
public import FormalResearch.ModularBootstrap.FiveTerm.LowerVirasoroPsi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperSmoothEnv

/-!
# Tip-gluing extension `OuterTipDatum` (`ctu:jets`, `cts:smooth-env` (3), `E0`)

Minimal record `OuterTipDatum` extending `OuterStripDatum` with the local holomorphic,
real-symmetric logarithm `logG` of `Gout` at `0`, its two odd jets `g₁ = (log G_outer)'(0)`
and `g₃ = (1/6)(log G_outer)'''(0)`, and nonnegativity of the slit modulus `Wslit` on `(0, 1)`.

From these fields alone, for every `D : OuterTipDatum`:
* `D.slope0_fDelta` and `D.c1Delta_eq`: `F_δ'(0) = -g₁ - δ/2` (`cts:smooth-env` (1));
* `D.toutPack`: the odd holomorphic factor `Tout` of `(logG(iz) - logG(-iz))/(2i) = z Tout(z²)`
  with `Tout(0) = g₁`, `Tout'(0) = -g₃`, `y Re(Tout(y²)) = D.thetaOut y` for small `y > 0`, and
  `u Re(Tout(-u²)) = Re((logG(u) - logG(-u))/2)` for small real `u`;
* `D.psi0_hasDerivAt`: the `δ = 0` fold-chart phase `D.psi0` has derivative `D.gamma0 = gamma0Of D.g1 D.g3` at `0`.

Instantiated at Virasoro (`virasoroOuterTipDatum`) from `virasoroOuterStripDatum`, `g3Out_taylor`,
`gout_conj`, and `gout_modulus`, with exact local agreement `virasoroOuterTipDatum.Tout = psiBase.Tout`
and `virasoroOuterTipDatum.psi0 = virasoroPsiEps 0`.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.TipFront

namespace FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-! ### Helper on `OuterStripDatum`: `thetaOut (yOfX x) = thetaOutX x` -/

/-- For any `D : OuterStripDatum` and `x > ξ_*`, `D.thetaOut (yOfX x) = D.thetaOutX x`. -/
lemma OuterStripDatum.thetaOut_yOfX (D : OuterStripDatum) {x : ℝ} (hx : xiStar < x) :
    D.thetaOut (yOfX x) = D.thetaOutX x := by
  unfold OuterStripDatum.thetaOut OuterStripDatum.thetaOutX
  rw [yOfX_eq hx]
  congr 1
  unfold tt
  rw [Real.artanh_tanh]
  have hpi := Real.pi_pos
  field_simp

/-! ### Minimal tip-gluing record `OuterTipDatum` -/

/-- Minimal extension of `OuterStripDatum` carrying the local holomorphic logarithm of `Gout`
at `0` and its two odd jets `g₁, g₃` (`ctu:jets`, `E0`). -/
structure OuterTipDatum extends OuterStripDatum where
  /-- First odd jet `g₁ = (log G_outer)'(0)` (`ctu:jets`). -/
  g1 : ℝ
  /-- Third odd jet `g₃ = (1/6)(log G_outer)'''(0)` (`ctu:jets`). -/
  g3 : ℝ
  /-- Radius of the local holomorphic logarithm of `G_outer` at `0`. -/
  ρLog : ℝ
  hρLog_pos : 0 < ρLog
  /-- Local holomorphic, real-symmetric logarithm `L` of `G_outer` on `ball 0 ρLog`. -/
  logG : ℂ → ℂ
  hlogG_diff : DifferentiableOn ℂ logG (ball (0 : ℂ) ρLog)
  hlogG_conj : ∀ z ∈ ball (0 : ℂ) ρLog, logG (starRingEnd ℂ z) = starRingEnd ℂ (logG z)
  hlogG_exp : ∀ z ∈ closure halfDisc, ‖z‖ < ρLog → Gout z = Complex.exp (logG z)
  hlogG_0 : logG 0 = 0
  hlogG_d1 : deriv logG 0 = (g1 : ℂ)
  hlogG_d3 : deriv (deriv (deriv logG)) 0 / 6 = (g3 : ℂ)
  /-- Nonnegativity of the slit modulus on `(0, 1)` (identifying `Im(logG(i y)) = thetaOut y` near `0`). -/
  hWslit_nonneg : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ Wslit y

namespace OuterTipDatum

/-- Affine saddle-phase slope `γ₀(D) = (3π/32)(g₃ - (7/15) g₁)` (`ctu:consts`). -/
noncomputable def gamma0 (D : OuterTipDatum) : ℝ := gamma0Of D.g1 D.g3

/-- Tip slope `c₁(δ) = Re(F_δ'(0))` (`cts:cutoffs`, `ctu:tip-window`). -/
noncomputable def c1Delta (D : OuterTipDatum) (δ : ℝ) : ℝ := (slope0 (fDelta D.Gout δ)).re

/-! ### Generic tip slope `slope0 (fDelta D.Gout δ) = -g₁ - δ/2` -/

/-- `F_δ'(0) = -g₁ - δ/2` directly from `D.logG` (`cts:smooth-env` (1), `ctu:tip-window`). -/
theorem slope0_fDelta (D : OuterTipDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    slope0 (fDelta D.Gout δ) = ((-D.g1 - δ / 2 : ℝ) : ℂ) := by
  let Fhol : ℂ → ℂ := fun z => mEps δ z * (1 + z ^ 2) * Complex.exp (-D.logG z)
  have hm_diff : DifferentiableAt ℂ (mEps δ) 0 :=
    (differentiableOn_mEps_ball hδ0 hδ1).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hm_hd : HasDerivAt (mEps δ) ((-(δ / 2) : ℝ) : ℂ) 0 := by
    simpa [deriv_mEps_zero] using hm_diff.hasDerivAt
  have hq_hd : HasDerivAt (fun z : ℂ => 1 + z ^ 2) 0 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).pow 2).const_add (1 : ℂ)
    simpa using this
  have hL_hd : HasDerivAt D.logG (D.g1 : ℂ) 0 := by
    simpa [D.hlogG_d1] using
      (D.hlogG_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self D.hρLog_pos))).hasDerivAt
  have he_hd : HasDerivAt (fun z => Complex.exp (-D.logG z)) (-(D.g1 : ℂ)) 0 := by
    have := hL_hd.neg.cexp
    simpa [D.hlogG_0] using this
  have hF_hd : HasDerivAt Fhol (((-D.g1 - δ / 2 : ℝ) : ℂ)) 0 := by
    have h1 := hm_hd.mul hq_hd
    have h2 := h1.mul he_hd
    refine h2.congr_deriv ?_
    simp [mEps_zero, D.hlogG_0]
    ring
  have hF0 : Fhol 0 = 1 := by simp [Fhol, mEps_zero, D.hlogG_0]
  have hslope : Tendsto (fun z : ℂ => (Fhol z - 1) / z) (𝓝[≠] (0 : ℂ)) (𝓝 (((-D.g1 - δ / 2 : ℝ) : ℂ))) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hF_hd)
    refine h.congr fun z => ?_
    simp [smul_eq_mul, hF0, div_eq_inv_mul]
  have hle : 𝓝[halfDisc] (0 : ℂ) ≤ 𝓝[≠] (0 : ℂ) := by
    refine nhdsWithin_mono 0 fun z hz => ?_
    intro h0; subst h0; simp [halfDisc] at hz
  have hne : (𝓝[halfDisc] (0 : ℂ)).NeBot := by
    rw [nhdsWithin_neBot]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨((min (ε / 2) (1 / 2) : ℝ) : ℂ), hball ?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · refine ⟨?_, by simp; positivity⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (min_le_right _ _).trans_lt (by norm_num)
  have hev : (fun z : ℂ => (fDelta D.Gout δ z - 1) / z) =ᶠ[𝓝[halfDisc] (0 : ℂ)]
      fun z : ℂ => (Fhol z - 1) / z := by
    have h1 : ∀ᶠ z : ℂ in 𝓝[halfDisc] (0 : ℂ), z ∈ ball (0 : ℂ) D.ρLog :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self D.hρLog_pos))
    filter_upwards [self_mem_nhdsWithin, h1] with z hz hzb
    have hG : D.Gout z = Complex.exp (D.logG z) :=
      D.hlogG_exp z (subset_closure hz) (mem_ball_zero_iff.mp hzb)
    have hFeq : fDelta D.Gout δ z = Fhol z := by
      unfold fDelta fStar
      dsimp [Fhol]
      rw [hG, Complex.exp_neg]
      ring
    rw [hFeq]
  have htend : Tendsto (fun z : ℂ => (fDelta D.Gout δ z - 1) / z) (𝓝[halfDisc] (0 : ℂ))
      (𝓝 (((-D.g1 - δ / 2 : ℝ) : ℂ))) :=
    (hslope.mono_left hle).congr' hev.symm
  exact htend.limUnder_eq

lemma c1Delta_eq (D : OuterTipDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    D.c1Delta δ = -D.g1 - δ / 2 := by
  unfold c1Delta
  rw [D.slope0_fDelta hδ0 hδ1, Complex.ofReal_re]

/-! ### Odd holomorphic factor `Tout` from `D.logG` -/

/-- Package holding the odd holomorphic factor `Tout` of `(logG(iz) - logG(-iz))/(2i) = z Tout(z²)`
for any `D : OuterTipDatum`. -/
structure OuterToutPack (D : OuterTipDatum) where
  rTout : ℝ
  yTout : ℝ
  Mout : ℝ
  hrTout_pos : 0 < rTout
  hyTout_pos : 0 < yTout
  hy2_le : yTout ^ 2 ≤ rTout / 4
  hyTout_half : yTout ≤ 1 / 2
  hMout_nn : 0 ≤ Mout
  Tout : ℂ → ℂ
  hTout_diff : DifferentiableOn ℂ Tout (ball 0 rTout)
  hTout_conj : ∀ w ∈ ball (0 : ℂ) rTout, Tout (starRingEnd ℂ w) = starRingEnd ℂ (Tout w)
  hTout_0 : Tout 0 = (D.g1 : ℂ)
  hdTout_0 : deriv Tout 0 = ((-D.g3 : ℝ) : ℂ)
  hTout_bd : ∀ w ∈ closedBall (0 : ℂ) (rTout / 4), ‖Tout w‖ ≤ Mout ∧ ‖deriv Tout w‖ ≤ Mout
  hTout_real : ∀ y : ℝ, 0 < y → y < yTout →
    y * (Tout ((y ^ 2 : ℝ) : ℂ)).re = D.thetaOut y ∧ |D.thetaOut y| < π
  hTout_oddLog : ∀ u : ℝ, |u| < yTout →
    u * (Tout ((-u ^ 2 : ℝ) : ℂ)).re = ((D.logG (u : ℂ) - D.logG ((-u : ℝ) : ℂ)) / 2).re

private lemma three_deriv_comp_const_mul_tip {F : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) ρ)) {a : ℂ} (ha : ‖a‖ = 1) :
    iteratedDeriv 3 (fun z => F (a * z)) 0 = a ^ 3 * iteratedDeriv 3 F 0 := by
  have h1 : ∀ z ∈ ball (0 : ℂ) ρ, deriv (fun w => F (a * w)) z = a * deriv F (a * z) := by
    intro z hz
    have haz : a * z ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_mul, ha, one_mul]; exact mem_ball_zero_iff.mp hz
    have hdF : HasDerivAt F (deriv F (a * z)) (a * z) :=
      (hF.differentiableAt (isOpen_ball.mem_nhds haz)).hasDerivAt
    have hdz : HasDerivAt (fun w : ℂ => a * w) a z := by
      simpa using (hasDerivAt_id z).const_mul a
    have hcomp : HasDerivAt (fun w => F (a * w)) (deriv F (a * z) * a) z := by
      simpa [Function.comp_def] using hdF.comp z hdz
    rw [hcomp.deriv]; ring
  have hF1 : DifferentiableOn ℂ (deriv F) (ball (0 : ℂ) ρ) := hF.deriv isOpen_ball
  have h2 : ∀ z ∈ ball (0 : ℂ) ρ,
      deriv (deriv (fun w => F (a * w))) z = a ^ 2 * deriv (deriv F) (a * z) := by
    intro z hz
    have hev : deriv (fun w => F (a * w)) =ᶠ[𝓝 z] fun w => a * deriv F (a * w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact h1 w hw
    rw [hev.deriv_eq]
    have haz : a * z ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_mul, ha, one_mul]; exact mem_ball_zero_iff.mp hz
    have hdF1 : HasDerivAt (deriv F) (deriv (deriv F) (a * z)) (a * z) :=
      (hF1.differentiableAt (isOpen_ball.mem_nhds haz)).hasDerivAt
    have hdz : HasDerivAt (fun w : ℂ => a * w) a z := by
      simpa using (hasDerivAt_id z).const_mul a
    have hdc0 : HasDerivAt (fun w => deriv F (a * w)) (deriv (deriv F) (a * z) * a) z := by
      simpa [Function.comp_def] using hdF1.comp z hdz
    have hdc := hdc0.const_mul a
    rw [hdc.deriv]; ring
  have hF2 : DifferentiableOn ℂ (deriv (deriv F)) (ball (0 : ℂ) ρ) := hF1.deriv isOpen_ball
  have h3 : deriv (deriv (deriv (fun w => F (a * w)))) 0 = a ^ 3 * deriv (deriv (deriv F)) 0 := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
    have hev : deriv (deriv (fun w => F (a * w))) =ᶠ[𝓝 (0 : ℂ)]
        fun w => a ^ 2 * deriv (deriv F) (a * w) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with w hw
      exact h2 w hw
    rw [hev.deriv_eq]
    have hdF2 : HasDerivAt (deriv (deriv F)) (deriv (deriv (deriv F)) 0) 0 :=
      (hF2.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hdz : HasDerivAt (fun w : ℂ => a * w) a 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul a
    have hdc0 : HasDerivAt (fun w => deriv (deriv F) (a * w)) (deriv (deriv (deriv F)) 0 * a) 0 := by
      simpa [Function.comp_def, mul_zero] using hdF2.comp_of_eq 0 hdz (mul_zero a).symm
    have hdc := hdc0.const_mul (a ^ 2)
    rw [hdc.deriv]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  exact h3

private lemma iy_mem_closure_halfDisc {y : ℝ} (hy : |y| < 1) :
    Complex.I * (y : ℂ) ∈ closure halfDisc := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (ε / 2) ((1 - |y|) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hy))
  have hδ_le_ε : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_y : δ ≤ (1 - |y|) / 2 := min_le_right _ _
  refine ⟨(δ : ℂ) + Complex.I * (y : ℂ), ?_, ?_⟩
  · refine ⟨?_, by simp [hδ_pos]⟩
    calc ‖(δ : ℂ) + Complex.I * (y : ℂ)‖ ≤ ‖(δ : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
      _ = δ + |y| := by simp [Complex.norm_real, abs_of_pos hδ_pos]
      _ < 1 := by linarith
  · rw [dist_eq_norm, show Complex.I * (y : ℂ) - ((δ : ℂ) + Complex.I * (y : ℂ)) = -(δ : ℂ) by ring,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
    linarith

lemma toutPack_nonempty (D : OuterTipDatum) : Nonempty (OuterToutPack D) := by
  have hρL := D.hρLog_pos
  have hL_diff := D.hlogG_diff
  have hL_conj := D.hlogG_conj
  have hL_exp := D.hlogG_exp
  have hL0 := D.hlogG_0
  have hdL0 := D.hlogG_d1
  have hdddL0 := D.hlogG_d3
  have hL_cont : ContinuousAt D.logG 0 :=
    (hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρL))).continuousAt
  have hev_L : ∀ᶠ z : ℂ in 𝓝 0, ‖D.logG z‖ < π / 4 := by
    have : Tendsto D.logG (𝓝 0) (𝓝 0) := by simpa [hL0] using hL_cont.tendsto
    have hball : ∀ᶠ z : ℂ in 𝓝 0, D.logG z ∈ ball (0 : ℂ) (π / 4) :=
      this.eventually (Metric.ball_mem_nhds (0 : ℂ) (div_pos Real.pi_pos (by norm_num)))
    exact hball.mono fun _ h => by simpa [Metric.mem_ball, dist_eq_norm] using h
  obtain ⟨δL, hδL_pos, hδL_ball⟩ := Metric.mem_nhds_iff.mp hev_L
  let oL : ℂ → ℂ := fun z => (D.logG (Complex.I * z) - D.logG (-Complex.I * z)) / (2 * Complex.I)
  have hoL_diff : DifferentiableOn ℂ oL (ball 0 D.ρLog) := fun z hz => by
    have hz1 : Complex.I * z ∈ ball (0 : ℂ) D.ρLog := by
      simpa [mem_ball_zero_iff, norm_mul, Complex.norm_I] using hz
    have hz2 : -Complex.I * z ∈ ball (0 : ℂ) D.ρLog := by
      simpa [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I] using hz
    have hd1 := (hL_diff.differentiableAt (isOpen_ball.mem_nhds hz1)).comp z
      ((hasDerivAt_id z).const_mul Complex.I).differentiableAt
    have hd2 := (hL_diff.differentiableAt (isOpen_ball.mem_nhds hz2)).comp z
      ((hasDerivAt_id z).const_mul (-Complex.I)).differentiableAt
    exact ((hd1.sub hd2).div_const (2 * Complex.I)).differentiableWithinAt
  have hoL_odd : ∀ z ∈ ball (0 : ℂ) D.ρLog, oL (-z) = -oL z := fun z _ => by
    dsimp [oL]
    rw [show Complex.I * -z = -Complex.I * z by ring,
      show -Complex.I * -z = Complex.I * z by ring]
    ring
  have hoL_conj : ∀ z ∈ ball (0 : ℂ) D.ρLog, oL (starRingEnd ℂ z) = starRingEnd ℂ (oL z) := fun z hz => by
    have hz1 : Complex.I * z ∈ ball (0 : ℂ) D.ρLog := by
      simpa [mem_ball_zero_iff, norm_mul, Complex.norm_I] using hz
    have hz2 : -Complex.I * z ∈ ball (0 : ℂ) D.ρLog := by
      simpa [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I] using hz
    have hc1 : Complex.I * starRingEnd ℂ z = starRingEnd ℂ (-Complex.I * z) := by
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg]
    have hc2 : -Complex.I * starRingEnd ℂ z = starRingEnd ℂ (Complex.I * z) := by
      simp only [map_mul, Complex.conj_I]
    dsimp [oL]
    rw [hc1, hc2, hL_conj _ hz2, hL_conj _ hz1]
    have h2I : starRingEnd ℂ (2 * Complex.I) = -(2 * Complex.I) := by
      simp only [map_mul, map_ofNat, Complex.conj_I]; ring
    rw [map_div₀, map_sub, h2I]
    ring
  have hdoL_0 : deriv oL 0 = (D.g1 : ℂ) := by
    have h0 : HasDerivAt D.logG (D.g1 : ℂ) 0 := by
      simpa [hdL0] using (hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρL))).hasDerivAt
    have hd_iz : HasDerivAt (fun z : ℂ => Complex.I * z) Complex.I 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I
    have hd_niz : HasDerivAt (fun z : ℂ => -Complex.I * z) (-Complex.I) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-Complex.I)
    have h1 : HasDerivAt (fun z => D.logG (Complex.I * z)) (Complex.I * (D.g1 : ℂ)) 0 := by
      simpa [Function.comp_def, mul_comm] using h0.comp_of_eq 0 hd_iz (mul_zero _).symm
    have h2 : HasDerivAt (fun z => D.logG (-Complex.I * z)) (-Complex.I * (D.g1 : ℂ)) 0 := by
      simpa [Function.comp_def, mul_comm] using h0.comp_of_eq 0 hd_niz (mul_zero _).symm
    have h12 := (h1.sub h2).div_const (2 * Complex.I)
    have hval : (Complex.I * (D.g1 : ℂ) - -Complex.I * (D.g1 : ℂ)) / (2 * Complex.I) = (D.g1 : ℂ) := by
      field_simp [Complex.I_ne_zero]; ring
    rw [hval] at h12
    exact h12.deriv
  have hddd_oL0 : iteratedDeriv 3 oL 0 / 6 = ((-D.g3 : ℝ) : ℂ) := by
    have h1 : iteratedDeriv 3 (fun z => D.logG (Complex.I * z)) 0 = Complex.I ^ 3 * iteratedDeriv 3 D.logG 0 :=
      three_deriv_comp_const_mul_tip hρL hL_diff (by simp)
    have h2 : iteratedDeriv 3 (fun z => D.logG (-Complex.I * z)) 0 = (-Complex.I) ^ 3 * iteratedDeriv 3 D.logG 0 :=
      three_deriv_comp_const_mul_tip hρL hL_diff (by simp)
    have hoL_fun : oL = ((1 / (2 * Complex.I)) • fun z => D.logG (Complex.I * z) - D.logG (-Complex.I * z)) := by
      ext z; simp [oL, div_eq_inv_mul, smul_eq_mul]
    have hd1 : ContDiffAt ℂ 3 (fun z => D.logG (Complex.I * z)) 0 := by
      have hdiff1 : DifferentiableOn ℂ (fun z => D.logG (Complex.I * z)) (ball 0 D.ρLog) := fun z hz => by
        have hz1 : Complex.I * z ∈ ball (0 : ℂ) D.ρLog := by simpa [mem_ball_zero_iff, norm_mul] using hz
        exact ((hL_diff.differentiableAt (isOpen_ball.mem_nhds hz1)).comp z
          ((hasDerivAt_id z).const_mul Complex.I).differentiableAt).differentiableWithinAt
      exact ((hdiff1.analyticOnNhd isOpen_ball) 0 (mem_ball_self hρL)).contDiffAt
    have hd2 : ContDiffAt ℂ 3 (fun z => D.logG (-Complex.I * z)) 0 := by
      have hdiff2 : DifferentiableOn ℂ (fun z => D.logG (-Complex.I * z)) (ball 0 D.ρLog) := fun z hz => by
        have hz2 : -Complex.I * z ∈ ball (0 : ℂ) D.ρLog := by
          simpa [mem_ball_zero_iff, norm_mul, norm_neg] using hz
        exact ((hL_diff.differentiableAt (isOpen_ball.mem_nhds hz2)).comp z
          ((hasDerivAt_id z).const_mul (-Complex.I)).differentiableAt).differentiableWithinAt
      exact ((hdiff2.analyticOnNhd isOpen_ball) 0 (mem_ball_self hρL)).contDiffAt
    rw [hoL_fun, iteratedDeriv_const_smul (hd1.sub hd2),
      show (fun z => D.logG (Complex.I * z) - D.logG (-Complex.I * z)) =
        (fun z => D.logG (Complex.I * z)) - (fun z => D.logG (-Complex.I * z)) from rfl,
      iteratedDeriv_sub hd1 hd2, h1, h2]
    have hL3 : iteratedDeriv 3 D.logG 0 / 6 = (D.g3 : ℂ) := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hdddL0
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = (-1) * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring
    have hnI3 : (-Complex.I) ^ 3 = Complex.I := by
      calc (-Complex.I) ^ 3 = -(Complex.I ^ 2 * Complex.I) := by ring
        _ = -((-1) * Complex.I) := by rw [Complex.I_sq]
        _ = Complex.I := by ring
    rw [hI3, hnI3, smul_eq_mul]
    calc (1 / (2 * Complex.I) * (-Complex.I * iteratedDeriv 3 D.logG 0 - Complex.I * iteratedDeriv 3 D.logG 0)) / 6
        = -(iteratedDeriv 3 D.logG 0 / 6) := by field_simp [Complex.I_ne_zero]; ring
      _ = -(D.g3 : ℂ) := by rw [hL3]
      _ = ((-D.g3 : ℝ) : ℂ) := by push_cast; ring
  set rL : ℝ := min (D.ρLog / 2) (1 / 2)
  have hrL_pos : 0 < rL := by positivity
  have hrL_lt : rL < D.ρLog := (min_le_left _ _).trans_lt (half_lt_self hρL)
  have h_bdd : BddAbove ((fun z => ‖oL z‖) '' closedBall (0 : ℂ) rL) :=
    ((isCompact_closedBall (0 : ℂ) rL).image_of_continuousOn
      ((hoL_diff.mono (closedBall_subset_ball hrL_lt)).continuousOn.norm)).bddAbove
  set Bout : ℝ := max (sSup ((fun z => ‖oL z‖) '' closedBall (0 : ℂ) rL)) 0
  have hBout_nn : 0 ≤ Bout := le_max_right _ _
  have hBout_bd : ∀ z ∈ closedBall (0 : ℂ) rL, ‖oL z‖ ≤ Bout := fun z hz =>
    (le_csSup h_bdd ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  obtain ⟨T_out, hT_diff, hT_conj, hT_eq, hT0, hdT0, hT_bd, hdT_bd⟩ :=
    odd_holomorphic_factor hρL hrL_pos hrL_lt hBout_nn hoL_diff hBout_bd hoL_odd hoL_conj
  rw [hdoL_0] at hT0
  rw [hddd_oL0] at hdT0
  have hsoft := D.toOuterStripDatum.thetaOut_soft
  have hev_theta : ∀ᶠ y : ℝ in 𝓝 0, |D.thetaOut y| < π / 4 := by
    have hcont : ContinuousWithinAt D.thetaOut (Ioo (-1 : ℝ) 1) 0 := hsoft.2.2 0 (by constructor <;> norm_num)
    have hnhds : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have hlim : Tendsto D.thetaOut (𝓝 0) (𝓝 0) := by
      simpa [hsoft.1] using (hcont.continuousAt hnhds).tendsto
    have hball : ∀ᶠ y : ℝ in 𝓝 0, D.thetaOut y ∈ ball (0 : ℝ) (π / 4) :=
      hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) (div_pos Real.pi_pos (by norm_num)))
    exact hball.mono fun _ h => by simpa [Metric.mem_ball, Real.dist_eq, Real.norm_eq_abs] using h
  obtain ⟨yθ, hyθ_pos, hyθ_ball⟩ := Metric.mem_nhds_iff.mp hev_theta
  set yTout : ℝ := min (min (rL / 3) δL) (min yθ (1 / 2))
  have hyTout_pos : 0 < yTout := lt_min (lt_min (by positivity) hδL_pos) (lt_min hyθ_pos (by norm_num))
  have hyTout_rL3 : yTout ≤ rL / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hyTout_half : yTout ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let rTout : ℝ := rL ^ 2 / 2
  have hrTout_pos : 0 < rTout := by positivity
  have hy2_le : yTout ^ 2 ≤ rTout / 4 := by
    have h1 : yTout ^ 2 ≤ (rL / 3) ^ 2 := pow_le_pow_left₀ hyTout_pos.le hyTout_rL3 2
    have h2 : (rL / 3) ^ 2 ≤ rTout / 4 := by dsimp [rTout]; nlinarith only [sq_nonneg rL]
    linarith only [h1, h2]
  let Mout : ℝ := max (4 / 3 * Bout / rL) (32 / 3 * Bout / rL ^ 3)
  have hMout_nn : 0 ≤ Mout := le_max_of_le_left (by positivity)
  refine ⟨⟨rTout, yTout, Mout, hrTout_pos, hyTout_pos, hy2_le, hyTout_half, hMout_nn, T_out,
    hT_diff.mono (ball_subset_ball (by dsimp [rTout]; nlinarith only [hrL_pos])),
    fun w hw => hT_conj w (ball_subset_ball (by dsimp [rTout]; nlinarith only [hrL_pos]) hw),
    hT0, hdT0, fun w hw => ?_, fun y hy0 hy_lt => ?_, fun u hu => ?_⟩⟩
  · have hw4 : w ∈ closedBall (0 : ℂ) (rL ^ 2 / 4) :=
      closedBall_subset_closedBall (by dsimp [rTout]; nlinarith only [hrL_pos]) hw
    have hw8 : w ∈ closedBall (0 : ℂ) (rL ^ 2 / 8) :=
      closedBall_subset_closedBall (by dsimp [rTout]; linarith only []) hw
    exact ⟨(hT_bd w hw4).trans (le_max_left _ _), (hdT_bd w hw8).trans (le_max_right _ _)⟩
  · have hy_rL : y < rL := hy_lt.trans_le (hyTout_rL3.trans (by linarith only [hrL_pos]))
    have hy_δL : y < δL := hy_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hy_yθ : y < yθ := hy_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hy_1 : y < 1 := hy_lt.trans_le hyTout_half |>.trans (by norm_num)
    have hy_ρL : ‖Complex.I * (y : ℂ)‖ < D.ρLog := by
      simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0] using hy_rL.trans hrL_lt
    have hy_cl : Complex.I * (y : ℂ) ∈ closure halfDisc :=
      iy_mem_closure_halfDisc (by rw [abs_of_pos hy0]; exact hy_1)
    have hG_exp : D.Gout (Complex.I * (y : ℂ)) = Complex.exp (D.logG (Complex.I * (y : ℂ))) :=
      hL_exp _ hy_cl hy_ρL
    have hL_im_eq : D.logG (-Complex.I * (y : ℂ)) = starRingEnd ℂ (D.logG (Complex.I * (y : ℂ))) := by
      have h1 : Complex.I * (y : ℂ) ∈ ball (0 : ℂ) D.ρLog := mem_ball_zero_iff.mpr hy_ρL
      rw [show -Complex.I * (y : ℂ) = starRingEnd ℂ (Complex.I * (y : ℂ)) by simp [Complex.conj_I]]
      exact hL_conj _ h1
    have hoL_y : oL (y : ℂ) = ((D.logG (Complex.I * (y : ℂ))).im : ℂ) := by
      dsimp [oL]
      rw [hL_im_eq]
      have hsub : D.logG (Complex.I * (y : ℂ)) - starRingEnd ℂ (D.logG (Complex.I * (y : ℂ))) =
          ((2 * (D.logG (Complex.I * (y : ℂ))).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp
        · simp; ring
      rw [hsub]
      field_simp [Complex.I_ne_zero]
      push_cast; ring
    have hT_y : (y : ℂ) * T_out ((y ^ 2 : ℝ) : ℂ) = oL (y : ℂ) := by
      have hy_ball : (y : ℂ) ∈ ball (0 : ℂ) rL := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]; exact hy_rL
      simpa [← Complex.ofReal_pow] using (hT_eq (y : ℂ) hy_ball).symm
    have hT_re : y * (T_out ((y ^ 2 : ℝ) : ℂ)).re = (D.logG (Complex.I * (y : ℂ))).im := by
      have hre := congrArg Complex.re hT_y
      rw [hoL_y, Complex.ofReal_re] at hre
      simpa [Complex.mul_re] using hre
    have hpolar := D.gout_polar y ⟨hy0, hy_1⟩
    have hW_nn : 0 ≤ D.Wslit y := D.hWslit_nonneg y ⟨hy0, hy_1⟩
    have hnorm_G : ‖D.Gout (Complex.I * (y : ℂ))‖ = D.Wslit y := by
      rw [hpolar, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW_nn,
        show Complex.I * (D.thetaOutT (slitTau y) : ℂ) = ((D.thetaOutT (slitTau y) : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hW_pos : 0 < D.Wslit y := by
      rw [← hnorm_G, hG_exp, Complex.norm_exp]
      exact Real.exp_pos _
    have hexp_norm : Real.exp (D.logG (Complex.I * (y : ℂ))).re = D.Wslit y := by
      rw [← hnorm_G, hG_exp, Complex.norm_exp]
    have hsplit : D.logG (Complex.I * (y : ℂ)) =
        ((D.logG (Complex.I * (y : ℂ))).re : ℂ) + ((D.logG (Complex.I * (y : ℂ))).im : ℂ) * Complex.I :=
      (Complex.re_add_im _).symm
    have htheta_eq : D.thetaOutT (slitTau y) = D.thetaOut y := rfl
    rw [htheta_eq] at hpolar
    have hexp_eq : Complex.exp (((D.logG (Complex.I * (y : ℂ))).im : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (D.thetaOut y : ℂ)) := by
      have h1 : (D.Wslit y : ℂ) * Complex.exp (((D.logG (Complex.I * (y : ℂ))).im : ℂ) * Complex.I) =
          (D.Wslit y : ℂ) * Complex.exp (Complex.I * (D.thetaOut y : ℂ)) := by
        calc (D.Wslit y : ℂ) * Complex.exp (((D.logG (Complex.I * (y : ℂ))).im : ℂ) * Complex.I)
            = Complex.exp ((D.logG (Complex.I * (y : ℂ))).re : ℂ) *
                Complex.exp (((D.logG (Complex.I * (y : ℂ))).im : ℂ) * Complex.I) := by
              rw [← Complex.ofReal_exp, hexp_norm]
          _ = Complex.exp (D.logG (Complex.I * (y : ℂ))) := by rw [← Complex.exp_add, ← hsplit]
          _ = D.Gout (Complex.I * (y : ℂ)) := hG_exp.symm
          _ = (D.Wslit y : ℂ) * Complex.exp (Complex.I * (D.thetaOut y : ℂ)) := hpolar
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hW_pos.ne') h1
    have hdiff_exp : Complex.exp (((((D.logG (Complex.I * (y : ℂ))).im - D.thetaOut y : ℝ) : ℂ)) * Complex.I) = 1 := by
      rw [show ((((D.logG (Complex.I * (y : ℂ))).im - D.thetaOut y : ℝ) : ℂ)) * Complex.I =
          ((D.logG (Complex.I * (y : ℂ))).im : ℂ) * Complex.I - Complex.I * (D.thetaOut y : ℂ) by push_cast; ring,
        Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiff_exp
    have hk_im : (D.logG (Complex.I * (y : ℂ))).im - D.thetaOut y = 2 * (k : ℝ) * π := by
      have h1 := congrArg Complex.im hk
      simp [Complex.mul_im] at h1
      linarith only [h1]
    have hLim_lt : |(D.logG (Complex.I * (y : ℂ))).im| < π / 4 := by
      have hnorm : ‖D.logG (Complex.I * (y : ℂ))‖ < π / 4 :=
        hδL_ball (by simpa [mem_ball_zero_iff, norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hy0] using hy_δL)
      exact (Complex.abs_im_le_norm _).trans_lt hnorm
    have hth_lt : |D.thetaOut y| < π / 4 :=
      hyθ_ball (by simpa [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hy0] using hy_yθ)
    have hdiff_lt : |(D.logG (Complex.I * (y : ℂ))).im - D.thetaOut y| < π / 2 := by
      calc |(D.logG (Complex.I * (y : ℂ))).im - D.thetaOut y|
          ≤ |(D.logG (Complex.I * (y : ℂ))).im| + |D.thetaOut y| := abs_sub _ _
        _ < π / 4 + π / 4 := add_lt_add hLim_lt hth_lt
        _ = π / 2 := by ring
    have hk0 : k = 0 := by
      have h_k : 2 * |(k : ℝ)| * π < π / 2 := by
        have h_abs : |2 * (k : ℝ) * π| = |(D.logG (Complex.I * (y : ℂ))).im - D.thetaOut y| := by
          rw [← hk_im]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos] at h_abs
        linarith only [h_abs, hdiff_lt]
      have h_k1 : |(k : ℝ)| < 1 / 4 := by nlinarith only [h_k, Real.pi_pos]
      rcases Int.lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · have h1 : (1 : ℝ) ≤ -(k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -k)
        linarith only [(abs_lt.mp h_k1).1, h1]
      · rfl
      · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
        linarith only [(abs_lt.mp h_k1).2, h1]
    rw [hk0, Int.cast_zero, mul_zero, zero_mul] at hk_im
    refine ⟨?_, by linarith only [hth_lt, Real.pi_pos]⟩
    linarith only [hT_re, hk_im]
  · have hu_rL : |u| < rL := hu.trans_le (hyTout_rL3.trans (by linarith only [hrL_pos]))
    set z : ℂ := -((u : ℂ) * Complex.I) with hz
    have hz_ball : z ∈ ball (0 : ℂ) rL := by
      rw [mem_ball_zero_iff, hz, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
      exact hu_rL
    have hTeq := hT_eq z hz_ball
    have hz_sq : z ^ 2 = ((-u ^ 2 : ℝ) : ℂ) := by
      rw [hz]; ring_nf; rw [Complex.I_sq]; push_cast; ring
    have hIz : Complex.I * z = (u : ℂ) := by
      rw [hz]; ring_nf; rw [Complex.I_sq]; ring
    have hnIz : -Complex.I * z = ((-u : ℝ) : ℂ) := by
      rw [hz]; ring_nf; rw [Complex.I_sq]; push_cast; ring
    have hoL_z : oL z = (D.logG (u : ℂ) - D.logG ((-u : ℝ) : ℂ)) / (2 * Complex.I) := by
      dsimp [oL]; rw [hIz, hnIz]
    have hprod : (D.logG (u : ℂ) - D.logG ((-u : ℝ) : ℂ)) / 2 =
        (u : ℂ) * T_out ((-u ^ 2 : ℝ) : ℂ) := by
      have h1 : Complex.I * oL z = Complex.I * (z * T_out (z ^ 2)) := congrArg (Complex.I * ·) hTeq
      rw [hoL_z, hz_sq] at h1
      have hlhs : Complex.I * ((D.logG (u : ℂ) - D.logG ((-u : ℝ) : ℂ)) / (2 * Complex.I)) =
          (D.logG (u : ℂ) - D.logG ((-u : ℝ) : ℂ)) / 2 := by
        field_simp [Complex.I_ne_zero]
      have hrhs : Complex.I * (z * T_out ((-u ^ 2 : ℝ) : ℂ)) =
          (u : ℂ) * T_out ((-u ^ 2 : ℝ) : ℂ) := by
        rw [← mul_assoc, hIz]
      rw [hlhs, hrhs] at h1
      exact h1
    have hre := congrArg Complex.re hprod
    simpa [Complex.re_ofReal_mul] using hre.symm

/-- Chosen `OuterToutPack D` for any `D : OuterTipDatum`. -/
noncomputable def toutPack (D : OuterTipDatum) : OuterToutPack D :=
  Classical.choice D.toutPack_nonempty

noncomputable abbrev rTout (D : OuterTipDatum) : ℝ := D.toutPack.rTout
noncomputable abbrev yTout (D : OuterTipDatum) : ℝ := D.toutPack.yTout
noncomputable abbrev Mout (D : OuterTipDatum) : ℝ := D.toutPack.Mout
noncomputable abbrev Tout (D : OuterTipDatum) : ℂ → ℂ := D.toutPack.Tout

/-- Odd part (in `ζ`) of `log F_δ(u)` for real `u` (`UpperDesign.oddLogF` generalised to
`D : OuterTipDatum`). -/
noncomputable def oddLogF (D : OuterTipDatum) (δ u : ℝ) : ℝ :=
  ((Complex.log (mEps δ (u : ℂ)) - Complex.log (mEps δ ((-u : ℝ) : ℂ))) / 2).re -
    u * (D.Tout ((-u ^ 2 : ℝ) : ℂ)).re

/-- For `|u| < D.yTout`, `D.oddLogF δ u` is literally the odd part of `log m_δ(u) - logG(u)`. -/
lemma oddLogF_eq_logG (D : OuterTipDatum) {δ u : ℝ} (hu : |u| < D.yTout) :
    D.oddLogF δ u =
      ((Complex.log (mEps δ (u : ℂ)) - Complex.log (mEps δ ((-u : ℝ) : ℂ))) / 2).re -
        ((D.logG (u : ℂ) - D.logG ((-u : ℝ) : ℂ)) / 2).re := by
  unfold oddLogF
  rw [D.toutPack.hTout_oddLog u hu]

/-! ### The `δ = 0` fold-chart phase `D.psi0` and its derivative `D.gamma0` at `0` -/

/-- The `δ = 0` fold-chart phase `ψ_0^{(D)}(a) = √(Y₀(-a))/(2 β^{3/2}) · Tout(-a Y₀(-a))`
(matches `virasoroPsiEps 0` at Virasoro and `gwPsiEps w hw hA 0` at general weight). -/
noncomputable def psi0 (D : OuterTipDatum) (a : ℂ) : ℂ :=
  (psiBase.Y0 (-a)) ^ ((1 / 2 : ℝ) : ℂ) / ((2 * betaTip ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
    D.Tout (-a * psiBase.Y0 (-a))

private lemma sqrt_slitY_div_two_betaTip_tip :
    √slitY / (2 * betaTip ^ (3 / 2 : ℝ)) = 3 / (8 * √2) := by
  have hpi := Real.pi_pos
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hY_pos : 0 < slitY := by unfold slitY; positivity
  have hsY_pos : 0 < √slitY := Real.sqrt_pos.mpr hY_pos
  have hsY_sq : √slitY ^ 2 = π / (2 * √2) := by rw [Real.sq_sqrt hY_pos.le]; rfl
  have hk_eq : KTip = 2 * π * kTip := rfl
  have hbt : betaTip ^ (3 / 2 : ℝ) = (3 / 4 : ℝ) * KTip := by linarith only [four_thirds_betaTip_rpow]
  have hbt' : betaTip ^ (3 / 2 : ℝ) = 8 / (3 * √2) * √slitY := by
    rw [hbt, hk_eq, kTip_eq_slit]
    have hc3 : √slitY ^ 3 = (π / (2 * √2)) * √slitY := by rw [pow_succ, hsY_sq]
    rw [hc3]
    field_simp [hpi.ne', h2pos.ne']
    norm_num
  rw [hbt']
  field_simp [hsY_pos.ne', h2pos.ne']
  nlinarith only [h2sq]

private lemma psi0_deriv_eq_gamma0Of (g1 g3 : ℝ) :
    √slitY / (2 * betaTip ^ (3 / 2 : ℝ)) * (slitY * g3 - slitB / 2 * g1) = gamma0Of g1 g3 := by
  rw [sqrt_slitY_div_two_betaTip_tip]
  unfold gamma0Of slitY slitB
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : √2 ≠ 0 := by positivity
  field_simp
  rw [h2sq]
  ring

/-- `D.psi0` has complex derivative `D.gamma0` at `0` (`ctu:consts`, `E0 (ii)`). -/
theorem psi0_hasDerivAt (D : OuterTipDatum) : HasDerivAt D.psi0 (D.gamma0 : ℂ) 0 := by
  have hY_pos : 0 < slitY := by unfold slitY; positivity
  have hY_slit : (slitY : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hY_pos))
  have hY_diff : HasDerivAt psiBase.Y0 ((slitY * slitB : ℝ) : ℂ) 0 := by
    simpa [psiBase.hd_Y0] using
      (psiBase.hY0_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self psiBase.hrY_pos))).hasDerivAt
  have hYneg : HasDerivAt (fun a : ℂ => psiBase.Y0 (-a)) (-((slitY * slitB : ℝ) : ℂ)) 0 := by
    have := hY_diff.comp_of_eq 0 (hasDerivAt_neg (0 : ℂ)) (by simp)
    simpa [Function.comp_def] using this
  have hcpow : HasDerivAt (fun a : ℂ => (psiBase.Y0 (-a)) ^ ((1 / 2 : ℝ) : ℂ))
      (((1 / 2 : ℝ) : ℂ) * (slitY : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - 1) * (-((slitY * slitB : ℝ) : ℂ))) 0 := by
    have h0 : psiBase.Y0 (-(0 : ℂ)) = (slitY : ℂ) := by simpa using psiBase.hY0_0
    have h := HasDerivAt.cpow_const (f := fun a : ℂ => psiBase.Y0 (-a)) hYneg (by rwa [h0])
      (c := ((1 / 2 : ℝ) : ℂ))
    rw [h0] at h
    exact h
  have hargW : HasDerivAt (fun a : ℂ => -a * psiBase.Y0 (-a)) (-(slitY : ℂ)) 0 := by
    have h := (hasDerivAt_neg (0 : ℂ)).mul hYneg
    refine h.congr_deriv ?_
    simp [psiBase.hY0_0]
  have hT_hd : HasDerivAt D.Tout ((-D.g3 : ℝ) : ℂ) 0 := by
    simpa [D.toutPack.hdTout_0] using
      (D.toutPack.hTout_diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self D.toutPack.hrTout_pos))).hasDerivAt
  have hTcomp : HasDerivAt (fun a : ℂ => D.Tout (-a * psiBase.Y0 (-a)))
      (((-D.g3 : ℝ) : ℂ) * (-(slitY : ℂ))) 0 := by
    simpa [Function.comp_def] using hT_hd.comp_of_eq 0 hargW (by simp)
  have hprod := (hcpow.div_const ((2 * betaTip ^ (3 / 2 : ℝ) : ℝ) : ℂ)).mul hTcomp
  refine hprod.congr_deriv ?_
  have h0 : psiBase.Y0 (-(0 : ℂ)) = (slitY : ℂ) := by simpa using psiBase.hY0_0
  have hT0 : D.Tout (-(0 : ℂ) * (slitY : ℂ)) = (D.g1 : ℂ) := by
    simpa using D.toutPack.hTout_0
  rw [h0, hT0]
  have hsq : (slitY : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (√slitY : ℂ) := by
    rw [← Complex.ofReal_cpow hY_pos.le, ← Real.sqrt_eq_rpow]
  have hsq_inv : (slitY : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - 1) = ((√slitY)⁻¹ : ℂ) := by
    have e : (((1 / 2 : ℝ) : ℂ) - 1) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_cpow hY_pos.le, Real.rpow_neg hY_pos.le, ← Real.sqrt_eq_rpow,
      Complex.ofReal_inv]
  rw [hsq, hsq_inv]
  have hval := congrArg (fun r : ℝ => (r : ℂ)) (psi0_deriv_eq_gamma0Of D.g1 D.g3)
  have hsy_ne : (√slitY : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hY_pos).ne'
  have hsy_sq : (√slitY : ℂ) * (√slitY : ℂ) = (slitY : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hY_pos.le]
  have hbt_ne : ((2 * betaTip ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have := betaTip_pos; exact_mod_cast (by positivity : (2 * betaTip ^ (3 / 2 : ℝ)) ≠ 0)
  unfold gamma0
  rw [← hval]
  push_cast
  field_simp [hsy_ne, hbt_ne]
  rw [show (√slitY : ℂ) ^ 2 = (slitY : ℂ) by rw [sq, hsy_sq]]
  ring

end OuterTipDatum

/-! ### Virasoro `OuterTipDatum` instance and agreement with `psiBase` -/

lemma virasoro_logG_exists :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L (ball (0 : ℂ) ρ) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, L (starRingEnd ℂ z) = starRingEnd ℂ (L z)) ∧
      (∀ z ∈ closure halfDisc, ‖z‖ < ρ → Gout z = Complex.exp (L z)) ∧
      L 0 = 0 ∧ deriv L 0 = (g1Vir : ℂ) ∧ deriv (deriv (deriv L)) 0 / 6 = (g3Vir : ℂ) := by
  obtain ⟨ρL, hρL, L, hL_diff, hL_exp, hL0, hdL0, _, hdddL0⟩ := g3Out_taylor
  have hL_cont : ContinuousAt L 0 :=
    (hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρL))).continuousAt
  have hev_L : ∀ᶠ z : ℂ in 𝓝 0, ‖L z‖ < π / 4 := by
    have : Tendsto L (𝓝 0) (𝓝 0) := by simpa [hL0] using hL_cont.tendsto
    have hball : ∀ᶠ z : ℂ in 𝓝 0, L z ∈ ball (0 : ℂ) (π / 4) :=
      this.eventually (Metric.ball_mem_nhds (0 : ℂ) (div_pos Real.pi_pos (by norm_num)))
    exact hball.mono fun _ h => by simpa [Metric.mem_ball, dist_eq_norm] using h
  obtain ⟨δL, hδL_pos, hδL_ball⟩ := Metric.mem_nhds_iff.mp hev_L
  have hL_conj : ∀ z ∈ ball (0 : ℂ) ρL, L (starRingEnd ℂ z) = starRingEnd ℂ (L z) := by
    let g_c : ℂ → ℂ := fun w => starRingEnd ℂ (L (starRingEnd ℂ w))
    have hgc_diff : DifferentiableOn ℂ g_c (ball (0 : ℂ) ρL) := fun w hw => by
      have hw' : starRingEnd ℂ w ∈ ball (0 : ℂ) ρL := by
        simpa only [mem_ball_zero_iff, Complex.norm_conj] using hw
      have hg := (hL_diff.differentiableAt (isOpen_ball.mem_nhds hw')).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope_zero] at hg
      have hcont : Continuous fun t : ℂ => starRingEnd ℂ t := Complex.continuous_conj
      have htend : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, map_eq_zero] using ht
      have hlim := (hcont.tendsto (deriv L (starRingEnd ℂ w))).comp (hg.comp htend)
      have hhd : HasDerivAt g_c (starRingEnd ℂ (deriv L (starRingEnd ℂ w))) w := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        refine hlim.congr' (Eventually.of_forall fun t => ?_)
        simp only [Function.comp_apply, smul_eq_mul, g_c]
        rw [map_mul, map_inv₀, Complex.conj_conj, map_sub, map_add]
      exact hhd.differentiableAt.differentiableWithinAt
    have han_L : AnalyticOnNhd ℂ L (ball 0 ρL) := hL_diff.analyticOnNhd isOpen_ball
    have han_gc : AnalyticOnNhd ℂ g_c (ball 0 ρL) := hgc_diff.analyticOnNhd isOpen_ball
    set δ : ℝ := min ρL (min δL (1 / 2))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ ρL := min_le_left _ _
    have hreal : ∀ x : ℝ, 0 < x → x < δ → (L (x : ℂ)).im = 0 := by
      intro x hx0 hx_lt
      have hx_half : (x : ℂ) ∈ halfDisc := by
        refine ⟨?_, by simp [hx0]⟩
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
        exact lt_trans (hx_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
      have hx_ρL : ‖(x : ℂ)‖ < ρL := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
        exact hx_lt.trans_le hδ_le
      have hx_δL : ‖(x : ℂ)‖ < δL := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
        exact hx_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hGx_exp : Gout (x : ℂ) = Complex.exp (L (x : ℂ)) := hL_exp (x : ℂ) (subset_closure hx_half) hx_ρL
      have hGx_conj : Gout (starRingEnd ℂ (x : ℂ)) = starRingEnd ℂ (Gout (x : ℂ)) := gout_conj hx_half
      simp only [Complex.conj_ofReal] at hGx_conj
      have h_exp_eq : Complex.exp (L (x : ℂ)) = Complex.exp (starRingEnd ℂ (L (x : ℂ))) := by
        rw [← hGx_exp]
        calc Gout (x : ℂ) = starRingEnd ℂ (Gout (x : ℂ)) := hGx_conj
          _ = starRingEnd ℂ (Complex.exp (L (x : ℂ))) := by rw [hGx_exp]
          _ = Complex.exp (starRingEnd ℂ (L (x : ℂ))) := (Complex.exp_conj _).symm
      have hdiff_exp : Complex.exp (L (x : ℂ) - starRingEnd ℂ (L (x : ℂ))) = 1 := by
        rw [Complex.exp_sub, h_exp_eq, div_self (Complex.exp_ne_zero _)]
      have hsub_eq : L (x : ℂ) - starRingEnd ℂ (L (x : ℂ)) = ((2 * (L (x : ℂ)).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp
        · simp; ring
      rw [hsub_eq] at hdiff_exp
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiff_exp
      have hk_im : 2 * (L (x : ℂ)).im = 2 * (k : ℝ) * π := by
        have h1 := congrArg Complex.im hk
        simp [Complex.mul_im] at h1
        linarith only [h1]
      have hLim_lt : |(L (x : ℂ)).im| < π / 4 :=
        (Complex.abs_im_le_norm _).trans_lt (hδL_ball (mem_ball_zero_iff.mpr hx_δL))
      have hk0 : k = 0 := by
        have h_k : |(k : ℝ)| * π < π / 4 := by
          have h_abs : |(k : ℝ) * π| = |(L (x : ℂ)).im| := by congr 1; linarith only [hk_im]
          rw [abs_mul, abs_of_pos Real.pi_pos] at h_abs
          linarith only [h_abs, hLim_lt]
        have h_k1 : |(k : ℝ)| < 1 / 4 := by nlinarith only [h_k, Real.pi_pos]
        rcases Int.lt_trichotomy k 0 with hk_neg | rfl | hk_pos
        · have h1 : (1 : ℝ) ≤ -(k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -k)
          linarith only [(abs_lt.mp h_k1).1, h1]
        · rfl
        · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
          linarith only [(abs_lt.mp h_k1).2, h1]
      rw [hk0, Int.cast_zero] at hk_im
      linarith only [hk_im]
    set w0 : ℝ := δ / 2
    have hw0_pos : 0 < w0 := half_pos hδ_pos
    have hw0_mem : (w0 : ℂ) ∈ ball (0 : ℂ) ρL := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0_pos]
      dsimp [w0]; linarith only [hδ_pos, hδ_le]
    have h_eqon : EqOn L g_c (ball 0 ρL) := by
      refine han_L.eqOn_of_preconnected_of_frequently_eq han_gc (convex_ball _ _).isPreconnected hw0_mem ?_
      rw [frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hV_open, hw0V, hVU⟩ := hU
      obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_open (w0 : ℂ) hw0V
      set x : ℝ := w0 + min (ε / 2) (δ / 4)
      have hxw : x ≠ w0 := by
        have : 0 < min (ε / 2) (δ / 4) := lt_min (half_pos hε_pos) (by positivity)
        linarith only [this]
      have hx_pos : 0 < x := by
        have : 0 ≤ min (ε / 2) (δ / 4) := le_min (half_pos hε_pos).le (by positivity)
        linarith only [hw0_pos, this]
      have hx_lt : x < δ := by
        have h1 : min (ε / 2) (δ / 4) ≤ δ / 4 := min_le_right _ _
        dsimp [x, w0]; linarith only [hδ_pos, h1]
      have hx_eq : L (x : ℂ) = g_c (x : ℂ) := by
        dsimp [g_c]
        apply Complex.ext <;> simp [hreal x hx_pos hx_lt]
      refine ⟨(x : ℂ), hVU ⟨hball ?_, Complex.ofReal_injective.ne hxw⟩, hx_eq⟩
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      dsimp [x]
      rw [add_sub_cancel_left, abs_of_nonneg (le_min (half_pos hε_pos).le (by positivity))]
      exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
    intro w hw
    have hwc : starRingEnd ℂ w ∈ ball (0 : ℂ) ρL := by
      simpa only [mem_ball_zero_iff, Complex.norm_conj] using hw
    have h := h_eqon hwc
    dsimp [g_c] at h
    simpa only [Complex.conj_conj] using h
  refine ⟨ρL, hρL, L, hL_diff, hL_conj, hL_exp, hL0, ?_, ?_⟩
  · rwa [g1Out_eq_g1Vir] at hdL0
  · rwa [g3Out_eq_g3Vir] at hdddL0

/-- Virasoro `OuterTipDatum` (`w = 1, Q = (1 - q)²`), built bottom-up from
`virasoroOuterStripDatum`, `g3Out_taylor`, `gout_conj`, and `gout_modulus`. -/
noncomputable def virasoroOuterTipDatum : OuterTipDatum where
  toOuterStripDatum := virasoroOuterStripDatum
  g1 := g1Vir
  g3 := g3Vir
  ρLog := Classical.choose virasoro_logG_exists
  hρLog_pos := (Classical.choose_spec virasoro_logG_exists).1
  logG := Classical.choose (Classical.choose_spec virasoro_logG_exists).2
  hlogG_diff := (Classical.choose_spec (Classical.choose_spec virasoro_logG_exists).2).1
  hlogG_conj := (Classical.choose_spec (Classical.choose_spec virasoro_logG_exists).2).2.1
  hlogG_exp := (Classical.choose_spec (Classical.choose_spec virasoro_logG_exists).2).2.2.1
  hlogG_0 := (Classical.choose_spec (Classical.choose_spec virasoro_logG_exists).2).2.2.2.1
  hlogG_d1 := (Classical.choose_spec (Classical.choose_spec virasoro_logG_exists).2).2.2.2.2.1
  hlogG_d3 := (Classical.choose_spec (Classical.choose_spec virasoro_logG_exists).2).2.2.2.2.2
  hWslit_nonneg := fun y hy => by
    show 0 ≤ Wslit y
    rw [← gout_modulus hy]
    exact norm_nonneg _

lemma virasoroOuterTipDatum_toOuterStripDatum :
    virasoroOuterTipDatum.toOuterStripDatum = virasoroOuterStripDatum := rfl

lemma virasoroOuterTipDatum_gamma0 : virasoroOuterTipDatum.gamma0 = gamma0 := by
  unfold OuterTipDatum.gamma0
  exact gamma0_eq_gamma0Of.symm

/-- `virasoroOuterTipDatum.Tout` agrees with `psiBase.Tout` on their common disc (identity theorem). -/
lemma virasoroOuterTipDatum_Tout_eq :
    EqOn virasoroOuterTipDatum.Tout psiBase.Tout
      (ball (0 : ℂ) (min virasoroOuterTipDatum.rTout psiBase.rTout)) := by
  set r : ℝ := min virasoroOuterTipDatum.rTout psiBase.rTout
  have hr : 0 < r := lt_min virasoroOuterTipDatum.toutPack.hrTout_pos psiBase.hrTout_pos
  have hf : AnalyticOnNhd ℂ virasoroOuterTipDatum.Tout (ball 0 r) :=
    (virasoroOuterTipDatum.toutPack.hTout_diff.mono (ball_subset_ball (min_le_left _ _))).analyticOnNhd isOpen_ball
  have hg : AnalyticOnNhd ℂ psiBase.Tout (ball 0 r) :=
    (psiBase.hTout_diff.mono (ball_subset_ball (min_le_right _ _))).analyticOnNhd isOpen_ball
  refine hf.eqOn_of_preconnected_of_frequently_eq hg (convex_ball _ _).isPreconnected (mem_ball_self hr) ?_
  have h1 : Tendsto (fun w : ℝ => (w : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa using ne_of_gt hw
  refine h1.frequently ?_
  set ym : ℝ := min virasoroOuterTipDatum.yTout psiBase.yTout
  have hym : 0 < ym := lt_min virasoroOuterTipDatum.toutPack.hyTout_pos psiBase.hyTout_pos
  have hrm : 0 < min (ym ^ 2) r := lt_min (sq_pos_of_pos hym) hr
  have : ∀ᶠ w : ℝ in 𝓝[>] (0 : ℝ), virasoroOuterTipDatum.Tout (w : ℂ) = psiBase.Tout (w : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hrm] with w hw
    have hw0 : 0 < w := hw.1
    have hwy : w < ym ^ 2 := hw.2.trans_le (min_le_left _ _)
    have hwr : w < r := hw.2.trans_le (min_le_right _ _)
    set y : ℝ := √w
    have hy0 : 0 < y := Real.sqrt_pos.mpr hw0
    have hy2 : y ^ 2 = w := Real.sq_sqrt hw0.le
    have hy_lt : y < ym := by
      have : y ^ 2 < ym ^ 2 := by rw [hy2]; exact hwy
      exact lt_of_pow_lt_pow_left₀ 2 hym.le this
    have hre1 := (virasoroOuterTipDatum.toutPack.hTout_real y hy0 (hy_lt.trans_le (min_le_left _ _))).1
    have hre2 := (psiBase.hTout_real y hy0 (hy_lt.trans_le (min_le_right _ _))).1
    have hre_eq : (virasoroOuterTipDatum.Tout (w : ℂ)).re = (psiBase.Tout (w : ℂ)).re := by
      rw [← hy2]
      exact mul_left_cancel₀ hy0.ne' (hre1.trans hre2.symm)
    have him1 : (virasoroOuterTipDatum.Tout (w : ℂ)).im = 0 := by
      have hc := virasoroOuterTipDatum.toutPack.hTout_conj (w : ℂ) (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0]
        exact hwr.trans_le (min_le_left _ _))
      rw [Complex.conj_ofReal] at hc
      exact Complex.conj_eq_iff_im.mp hc.symm
    have him2 : (psiBase.Tout (w : ℂ)).im = 0 := by
      have hc := psiBase.hTout_conj (w : ℂ) (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0]
        exact hwr.trans_le (min_le_right _ _))
      rw [Complex.conj_ofReal] at hc
      exact Complex.conj_eq_iff_im.mp hc.symm
    exact Complex.ext hre_eq (him1.trans him2.symm)
  exact this.frequently

/-- `virasoroOuterTipDatum.psi0` agrees with `virasoroPsiEps 0` on a ball around `0`. -/
lemma virasoroOuterTipDatum_psi0_eq :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ ball (0 : ℂ) r, virasoroOuterTipDatum.psi0 a = virasoroPsiEps 0 a := by
  set rT : ℝ := min virasoroOuterTipDatum.rTout psiBase.rTout
  have hrT : 0 < rT := lt_min virasoroOuterTipDatum.toutPack.hrTout_pos psiBase.hrTout_pos
  have hY_cont : ContinuousAt psiBase.Y0 0 :=
    (psiBase.hY0_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self psiBase.hrY_pos))).continuousAt
  have hYneg_cont : ContinuousAt (fun a : ℂ => psiBase.Y0 (-a)) (0 : ℂ) := by
    have h0 : -(0 : ℂ) = 0 := neg_zero
    exact ContinuousAt.comp (g := psiBase.Y0) (f := fun a : ℂ => -a) (by rwa [h0])
      (continuous_neg.continuousAt)
  have harg_cont : ContinuousAt (fun a : ℂ => -a * psiBase.Y0 (-a)) (0 : ℂ) :=
    (continuous_neg.continuousAt).mul hYneg_cont
  have hev : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), ‖-a * psiBase.Y0 (-a)‖ < min rT (1 / 16) := by
    have ht : Tendsto (fun a : ℂ => -a * psiBase.Y0 (-a)) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa using harg_cont.tendsto
    have hpos : (0 : ℝ) < min rT (1 / 16) := lt_min hrT (by norm_num)
    exact (ht.eventually (Metric.ball_mem_nhds (0 : ℂ) hpos)).mono fun _ h =>
      by simpa [Metric.mem_ball, dist_eq_norm] using h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r, hr, fun a ha => ?_⟩
  have hn := hball ha
  have hnrT : -a * psiBase.Y0 (-a) ∈ ball (0 : ℂ) rT :=
    mem_ball_zero_iff.mpr (hn.trans_le (min_le_left _ _))
  have hn16 : ‖-a * psiBase.Y0 (-a)‖ ≤ 1 / 16 := (hn.trans_le (min_le_right _ _)).le
  unfold OuterTipDatum.psi0 virasoroPsiEps
  simp only [le_refl, true_and, show (0 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte]
  have hTM : virasoroTM 0 (-a * psiBase.Y0 (-a)) = 0 := by
    unfold virasoroTM
    simp only [le_refl, true_and, show (0 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceDIte]
    have h0 := (Classical.choose_spec (virasoro_TM_exists 0 le_rfl (by norm_num))).2.2.1 _
      (mem_closedBall_zero_iff.mpr hn16)
    exact norm_le_zero_iff.mp (by simpa using h0)
  rw [hTM, add_zero, virasoroOuterTipDatum_Tout_eq hnrT]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.OuterTipDatum.slope0_fDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OuterTipDatum.slope0_fDelta

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.OuterTipDatum.psi0_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OuterTipDatum.psi0_hasDerivAt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.virasoroOuterTipDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms virasoroOuterTipDatum

end FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
