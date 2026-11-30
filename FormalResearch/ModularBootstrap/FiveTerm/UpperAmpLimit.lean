module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperAmpExplicit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperRegRootLip
public import FormalResearch.ModularBootstrap.FiveTerm.UpperPsiUp

/-!
# Lemma BC: the explicit amplitude is `O(δ + 1/k + M + ε_ψ)`-close to its limit amplitude (`cts:regI-vdC`; `E4`)

`ampB0` is the limit amplitude of `ampB` as `δ → 0`, `k → ∞`, `F → 0`, `ψ → ψ_0 = virPsi 0`:

`ampB0 s a = R_0(s, a) · conj(ampFix(b̄) b̄^{1/2}) · V_s(s, a) · e^{-i ψ_0(a) s}`,   `b̄ = conj V(s, a) + i/2`.

It is defined by the same explicit holomorphic ingredients as `ampB` (`regR 0` of `UpperRegRootLip`), so it is jointly `C¹`
on a polydisc with no removable-singularity argument (`ampB0_smooth`).  `ampB_close_ampB0` (**Lemma BC**) compares the two term
by term on a *complex* polydisc `‖s‖, ‖a‖ < r'`:
`‖ampB δ k F ψ s a - ampB0 s a‖ ≤ C (δ + 1/k + M + ε_ψ)` for `‖F‖ ≤ M` near `i/2` and `‖ψ - ψ_0‖ ≤ ε_ψ` on `ball 0 r'`:
the regulariser root is Lipschitz in `δ` (`regRoot_lip`), `|ε_H(k b̄)| ≤ 1/k` (`norm_hankelEps_le`), `|e^F - 1| ≤ 2 M`,
`|e^{-i(ψ-ψ_0)s} - 1| ≤ 2 ε_ψ`.  The identification of `ampB0` with `B0`/`B0raw` is in `UpperAmpLimitReal`.
Class: proved.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.ConjSymmetry
open FormalResearch.ModularBootstrap.Upper.Hankel

/-- `ψ_0 = virPsi 0` is holomorphic and bounded on a disc. -/
lemma virPsi0_holo : ∃ rψ Ψ0 : ℝ, 0 < rψ ∧ 0 ≤ Ψ0 ∧ DifferentiableOn ℂ (virPsi 0) (ball (0 : ℂ) rψ) ∧
    ∀ a ∈ ball (0 : ℂ) rψ, ‖virPsi 0 a‖ ≤ Ψ0 := by
  set K : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip with hK
  have hKpos : 0 < K := virPsi_scale_pos
  have hspec := (chartParams.hψ_spec 0 le_rfl (by norm_num)).1
  have hρψ_pos : 0 < chartParams.ρ_ψ := lt_trans chartParams.hrψ_pos chartParams.hrψ_lt
  have heq : virPsi 0 = fun z => ((K : ℝ) : ℂ) * virasoroPsiEps 0 (((K⁻¹ : ℝ) : ℂ) * z) := by
    ext z; unfold virPsi; rw [Real.zero_rpow (by norm_num)]
  have hd : ∀ a ∈ ball (0 : ℂ) (K * chartParams.ρ_ψ), DifferentiableAt ℂ (virPsi 0) a := by
    intro a ha
    have hmem : ((K⁻¹ : ℝ) : ℂ) * a ∈ ball (0 : ℂ) chartParams.ρ_ψ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le)]
      rw [mem_ball_zero_iff] at ha
      calc K⁻¹ * ‖a‖ < K⁻¹ * (K * chartParams.ρ_ψ) := mul_lt_mul_of_pos_left ha (inv_pos.mpr hKpos)
        _ = chartParams.ρ_ψ := by field_simp
    have h1 := hspec.differentiableAt (isOpen_ball.mem_nhds hmem)
    rw [heq]
    exact (h1.comp a ((differentiableAt_const _).mul differentiableAt_id)).const_mul _
  have hc : ContinuousAt (virPsi 0) 0 := virPsi0_continuousAt
  obtain ⟨ρ1, hρ1, hb1⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  refine ⟨min (K * chartParams.ρ_ψ) ρ1, ‖virPsi 0 0‖ + 1, lt_min (by positivity) hρ1, by positivity,
    fun a ha => (hd a (ball_subset_ball (min_le_left _ _) ha)).differentiableWithinAt, fun a ha => ?_⟩
  have := hb1 (show dist a 0 < ρ1 from by
    rw [dist_zero_right]; exact (mem_ball_zero_iff.mp ha).trans_le (min_le_right _ _))
  rw [dist_eq_norm] at this
  have h2 := norm_le_norm_add_norm_sub' (virPsi 0 a) (virPsi 0 0)
  linarith

/-- The `k = ∞`, `F = 0` smooth factor of `upperAmp`. -/
noncomputable def smoothAmp0 (b : ℂ) : ℂ := ampFix b * b ^ (1 / 2 : ℂ)

lemma smoothAmp_eq_smoothAmp0 (F : ℂ → ℂ) (k : ℝ) (b : ℂ) :
    smoothAmp F k b = smoothAmp0 b * Complex.exp (F b) * (1 + hankelEps ((k : ℂ) * b)) := by
  unfold smoothAmp smoothAmp0; ring

/-- The limit amplitude `B_0`-chart object: `ampB` at `δ = 0`, `k = ∞`, `F = 0`, `ψ = ψ_0`. -/
noncomputable def ampB0 (s a : ℂ) : ℂ :=
  regR 0 s a * starRingEnd ℂ (smoothAmp0 (starRingEnd ℂ (virV s a) + Complex.I / 2)) *
    deriv (fun t => virV t a) s * Complex.exp (-(Complex.I * virPsi 0 a * s))

lemma mem_ball_of_conj_chart {w : ℂ} (hw : ‖w‖ < 1 / 32) :
    starRingEnd ℂ w + Complex.I / 2 ∈ ball (Complex.I / 2) (1 / 32) := by
  rw [mem_ball_iff_norm, add_sub_cancel_right, Complex.norm_conj]; exact hw

lemma im_pos_of_mem_ball' {b : ℂ} (hb : b ∈ ball (Complex.I / 2) (1 / 32)) : 15 / 32 ≤ b.im := by
  have h1 : ‖b - Complex.I / 2‖ < 1 / 32 := by simpa [dist_eq_norm] using hb
  have h2 : |(b - Complex.I / 2).im| ≤ ‖b - Complex.I / 2‖ := Complex.abs_im_le_norm _
  have h3 : (b - Complex.I / 2).im = b.im - 1 / 2 := by simp
  rw [h3] at h2
  have := (abs_le.mp h2).1
  linarith

lemma norm_cpow_half_le_one' {b : ℂ} (hb : b ∈ ball (Complex.I / 2) (1 / 32)) : ‖b ^ (1 / 2 : ℂ)‖ ≤ 1 := by
  have hb0 := im_pos_of_mem_ball' hb
  have hb1 : ‖b‖ ≤ 1 := by
    have h1 : ‖b - Complex.I / 2‖ < 1 / 32 := by simpa [dist_eq_norm] using hb
    have h2 : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
    have := norm_add_le (b - Complex.I / 2) (Complex.I / 2)
    rw [sub_add_cancel] at this
    linarith
  have hbne : b ≠ 0 := fun h => by rw [h] at hb0; simp at hb0; linarith
  rw [Complex.norm_cpow_of_ne_zero hbne]
  have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have him : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [hre, him, mul_zero, Real.exp_zero, div_one]
  exact Real.rpow_le_one (norm_nonneg _) hb1 (by norm_num)

lemma differentiableOn_smoothAmp0 : DifferentiableOn ℂ smoothAmp0 (ball (Complex.I / 2) (1 / 32)) := by
  intro b hb
  have hb0 := im_pos_of_mem_ball' hb
  have hband : b ∈ bandUpper (1 / 8) := by
    change |b.im - 1 / 2| < 1 / 8
    have h1 : ‖b - Complex.I / 2‖ < 1 / 32 := by simpa [dist_eq_norm] using hb
    have h2 : |(b - Complex.I / 2).im| ≤ ‖b - Complex.I / 2‖ := Complex.abs_im_le_norm _
    have h3 : (b - Complex.I / 2).im = b.im - 1 / 2 := by simp
    rw [h3] at h2
    linarith
  have h1 : DifferentiableAt ℂ ampFix b :=
    differentiableOn_ampFix.differentiableAt
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const |>.mem_nhds hband)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => w ^ (1 / 2 : ℂ)) b :=
    differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inr (by linarith : b.im ≠ 0)))
  exact (h1.mul h3).differentiableWithinAt

lemma differentiableOn_smoothAmp0Refl :
    DifferentiableOn ℂ (fun w : ℂ => starRingEnd ℂ (smoothAmp0 (starRingEnd ℂ w + Complex.I / 2)))
      (ball (0 : ℂ) (1 / 32)) := by
  intro u hu
  have hu' : ‖u‖ < 1 / 32 := mem_ball_zero_iff.mp hu
  have h1 : DifferentiableAt ℂ smoothAmp0 (starRingEnd ℂ u + Complex.I / 2) :=
    differentiableOn_smoothAmp0.differentiableAt (isOpen_ball.mem_nhds (mem_ball_of_conj_chart hu'))
  exact (differentiableAt_conj_conj (g := fun w => smoothAmp0 (w + Complex.I / 2))
    (h1.comp (starRingEnd ℂ u) (differentiableAt_id.add_const _))).differentiableWithinAt

/-- **Joint smoothness and bound of the limit amplitude.**  `ampB0` is jointly `C¹` on `‖s‖, ‖a‖ < r` and bounded there by `C`.
Class: proved. -/
theorem ampB0_smooth : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r →
    ‖ampB0 s a‖ ≤ C ∧ ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB0 p.1 p.2) (s, a) := by
  obtain ⟨r₁, δ₁, C₁, L₁, hr₁, hδ₁, -, hC₁, -, hroot⟩ := regRoot_lip
  obtain ⟨R₂, Dmax, hR₂, hDmax, hchart⟩ := exists_ampChart
  obtain ⟨M0, hM0⟩ := exists_ampFix_bound
  obtain ⟨rψ, Ψ0, hrψ, hΨ0, hψd, hψb⟩ := virPsi0_holo
  set M0' : ℝ := max M0 1 with hM0'
  have hM0'' : ∀ b ∈ closedBall (Complex.I / 2) (1 / 32), ‖ampFix b‖ ≤ M0' := fun b hb =>
    (hM0 b hb).trans (le_max_left _ _)
  have hM0pos : 0 < M0' := lt_max_of_lt_right one_pos
  set r : ℝ := min (min r₁ R₂) (min rψ 1) with hr
  have hrpos : 0 < r := lt_min (lt_min hr₁ hR₂) (lt_min hrψ one_pos)
  refine ⟨r, C₁ * M0' * Dmax * Real.exp Ψ0, hrpos, by positivity, fun s a hs ha => ?_⟩
  have hsr₁ : ‖s‖ < r₁ := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have har₁ : ‖a‖ < r₁ := ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsR₂ : ‖s‖ < R₂ := hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have haR₂ : ‖a‖ < R₂ := ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have harψ : ‖a‖ < rψ := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs1 : ‖s‖ < 1 := hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hp : ‖(s, a)‖ < R₂ := by rw [Prod.norm_def, max_lt_iff]; exact ⟨hsR₂, haR₂⟩
  obtain ⟨hVn, hVcd, hDcd, hDn⟩ := hchart (s, a) hp
  obtain ⟨-, -, hRC, hR0, -, -, hRcd, -⟩ := hroot 0 le_rfl hδ₁ s a hsr₁ har₁
  have hmemb := mem_ball_of_conj_chart hVn
  have hGb : ‖starRingEnd ℂ (smoothAmp0 (starRingEnd ℂ (virV s a) + Complex.I / 2))‖ ≤ M0' := by
    rw [Complex.norm_conj, smoothAmp0, norm_mul]
    calc ‖ampFix (starRingEnd ℂ (virV s a) + Complex.I / 2)‖ * ‖(starRingEnd ℂ (virV s a) + Complex.I / 2) ^ (1 / 2 : ℂ)‖
        ≤ M0' * 1 := mul_le_mul (hM0'' _ (ball_subset_closedBall hmemb)) (norm_cpow_half_le_one' hmemb)
          (norm_nonneg _) hM0pos.le
      _ = M0' := mul_one _
  have haball : a ∈ ball (0 : ℂ) rψ := mem_ball_zero_iff.mpr harψ
  have hEb : ‖Complex.exp (-(Complex.I * virPsi 0 a * s))‖ ≤ Real.exp Ψ0 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(Complex.I * virPsi 0 a * s)).re ≤ ‖virPsi 0 a‖ * ‖s‖ := by
      calc (-(Complex.I * virPsi 0 a * s)).re ≤ ‖-(Complex.I * virPsi 0 a * s)‖ := Complex.re_le_norm _
        _ = ‖virPsi 0 a‖ * ‖s‖ := by rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
    calc (-(Complex.I * virPsi 0 a * s)).re ≤ ‖virPsi 0 a‖ * ‖s‖ := hre
      _ ≤ Ψ0 * 1 := mul_le_mul (hψb a haball) hs1.le (norm_nonneg _) hΨ0
      _ = Ψ0 := mul_one _
  refine ⟨?_, ?_⟩
  · unfold ampB0
    rw [norm_mul, norm_mul, norm_mul, show C₁ * M0' * Dmax * Real.exp Ψ0 =
      C₁ * M0' * Dmax * Real.exp Ψ0 by ring]
    gcongr
  · have hGan : AnalyticAt ℂ (fun w : ℂ => starRingEnd ℂ (smoothAmp0 (starRingEnd ℂ w + Complex.I / 2)))
        (virV s a) :=
      (differentiableOn_smoothAmp0Refl.analyticOnNhd isOpen_ball) _ (mem_ball_zero_iff.mpr hVn)
    have hGcd : ContDiffAt ℂ 1 (fun p : ℂ × ℂ =>
        starRingEnd ℂ (smoothAmp0 (starRingEnd ℂ (virV p.1 p.2) + Complex.I / 2))) (s, a) :=
      ContDiffAt.comp (g := fun w : ℂ => starRingEnd ℂ (smoothAmp0 (starRingEnd ℂ w + Complex.I / 2)))
        (f := fun p : ℂ × ℂ => virV p.1 p.2) (s, a) hGan.contDiffAt hVcd
    have hψan : AnalyticAt ℂ (virPsi 0) a := (hψd.analyticOnNhd isOpen_ball) a haball
    have hψcd : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => virPsi 0 p.2) (s, a) :=
      ContDiffAt.comp (g := virPsi 0) (f := fun p : ℂ × ℂ => p.2) (s, a) hψan.contDiffAt contDiff_snd.contDiffAt
    have hE : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => Complex.exp (-(Complex.I * virPsi 0 p.2 * p.1))) (s, a) :=
      ((contDiffAt_const.mul hψcd).mul contDiff_fst.contDiffAt).neg.cexp
    exact ((hRcd.mul hGcd).mul hDcd).mul hE

/-- **Lemma BC (sup form on a complex polydisc).**  There are `r, δ₀, C > 0`, `r ≤ 1`, such that for every `r' ≤ r`, `0 < δ < δ₀`,
`k ≥ 1`, `F` holomorphic near `i/2` with `‖F‖ ≤ M ≤ 1` and a phase `ψ` with `‖ψ - ψ_0‖ ≤ ε_ψ ≤ 1` on `ball 0 r'`:
`‖ampB δ k F ψ s a - ampB0 s a‖ ≤ C (δ + 1/k + M + ε_ψ)` for all complex `‖s‖, ‖a‖ < r'`.  Class: proved. -/
theorem ampB_close_ampB0 : ∃ r δ₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < C ∧ r ≤ 1 ∧ ∀ r' : ℝ, 0 < r' → r' ≤ r →
    ∀ (δ k M εψ : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → 1 ≤ k → 0 ≤ M → M ≤ 1 → 0 ≤ εψ → εψ ≤ 1 →
      (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      (∀ a ∈ ball (0 : ℂ) r', ‖ψ a - virPsi 0 a‖ ≤ εψ) →
      ∀ s a : ℂ, ‖s‖ < r' → ‖a‖ < r' →
        ‖ampB δ k F ψ s a - ampB0 s a‖ ≤ C * (δ + 1 / k + M + εψ) := by
  obtain ⟨r₁, δ₁, C₁, L₁, hr₁, hδ₁, -, hC₁, hL₁, hroot⟩ := regRoot_lip
  obtain ⟨R₂, Dmax, hR₂, hDmax, hchart⟩ := exists_ampChart
  obtain ⟨M0, hM0⟩ := exists_ampFix_bound
  obtain ⟨rψ, Ψ0, hrψ, hΨ0, hψd, hψb⟩ := virPsi0_holo
  set M0' : ℝ := max M0 1 with hM0'
  have hM0'' : ∀ b ∈ closedBall (Complex.I / 2) (1 / 32), ‖ampFix b‖ ≤ M0' := fun b hb =>
    (hM0 b hb).trans (le_max_left _ _)
  have hM0pos : 0 < M0' := lt_max_of_lt_right one_pos
  set r : ℝ := min (min r₁ R₂) (min rψ 1) with hr
  have hrpos : 0 < r := lt_min (lt_min hr₁ hR₂) (lt_min hrψ one_pos)
  set Ee : ℝ := Real.exp (Ψ0 + 1) with hEe
  have hEepos : 0 < Ee := Real.exp_pos _
  set K1 : ℝ := Dmax * (L₁ * M0' * 3 * Ee + C₁ * M0' * 2 * Ee + 2 * C₁ * M0' * Ee) with hK1
  refine ⟨r, δ₁, K1 + 1, hrpos, hδ₁, by positivity, (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro r' hr' hr'r δ k M εψ F ψ hδ hδδ hk hM0le hM1 hεψ0 hεψ1 hFb hψε s a hs ha
  have hkpos : 0 < k := lt_of_lt_of_le one_pos hk
  have hr'r₁ : r' ≤ r₁ := hr'r.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr'R₂ : r' ≤ R₂ := hr'r.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr'ψ : r' ≤ rψ := hr'r.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr'1 : r' ≤ 1 := hr'r.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsr₁ : ‖s‖ < r₁ := hs.trans_le hr'r₁
  have har₁ : ‖a‖ < r₁ := ha.trans_le hr'r₁
  have hsR₂ : ‖s‖ < R₂ := hs.trans_le hr'R₂
  have haR₂ : ‖a‖ < R₂ := ha.trans_le hr'R₂
  have hs1 : ‖s‖ ≤ 1 := (hs.trans_le hr'1).le
  have hp : ‖(s, a)‖ < R₂ := by rw [Prod.norm_def, max_lt_iff]; exact ⟨hsR₂, haR₂⟩
  obtain ⟨hVn, -, -, hDn⟩ := hchart (s, a) hp
  obtain ⟨-, -, hRC, -, -, -, -, hlipR⟩ := hroot δ hδ.le hδδ s a hsr₁ har₁
  obtain ⟨-, -, hRC0, -, -, -, -, -⟩ := hroot 0 le_rfl hδ₁ s a hsr₁ har₁
  have hmemb := mem_ball_of_conj_chart hVn
  set bb : ℂ := starRingEnd ℂ (virV s a) + Complex.I / 2 with hbb
  have hbim : 15 / 32 ≤ bb.im := im_pos_of_mem_ball' hmemb
  -- sizes of the factors
  have h0b : ‖smoothAmp0 bb‖ ≤ M0' := by
    rw [smoothAmp0, norm_mul]
    calc ‖ampFix bb‖ * ‖bb ^ (1 / 2 : ℂ)‖ ≤ M0' * 1 :=
          mul_le_mul (hM0'' _ (ball_subset_closedBall hmemb)) (norm_cpow_half_le_one' hmemb) (norm_nonneg _) hM0pos.le
      _ = M0' := mul_one _
  have hexpM : Real.exp M ≤ 3 := by
    have h1 : Real.exp M ≤ Real.exp 1 := Real.exp_le_exp.mpr hM1
    have := Real.exp_one_lt_d9
    linarith
  have hYn : ‖starRingEnd ℂ (smoothAmp F k bb)‖ ≤ M0' * 3 := by
    rw [Complex.norm_conj]
    exact (norm_smoothAmp_le hM0'' hkpos hFb hmemb).trans (mul_le_mul_of_nonneg_left hexpM hM0pos.le)
  -- the Hankel factor
  have hkb : 0 < ((k : ℂ) * bb).im := by
    rw [Complex.im_ofReal_mul]; exact mul_pos hkpos (by linarith)
  have hε1 : ‖hankelEps ((k : ℂ) * bb)‖ ≤ 1 / k := by
    refine (norm_hankelEps_le hkb).trans ?_
    have hnb : 15 / 32 ≤ ‖bb‖ := hbim.trans (Complex.im_le_norm _)
    have hkn : ‖(k : ℂ) * bb‖ = k * ‖bb‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hkpos.le]
    rw [hkn, div_le_div_iff₀ (by positivity) hkpos]
    nlinarith only [hnb, hkpos]
  have h1pε : ‖1 + hankelEps ((k : ℂ) * bb)‖ ≤ 1 := norm_one_add_hankelEps_le hkb
  have hFbb : ‖F bb‖ ≤ M := hFb bb hmemb
  have hexF : ‖Complex.exp (F bb) - 1‖ ≤ 2 * M :=
    (Complex.norm_exp_sub_one_le (hFbb.trans hM1)).trans (by linarith)
  have hYY0 : ‖starRingEnd ℂ (smoothAmp F k bb) - starRingEnd ℂ (smoothAmp0 bb)‖ ≤ M0' * (2 * M + 1 / k) := by
    rw [← map_sub, Complex.norm_conj, smoothAmp_eq_smoothAmp0]
    have e : smoothAmp0 bb * Complex.exp (F bb) * (1 + hankelEps ((k : ℂ) * bb)) - smoothAmp0 bb =
        smoothAmp0 bb * ((Complex.exp (F bb) - 1) * (1 + hankelEps ((k : ℂ) * bb)) + hankelEps ((k : ℂ) * bb)) := by ring
    rw [e, norm_mul]
    refine mul_le_mul h0b ?_ (norm_nonneg _) hM0pos.le
    calc ‖(Complex.exp (F bb) - 1) * (1 + hankelEps ((k : ℂ) * bb)) + hankelEps ((k : ℂ) * bb)‖
        ≤ ‖(Complex.exp (F bb) - 1) * (1 + hankelEps ((k : ℂ) * bb))‖ + ‖hankelEps ((k : ℂ) * bb)‖ := norm_add_le _ _
      _ ≤ 2 * M * 1 + 1 / k := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul hexF h1pε (norm_nonneg _) (by linarith)) hε1
      _ = 2 * M + 1 / k := by ring
  -- the phases
  have hrψ' : ∀ a' ∈ ball (0 : ℂ) r', a' ∈ ball (0 : ℂ) rψ := fun a' h => ball_subset_ball hr'ψ h
  have haball : a ∈ ball (0 : ℂ) r' := mem_ball_zero_iff.mpr ha
  have hψ0b : ‖virPsi 0 a‖ ≤ Ψ0 := hψb a (hrψ' a haball)
  have hψb' : ‖ψ a‖ ≤ Ψ0 + 1 := by
    have := hψε a haball
    have h2 := norm_le_norm_add_norm_sub' (ψ a) (virPsi 0 a)
    linarith
  have hnorm_exp : ∀ (c : ℂ) (B : ℝ), ‖c‖ ≤ B → ‖s‖ ≤ 1 → 0 ≤ B →
      ‖Complex.exp (-(Complex.I * c * s))‖ ≤ Real.exp B := by
    intro c B hc hs1' hB
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc (-(Complex.I * c * s)).re ≤ ‖-(Complex.I * c * s)‖ := Complex.re_le_norm _
      _ = ‖c‖ * ‖s‖ := by rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
      _ ≤ B * 1 := mul_le_mul hc hs1' (norm_nonneg _) hB
      _ = B := mul_one _
  have hEn : ‖Complex.exp (-(Complex.I * ψ a * s))‖ ≤ Ee := hnorm_exp (ψ a) (Ψ0 + 1) hψb' hs1 (by linarith)
  have hE0n : ‖Complex.exp (-(Complex.I * virPsi 0 a * s))‖ ≤ Ee :=
    (hnorm_exp (virPsi 0 a) Ψ0 hψ0b hs1 hΨ0).trans (Real.exp_le_exp.mpr (by linarith))
  have hEE0 : ‖Complex.exp (-(Complex.I * ψ a * s)) - Complex.exp (-(Complex.I * virPsi 0 a * s))‖ ≤ Ee * (2 * εψ) := by
    have e : Complex.exp (-(Complex.I * ψ a * s)) - Complex.exp (-(Complex.I * virPsi 0 a * s)) =
        Complex.exp (-(Complex.I * virPsi 0 a * s)) * (Complex.exp (-(Complex.I * (ψ a - virPsi 0 a) * s)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
    rw [e, norm_mul]
    have hz : ‖-(Complex.I * (ψ a - virPsi 0 a) * s)‖ ≤ εψ := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
      calc ‖ψ a - virPsi 0 a‖ * ‖s‖ ≤ εψ * 1 := mul_le_mul (hψε a haball) hs1 (norm_nonneg _) hεψ0
        _ = εψ := mul_one _
    have h2 := Complex.norm_exp_sub_one_le (hz.trans hεψ1)
    exact mul_le_mul hE0n (h2.trans (by linarith)) (norm_nonneg _) hEepos.le
  -- assemble
  have hDv : ‖deriv (fun t => virV t a) s‖ ≤ Dmax := hDn.le
  have hdecomp : ampB δ k F ψ s a - ampB0 s a =
      deriv (fun t => virV t a) s *
        ((regR δ s a - regR 0 s a) * starRingEnd ℂ (smoothAmp F k bb) * Complex.exp (-(Complex.I * ψ a * s)) +
         regR 0 s a * (starRingEnd ℂ (smoothAmp F k bb) - starRingEnd ℂ (smoothAmp0 bb)) *
           Complex.exp (-(Complex.I * ψ a * s)) +
         regR 0 s a * starRingEnd ℂ (smoothAmp0 bb) *
           (Complex.exp (-(Complex.I * ψ a * s)) - Complex.exp (-(Complex.I * virPsi 0 a * s)))) := by
    unfold ampB ampB0
    ring
  have hY0n : ‖starRingEnd ℂ (smoothAmp0 bb)‖ ≤ M0' := by rw [Complex.norm_conj]; exact h0b
  have t1 : ‖(regR δ s a - regR 0 s a) * starRingEnd ℂ (smoothAmp F k bb) * Complex.exp (-(Complex.I * ψ a * s))‖ ≤
      (L₁ * δ) * (M0' * 3) * Ee := by
    rw [norm_mul, norm_mul]
    gcongr
  have t2 : ‖regR 0 s a * (starRingEnd ℂ (smoothAmp F k bb) - starRingEnd ℂ (smoothAmp0 bb)) *
      Complex.exp (-(Complex.I * ψ a * s))‖ ≤ C₁ * (M0' * (2 * M + 1 / k)) * Ee := by
    rw [norm_mul, norm_mul]
    gcongr
  have t3 : ‖regR 0 s a * starRingEnd ℂ (smoothAmp0 bb) *
      (Complex.exp (-(Complex.I * ψ a * s)) - Complex.exp (-(Complex.I * virPsi 0 a * s)))‖ ≤
      C₁ * M0' * (Ee * (2 * εψ)) := by
    rw [norm_mul, norm_mul]
    gcongr
  rw [hdecomp, norm_mul]
  have hsum := norm_add₃_le (a := (regR δ s a - regR 0 s a) * starRingEnd ℂ (smoothAmp F k bb) *
      Complex.exp (-(Complex.I * ψ a * s)))
    (b := regR 0 s a * (starRingEnd ℂ (smoothAmp F k bb) - starRingEnd ℂ (smoothAmp0 bb)) *
      Complex.exp (-(Complex.I * ψ a * s)))
    (c := regR 0 s a * starRingEnd ℂ (smoothAmp0 bb) *
      (Complex.exp (-(Complex.I * ψ a * s)) - Complex.exp (-(Complex.I * virPsi 0 a * s))))
  have hu : 0 ≤ 1 / k := by positivity
  have hP1 : 0 ≤ Dmax * (L₁ * M0' * 3 * Ee) := by positivity
  have hP2 : 0 ≤ Dmax * (C₁ * M0' * 2 * Ee) := by positivity
  have hP3 : 0 ≤ Dmax * (2 * C₁ * M0' * Ee) := by positivity
  calc ‖deriv (fun t => virV t a) s‖ * _ ≤ Dmax * ((L₁ * δ) * (M0' * 3) * Ee + C₁ * (M0' * (2 * M + 1 / k)) * Ee +
        C₁ * M0' * (Ee * (2 * εψ))) :=
        mul_le_mul hDv (hsum.trans (by linarith only [t1, t2, t3])) (norm_nonneg _) hDmax.le
    _ = Dmax * (L₁ * M0' * 3 * Ee) * δ + Dmax * (C₁ * M0' * 2 * Ee) * M + (Dmax * (C₁ * M0' * 2 * Ee) / 2) * (1 / k) +
        Dmax * (2 * C₁ * M0' * Ee) * εψ := by ring
    _ ≤ (K1 + 1) * (δ + 1 / k + M + εψ) := by
        rw [hK1]
        nlinarith only [mul_nonneg hP1 hδ.le, mul_nonneg hP1 hu, mul_nonneg hP1 hM0le, mul_nonneg hP1 hεψ0,
          mul_nonneg hP2 hδ.le, mul_nonneg hP2 hu, mul_nonneg hP2 hM0le, mul_nonneg hP2 hεψ0,
          mul_nonneg hP3 hδ.le, mul_nonneg hP3 hu, mul_nonneg hP3 hM0le, mul_nonneg hP3 hεψ0,
          hδ, hu, hM0le, hεψ0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampB0_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampB0_smooth

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampB_close_ampB0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampB_close_ampB0

end FormalResearch.ModularBootstrap.FiveTerm
