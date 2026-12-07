module

public import FormalResearch.ModularBootstrap.Mixtures.JetsConcavity
public import FormalResearch.ModularBootstrap.Mixtures.JetsEndpointI

/-!
# `pmix:jets` (Proposition PM.13 of `positive_mixtures.tex`): full statement, Hessian, and measure scope

`positive_mixtures.tex`, Proposition PM.13 (`pmix:jets`):
* **General finite signed measure scope** (`jetAmplitude_signedMeasure`): for any finite signed
  Borel measure `λ = μp - μn` carried by `[0, S]` (`0 ≤ S`) whose Laplace amplitude
  `A(x) = ∫ e^{-4πrx} dμp(r) - ∫ e^{-4πrx} dμn(r)` satisfies a positive lower bound on `[ξ_*, ∞)`,
  `A` is entire (`AnalyticOnNhd ℝ A univ`), bounded above by `μp.real univ + μn.real univ`,
  has derivative bounded by `4π S (μp.real univ + μn.real univ)` on `[0, ∞)`, and satisfies
  `JetAmplitude A`, so `ctu:jets` and the full `ctu:common-functional` (including class
  independence `HConj`, defect identity, equality criterion, and regularisation) apply.
* **Second-derivative (Hessian) formula on the normalised convex slice** (`jSeg_hasDerivAt_second`,
  `iteratedDeriv_two_jSeg`): for any `A₀, A₁` satisfying `JetAmplitude` with `A₀(ξ_*) = A₁(ξ_*) = 1`
  and `A_s = (1 - s) A₀ + s A₁` (`s ∈ [0, 1]`),
  `(d²/ds²) j(w, A_s) = -(8 α_tip / π) ∫₀^∞ (A₁(x(t)) - A₀(x(t)))² / A_s(x(t))² dt/t²`.
* **Complete `pmix:jets` statements** (`pmix_jets_signedMeasure`, `pmix_jets_common_full`):
  combining `ctu_common_functional` (with the new two-sided `±i` bound and `HConj` class statement),
  the odd jets `g₁, g₃`, exact minimum `j(w, A) = α_tip g₁(w, A)`, strict concavity + Hessian
  formula, and the unconditional Jensen comparison `MixtureData.pmix_jensen_full` (`pmix:jensen`).

All results are proved unconditionally.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set Metric
open scoped Real
open FormalResearch.ModularBootstrap.FiveTerm

namespace FormalResearch.ModularBootstrap.Mixtures

/-! ### 1. General finite signed measure amplitude (`H_{w,λ}`) satisfies `JetAmplitude` -/

/-- The Laplace amplitude `A(x) = ∫ e^{-4π r x} d(μp - μn)(r)` of a finite signed Borel measure
`λ = μp - μn`. -/
noncomputable def signedMeasureAmp (μp μn : Measure ℝ) (x : ℝ) : ℝ :=
  (∫ r, Real.exp (-4 * π * r * x) ∂μp) - ∫ r, Real.exp (-4 * π * r * x) ∂μn

private lemma integrable_of_supp_cont {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ}
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) : Integrable f μ := by
  have : μ.restrict (Icc 0 S) = μ := Measure.restrict_eq_self_of_ae_mem hsupp
  rw [← this]
  exact hf.integrableOn_Icc

private lemma hasDerivAt_intC_laplace {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ}
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 S) (b₀ : ℂ) :
    HasDerivAt (fun b : ℂ => ∫ r, Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) ∂μ)
      (∫ r, (-(4 * (π : ℂ) * (r : ℂ))) * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b₀)) ∂μ) b₀ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (b : ℂ) (r : ℝ) => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)))
    (F' := fun (b : ℂ) (r : ℝ) => (-(4 * (π : ℂ) * (r : ℂ))) * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)))
    (Metric.ball_mem_nhds b₀ zero_lt_one) ?_ ?_ ?_
    (bound := fun (_ : ℝ) => (4 * π * |S|) * Real.exp (4 * π * |S| * (‖b₀‖ + 1))) ?_
    (integrable_const (μ := μ) _) ?_).2
  · exact Filter.Eventually.of_forall fun b => by fun_prop
  · exact integrable_of_supp_cont hsupp (by fun_prop)
  · exact (by fun_prop : Continuous fun r : ℝ =>
      (-(4 * (π : ℂ) * (r : ℂ))) * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b₀))).aestronglyMeasurable
  · filter_upwards [hsupp] with r hr b hb
    obtain ⟨hr0, hrS⟩ := hr
    have hS0 : 0 ≤ S := hr0.trans hrS
    have hbn : ‖b‖ ≤ ‖b₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hb
      have := norm_sub_norm_le b b₀
      linarith only [this, hb]
    have hre : (-(4 * (π : ℂ) * (r : ℂ) * b)).re ≤ 4 * π * |S| * (‖b₀‖ + 1) := by
      have h1 : (-(4 * (π : ℂ) * (r : ℂ) * b)).re = -(4 * π * r) * b.re := by simp
      rw [h1, abs_of_nonneg hS0]
      have hb_re : -b.re ≤ ‖b‖ := by
        have := Complex.abs_re_le_norm b
        linarith only [neg_le_abs b.re, this]
      have hpr : 0 ≤ 4 * π * r := by positivity [Real.pi_pos]
      have h2 : -(4 * π * r) * b.re ≤ (4 * π * r) * ‖b‖ := by nlinarith only [hb_re, hpr]
      have h3 : (4 * π * r) * ‖b‖ ≤ (4 * π * S) * (‖b₀‖ + 1) :=
        mul_le_mul (by nlinarith only [hrS, Real.pi_pos]) hbn (norm_nonneg _) (by positivity [Real.pi_pos])
      linarith only [h2, h3]
    rw [norm_mul, Complex.norm_exp, norm_neg, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hr0,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    have h1 : 4 * π * r ≤ 4 * π * |S| := by
      rw [abs_of_nonneg hS0]; nlinarith only [hrS, Real.pi_pos]
    exact mul_le_mul h1 (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity [Real.pi_pos])
  · refine Filter.Eventually.of_forall fun r b _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -(4 * (π : ℂ) * (r : ℂ) * w)) (-(4 * (π : ℂ) * (r : ℂ))) b := by
      have := (hasDerivAt_id b).const_mul (-(4 * (π : ℂ) * (r : ℂ)))
      convert this using 1
      · ext w; dsimp only [id]; ring
      · ring
    simpa [mul_comm] using h1.cexp

private lemma hasDerivAt_intR_laplace {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ}
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 S) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ r, Real.exp (-4 * π * r * x) ∂μ)
      (∫ r, (-4 * π * r) * Real.exp (-4 * π * r * x₀) ∂μ) x₀ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x r => Real.exp (-4 * π * r * x))
    (F' := fun x r => (-4 * π * r) * Real.exp (-4 * π * r * x))
    (Metric.ball_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_
    (bound := fun _ => (4 * π * |S|) * Real.exp (4 * π * |S| * (|x₀| + 1))) ?_
    (integrable_const (μ := μ) _) ?_).2
  · exact Filter.Eventually.of_forall fun x => by fun_prop
  · exact integrable_of_supp_cont hsupp (by fun_prop)
  · exact (by fun_prop : Continuous fun r : ℝ => (-4 * π * r) * Real.exp (-4 * π * r * x₀)).aestronglyMeasurable
  · filter_upwards [hsupp] with r hr x hx
    obtain ⟨hr0, hrS⟩ := hr
    have hS0 : 0 ≤ S := hr0.trans hrS
    have hxa : |x| ≤ |x₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      linarith only [abs_sub_abs_le_abs_sub x x₀, hx]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |-4 * π * r| ≤ 4 * π * |S| := by
      rw [show -4 * π * r = -(4 * π * r) by ring, abs_neg,
        abs_of_nonneg (by positivity [Real.pi_pos]), abs_of_nonneg hS0]
      nlinarith only [hrS, Real.pi_pos]
    have h2 : -4 * π * r * x ≤ 4 * π * |S| * (|x₀| + 1) := by
      rw [abs_of_nonneg hS0]
      have hx1 : -x ≤ |x| := neg_le_abs x
      have hpr : 0 ≤ 4 * π * r := by positivity [Real.pi_pos]
      have ha : -4 * π * r * x ≤ (4 * π * r) * |x| := by nlinarith only [hx1, hpr]
      have hb : (4 * π * r) * |x| ≤ (4 * π * S) * (|x₀| + 1) :=
        mul_le_mul (by nlinarith only [hrS, Real.pi_pos]) hxa (abs_nonneg _) (by positivity [Real.pi_pos])
      linarith only [ha, hb]
    exact mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity [Real.pi_pos])
  · refine Filter.Eventually.of_forall fun r x _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => -4 * π * r * t) (-4 * π * r) x := by
      simpa using (hasDerivAt_id x).const_mul (-4 * π * r)
    simpa [mul_comm] using h1.exp

/-- **`pmix:jets` (general finite signed Borel measure scope)**: for any finite signed measure
`λ = μp - μn` carried by `[0, S]` (`0 ≤ S`) whose Laplace amplitude `A = signedMeasureAmp μp μn`
satisfies `lo ≤ A(x)` on `x ≥ ξ_*` (`lo > 0`), `A` is entire, satisfies `|A(x)| ≤ TV` and
`|A'(x)| ≤ 4π S · TV` on `x ≥ 0`, and obeys `JetAmplitude A`. -/
theorem jetAmplitude_signedMeasure {μp μn : Measure ℝ} [IsFiniteMeasure μp] [IsFiniteMeasure μn]
    {S : ℝ} (hS : 0 ≤ S) (hp : ∀ᵐ r ∂μp, r ∈ Icc 0 S) (hn : ∀ᵐ r ∂μn, r ∈ Icc 0 S)
    {lo : ℝ} (hlo : 0 < lo) (hfloor : ∀ x : ℝ, xiStar ≤ x → lo ≤ signedMeasureAmp μp μn x) :
    JetAmplitude (signedMeasureAmp μp μn) ∧
      (∀ x : ℝ, 0 ≤ x → |signedMeasureAmp μp μn x| ≤ μp.real univ + μn.real univ) ∧
      (∀ x : ℝ, 0 ≤ x → |deriv (signedMeasureAmp μp μn) x| ≤ 4 * π * S * (μp.real univ + μn.real univ)) := by
  let AC : ℂ → ℂ := fun b =>
    (∫ r, Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) ∂μp) -
      ∫ r, Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) ∂μn
  have hdiffC : Differentiable ℂ AC := fun b =>
    ((hasDerivAt_intC_laplace hp b).sub (hasDerivAt_intC_laplace hn b)).differentiableAt
  have hAC_re : ∀ x : ℝ, (AC (x : ℂ)).re = signedMeasureAmp μp μn x := fun x => by
    dsimp only [AC]
    unfold signedMeasureAmp
    have hcast : ∀ r : ℝ, Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * (x : ℂ))) =
        ((Real.exp (-4 * π * r * x) : ℝ) : ℂ) := fun r => by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    simp_rw [hcast]
    have hp_re : (∫ r, ((Real.exp (-4 * π * r * x) : ℝ) : ℂ) ∂μp).re =
        ∫ r, Real.exp (-4 * π * r * x) ∂μp := by
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using (Complex.reCLM.integral_comp_comm
        (integrable_of_supp_cont hp (by fun_prop : Continuous fun r : ℝ =>
          ((Real.exp (-4 * π * r * x) : ℝ) : ℂ)))).symm
    have hn_re : (∫ r, ((Real.exp (-4 * π * r * x) : ℝ) : ℂ) ∂μn).re =
        ∫ r, Real.exp (-4 * π * r * x) ∂μn := by
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using (Complex.reCLM.integral_comp_comm
        (integrable_of_supp_cont hn (by fun_prop : Continuous fun r : ℝ =>
          ((Real.exp (-4 * π * r * x) : ℝ) : ℂ)))).symm
    rw [Complex.sub_re, hp_re, hn_re]
  have hAnal : AnalyticOnNhd ℝ (signedMeasureAmp μp μn) univ := fun x _ => by
    have hC : AnalyticAt ℂ AC (x : ℂ) :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hdiffC.differentiableOn _ (mem_univ _)
    have hR : AnalyticAt ℝ (fun t : ℝ => (AC (t : ℂ)).re) x :=
      (Complex.reCLM.analyticAt _).comp
        ((hC.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x))
    exact hR.congr (Filter.Eventually.of_forall hAC_re)
  have hup : ∀ x : ℝ, 0 ≤ x → |signedMeasureAmp μp μn x| ≤ μp.real univ + μn.real univ := fun x hx => by
    have hb : ∀ r ∈ Icc 0 S, ‖Real.exp (-4 * π * r * x)‖ ≤ 1 := fun r hr => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have hnn : 0 ≤ 4 * π * r * x := by positivity [Real.pi_pos, hr.1]
      linarith only [hnn]
    have h1 : ‖∫ r, Real.exp (-4 * π * r * x) ∂μp‖ ≤ 1 * μp.real univ :=
      norm_integral_le_of_norm_le_const (by filter_upwards [hp] with r hr using hb r hr)
    have h2 : ‖∫ r, Real.exp (-4 * π * r * x) ∂μn‖ ≤ 1 * μn.real univ :=
      norm_integral_le_of_norm_le_const (by filter_upwards [hn] with r hr using hb r hr)
    rw [Real.norm_eq_abs, one_mul] at h1 h2
    unfold signedMeasureAmp
    calc |(∫ r, Real.exp (-4 * π * r * x) ∂μp) - ∫ r, Real.exp (-4 * π * r * x) ∂μn|
        ≤ |∫ r, Real.exp (-4 * π * r * x) ∂μp| + |∫ r, Real.exp (-4 * π * r * x) ∂μn| := abs_sub _ _
      _ ≤ μp.real univ + μn.real univ := by linarith only [h1, h2]
  have hder : ∀ x : ℝ, 0 ≤ x →
      |deriv (signedMeasureAmp μp μn) x| ≤ 4 * π * S * (μp.real univ + μn.real univ) := fun x hx => by
    have hd := (hasDerivAt_intR_laplace hp x).sub (hasDerivAt_intR_laplace hn x)
    rw [show deriv (signedMeasureAmp μp μn) x = _ from hd.deriv]
    have hb : ∀ r ∈ Icc 0 S, ‖(-4 * π * r) * Real.exp (-4 * π * r * x)‖ ≤ 4 * π * S := fun r hr => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |-4 * π * r| ≤ 4 * π * S := by
        rw [show -4 * π * r = -(4 * π * r) by ring, abs_neg,
          abs_of_nonneg (by positivity [Real.pi_pos, hr.1])]
        nlinarith only [hr.2, Real.pi_pos]
      have h2 : Real.exp (-4 * π * r * x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hnn : 0 ≤ 4 * π * r * x := by positivity [Real.pi_pos, hr.1]
        linarith only [hnn]
      calc |-4 * π * r| * Real.exp (-4 * π * r * x)
          ≤ (4 * π * S) * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity [Real.pi_pos])
        _ = 4 * π * S := mul_one _
    have h1 : ‖∫ r, (-4 * π * r) * Real.exp (-4 * π * r * x) ∂μp‖ ≤ (4 * π * S) * μp.real univ :=
      norm_integral_le_of_norm_le_const (by filter_upwards [hp] with r hr using hb r hr)
    have h2 : ‖∫ r, (-4 * π * r) * Real.exp (-4 * π * r * x) ∂μn‖ ≤ (4 * π * S) * μn.real univ :=
      norm_integral_le_of_norm_le_const (by filter_upwards [hn] with r hr using hb r hr)
    rw [Real.norm_eq_abs] at h1 h2
    calc |(∫ r, (-4 * π * r) * Real.exp (-4 * π * r * x) ∂μp) -
            ∫ r, (-4 * π * r) * Real.exp (-4 * π * r * x) ∂μn|
        ≤ |∫ r, (-4 * π * r) * Real.exp (-4 * π * r * x) ∂μp| +
            |∫ r, (-4 * π * r) * Real.exp (-4 * π * r * x) ∂μn| := abs_sub _ _
      _ ≤ 4 * π * S * (μp.real univ + μn.real univ) := by linarith only [h1, h2]
  refine ⟨⟨hAnal.mono (subset_univ _), ⟨lo, hlo, hfloor⟩,
    ⟨μp.real univ + μn.real univ, fun x hx => (le_abs_self _).trans (hup x (xiStar_pos.le.trans hx))⟩,
    ⟨4 * π * S * (μp.real univ + μn.real univ), fun x hx => hder x (xiStar_pos.le.trans hx)⟩⟩,
    hup, hder⟩

/-! ### 2. Exact second-derivative (Hessian) formula on the normalised convex slice (`pmix:jets`) -/

private lemma xChart_sub_le_sq {t : ℝ} (ht : 0 ≤ t) :
    xChart t - xiStar ≤ 1 / (4 * π) * t ^ 2 := by
  have hpi := Real.pi_pos
  have hd : ∀ s : ℝ, 0 ≤ s → deriv xChart s ≤ s / (2 * π) := fun s hs => by
    have hxd := xChart_hasDerivAt s
    have hq1 : 1 ≤ qChart s := one_le_qChart s
    have hsq1 : 1 ≤ Real.sqrt (qChart s) := Real.one_le_sqrt.mpr hq1
    have hsq2 : 1 ≤ Real.sqrt (1 + qChart s) := Real.one_le_sqrt.mpr (by linarith only [hq1])
    have hden_ge : 2 * π ≤ 2 * π * (qChart s * Real.sqrt (qChart s)) * Real.sqrt (1 + qChart s) := by
      have hprod : 1 ≤ qChart s * Real.sqrt (qChart s) * Real.sqrt (1 + qChart s) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq1 hsq1) hsq2
      nlinarith only [hprod, hpi]
    rw [hxd.deriv]
    exact div_le_div_of_nonneg_left hs (by positivity) hden_ge
  have hcont_d : Continuous (fun s => deriv xChart s) := by
    have heq : (fun s => deriv xChart s) = fun s =>
        s / (2 * π * (qChart s * Real.sqrt (qChart s)) * Real.sqrt (1 + qChart s)) :=
      funext fun s => (xChart_hasDerivAt s).deriv
    rw [heq]
    have hqc : Continuous qChart := (by fun_prop : Continuous fun s : ℝ => 1 + s ^ 2).sqrt
    refine Continuous.div continuous_id ?_ fun s => by have := qChart_pos s; positivity
    exact (continuous_const.mul (hqc.mul hqc.sqrt)).mul (continuous_const.add hqc).sqrt
  have hid : xChart t - xiStar = ∫ s in (0 : ℝ)..t, deriv xChart s := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (xChart_hasDerivAt s).deriv ▸ xChart_hasDerivAt s)
      (hcont_d.intervalIntegrable 0 t)
    rw [xChart_zero] at hftc
    exact hftc.symm
  rw [hid]
  have hmono : ∫ s in (0 : ℝ)..t, deriv xChart s ≤ ∫ s in (0 : ℝ)..t, s / (2 * π) :=
    intervalIntegral.integral_mono_on ht (hcont_d.intervalIntegrable 0 t)
      ((continuous_id.div_const (2 * π)).intervalIntegrable 0 t) fun s hs => hd s hs.1
  have hpow : ∫ s in (0 : ℝ)..t, s / (2 * π) = 1 / (4 * π) * t ^ 2 := by
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_id]
    ring
  linarith only [hmono, hpow]

private lemma diff_amp_div_sq_le {A0 A1 : ℝ → ℝ} (h0 : JetAmplitude A0) (h1 : JetAmplitude A1)
    (hn0 : A0 xiStar = 1) (hn1 : A1 xiStar = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      |A1 (xChart t) - A0 (xChart t)| / t ^ 2 ≤ C / (1 + t ^ 2) := by
  obtain ⟨lo0, hlo0, hl0⟩ := h0.lower
  obtain ⟨lo1, hlo1, hl1⟩ := h1.lower
  obtain ⟨hi0, hu0⟩ := h0.upper
  obtain ⟨hi1, hu1⟩ := h1.upper
  obtain ⟨D0, hD0⟩ := h0.deriv_bdd
  obtain ⟨D1, hD1⟩ := h1.deriv_bdd
  have hhi0 : 0 < hi0 := hlo0.trans_le ((hl0 xiStar le_rfl).trans (hu0 xiStar le_rfl))
  have hhi1 : 0 < hi1 := hlo1.trans_le ((hl1 xiStar le_rfl).trans (hu1 xiStar le_rfl))
  have hD0nn : 0 ≤ D0 := (abs_nonneg _).trans (hD0 xiStar le_rfl)
  have hD1nn : 0 ≤ D1 := (abs_nonneg _).trans (hD1 xiStar le_rfl)
  set C : ℝ := 2 * ((D0 + D1) / (4 * π) + hi0 + hi1)
  refine ⟨C, by positivity [Real.pi_pos], fun t ht => ?_⟩
  have hlip : ∀ {A : ℝ → ℝ} {D : ℝ}, JetAmplitude A → (∀ x, xiStar ≤ x → |deriv A x| ≤ D) →
      ∀ x, xiStar ≤ x → |A x - A xiStar| ≤ D * (x - xiStar) := fun {A D} hA hDA x hx => by
    have hdiff : ∀ y ∈ Ici xiStar, DifferentiableAt ℝ A y := fun y hy =>
      (hA.analytic y hy).differentiableAt
    have hbn : ∀ y ∈ Ici xiStar, ‖deriv A y‖ ≤ D := fun y hy => by
      simpa [Real.norm_eq_abs] using hDA y hy
    have hmv := (convex_Ici xiStar).norm_image_sub_le_of_norm_deriv_le hdiff hbn le_rfl hx
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx)] using hmv
  have hbd_small : |A1 (xChart t) - A0 (xChart t)| ≤ (D0 + D1) / (4 * π) * t ^ 2 := by
    have e0 := hlip h0 hD0 (xChart t) (xiStar_le_xChart t)
    have e1 := hlip h1 hD1 (xChart t) (xiStar_le_xChart t)
    rw [hn0] at e0; rw [hn1] at e1
    have hxs := xChart_sub_le_sq ht.le
    have hsub : |A1 (xChart t) - A0 (xChart t)| ≤ |A1 (xChart t) - 1| + |A0 (xChart t) - 1| := by
      have : A1 (xChart t) - A0 (xChart t) = (A1 (xChart t) - 1) - (A0 (xChart t) - 1) := by ring
      rw [this]; exact abs_sub _ _
    have hmul : (D0 + D1) * (xChart t - xiStar) ≤ (D0 + D1) * (1 / (4 * π) * t ^ 2) :=
      mul_le_mul_of_nonneg_left hxs (by linarith only [hD0nn, hD1nn])
    have hrew : (D0 + D1) * (1 / (4 * π) * t ^ 2) = (D0 + D1) / (4 * π) * t ^ 2 := by ring
    linarith only [hsub, e0, e1, hmul, hrew]
  have hbd_big : |A1 (xChart t) - A0 (xChart t)| ≤ hi0 + hi1 := by
    have h0pos : 0 ≤ A0 (xChart t) := hlo0.le.trans (hl0 _ (xiStar_le_xChart t))
    have h1pos : 0 ≤ A1 (xChart t) := hlo1.le.trans (hl1 _ (xiStar_le_xChart t))
    have h0le := hu0 _ (xiStar_le_xChart t)
    have h1le := hu1 _ (xiStar_le_xChart t)
    rw [abs_le]
    exact ⟨by linarith only [h1pos, h0le, hhi1], by linarith only [h0pos, h1le, hhi0]⟩
  rcases le_total t 1 with ht1 | ht1
  · have ht2 : 1 + t ^ 2 ≤ 2 := by nlinarith only [ht, ht1]
    have h1 : |A1 (xChart t) - A0 (xChart t)| / t ^ 2 ≤ (D0 + D1) / (4 * π) := by
      rw [div_le_iff₀ (sq_pos_of_pos ht)]; exact hbd_small
    have h2 : (D0 + D1) / (4 * π) ≤ C / (1 + t ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hnn : 0 ≤ (D0 + D1) / (4 * π) := by positivity [Real.pi_pos]
      dsimp only [C]; nlinarith only [ht2, hnn, hhi0, hhi1]
    exact h1.trans h2
  · have ht2 : 1 + t ^ 2 ≤ 2 * t ^ 2 := by nlinarith only [ht1]
    have h1 : |A1 (xChart t) - A0 (xChart t)| / t ^ 2 ≤ (hi0 + hi1) / t ^ 2 :=
      div_le_div_of_nonneg_right hbd_big (sq_nonneg t)
    have h2 : (hi0 + hi1) / t ^ 2 ≤ C / (1 + t ^ 2) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos ht) (by positivity)]
      have hnn : 0 ≤ (D0 + D1) / (4 * π) := by positivity [Real.pi_pos]
      dsimp only [C]; nlinarith only [ht2, hnn, hhi0, hhi1, sq_nonneg t]
    exact h1.trans h2

private lemma segAmp_jetAmplitude_of_lower {A0 A1 : ℝ → ℝ} (h0 : JetAmplitude A0) (h1 : JetAmplitude A1)
    {u lo : ℝ} (hlo : 0 < lo) (hge : ∀ x, xiStar ≤ x → lo ≤ segAmp A0 A1 u x) :
    JetAmplitude (segAmp A0 A1 u) := by
  obtain ⟨lo0, hlo0, hl0⟩ := h0.lower
  obtain ⟨lo1, hlo1, hl1⟩ := h1.lower
  obtain ⟨hi0, hu0⟩ := h0.upper
  obtain ⟨hi1, hu1⟩ := h1.upper
  obtain ⟨D0, hD0⟩ := h0.deriv_bdd
  obtain ⟨D1, hD1⟩ := h1.deriv_bdd
  have hhi0 : 0 ≤ hi0 := (hlo0.le.trans (hl0 xiStar le_rfl)).trans (hu0 xiStar le_rfl)
  have hhi1 : 0 ≤ hi1 := (hlo1.le.trans (hl1 xiStar le_rfl)).trans (hu1 xiStar le_rfl)
  have hD0nn : 0 ≤ D0 := (abs_nonneg _).trans (hD0 xiStar le_rfl)
  have hD1nn : 0 ≤ D1 := (abs_nonneg _).trans (hD1 xiStar le_rfl)
  refine ⟨(analyticOnNhd_const.mul h0.analytic).add (analyticOnNhd_const.mul h1.analytic),
    ⟨lo, hlo, hge⟩, ⟨|1 - u| * hi0 + |u| * hi1, fun x hx => ?_⟩,
    ⟨|1 - u| * D0 + |u| * D1, fun x hx => ?_⟩⟩
  · have h0nn : 0 ≤ A0 x := hlo0.le.trans (hl0 x hx)
    have h1nn : 0 ≤ A1 x := hlo1.le.trans (hl1 x hx)
    have e0 : (1 - u) * A0 x ≤ |1 - u| * hi0 :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) h0nn).trans (mul_le_mul_of_nonneg_left (hu0 x hx) (abs_nonneg _))
    have e1 : u * A1 x ≤ |u| * hi1 :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) h1nn).trans (mul_le_mul_of_nonneg_left (hu1 x hx) (abs_nonneg _))
    unfold segAmp; linarith only [e0, e1]
  · have hd0 : DifferentiableAt ℝ A0 x := (h0.analytic x hx).differentiableAt
    have hd1 : DifferentiableAt ℝ A1 x := (h1.analytic x hx).differentiableAt
    have hd : deriv (segAmp A0 A1 u) x = (1 - u) * deriv A0 x + u * deriv A1 x :=
      ((hd0.hasDerivAt.const_mul (1 - u)).add (hd1.hasDerivAt.const_mul u)).deriv
    rw [hd]
    calc |(1 - u) * deriv A0 x + u * deriv A1 x|
        ≤ |(1 - u) * deriv A0 x| + |u * deriv A1 x| := abs_add_le _ _
      _ = |1 - u| * |deriv A0 x| + |u| * |deriv A1 x| := by rw [abs_mul, abs_mul]
      _ ≤ |1 - u| * D0 + |u| * D1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hD0 x hx) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hD1 x hx) (abs_nonneg _))

/-- **`pmix:jets` (Proposition PM.13), exact first and second derivatives (Hessian) on the convex slice**:
for normalised `A₀, A₁ : JetAmplitude` (`A₀(ξ_*) = A₁(ξ_*) = 1`) and `s ∈ [0, 1]`,
`d/ds j(w, A_s) = (8 α_tip / π) ∫₀^∞ ((A₁(x(t)) - A₀(x(t))) / A_s(x(t))) dt/t²` and
`d²/ds² j(w, A_s) = -(8 α_tip / π) ∫₀^∞ (A₁(x(t)) - A₀(x(t)))² / A_s(x(t))² dt/t²`. -/
theorem jSeg_hasDerivAt_second (w : ℕ) {A0 A1 : ℝ → ℝ} (h0 : JetAmplitude A0) (h1 : JetAmplitude A1)
    (hn0 : A0 xiStar = 1) (hn1 : A1 xiStar = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (jSeg w A0 A1)
      ((8 * alphaTip / π) * ∫ t in Ioi (0 : ℝ),
        (A1 (xChart t) - A0 (xChart t)) / segAmp A0 A1 s (xChart t) / t ^ 2) s ∧
    HasDerivAt (deriv (jSeg w A0 A1))
      (-(8 * alphaTip / π) * ∫ t in Ioi (0 : ℝ),
        (A1 (xChart t) - A0 (xChart t)) ^ 2 / (segAmp A0 A1 s (xChart t)) ^ 2 / t ^ 2) s := by
  obtain ⟨lo0, hlo0, hl0⟩ := h0.lower
  obtain ⟨lo1, hlo1, hl1⟩ := h1.lower
  obtain ⟨hi0, hu0⟩ := h0.upper
  obtain ⟨hi1, hu1⟩ := h1.upper
  have hhi0 : 0 < hi0 := hlo0.trans_le ((hl0 xiStar le_rfl).trans (hu0 xiStar le_rfl))
  have hhi1 : 0 < hi1 := hlo1.trans_le ((hl1 xiStar le_rfl).trans (hu1 xiStar le_rfl))
  set lo : ℝ := min lo0 lo1
  have hlo : 0 < lo := lt_min hlo0 hlo1
  set ε : ℝ := lo / (2 * (hi0 + hi1 + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨Cdiff, hCdiff, hdiff_bd⟩ := diff_amp_div_sq_le h0 h1 hn0 hn1
  have hseg_lower : ∀ u ∈ ball s ε, ∀ x : ℝ, xiStar ≤ x → lo / 2 ≤ segAmp A0 A1 u x := by
    intro u hu x hx
    have hseg_s : lo ≤ segAmp A0 A1 s x := by
      have e : (1 - s) * lo + s * lo = lo := by ring
      have h0x : lo ≤ A0 x := (min_le_left _ _).trans (hl0 x hx)
      have h1x : lo ≤ A1 x := (min_le_right _ _).trans (hl1 x hx)
      unfold segAmp
      linarith only [mul_le_mul_of_nonneg_left h0x (sub_nonneg.mpr hs.2),
        mul_le_mul_of_nonneg_left h1x hs.1, e]
    have hdiff_x : |A1 x - A0 x| ≤ hi0 + hi1 := by
      have h0nn : 0 ≤ A0 x := hlo0.le.trans (hl0 x hx)
      have h1nn : 0 ≤ A1 x := hlo1.le.trans (hl1 x hx)
      rw [abs_le]
      exact ⟨by linarith only [h1nn, hu0 x hx, hhi1], by linarith only [h0nn, hu1 x hx, hhi0]⟩
    have hus : |u - s| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    have hpert : |(u - s) * (A1 x - A0 x)| ≤ lo / 2 := by
      rw [abs_mul]
      calc |u - s| * |A1 x - A0 x| ≤ ε * (hi0 + hi1) :=
            mul_le_mul hus.le hdiff_x (abs_nonneg _) hε.le
        _ ≤ ε * (hi0 + hi1 + 1) := by nlinarith only [hε]
        _ = lo / 2 := by dsimp only [ε]; field_simp
    have hsplit : segAmp A0 A1 u x = segAmp A0 A1 s x + (u - s) * (A1 x - A0 x) := by
      unfold segAmp; ring
    rw [hsplit]
    linarith only [hseg_s, (abs_le.mp hpert).1]
  have hseg_norm : ∀ u : ℝ, segAmp A0 A1 u xiStar = 1 := fun u => by
    unfold segAmp; rw [hn0, hn1]; ring
  have hseg_I1 : ∀ u ∈ ball s ε,
      I1Amp (segAmp A0 A1 u) = ∫ t in Ioi (0 : ℝ), Real.log (segAmp A0 A1 u (xChart t)) / t ^ 2 := by
    intro u hu
    have hJu := segAmp_jetAmplitude_of_lower h0 h1 (by positivity : 0 < lo / 2) (hseg_lower u hu)
    rw [← integral_logAmp_div_sq_eq_I1Amp hJu]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [logAmp, hseg_norm u]
  have hcontA0 : Continuous (fun t => A0 (xChart t)) :=
    h0.analytic.continuousOn.comp_continuous continuous_xChart xiStar_le_xChart
  have hcontA1 : Continuous (fun t => A1 (xChart t)) :=
    h1.analytic.continuousOn.comp_continuous continuous_xChart xiStar_le_xChart
  have hcontSeg : ∀ u : ℝ, Continuous (fun t => segAmp A0 A1 u (xChart t)) := fun u =>
    (continuous_const.mul hcontA0).add (continuous_const.mul hcontA1)
  have hinv_int : IntegrableOn (fun t : ℝ => (1 + t ^ 2)⁻¹) (Ioi (0 : ℝ)) :=
    integrable_inv_one_add_sq.integrableOn
  -- First derivative of `u ↦ ∫ t in Ioi 0, log(A_u(x(t))) / t²` at every `u ∈ ball s (ε / 2)`
  have hderiv1_ball : ∀ u ∈ ball s (ε / 2),
      HasDerivAt (fun v => ∫ t in Ioi (0 : ℝ), Real.log (segAmp A0 A1 v (xChart t)) / t ^ 2)
        (∫ t in Ioi (0 : ℝ), (A1 (xChart t) - A0 (xChart t)) / segAmp A0 A1 u (xChart t) / t ^ 2) u := by
    intro u hu
    have hsub : ball u (ε / 2) ⊆ ball s ε := fun v hv => by
      rw [Metric.mem_ball] at hu hv ⊢
      linarith only [dist_triangle v u s, hu, hv]
    have hu_in : u ∈ ball s ε := hsub (Metric.mem_ball_self (by positivity))
    have hJu := segAmp_jetAmplitude_of_lower h0 h1 (by positivity : 0 < lo / 2) (hseg_lower u hu_in)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun v t => Real.log (segAmp A0 A1 v (xChart t)) / t ^ 2)
      (F' := fun v t => (A1 (xChart t) - A0 (xChart t)) / segAmp A0 A1 v (xChart t) / t ^ 2)
      (Metric.ball_mem_nhds u (by positivity : 0 < ε / 2)) ?_ ?_ ?_
      (bound := fun t => (2 / lo * Cdiff) * (1 + t ^ 2)⁻¹) ?_ (hinv_int.const_mul _) ?_).2
    · filter_upwards [Metric.ball_mem_nhds u (by positivity : 0 < ε / 2)] with v hv
      have hJv := segAmp_jetAmplitude_of_lower h0 h1 (by positivity : 0 < lo / 2) (hseg_lower v (hsub hv))
      refine ((integrableOn_logAmp_div_sq hJv).aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      simp [logAmp, hseg_norm v]
    · refine (integrableOn_logAmp_div_sq hJu).congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp [logAmp, hseg_norm u]
    · have hcontF' : ContinuousOn
          (fun t : ℝ => (A1 (xChart t) - A0 (xChart t)) / segAmp A0 A1 u (xChart t) / t ^ 2) (Ioi 0) :=
        ((hcontA1.sub hcontA0).continuousOn.div (hcontSeg u).continuousOn
          (fun t _ => (lt_of_lt_of_le (by positivity) (hseg_lower u hu_in _ (xiStar_le_xChart t))).ne')).div
          (continuous_id.pow 2).continuousOn (fun t ht => pow_ne_zero 2 (ne_of_gt ht))
      exact hcontF'.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v hv
      have hseg_v : lo / 2 ≤ segAmp A0 A1 v (xChart t) := hseg_lower v (hsub hv) _ (xiStar_le_xChart t)
      have hseg_pos : 0 < segAmp A0 A1 v (xChart t) := lt_of_lt_of_le (by positivity) hseg_v
      rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hseg_pos, abs_of_pos (sq_pos_of_pos ht)]
      have h1 : |A1 (xChart t) - A0 (xChart t)| / segAmp A0 A1 v (xChart t) / t ^ 2 =
          (segAmp A0 A1 v (xChart t))⁻¹ * (|A1 (xChart t) - A0 (xChart t)| / t ^ 2) := by ring
      rw [h1]
      have hinv_le : (segAmp A0 A1 v (xChart t))⁻¹ ≤ 2 / lo := by
        rw [show (2 : ℝ) / lo = (lo / 2)⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) hseg_v
      have hd_le := hdiff_bd t ht
      calc (segAmp A0 A1 v (xChart t))⁻¹ * (|A1 (xChart t) - A0 (xChart t)| / t ^ 2)
          ≤ (2 / lo) * (Cdiff / (1 + t ^ 2)) :=
            mul_le_mul hinv_le hd_le (by positivity) (by positivity)
        _ = 2 / lo * Cdiff * (1 + t ^ 2)⁻¹ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v hv
      have hseg_pos : 0 < segAmp A0 A1 v (xChart t) :=
        lt_of_lt_of_le (by positivity) (hseg_lower v (hsub hv) _ (xiStar_le_xChart t))
      have hd_seg : HasDerivAt (fun w => segAmp A0 A1 w (xChart t)) (A1 (xChart t) - A0 (xChart t)) v := by
        unfold segAmp
        have h1' : HasDerivAt (fun w : ℝ => (1 - w) * A0 (xChart t)) (-A0 (xChart t)) v := by
          simpa using ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).mul_const (A0 (xChart t))
        have h2' : HasDerivAt (fun w : ℝ => w * A1 (xChart t)) (A1 (xChart t)) v := by
          simpa using (hasDerivAt_id v).mul_const (A1 (xChart t))
        exact (h1'.add h2').congr_deriv (by ring)
      exact (hd_seg.log hseg_pos.ne').div_const (t ^ 2)
  -- First derivative of `jSeg w A0 A1` on `ball s (ε / 2)`
  have hjSeg_deriv1 : ∀ u ∈ ball s (ε / 2),
      HasDerivAt (jSeg w A0 A1)
        ((8 * alphaTip / π) * ∫ t in Ioi (0 : ℝ),
          (A1 (xChart t) - A0 (xChart t)) / segAmp A0 A1 u (xChart t) / t ^ 2) u := by
    intro u hu
    have hsub : ball u (ε / 2) ⊆ ball s ε := fun v hv => by
      rw [Metric.mem_ball] at hu hv ⊢
      linarith only [dist_triangle v u s, hu, hv]
    have hd := ((hderiv1_ball u hu).const_mul (8 * alphaTip / π)).const_add
      (alphaTip * (2 * (w : ℝ) - 3 - 2 / π))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds u (by positivity : 0 < ε / 2)] with v hv
    unfold jSeg
    rw [hseg_I1 v (hsub hv)]
  -- Second derivative at `s`
  have hderiv2 :
      HasDerivAt (fun u => ∫ t in Ioi (0 : ℝ),
          (A1 (xChart t) - A0 (xChart t)) / segAmp A0 A1 u (xChart t) / t ^ 2)
        (∫ t in Ioi (0 : ℝ),
          -((A1 (xChart t) - A0 (xChart t)) ^ 2 / (segAmp A0 A1 s (xChart t)) ^ 2 / t ^ 2)) s := by
    have hsub : ball s (ε / 2) ⊆ ball s ε := Metric.ball_subset_ball (by linarith only [hε])
    have hs_in : s ∈ ball s ε := Metric.mem_ball_self hε
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun v t => (A1 (xChart t) - A0 (xChart t)) / segAmp A0 A1 v (xChart t) / t ^ 2)
      (F' := fun v t => -((A1 (xChart t) - A0 (xChart t)) ^ 2 / (segAmp A0 A1 v (xChart t)) ^ 2 / t ^ 2))
      (Metric.ball_mem_nhds s (by positivity : 0 < ε / 2)) ?_ ?_ ?_
      (bound := fun t => ((hi0 + hi1) * (2 / lo) ^ 2 * Cdiff) * (1 + t ^ 2)⁻¹) ?_
      (hinv_int.const_mul _) ?_).2
    · filter_upwards [Metric.ball_mem_nhds s (by positivity : 0 < ε / 2)] with v hv
      have hcontF : ContinuousOn
          (fun t : ℝ => (A1 (xChart t) - A0 (xChart t)) / segAmp A0 A1 v (xChart t) / t ^ 2) (Ioi 0) :=
        ((hcontA1.sub hcontA0).continuousOn.div (hcontSeg v).continuousOn
          (fun t _ => (lt_of_lt_of_le (by positivity) (hseg_lower v (hsub hv) _ (xiStar_le_xChart t))).ne')).div
          (continuous_id.pow 2).continuousOn (fun t ht => pow_ne_zero 2 (ne_of_gt ht))
      exact hcontF.aestronglyMeasurable measurableSet_Ioi
    · have hcontFs : ContinuousOn
          (fun t : ℝ => (A1 (xChart t) - A0 (xChart t)) / segAmp A0 A1 s (xChart t) / t ^ 2) (Ioi 0) :=
        ((hcontA1.sub hcontA0).continuousOn.div (hcontSeg s).continuousOn
          (fun t _ => (lt_of_lt_of_le (by positivity) (hseg_lower s hs_in _ (xiStar_le_xChart t))).ne')).div
          (continuous_id.pow 2).continuousOn (fun t ht => pow_ne_zero 2 (ne_of_gt ht))
      refine Integrable.mono' (hinv_int.const_mul (2 / lo * Cdiff))
        (hcontFs.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hseg_s : lo / 2 ≤ segAmp A0 A1 s (xChart t) := hseg_lower s hs_in _ (xiStar_le_xChart t)
      have hseg_pos : 0 < segAmp A0 A1 s (xChart t) := lt_of_lt_of_le (by positivity) hseg_s
      rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hseg_pos, abs_of_pos (sq_pos_of_pos ht)]
      have h1 : |A1 (xChart t) - A0 (xChart t)| / segAmp A0 A1 s (xChart t) / t ^ 2 =
          (segAmp A0 A1 s (xChart t))⁻¹ * (|A1 (xChart t) - A0 (xChart t)| / t ^ 2) := by ring
      rw [h1]
      have hinv_le : (segAmp A0 A1 s (xChart t))⁻¹ ≤ 2 / lo := by
        rw [show (2 : ℝ) / lo = (lo / 2)⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) hseg_s
      calc (segAmp A0 A1 s (xChart t))⁻¹ * (|A1 (xChart t) - A0 (xChart t)| / t ^ 2)
          ≤ (2 / lo) * (Cdiff / (1 + t ^ 2)) :=
            mul_le_mul hinv_le (hdiff_bd t ht) (by positivity) (by positivity)
        _ = 2 / lo * Cdiff * (1 + t ^ 2)⁻¹ := by ring
    · have hcontF'' : ContinuousOn
          (fun t : ℝ => -((A1 (xChart t) - A0 (xChart t)) ^ 2 / (segAmp A0 A1 s (xChart t)) ^ 2 / t ^ 2))
          (Ioi 0) :=
        ((((hcontA1.sub hcontA0).pow 2).continuousOn.div ((hcontSeg s).pow 2).continuousOn
          (fun t _ => pow_ne_zero 2
            (lt_of_lt_of_le (by positivity) (hseg_lower s hs_in _ (xiStar_le_xChart t))).ne')).div
          (continuous_id.pow 2).continuousOn (fun t ht => pow_ne_zero 2 (ne_of_gt ht))).neg
      exact hcontF''.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v hv
      have hseg_v : lo / 2 ≤ segAmp A0 A1 v (xChart t) := hseg_lower v (hsub hv) _ (xiStar_le_xChart t)
      have hseg_pos : 0 < segAmp A0 A1 v (xChart t) := lt_of_lt_of_le (by positivity) hseg_v
      have hdiff_x : |A1 (xChart t) - A0 (xChart t)| ≤ hi0 + hi1 := by
        have h0nn : 0 ≤ A0 (xChart t) := hlo0.le.trans (hl0 _ (xiStar_le_xChart t))
        have h1nn : 0 ≤ A1 (xChart t) := hlo1.le.trans (hl1 _ (xiStar_le_xChart t))
        rw [abs_le]
        exact ⟨by linarith only [h1nn, hu0 _ (xiStar_le_xChart t), hhi1],
          by linarith only [h0nn, hu1 _ (xiStar_le_xChart t), hhi0]⟩
      rw [Real.norm_eq_abs, abs_neg, abs_div, abs_div, abs_pow, abs_pow,
        abs_of_pos hseg_pos, abs_of_pos (sq_pos_of_pos ht)]
      have hinv_le : (segAmp A0 A1 v (xChart t))⁻¹ ≤ 2 / lo := by
        rw [show (2 : ℝ) / lo = (lo / 2)⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) hseg_v
      have hinv_sq : ((segAmp A0 A1 v (xChart t)) ^ 2)⁻¹ ≤ (2 / lo) ^ 2 := by
        rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hinv_le 2
      have hrew : |A1 (xChart t) - A0 (xChart t)| ^ 2 / segAmp A0 A1 v (xChart t) ^ 2 / t ^ 2 =
          |A1 (xChart t) - A0 (xChart t)| * ((segAmp A0 A1 v (xChart t)) ^ 2)⁻¹ *
            (|A1 (xChart t) - A0 (xChart t)| / t ^ 2) := by ring
      rw [hrew]
      calc |A1 (xChart t) - A0 (xChart t)| * ((segAmp A0 A1 v (xChart t)) ^ 2)⁻¹ *
              (|A1 (xChart t) - A0 (xChart t)| / t ^ 2)
          ≤ ((hi0 + hi1) * (2 / lo) ^ 2) * (Cdiff / (1 + t ^ 2)) :=
            mul_le_mul (mul_le_mul hdiff_x hinv_sq (by positivity) (by positivity))
              (hdiff_bd t ht) (by positivity) (by positivity)
        _ = (hi0 + hi1) * (2 / lo) ^ 2 * Cdiff * (1 + t ^ 2)⁻¹ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v hv
      have hseg_pos : 0 < segAmp A0 A1 v (xChart t) :=
        lt_of_lt_of_le (by positivity) (hseg_lower v (hsub hv) _ (xiStar_le_xChart t))
      have hd_seg : HasDerivAt (fun w => segAmp A0 A1 w (xChart t)) (A1 (xChart t) - A0 (xChart t)) v := by
        unfold segAmp
        have h1' : HasDerivAt (fun w : ℝ => (1 - w) * A0 (xChart t)) (-A0 (xChart t)) v := by
          simpa using ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).mul_const (A0 (xChart t))
        have h2' : HasDerivAt (fun w : ℝ => w * A1 (xChart t)) (A1 (xChart t)) v := by
          simpa using (hasDerivAt_id v).mul_const (A1 (xChart t))
        exact (h1'.add h2').congr_deriv (by ring)
      have hd_inv := hd_seg.inv hseg_pos.ne'
      have hd_mul := (hd_inv.const_mul (A1 (xChart t) - A0 (xChart t))).div_const (t ^ 2)
      refine hd_mul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
        dsimp only [Pi.inv_apply]; ring) |>.congr_deriv ?_
      ring
  refine ⟨hjSeg_deriv1 s (Metric.mem_ball_self (by positivity)), ?_⟩
  have h2 := hderiv2.const_mul (8 * alphaTip / π)
  rw [integral_neg] at h2
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [Metric.ball_mem_nhds s (by positivity : 0 < ε / 2)] with u hu
  exact (hjSeg_deriv1 u hu).deriv

/-- **`pmix:jets` (Proposition PM.13), `iteratedDeriv 2` form of the Hessian formula**. -/
theorem iteratedDeriv_two_jSeg (w : ℕ) {A0 A1 : ℝ → ℝ} (h0 : JetAmplitude A0) (h1 : JetAmplitude A1)
    (hn0 : A0 xiStar = 1) (hn1 : A1 xiStar = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    iteratedDeriv 2 (jSeg w A0 A1) s =
      -(8 * alphaTip / π) * ∫ t in Ioi (0 : ℝ),
        (A1 (xChart t) - A0 (xChart t)) ^ 2 / (segAmp A0 A1 s (xChart t)) ^ 2 / t ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (jSeg_hasDerivAt_second w h0 h1 hn0 hn1 hs).2.deriv

/-! ### 3. Complete `pmix:jets` (Proposition PM.13) statements -/

/-- **`pmix:jets` (Proposition PM.13 of `positive_mixtures.tex`), complete statement for any finite
signed Borel measure `λ = μp - μn` on `[0, S]` with a uniform positive floor on `[ξ_*, ∞)`**:
`A = signedMeasureAmp μp μn` satisfies `JetAmplitude A`, `j(w, A) = α_tip g₁(w, A)` with `ctu:g13A`,
and the full `ctu:common-functional` (defect identity, `HConj` class independence, minimum, equality
criterion, and full regularisation `ctu_common_regularisation`). -/
theorem pmix_jets_signedMeasure (w : ℕ) (hw : 1 ≤ w)
    {μp μn : Measure ℝ} [IsFiniteMeasure μp] [IsFiniteMeasure μn]
    {S : ℝ} (hS : 0 ≤ S) (hp : ∀ᵐ r ∂μp, r ∈ Icc 0 S) (hn : ∀ᵐ r ∂μn, r ∈ Icc 0 S)
    {lo : ℝ} (hlo : 0 < lo) (hfloor : ∀ x : ℝ, xiStar ≤ x → lo ≤ signedMeasureAmp μp μn x) :
    let A := signedMeasureAmp μp μn
    let hA := (jetAmplitude_signedMeasure hS hp hn hlo hfloor).1
    JetAmplitude A ∧
      g1OutWA w hw hA = 2 * (w : ℝ) - 3 - 2 / π + 8 * I1Amp A / π ∧
      g3OutWA w hw hA =
        (7 / 3) * (2 * (w : ℝ) - 3) - 10 / (9 * π) - 24 * I1Amp A / π - 128 * I3Amp A / (3 * π) ∧
      IsLeast {x : ℝ | ∃ (F : ℂ → ℂ) (c1 : ℝ), HAdm F c1 ∧ combJ (WslitWA w A) (KedgeW w) F = x}
        (jMinWA w hw hA) ∧
      (∀ {F : ℂ → ℂ} {c1 : ℝ}, HAdm F c1 →
        0 ≤ combJ (WslitWA w A) (KedgeW w) F - jMinWA w hw hA ∧
        combJ (WslitWA w A) (KedgeW w) F = jMinWA w hw hA +
          alphaC * ∫ y in Ioo (0 : ℝ) 1, defectInt (fun z => F z * GoutWA w A z) y) ∧
      (∀ (H : ℂ → ℂ) (h1 : ℝ),
        HConj H h1 ↔ ∃ F : ℂ → ℂ, HAdm F (h1 - g1OutWA w hw hA) ∧
          ∀ z ∈ closure halfDisc \ singPts, H z = GoutWA w A z * F z) ∧
      (∀ {F : ℂ → ℂ} {c1 : ℝ}, HAdm F c1 →
        (combJ (WslitWA w A) (KedgeW w) F = jMinWA w hw hA ↔
          ∀ y ∈ Ioo (0 : ℝ) 1,
            (edgeSum (fun z => F z * GoutWA w A z) y).im = 0 ∧
            0 ≤ (edgeSum (fun z => F z * GoutWA w A z) y).re ∧
            ‖F (Complex.I * (y : ℂ)) * GoutWA w A (Complex.I * (y : ℂ))‖ ≤
              (edgeSum (fun z => F z * GoutWA w A z) y).re)) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        (HAdm (fun z => mEps ε z * fStar (GoutWA w A) z) (-g1OutWA w hw hA - ε / 2) ∧
          jMinWA w hw hA ≤
            combJ (WslitWA w A) (KedgeW w) (fun z => mEps ε z * fStar (GoutWA w A) z) ∧
          combJ (WslitWA w A) (KedgeW w) (fun z => mEps ε z * fStar (GoutWA w A) z) ≤
            jMinWA w hw hA + 25 * alphaC * ε ^ 2) ∧
        (∃ (Fe : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ Fe (ball (1 : ℂ) ρ) ∧
          (∀ z ∈ ball (1 : ℂ) ρ, Fe z ≠ 0) ∧
          ∀ z ∈ closure halfDisc \ singPts, ‖z - 1‖ < ρ → mEps ε z * fStar (GoutWA w A) z = Fe z) ∧
        ∀ y : ℝ, y ∈ Ioo (0 : ℝ) 1 →
          ‖mEps ε (Complex.I * (y : ℂ)) * fStar (GoutWA w A) (Complex.I * (y : ℂ)) +
              KedgeW w y * (mEps ε (starRingEnd ℂ (wPt y)) * fStar (GoutWA w A) (starRingEnd ℂ (wPt y)))‖ =
            detEps ε y * ‖mEps ε (Complex.I * (y : ℂ)) * fStar (GoutWA w A) (Complex.I * (y : ℂ))‖ ∧
          1 < detEps ε y ∧ detEps ε y ≤ 1 + √2 ∧ 1 + √2 < Real.cosh (π / 2) ∧
          detEps ε y ≤ 1 + rEps ε y ∧ rEps ε y / 12 ≤ detEps ε y - 1 ∧
          (1 / 2 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)) ≤ rEps ε y ∧
            rEps ε y ≤ 8 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ))) ∧
          (1 / 24 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)) ≤ detEps ε y - 1 ∧
            detEps ε y - 1 ≤ 8 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)))) := by
  intro A hA
  obtain ⟨hdef, -, hcls, ⟨hmin, -, -, -, heq⟩, hreg⟩ := ctu_common_functional w hw hA
  exact ⟨hA, g1OutWA_eq hw hA, g3OutWA_eq hw hA, hmin, hdef, hcls, heq, hreg⟩

/-- **`pmix:jets` (Proposition PM.13), complete common-source statement** (upgrading `pmix_jets_common`
with the full `ctu:common-functional` scope: defect identity, `HConj` class independence, equality
criterion, and full regularisation `ctu_common_regularisation`). -/
theorem pmix_jets_common_full (C : CommonSource) (hw : 1 ≤ C.src.w) :
    let hA := (pmix_jets_hyp C).1
    JetAmplitude C.src.ampl ∧
      g1OutWA C.src.w hw hA = 2 * (C.src.w : ℝ) - 3 - 2 / π + 8 * I1Amp C.src.ampl / π ∧
      g3OutWA C.src.w hw hA =
        (7 / 3) * (2 * (C.src.w : ℝ) - 3) - 10 / (9 * π) -
          24 * I1Amp C.src.ampl / π - 128 * I3Amp C.src.ampl / (3 * π) ∧
      IsLeast
        {x : ℝ | ∃ (F : ℂ → ℂ) (c1 : ℝ),
          HAdm F c1 ∧ combJ (WslitWA C.src.w C.src.ampl) (KedgeW C.src.w) F = x}
        (jMinWA C.src.w hw hA) ∧
      (∀ {F : ℂ → ℂ} {c1 : ℝ}, HAdm F c1 →
        0 ≤ combJ (WslitWA C.src.w C.src.ampl) (KedgeW C.src.w) F - jMinWA C.src.w hw hA ∧
        combJ (WslitWA C.src.w C.src.ampl) (KedgeW C.src.w) F = jMinWA C.src.w hw hA +
          alphaC * ∫ y in Ioo (0 : ℝ) 1, defectInt (fun z => F z * GoutWA C.src.w C.src.ampl z) y) ∧
      (∀ (H : ℂ → ℂ) (h1 : ℝ),
        HConj H h1 ↔ ∃ F : ℂ → ℂ, HAdm F (h1 - g1OutWA C.src.w hw hA) ∧
          ∀ z ∈ closure halfDisc \ singPts, H z = GoutWA C.src.w C.src.ampl z * F z) ∧
      (∀ {F : ℂ → ℂ} {c1 : ℝ}, HAdm F c1 →
        (combJ (WslitWA C.src.w C.src.ampl) (KedgeW C.src.w) F = jMinWA C.src.w hw hA ↔
          ∀ y ∈ Ioo (0 : ℝ) 1,
            (edgeSum (fun z => F z * GoutWA C.src.w C.src.ampl z) y).im = 0 ∧
            0 ≤ (edgeSum (fun z => F z * GoutWA C.src.w C.src.ampl z) y).re ∧
            ‖F (Complex.I * (y : ℂ)) * GoutWA C.src.w C.src.ampl (Complex.I * (y : ℂ))‖ ≤
              (edgeSum (fun z => F z * GoutWA C.src.w C.src.ampl z) y).re)) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        (HAdm (fun z => mEps ε z * fStar (GoutWA C.src.w C.src.ampl) z)
            (-g1OutWA C.src.w hw hA - ε / 2) ∧
          jMinWA C.src.w hw hA ≤
            combJ (WslitWA C.src.w C.src.ampl) (KedgeW C.src.w)
              (fun z => mEps ε z * fStar (GoutWA C.src.w C.src.ampl) z) ∧
          combJ (WslitWA C.src.w C.src.ampl) (KedgeW C.src.w)
              (fun z => mEps ε z * fStar (GoutWA C.src.w C.src.ampl) z) ≤
            jMinWA C.src.w hw hA + 25 * alphaC * ε ^ 2) ∧
        (∃ (Fe : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ Fe (ball (1 : ℂ) ρ) ∧
          (∀ z ∈ ball (1 : ℂ) ρ, Fe z ≠ 0) ∧
          ∀ z ∈ closure halfDisc \ singPts, ‖z - 1‖ < ρ →
            mEps ε z * fStar (GoutWA C.src.w C.src.ampl) z = Fe z) ∧
        ∀ y : ℝ, y ∈ Ioo (0 : ℝ) 1 →
          ‖mEps ε (Complex.I * (y : ℂ)) * fStar (GoutWA C.src.w C.src.ampl) (Complex.I * (y : ℂ)) +
              KedgeW C.src.w y * (mEps ε (starRingEnd ℂ (wPt y)) *
                fStar (GoutWA C.src.w C.src.ampl) (starRingEnd ℂ (wPt y)))‖ =
            detEps ε y * ‖mEps ε (Complex.I * (y : ℂ)) *
              fStar (GoutWA C.src.w C.src.ampl) (Complex.I * (y : ℂ))‖ ∧
          1 < detEps ε y ∧ detEps ε y ≤ 1 + √2 ∧ 1 + √2 < Real.cosh (π / 2) ∧
          detEps ε y ≤ 1 + rEps ε y ∧ rEps ε y / 12 ≤ detEps ε y - 1 ∧
          (1 / 2 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)) ≤ rEps ε y ∧
            rEps ε y ≤ 8 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ))) ∧
          (1 / 24 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)) ≤ detEps ε y - 1 ∧
            detEps ε y - 1 ≤ 8 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)))) := by
  intro hA
  obtain ⟨hdef, -, hcls, ⟨hmin, -, -, -, heq⟩, hreg⟩ := ctu_common_functional C.src.w hw hA
  exact ⟨hA, g1OutWA_eq hw hA, g3OutWA_eq hw hA, hmin, hdef, hcls, heq, hreg⟩

end FormalResearch.ModularBootstrap.Mixtures

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.jetAmplitude_signedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.jetAmplitude_signedMeasure

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.jSeg_hasDerivAt_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.jSeg_hasDerivAt_second

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.iteratedDeriv_two_jSeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.iteratedDeriv_two_jSeg

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_jets_signedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.pmix_jets_signedMeasure

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_jets_common_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.pmix_jets_common_full
