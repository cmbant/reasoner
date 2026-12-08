module

public import FormalResearch.ModularBootstrap.Crossing.SumRule
public import FormalResearch.ModularBootstrap.FixedWeight.DualMajorant
public import FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure
public import FormalResearch.ModularBootstrap.Mixtures.KernelProd

/-!
# Shift sources: a finite signed Borel measure of shifts (`pmix:rebase`, `pmix:weight`, `pmix:crossing`)

Setting of `positive_mixtures.tex`, Section `pmix:s-weight` (PM-0), and of the common source class
`(H_{w,λ})` of `dual_spectrum.tex` (`ds:source-floor`), for a finite signed Borel measure `λ` of shifts.

* `ShiftSource`: weight `w ≥ 1`, a bound `S ≥ 0`, and the Jordan pair `λ = μp - μn` of finite Borel measures on `ℝ`
  carried by `[0, S]` (the form of `FiveTerm.CtuWeightMeasure`).  Its Cardy weight is
  `V_a(t) = ∫ K^{(w)}_{a - r}(t) dλ(r)` (`ShiftSource.cardyV`), the amplitude is `A(b) = ∫ e^{-4π r b} dλ(r)`,
  the source is `v_a(β) = ∫ e^{2π (a - r) β} dλ(r)`.
* `ShiftSource.ofAtoms`: the atomic source `λ = ∑_j coef_j δ_{shift_j}` (`atomPos`, `atomNeg`), with the bridge
  lemmas `ofAtoms_cardyV`, `ofAtoms_ampl`, `ofAtoms_srcFun`, ... to the finite sums.
* The fixed-weight setting `FixedWeightProblem` is the special case with atoms = subsets of the null shifts
  and coefficients `(-1)^{|s|}` (`ShiftSource.ofProblem`, with `ofProblem_cardyV : cardyV = cardyV`); the test class
  `TestClass`, `g_vac`, feasibility and the thresholds `T_V`, `T_weak`, `T_P` are re-defined for a source and
  agree with the old ones on `ofProblem`.
* `MixtureData` is the paper's `(H_{w,mix})`: components `(d_i, r_i, Q_i)`; `toSource` flattens it, and the
  flattened Cardy weight is `V_mix = ∑_i d_i V_{Q_i}(a - r_i, ·)` (`MixtureData.toSource_cardyV`).
* `MixtureData.rebase` is `pmix:rebase` (a): the rebased data have the same Cardy weight at `a - r_min`, hence
  the same test class, `g_vac`, feasibility and thresholds (`rebase_cardyV`, `rebase_testClass_iff`,
  `rebase_T_V`, ...), and the same source function (`rebase_srcFun`).

A general Borel `λ` (continuum of shifts) is covered: every statement of the common-source lane holds for it.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real FourierTransform ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure

/-! ### Section 1: the source -/

/-- A finite signed Borel measure of shifts at integer weight `w ≥ 1`: `λ = μp - μn`, both finite and carried by
`[0, S]`. -/
structure ShiftSource where
  w : ℕ
  hw : 1 ≤ w
  S : ℝ
  hS : 0 ≤ S
  μp : Measure ℝ
  μn : Measure ℝ
  [fp : IsFiniteMeasure μp]
  [fn : IsFiniteMeasure μn]
  supp : Supp S μp μn

attribute [instance] ShiftSource.fp ShiftSource.fn

namespace ShiftSource

variable (src : ShiftSource)

/-- Cardy weight `V(t) = ∫ K^{(w)}_{a - r}(t) dλ(r)`. -/
noncomputable def cardyV (a t : ℝ) : ℝ :=
  cardyVS src.w src.μp src.μn a t

/-- Cardy density `ρ(t) = 2π V(t)`. -/
noncomputable def cardyDensity (a t : ℝ) : ℝ := 2 * π * src.cardyV a t

/-- `V(t) / t^{w-1}`, extended smoothly to `t ∈ ℝ`. -/
noncomputable def cardyVReduced (a t : ℝ) : ℝ :=
  sInt src.μp src.μn fun r => kernelKReduced src.w (a - r) t

/-- Cartesian Cardy density of the source (normalisation of `FixedWeightProblem.rhoDensity`). -/
noncomputable def rhoDensity (a t : ℝ) : ℝ :=
  ((src.w - 1).factorial : ℝ) / (2 * π) ^ src.w * (2 * π * src.cardyVReduced a t)

/-- Total variation `‖λ‖_TV = μp(ℝ) + μn(ℝ)`. -/
noncomputable def tv : ℝ := src.μp.real univ + src.μn.real univ

/-- All shifts are at most the charge `a` (`a ≥ S_λ`). -/
def ShiftLE (a : ℝ) : Prop := src.S ≤ a

/-- The source function `v_a(β) = ∫ e^{2π (a - r) β} dλ(r)` (`v_n` of `pmix:vn`). -/
noncomputable def srcFun (a β : ℝ) : ℝ :=
  sInt src.μp src.μn fun r => Real.exp (2 * π * (a - r) * β)

/-- The amplitude `A(x) = ∫ e^{-4π r x} dλ(r)` on the real line. -/
noncomputable def ampl (x : ℝ) : ℝ :=
  ampA src.μp src.μn x

/-- The amplitude `A(b)` on `ℂ` (an entire function). -/
noncomputable def amplC (b : ℂ) : ℂ :=
  ampAC src.μp src.μn b

/-- The point mass `λ({0})` of the shift measure at zero. -/
noncomputable def zeroMass : ℝ := src.μp.real {0} - src.μn.real {0}

lemma integrable_p {f : ℝ → ℝ} (hf : Continuous f) : Integrable f src.μp :=
  integrable_of_cont src.supp.p hf

lemma integrable_n {f : ℝ → ℝ} (hf : Continuous f) : Integrable f src.μn :=
  integrable_of_cont src.supp.n hf

lemma abs_sInt_le_tv {f : ℝ → ℝ} {M : ℝ} (hbd : ∀ r ∈ Icc 0 src.S, |f r| ≤ M) :
    |sInt src.μp src.μn f| ≤ M * src.tv :=
  abs_sInt_le src.supp hbd

lemma cardyV_eq_pow_mul_reduced (a t : ℝ) :
    src.cardyV a t = t ^ (src.w - 1) * src.cardyVReduced a t := by
  unfold cardyV cardyVReduced cardyVS sInt
  have hfun : (fun r => kernelK src.w (a - r) t) =
      fun r => t ^ (src.w - 1) * kernelKReduced src.w (a - r) t := by
    ext r; exact kernelK_eq_pow_mul_reduced src.w (a - r) t
  rw [hfun, integral_const_mul, integral_const_mul]
  ring

private lemma continuous_integral_kernelKReduced (a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 src.S) :
    Continuous fun t : ℝ => ∫ r, kernelKReduced src.w (a - r) t ∂μ := by
  refine continuous_iff_continuousAt.mpr fun t₀ => ?_
  let K : Set (ℝ × ℝ) := Icc (a - src.S) a ×ˢ Icc (t₀ - 1) (t₀ + 1)
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn
    (Duality.continuous_kernelKReduced_prod src.w).continuousOn
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const B) ?_
  · refine Eventually.of_forall fun t => ?_
    exact ((Duality.continuous_kernelKReduced_prod src.w).comp
      ((continuous_const.sub continuous_id).prodMk continuous_const)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by linarith only : t₀ - 1 < t₀)
      (by linarith only : t₀ < t₀ + 1)] with t ht
    filter_upwards [hsupp] with r hr
    exact hB (a - r, t) ⟨⟨by linarith only [hr.2], by linarith only [hr.1]⟩, ht⟩
  · filter_upwards [hsupp] with r _
    exact ((Duality.continuous_kernelKReduced_prod src.w).comp
      (continuous_const.prodMk continuous_id)).continuousAt

lemma continuous_cardyVReduced (a : ℝ) : Continuous (src.cardyVReduced a) := by
  unfold cardyVReduced sInt
  exact (src.continuous_integral_kernelKReduced a src.μp src.supp.p).sub
    (src.continuous_integral_kernelKReduced a src.μn src.supp.n)

lemma continuous_cardyV (a : ℝ) : Continuous (src.cardyV a) := by
  have heq : src.cardyV a = fun t => t ^ (src.w - 1) * src.cardyVReduced a t :=
    funext (src.cardyV_eq_pow_mul_reduced a)
  rw [heq]
  exact (continuous_id.pow _).mul (src.continuous_cardyVReduced a)

lemma continuous_rhoDensity (a : ℝ) : Continuous (src.rhoDensity a) := by
  unfold rhoDensity
  exact continuous_const.mul (continuous_const.mul (src.continuous_cardyVReduced a))

lemma tv_nonneg : 0 ≤ src.tv := by
  unfold tv; positivity

lemma amplC_entire : Differentiable ℂ src.amplC := by
  intro b
  have h := hasDerivAt_sIntC_exp src.supp 0 b
  simp only [pow_zero, one_mul] at h
  exact h.differentiableAt

lemma amplC_ofReal (x : ℝ) : src.amplC (x : ℂ) = (src.ampl x : ℂ) := by
  unfold amplC ampAC sIntC ampl ampA sInt
  have hfun : (fun r : ℝ => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * (x : ℂ)))) =
      fun r : ℝ => Complex.ofRealCLM (Real.exp (-4 * π * r * x)) := by
    ext r
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_exp]
    congr 1; push_cast; ring
  simp only [hfun, Complex.ofReal_sub]
  rw [Complex.ofRealCLM.integral_comp_comm (src.integrable_p (by fun_prop)),
    Complex.ofRealCLM.integral_comp_comm (src.integrable_n (by fun_prop))]
  simp only [Complex.ofRealCLM_apply]

lemma ampl_eq_re_amplC (x : ℝ) : src.ampl x = (src.amplC (x : ℂ)).re := by
  rw [src.amplC_ofReal, Complex.ofReal_re]

/-- `A` is real-analytic at every `x : ℝ` (in fact the restriction of an entire function). -/
lemma analyticAt_ampl (x : ℝ) : AnalyticAt ℝ src.ampl x := by
  have hC : AnalyticAt ℝ src.amplC (x : ℂ) :=
    (src.amplC_entire.differentiableOn.analyticAt (s := univ) univ_mem).restrictScalars
  have hcomp1 : AnalyticAt ℝ (fun t : ℝ => src.amplC (t : ℂ)) x :=
    AnalyticAt.comp (g := src.amplC) (f := fun t : ℝ => (t : ℂ)) hC (Complex.ofRealCLM.analyticAt x)
  have hcomp2 : AnalyticAt ℝ (fun t : ℝ => (src.amplC (t : ℂ)).re) x :=
    AnalyticAt.comp (g := fun z : ℂ => z.re) (f := fun t : ℝ => src.amplC (t : ℂ))
      (Complex.reCLM.analyticAt _) hcomp1
  have heq : (fun t : ℝ => (src.amplC (t : ℂ)).re) = src.ampl :=
    funext fun t => (src.ampl_eq_re_amplC t).symm
  rwa [heq] at hcomp2

lemma abs_ampl_le {x : ℝ} (hx : 0 ≤ x) : |src.ampl x| ≤ src.tv := by
  have h := abs_sInt_le_tv src (f := fun r => Real.exp (-4 * π * r * x)) (M := 1) fun r hr => by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hrx : 0 ≤ r * x := mul_nonneg hr.1 hx
    nlinarith only [Real.pi_pos, hrx]
  rwa [one_mul] at h

lemma ampl_le_tv {x : ℝ} (hx : 0 ≤ x) : src.ampl x ≤ src.tv :=
  (le_abs_self _).trans (src.abs_ampl_le hx)

/-- Derivative bound `|A'(x)| ≤ 4π S ‖λ‖_TV` on `x ≥ 0`. -/
lemma abs_deriv_ampl_le {x : ℝ} (hx : 0 ≤ x) :
    |deriv src.ampl x| ≤ 4 * π * src.S * src.tv := by
  unfold ampl
  rw [congrFun (deriv_ampA src.supp) x]
  have h := abs_sInt_le_tv src
    (f := fun r => (-4 * π * r) * Real.exp (-4 * π * r * x))
    (M := 4 * π * src.S) fun r hr => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-4 * π * r * x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hrx : 0 ≤ r * x := mul_nonneg hr.1 hx
        nlinarith only [Real.pi_pos, hrx]
      have habs : |-4 * π * r| ≤ 4 * π * src.S := by
        rw [show -4 * π * r = -(4 * π * r) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg (by positivity [Real.pi_pos]) hr.1)]
        exact mul_le_mul_of_nonneg_left hr.2 (by positivity [Real.pi_pos])
      calc |-4 * π * r| * Real.exp (-4 * π * r * x)
          ≤ (4 * π * src.S) * 1 :=
            mul_le_mul habs hexp (Real.exp_pos _).le (by positivity [Real.pi_pos, src.hS])
        _ = 4 * π * src.S := mul_one _
  exact h

/-- Lipschitz bound `|A(x) - A(y)| ≤ 4π S ‖λ‖_TV |x - y|` for `x, y ≥ 0`. -/
lemma abs_ampl_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |src.ampl x - src.ampl y| ≤ 4 * π * src.S * src.tv * |x - y| := by
  have hdiff : Differentiable ℝ src.ampl := fun t => (src.analyticAt_ampl t).differentiableAt
  have hconv : Convex ℝ (Ici (0 : ℝ)) := convex_Ici 0
  have hbd : ∀ t ∈ Ici (0 : ℝ), ‖deriv src.ampl t‖ ≤ 4 * π * src.S * src.tv := fun t ht => by
    rw [Real.norm_eq_abs]; exact src.abs_deriv_ampl_le ht
  simpa only [Real.norm_eq_abs] using
    hconv.norm_image_sub_le_of_norm_deriv_le (fun t _ => hdiff t) hbd hy hx

/-- **Upper bound by the Bessel kernel**: `|V_a(t)| ≤ ‖λ‖_TV K_a(t)` when `a ≥ S_λ`, `t ≥ 0`. -/
lemma abs_cardyV_le {a : ℝ} (ha : src.ShiftLE a) {t : ℝ} (ht : 0 ≤ t) :
    |src.cardyV a t| ≤ src.tv * kernelK src.w a t := by
  rw [mul_comm]
  refine abs_sInt_le_tv src (f := fun r => kernelK src.w (a - r) t) fun r hr => ?_
  have h0 : 0 ≤ a - r := by linarith only [hr.2, (show src.S ≤ a from ha)]
  rw [abs_of_nonneg (kernelK_nonneg h0 ht)]
  exact kernelK_mono_alpha h0 (by linarith only [hr.1]) ht

lemma cardyV_le {a : ℝ} (ha : src.ShiftLE a) {t : ℝ} (ht : 0 ≤ t) :
    src.cardyV a t ≤ src.tv * kernelK src.w a t :=
  (le_abs_self _).trans (src.abs_cardyV_le ha ht)

/-- `|v_a(β)| ≤ ‖λ‖_TV e^{2π a β}` for `β ≥ 0`. -/
lemma abs_srcFun_le (a : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    |src.srcFun a β| ≤ src.tv * Real.exp (2 * π * a * β) := by
  have h := abs_sInt_le_tv src (f := fun r => Real.exp (2 * π * (a - r) * β))
    (M := Real.exp (2 * π * a * β)) fun r hr => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ r * β := mul_nonneg hr.1 hβ
      nlinarith only [Real.pi_pos, this]
  rw [mul_comm src.tv]; exact h

lemma srcFun_le (a : ℝ) {β : ℝ} (hβ : 0 ≤ β) : src.srcFun a β ≤ src.tv * Real.exp (2 * π * a * β) :=
  (le_abs_self _).trans (src.abs_srcFun_le a hβ)

/-- `v_a(β) = e^{2π a β} A(β/2)`. -/
lemma srcFun_eq_exp_mul_ampl (a β : ℝ) :
    src.srcFun a β = Real.exp (2 * π * a * β) * src.ampl (β / 2) := by
  unfold srcFun ampl ampA sInt
  have hfun : ∀ r : ℝ, Real.exp (2 * π * (a - r) * β) =
      Real.exp (2 * π * a * β) * Real.exp (-4 * π * r * (β / 2)) := fun r => by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hfun, integral_const_mul]
  ring

/-- `srcFun a (2x) = e^{4π a x} A(x)`. -/
lemma srcFun_two_mul (a x : ℝ) : src.srcFun a (2 * x) = Real.exp (4 * π * a * x) * src.ampl x := by
  rw [src.srcFun_eq_exp_mul_ampl a (2 * x)]
  have h1 : 2 * π * a * (2 * x) = 4 * π * a * x := by ring
  have h2 : 2 * x / 2 = x := by ring
  rw [h1, h2]

/-- The source function `src.srcFun a` is real-analytic (in fact entire). -/
lemma analyticAt_srcFun (a β : ℝ) : AnalyticAt ℝ (src.srcFun a) β := by
  have h : src.srcFun a = fun β => Real.exp (2 * π * a * β) * src.ampl (β / 2) :=
    funext (src.srcFun_eq_exp_mul_ampl a)
  rw [h]
  have h2 : AnalyticAt ℝ (fun β : ℝ => β / 2) β := analyticAt_id.div_const
  exact (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)).mul
    (AnalyticAt.comp (g := src.ampl) (f := fun β : ℝ => β / 2) (src.analyticAt_ampl (β / 2)) h2)

private lemma abs_kernelK_le (w : ℕ) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |kernelK w α t| ≤ kernelK w |α| t := by
  unfold kernelK
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * π * t) ^ (w - 1))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_tsum_le_tsum_norm (summable_kernelKTerm w α t).norm).trans ?_
  refine (summable_kernelKTerm w α t).norm.tsum_le_tsum (fun k => ?_) (summable_kernelKTerm w |α| t)
  unfold kernelKTerm
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : 0 < (k.factorial : ℝ) * ((k + w - 1).factorial : ℝ))]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ k) (by positivity)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_pos (by positivity : 0 < π ^ 2), abs_of_nonneg ht]


private lemma laplace_swap (a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 src.S) {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t => (∫ r, kernelK src.w (a - r) t ∂μ) * Real.exp (-2 * π * β * t)) (Ioi 0) ∧
    2 * π * ∫ t in Ioi (0 : ℝ), (∫ r, kernelK src.w (a - r) t ∂μ) * Real.exp (-2 * π * β * t) =
      β ^ (-(src.w : ℝ)) * ∫ r, Real.exp (2 * π * (a - r) * β⁻¹) ∂μ := by
  let f : ℝ → ℝ → ℝ := fun t r => kernelK src.w (a - r) t * Real.exp (-2 * π * β * t)
  have hK_int : IntegrableOn (fun t => kernelK src.w (|a| + src.S) t * Real.exp (-2 * π * β * t)) (Ioi 0) :=
    (kernelK_laplace src.hw (|a| + src.S) hβ).1
  have hdom : Integrable (fun p : ℝ × ℝ =>
      (kernelK src.w (|a| + src.S) p.1 * Real.exp (-2 * π * β * p.1)) * (1 : ℝ))
      ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
    hK_int.mul_prod (integrable_const (1 : ℝ))
  have hf_cont : Continuous (Function.uncurry f) := by
    have heq : Function.uncurry f = fun p : ℝ × ℝ =>
        kernelK src.w (a - p.2) p.1 * Real.exp (-2 * π * β * p.1) := rfl
    rw [heq]
    exact ((Duality.continuous_kernelK_prod src.w).comp
      ((continuous_const.sub continuous_snd).prodMk continuous_fst)).mul (by fun_prop)
  have hf_int : Integrable (Function.uncurry f) ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    refine hdom.mono' hf_cont.aestronglyMeasurable ?_
    have hae1 : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod μ), p.1 ∈ Ioi (0 : ℝ) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).2
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht =>
          Eventually.of_forall fun _ => ht)
    have hae2 : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod μ), p.2 ∈ Icc 0 src.S :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).2
        (Eventually.of_forall fun _ => hsupp)
    filter_upwards [hae1, hae2] with p ht hr
    have hle : |a - p.2| ≤ |a| + src.S := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg hr.1]; exact hr.2
    rw [Real.norm_eq_abs]
    change |kernelK src.w (a - p.2) p.1 * Real.exp (-2 * π * β * p.1)| ≤ _
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
    exact mul_le_mul_of_nonneg_right
      ((abs_kernelK_le src.w _ (le_of_lt ht)).trans
        (kernelK_mono_alpha (abs_nonneg _) hle (le_of_lt ht))) (Real.exp_pos _).le
  have hpull : (fun t => (∫ r, kernelK src.w (a - r) t ∂μ) * Real.exp (-2 * π * β * t)) =
      fun t => ∫ r, f t r ∂μ := by
    ext t; exact (integral_mul_const _ _).symm
  refine ⟨?_, ?_⟩
  · rw [hpull]; exact hf_int.integral_prod_left
  · rw [hpull, MeasureTheory.integral_integral_swap hf_int, ← integral_const_mul]
    have hinner : ∀ r, 2 * π * ∫ t in Ioi (0 : ℝ), f t r =
        β ^ (-(src.w : ℝ)) * Real.exp (2 * π * (a - r) * β⁻¹) := fun r => by
      have hlap := (kernelK_laplace src.hw (a - r) hβ).2
      change 2 * π * ∫ t in Ioi (0 : ℝ), kernelK src.w (a - r) t * Real.exp (-2 * π * β * t) = _
      rw [hlap, div_eq_mul_inv]
    simp_rw [hinner]
    rw [integral_const_mul]

/-- **Laplace identity** (`pmix:weight` (a)): `2π ∫₀^∞ V e^{-2πβt} dt = β^{-w} v_a(1/β)`. -/
theorem cardyV_laplace (a : ℝ) {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t => src.cardyV a t * Real.exp (-2 * π * β * t)) (Ioi 0) ∧
      2 * π * ∫ t in Ioi 0, src.cardyV a t * Real.exp (-2 * π * β * t) =
        β ^ (-(src.w : ℝ)) * src.srcFun a β⁻¹ := by
  obtain ⟨hp_int, hp_eq⟩ := src.laplace_swap a src.μp src.supp.p hβ
  obtain ⟨hn_int, hn_eq⟩ := src.laplace_swap a src.μn src.supp.n hβ
  have hsub : (fun t => src.cardyV a t * Real.exp (-2 * π * β * t)) =
      fun t => (∫ r, kernelK src.w (a - r) t ∂src.μp) * Real.exp (-2 * π * β * t) -
        (∫ r, kernelK src.w (a - r) t ∂src.μn) * Real.exp (-2 * π * β * t) := by
    ext t; unfold cardyV cardyVS sInt; ring
  refine ⟨by rw [hsub]; exact hp_int.sub hn_int, ?_⟩
  rw [hsub, integral_sub hp_int hn_int, mul_sub, hp_eq, hn_eq]
  unfold srcFun sInt
  ring

/-- `A(x) → λ({0})` as `x → ∞`. -/
private lemma tendsto_int_exp_atTop {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 src.S) :
    Tendsto (fun x : ℝ => ∫ r, Real.exp (-4 * π * r * x) ∂μ) atTop (𝓝 (μ.real {0})) := by
  let f : ℝ → ℝ := ({0} : Set ℝ).indicator fun _ => (1 : ℝ)
  have hint_eq : ∫ r, f r ∂μ = μ.real {0} := by
    simp only [f, integral_indicator_const (1 : ℝ) (measurableSet_singleton (0 : ℝ)), smul_eq_mul,
      mul_one]
  rw [← hint_eq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
    (integrable_const (1 : ℝ)) ?_
  · exact Eventually.of_forall fun x =>
      (by fun_prop : Continuous fun r : ℝ => Real.exp (-4 * π * r * x)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    filter_upwards [hsupp] with r hr
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hrx : 0 ≤ r * x := mul_nonneg hr.1 hx
    nlinarith only [Real.pi_pos, hrx]
  · filter_upwards [hsupp] with r hr
    by_cases h0 : r = 0
    · subst h0
      simp only [f, Set.mem_singleton_iff, Set.indicator_of_mem, mul_zero, zero_mul, Real.exp_zero]
      exact tendsto_const_nhds
    · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm h0)
      simp only [f, Set.mem_singleton_iff, h0, not_false_eq_true, Set.indicator_of_notMem]
      have hneg : -4 * π * r < 0 := by
        have h1 := mul_pos Real.pi_pos hr_pos
        linarith only [h1]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)

theorem tendsto_ampl_atTop : Tendsto src.ampl atTop (𝓝 src.zeroMass) :=
  (src.tendsto_int_exp_atTop src.supp.p).sub (src.tendsto_int_exp_atTop src.supp.n)

end ShiftSource

/-! ### Atomic sources: `λ = ∑_j coef_j δ_{shift_j}` -/

section Atoms

variable {ι : Type} [Fintype ι] (coef shift : ι → ℝ)

/-- Positive atomic part `λ⁺ = ∑_j (coef_j)⁺ δ_{shift_j}`. -/
noncomputable def atomPos : Measure ℝ :=
  Measure.sum fun j => ENNReal.ofReal (max (coef j) 0) • Measure.dirac (shift j)

/-- Negative atomic part `λ⁻ = ∑_j (coef_j)⁻ δ_{shift_j}`. -/
noncomputable def atomNeg : Measure ℝ :=
  Measure.sum fun j => ENNReal.ofReal (max (-coef j) 0) • Measure.dirac (shift j)

instance atomPos_isFiniteMeasure : IsFiniteMeasure (atomPos coef shift) := by
  constructor
  unfold atomPos
  rw [Measure.sum_apply_of_countable, tsum_fintype]
  refine ENNReal.sum_lt_top.2 fun j _ => ?_
  simp

instance atomNeg_isFiniteMeasure : IsFiniteMeasure (atomNeg coef shift) := by
  constructor
  unfold atomNeg
  rw [Measure.sum_apply_of_countable, tsum_fintype]
  refine ENNReal.sum_lt_top.2 fun j _ => ?_
  simp

variable {coef shift}

/-- The atoms lie in `[0, S]`: `λ⁺` vanishes off `[0, S]`. -/
lemma atomPos_compl {S : ℝ} (hshift : ∀ j, 0 ≤ shift j ∧ shift j ≤ S) :
    atomPos coef shift (Icc 0 S)ᶜ = 0 := by
  unfold atomPos
  rw [Measure.sum_apply_of_countable, tsum_fintype]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hmem : shift j ∈ Icc 0 S := hshift j
  rw [smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem), smul_zero]

/-- The negative atomic part also vanishes off `[0, S]`. -/
lemma atomNeg_compl {S : ℝ} (hshift : ∀ j, 0 ≤ shift j ∧ shift j ≤ S) :
    atomNeg coef shift (Icc 0 S)ᶜ = 0 := by
  unfold atomNeg
  rw [Measure.sum_apply_of_countable, tsum_fintype]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hmem : shift j ∈ Icc 0 S := hshift j
  rw [smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem), smul_zero]

variable (coef shift)

lemma integral_atomPos (f : ℝ → ℝ) :
    ∫ r, f r ∂atomPos coef shift = ∑ j, max (coef j) 0 * f (shift j) := by
  unfold atomPos
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]

lemma integral_atomNeg (f : ℝ → ℝ) :
    ∫ r, f r ∂atomNeg coef shift = ∑ j, max (-coef j) 0 * f (shift j) := by
  unfold atomNeg
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]

/-- **Signed integral of the atoms**: `∫ f dλ⁺ - ∫ f dλ⁻ = ∑_j coef_j f(shift_j)` for every `f`. -/
lemma sInt_atoms (f : ℝ → ℝ) :
    sInt (atomPos coef shift) (atomNeg coef shift) f = ∑ j, coef j * f (shift j) := by
  unfold sInt
  rw [integral_atomPos, integral_atomNeg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]

lemma sIntC_atoms (f : ℝ → ℂ) :
    sIntC (atomPos coef shift) (atomNeg coef shift) f = ∑ j, (coef j : ℂ) * f (shift j) := by
  unfold sIntC
  have hp : ∀ g : ℝ → ℂ, ∫ r, g r ∂atomPos coef shift = ∑ j, (max (coef j) 0 : ℝ) • g (shift j) := by
    intro g
    unfold atomPos
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_ofReal (le_max_right _ _)]
  have hn : ∀ g : ℝ → ℂ, ∫ r, g r ∂atomNeg coef shift = ∑ j, (max (-coef j) 0 : ℝ) • g (shift j) := by
    intro g
    unfold atomNeg
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_ofReal (le_max_right _ _)]
  rw [hp, hn, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.real_smul, Complex.real_smul, ← sub_mul, ← Complex.ofReal_sub,
    max_zero_sub_max_neg_zero_eq_self]

end Atoms

/-- The atomic source `λ = ∑_j coef_j δ_{shift_j}` at weight `w ≥ 1`, with `0 ≤ shift_j ≤ S`. -/
noncomputable def ShiftSource.ofAtoms (w : ℕ) (hw : 1 ≤ w) {ι : Type} [Fintype ι] (coef shift : ι → ℝ)
    (S : ℝ) (hS : 0 ≤ S) (hshift : ∀ j, 0 ≤ shift j ∧ shift j ≤ S) : ShiftSource where
  w := w
  hw := hw
  S := S
  hS := hS
  μp := atomPos coef shift
  μn := atomNeg coef shift
  supp :=
    ⟨measure_eq_zero_iff_ae_notMem.1 (atomPos_compl hshift) |>.mono fun r hr => Set.notMem_compl_iff.1 hr,
      measure_eq_zero_iff_ae_notMem.1 (atomNeg_compl hshift) |>.mono fun r hr => Set.notMem_compl_iff.1 hr⟩

section OfAtoms

variable {w : ℕ} {hw : 1 ≤ w} {ι : Type} [Fintype ι] {coef shift : ι → ℝ} {S : ℝ} {hS : 0 ≤ S}
  {hshift : ∀ j, 0 ≤ shift j ∧ shift j ≤ S}

@[simp] lemma ofAtoms_w : (ShiftSource.ofAtoms w hw coef shift S hS hshift).w = w := rfl

@[simp] lemma ofAtoms_S : (ShiftSource.ofAtoms w hw coef shift S hS hshift).S = S := rfl

lemma ofAtoms_cardyV (a t : ℝ) :
    (ShiftSource.ofAtoms w hw coef shift S hS hshift).cardyV a t =
      ∑ j, coef j * kernelK w (a - shift j) t :=
  sInt_atoms coef shift fun r => kernelK w (a - r) t

lemma ofAtoms_cardyVReduced (a t : ℝ) :
    (ShiftSource.ofAtoms w hw coef shift S hS hshift).cardyVReduced a t =
      ∑ j, coef j * kernelKReduced w (a - shift j) t :=
  sInt_atoms coef shift fun r => kernelKReduced w (a - r) t

lemma ofAtoms_ampl (x : ℝ) :
    (ShiftSource.ofAtoms w hw coef shift S hS hshift).ampl x =
      ∑ j, coef j * Real.exp (-4 * π * shift j * x) :=
  sInt_atoms coef shift fun r => Real.exp (-4 * π * r * x)

lemma ofAtoms_amplC (b : ℂ) :
    (ShiftSource.ofAtoms w hw coef shift S hS hshift).amplC b =
      ∑ j, (coef j : ℂ) * Complex.exp (-4 * (π : ℂ) * (shift j : ℂ) * b) := by
  refine (sIntC_atoms coef shift fun r => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  congr 2; ring

lemma ofAtoms_srcFun (a β : ℝ) :
    (ShiftSource.ofAtoms w hw coef shift S hS hshift).srcFun a β =
      ∑ j, coef j * Real.exp (2 * π * (a - shift j) * β) :=
  sInt_atoms coef shift fun r => Real.exp (2 * π * (a - r) * β)

lemma ofAtoms_tv :
    (ShiftSource.ofAtoms w hw coef shift S hS hshift).tv = ∑ j, |coef j| := by
  unfold ShiftSource.tv
  have h1 : ∀ μ : Measure ℝ, [IsFiniteMeasure μ] → ∫ _r, (1 : ℝ) ∂μ = μ.real univ := fun μ _ => by
    simp [integral_const]
  show (atomPos coef shift).real univ + (atomNeg coef shift).real univ = _
  rw [← h1, ← h1, integral_atomPos, integral_atomNeg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_one, mul_one]
  rcases le_total 0 (coef j) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring

lemma ofAtoms_zeroMass :
    (ShiftSource.ofAtoms w hw coef shift S hS hshift).zeroMass =
      ∑ j ∈ Finset.univ.filter fun j => shift j = 0, coef j := by
  unfold ShiftSource.zeroMass
  let ind : ℝ → ℝ := ({0} : Set ℝ).indicator fun _ => (1 : ℝ)
  have h1 : ∀ μ : Measure ℝ, ∫ r, ind r ∂μ = μ.real {0} := fun μ => by
    simp only [ind, integral_indicator_const (1 : ℝ) (measurableSet_singleton (0 : ℝ)),
      smul_eq_mul, mul_one]
  show (atomPos coef shift).real {0} - (atomNeg coef shift).real {0} = _
  rw [← h1, ← h1]
  have := sInt_atoms coef shift ind
  unfold sInt at this
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : shift j = 0 <;> simp [ind, hj]

end OfAtoms

/-! ### Section 2: test class, vacuum pairing, feasibility and thresholds -/

/-- The Hankel-odd test class `\overline{\mathcal A}_{w, src}` at vacuum shift `a`. -/
structure TestClass (src : ShiftSource) (a : ℝ) (g : ℝ → ℝ) : Prop where
  cont : ContinuousOn g (Ici 0)
  int_lift : Integrable (radialLift src.w g)
  fourier_odd : 𝓕 (radialLift src.w g) = -(radialLift src.w g)
  int_cardy : IntegrableOn (fun t => |g t| * src.cardyV a t) (Ioi 0)

namespace ShiftSource

variable (src : ShiftSource)

/-- Cardy norm `M[g] = ∫₀^∞ |g| V dt`. -/
noncomputable def cardyNorm (a : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, |g t| * src.cardyV a t

/-- Vacuum pairing `g_vac = -2π ∫₀^∞ g V dt = -∫ g ρ dt`. -/
noncomputable def gVac (a : ℝ) (g : ℝ → ℝ) : ℝ :=
  -2 * π * ∫ t in Ioi 0, g t * src.cardyV a t

/-- Strict feasibility: `g_vac > 0` and `g ≥ 0` on `[T, ∞)`. -/
def IsFeasible (a T : ℝ) (g : ℝ → ℝ) : Prop :=
  TestClass src a g ∧ 0 < src.gVac a g ∧ ∀ t ≥ T, 0 ≤ g t

/-- Weak feasibility: `g ≢ 0`, `g_vac ≥ 0` and `g ≥ 0` on `[T, ∞)`. -/
def IsWeaklyFeasible (a T : ℝ) (g : ℝ → ℝ) : Prop :=
  TestClass src a g ∧ (∃ t ≥ 0, g t ≠ 0) ∧ 0 ≤ src.gVac a g ∧ ∀ t ≥ T, 0 ≤ g t

/-- Strict threshold `T(c̃) = inf {T > 0 : ∃ g ∈ \overline{\mathcal A}, g_vac > 0, g|_{[T,∞)} ≥ 0}`
(`T_mix` of `positive_mixtures.tex`, `T_V` of `dual_spectrum.tex`). -/
noncomputable def T_V (cTilde : ℝ) : ℝ :=
  sInf {T : ℝ | 0 < T ∧ ∃ g, src.IsFeasible (cTilde / 12) T g}

/-- Weak threshold `T_weak(c̃)` (`T_{weak,mix}`). -/
noncomputable def T_weak (cTilde : ℝ) : ℝ :=
  sInf {T : ℝ | 0 < T ∧ ∃ g, src.IsWeaklyFeasible (cTilde / 12) T g}

/-- Finite-order odd-Laguerre threshold `T_{mix,P}(c̃)`: strict threshold over
`span {ψ_{2j-1}}_{j=1}^P`, `ψ_k = L_k^{(w-1)}(4π t) e^{-2π t}`. -/
noncomputable def T_P (P : ℕ) (cTilde : ℝ) : ℝ :=
  sInf {T : ℝ | 0 < T ∧ ∃ g, src.IsFeasible (cTilde / 12) T g ∧
    ∃ c : Fin P → ℝ, ∀ t, g t = ∑ j : Fin P, c j * FixedWeight.genLaguerrePsi src.w (2 * (j : ℕ) + 1) t}

/-- Optimal primary dimension gap `Δ(c̃) = c̃/12 + T_V(c̃)`. -/
noncomputable def Delta_best (cTilde : ℝ) : ℝ := cTilde / 12 + src.T_V cTilde

end ShiftSource

/-! ### Section 3: the bridge with the fixed-weight setting -/

/-- A fixed-weight problem as a shift source: atoms are the subsets `s` of the null shifts, with
coefficient `(-1)^{|s|}` and shift `∑_{l ∈ s} μ_l`; `S = totalShift`. -/
noncomputable def ShiftSource.ofProblem (prob : FixedWeightProblem) : ShiftSource :=
  ShiftSource.ofAtoms prob.w prob.hw (fun s : Finset (Fin prob.m) => (-1 : ℝ) ^ s.card) prob.shiftSum
    prob.totalShift prob.totalShift_nonneg
    (fun s => ⟨prob.shiftSum_nonneg s, prob.shiftSum_le_totalShift s⟩)

section Bridge

variable (prob : FixedWeightProblem)

@[simp] lemma ofProblem_w : (ShiftSource.ofProblem prob).w = prob.w := rfl

@[simp] lemma ofProblem_S : (ShiftSource.ofProblem prob).S = prob.totalShift := rfl

@[simp] lemma ofProblem_cardyV (a t : ℝ) :
    (ShiftSource.ofProblem prob).cardyV a t = prob.cardyV a t :=
  ofAtoms_cardyV a t

@[simp] lemma ofProblem_cardyDensity (a t : ℝ) :
    (ShiftSource.ofProblem prob).cardyDensity a t = prob.cardyDensity a t := by
  unfold ShiftSource.cardyDensity FixedWeightProblem.cardyDensity
  rw [ofProblem_cardyV]

@[simp] lemma ofProblem_cardyVReduced (a t : ℝ) :
    (ShiftSource.ofProblem prob).cardyVReduced a t = prob.cardyVReduced a t :=
  ofAtoms_cardyVReduced a t

@[simp] lemma ofProblem_rhoDensity (a t : ℝ) :
    (ShiftSource.ofProblem prob).rhoDensity a t = prob.rhoDensity a t := by
  unfold ShiftSource.rhoDensity FixedWeightProblem.rhoDensity
  rw [ofProblem_cardyVReduced]
  rfl

lemma ofProblem_testClass_iff {a : ℝ} {g : ℝ → ℝ} :
    TestClass (ShiftSource.ofProblem prob) a g ↔ Crossing.TestClass prob a g := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by simpa only [ofProblem_cardyV] using h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by simpa only [ofProblem_cardyV] using h4⟩

@[simp] lemma ofProblem_cardyNorm (a : ℝ) (g : ℝ → ℝ) :
    (ShiftSource.ofProblem prob).cardyNorm a g = prob.cardyNorm a g := by
  unfold ShiftSource.cardyNorm FixedWeightProblem.cardyNorm
  simp only [ofProblem_cardyV]

@[simp] lemma ofProblem_gVac (a : ℝ) (g : ℝ → ℝ) :
    (ShiftSource.ofProblem prob).gVac a g = prob.gVac a g := by
  unfold ShiftSource.gVac FixedWeightProblem.gVac
  simp only [ofProblem_cardyV]

lemma ofProblem_isFeasible_iff {a T : ℝ} {g : ℝ → ℝ} :
    (ShiftSource.ofProblem prob).IsFeasible a T g ↔ prob.IsFeasible a T g := by
  unfold ShiftSource.IsFeasible FixedWeightProblem.IsFeasible
  rw [ofProblem_testClass_iff, ofProblem_gVac]

lemma ofProblem_isWeaklyFeasible_iff {a T : ℝ} {g : ℝ → ℝ} :
    (ShiftSource.ofProblem prob).IsWeaklyFeasible a T g ↔ prob.IsWeaklyFeasible a T g := by
  unfold ShiftSource.IsWeaklyFeasible FixedWeightProblem.IsWeaklyFeasible
  rw [ofProblem_testClass_iff, ofProblem_gVac]

lemma ofProblem_T_V (cTilde : ℝ) :
    (ShiftSource.ofProblem prob).T_V cTilde = prob.T_V cTilde := by
  unfold ShiftSource.T_V FixedWeightProblem.T_V
  simp only [ofProblem_isFeasible_iff]

lemma ofProblem_T_weak (cTilde : ℝ) :
    (ShiftSource.ofProblem prob).T_weak cTilde = prob.T_weak cTilde := by
  unfold ShiftSource.T_weak FixedWeightProblem.T_weak
  simp only [ofProblem_isWeaklyFeasible_iff]

lemma ofProblem_Delta_best (cTilde : ℝ) :
    (ShiftSource.ofProblem prob).Delta_best cTilde = prob.Delta_best cTilde := by
  unfold ShiftSource.Delta_best FixedWeightProblem.Delta_best
  rw [ofProblem_T_V]

lemma ofProblem_shiftLE_iff {a : ℝ} :
    (ShiftSource.ofProblem prob).ShiftLE a ↔ prob.totalShift ≤ a := Iff.rfl

lemma ofProblem_ampl (x : ℝ) :
    (ShiftSource.ofProblem prob).ampl x = prob.nullPoly (Real.exp (-4 * π * x)) := by
  unfold ShiftSource.ofProblem
  rw [ofAtoms_ampl, prob.nullPoly_eq_sum (Real.exp_pos _).le]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1; ring

end Bridge

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ShiftSource.cardyV_laplace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShiftSource.cardyV_laplace

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ofProblem_T_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ofProblem_T_V

end FormalResearch.ModularBootstrap.Mixtures
