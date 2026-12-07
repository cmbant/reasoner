module

public import FormalResearch.ModularBootstrap.Duality.Primal.DominatedBridge
public import FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure
public import FormalResearch.ModularBootstrap.Mixtures.FloorNecessity

/-!
# Cardy amplitude and PM-S0 necessity for general dominated sources `(H_{w, λ})`
(`positive_mixtures.tex`, `pmix:weight` (b), Proposition PM-S0 `pmix:floor-criterion`;
`dual_spectrum.tex`, `ds:source-floor`)

For any general dominated source `D : DominatedSource` (a finite real signed Borel measure `λ`
supported on `[0, D.S]` satisfying the fixed-charge Cardy floor `D.d * V_{w, Q₀}(a, t) ≤ V(t)` at
one admissible charge `a ≥ max D.S Q₀.totalShift`), this module defines and analyses the Cardy
amplitude `A_D(x) = ∫_{[0, S]} e^{-4π r x} dλ(r)` and its complex extension `A_{D,ℂ}(b)`:

* `DominatedSource.ampl`, `DominatedSource.amplC`, `DominatedSource.zeroMass` (`λ({0})`), reusing
  `CtuWeightMeasure.ampA` and `CtuWeightComplexMeasure.ampAC` on the Jordan pair `(λ⁺, λ⁻)`.
* Entire holomorphy of `amplC`, real-analyticity of `ampl` and `srcFun` on `ℝ` (`analyticAt_ampl`,
  `analyticOnNhd_srcFun`), uniform upper bounds `|A_D(x)| ≤ ‖λ‖_TV` and
  `|A_D'(x)| ≤ 4π S ‖λ‖_TV` on `x ≥ 0`, and Lipschitz continuity on `[0, ∞)`.
* **Fixed-charge Laplace amplitude floor (`ampl_ge_nullPoly`)**: integrating the fixed-charge floor
  against `2π e^{-2π β t}` at `β = (2x)⁻¹` yields `D.d * Q₀(e^{-4π x}) ≤ A_D(x)` for all `x > 0`
  without taking `n → ∞` or invoking Bessel asymptotics.
* **PM-S0 necessity for general signed Borel measures (`zeroMass_ge`, `pmix_floor_necessity_dom`)**:
  `A_D(x) → λ({0})` as `x → ∞`, hence `λ({0}) ≥ D.d > 0` and `A_D(x) > 0` for all `x > 0`.
* Bridge to atomic sources via `DominatedSource.ofFloorAt` (`ofFloorAt_ampl`, `ofFloorAt_amplC`,
  `ofFloorAt_zeroMass`), recovering the atomic necessity inequalities as immediate corollaries.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Duality.DominatedSource

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure
open FormalResearch.ModularBootstrap.Mixtures

variable (D : DominatedSource)

/-! ### 1. Definitions and basic identities -/

/-- Support witness `Supp D.S D.posPart D.negPart` for `CtuWeightMeasure`. -/
lemma supp : Supp D.S D.posPart D.negPart :=
  ⟨D.ae_mem_Icc_posPart, D.ae_mem_Icc_negPart⟩

/-- Real Cardy amplitude `A_D(x) = ∫_{[0, S]} e^{-4π r x} dλ(r)` (`positive_mixtures.tex`,
`pmix:weight` (b); `constant_term_universality.tex`, `ctu:weight`), reusing `ampA` on `(λ⁺, λ⁻)`. -/
noncomputable def ampl (x : ℝ) : ℝ :=
  ampA D.posPart D.negPart x

/-- Complex Cardy amplitude `A_{D,ℂ}(b) = ∫_{[0, S]} e^{-4π r b} dλ(r)`, reusing `ampAC`. -/
noncomputable def amplC (b : ℂ) : ℂ :=
  ampAC D.posPart D.negPart b

/-- Point mass `λ({0})` of the signed shift measure at zero (`pmix:floor-criterion`). -/
noncomputable def zeroMass : ℝ :=
  D.lam {0}

lemma ampl_eq_signedInt (x : ℝ) :
    D.ampl x = D.signedInt fun r => Real.exp (-4 * π * r * x) := rfl

lemma zeroMass_eq :
    D.zeroMass = D.posPart.real {0} - D.negPart.real {0} :=
  SignedMeasure.apply_eq_posPart_real_sub_negPart_real D.lam (measurableSet_singleton (0 : ℝ))

lemma srcFun_eq_exp_mul_ampl (b : ℝ) :
    D.srcFun b = Real.exp (2 * π * D.a * b) * D.ampl (b / 2) := by
  unfold srcFun ampl ampA sInt signedInt
  have hfun : (fun r : ℝ => Real.exp (-2 * π * r * b)) =
      fun r : ℝ => Real.exp (-4 * π * r * (b / 2)) := by
    ext r; congr 1; ring
  rw [hfun]

lemma srcFun_two_mul (x : ℝ) :
    D.srcFun (2 * x) = Real.exp (4 * π * D.a * x) * D.ampl x := by
  rw [D.srcFun_eq_exp_mul_ampl (2 * x)]
  have h1 : 2 * π * D.a * (2 * x) = 4 * π * D.a * x := by ring
  have h2 : 2 * x / 2 = x := by ring
  rw [h1, h2]

/-! ### 2. Entire holomorphy, real-analyticity, and derivative bounds -/

lemma amplC_ofReal (x : ℝ) : D.amplC (x : ℂ) = (D.ampl x : ℂ) := by
  unfold amplC ampAC sIntC ampl ampA sInt
  have hfun : (fun r : ℝ => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * (x : ℂ)))) =
      fun r : ℝ => Complex.ofRealCLM (Real.exp (-4 * π * r * x)) := by
    ext r
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_exp]
    congr 1; push_cast; ring
  simp only [hfun, Complex.ofReal_sub]
  rw [Complex.ofRealCLM.integral_comp_comm (D.integrable_of_continuous_posPart (by fun_prop)),
    Complex.ofRealCLM.integral_comp_comm (D.integrable_of_continuous_negPart (by fun_prop))]
  simp only [Complex.ofRealCLM_apply]

lemma ampl_eq_re_amplC (x : ℝ) : D.ampl x = (D.amplC (x : ℂ)).re := by
  rw [D.amplC_ofReal, Complex.ofReal_re]

/-- `A_{D,ℂ}` is entire on `ℂ`. -/
lemma amplC_entire : Differentiable ℂ D.amplC := by
  intro b
  have h := hasDerivAt_sIntC_exp D.supp 0 b
  simp only [pow_zero, one_mul] at h
  exact h.differentiableAt

/-- `A_D` is real-analytic at every `x : ℝ`. -/
lemma analyticAt_ampl (x : ℝ) : AnalyticAt ℝ D.ampl x := by
  have hC : AnalyticAt ℝ D.amplC (x : ℂ) :=
    (D.amplC_entire.differentiableOn.analyticAt (s := univ) univ_mem).restrictScalars
  have hcomp1 : AnalyticAt ℝ (fun t : ℝ => D.amplC (t : ℂ)) x :=
    AnalyticAt.comp (g := D.amplC) (f := fun t : ℝ => (t : ℂ)) hC (Complex.ofRealCLM.analyticAt x)
  have hcomp2 : AnalyticAt ℝ (fun t : ℝ => (D.amplC (t : ℂ)).re) x :=
    AnalyticAt.comp (g := fun z : ℂ => z.re) (f := fun t : ℝ => D.amplC (t : ℂ))
      (Complex.reCLM.analyticAt _) hcomp1
  have heq : (fun t : ℝ => (D.amplC (t : ℂ)).re) = D.ampl :=
    funext fun t => (D.ampl_eq_re_amplC t).symm
  rwa [heq] at hcomp2

lemma analyticOnNhd_ampl (s : Set ℝ) : AnalyticOnNhd ℝ D.ampl s :=
  fun x _ => D.analyticAt_ampl x

/-- `srcFun` is real-analytic at every `b : ℝ` (hence on `(0, ∞)` for `ds:LP`). -/
lemma analyticAt_srcFun (b : ℝ) : AnalyticAt ℝ D.srcFun b := by
  have hexp : AnalyticAt ℝ (fun t : ℝ => Real.exp (2 * π * D.a * t)) b :=
    ((analyticAt_const.mul analyticAt_id).rexp)
  have hamp : AnalyticAt ℝ (fun t : ℝ => D.ampl (t / 2)) b :=
    AnalyticAt.comp (g := D.ampl) (f := fun t : ℝ => t / 2) (D.analyticAt_ampl (b / 2))
      (analyticAt_id.div analyticAt_const (by norm_num))
  have heq : (fun t : ℝ => Real.exp (2 * π * D.a * t) * D.ampl (t / 2)) = D.srcFun :=
    funext fun t => (D.srcFun_eq_exp_mul_ampl t).symm
  simpa only [heq] using hexp.fun_mul hamp

lemma analyticOnNhd_srcFun : AnalyticOnNhd ℝ D.srcFun (Ioi 0) :=
  fun b _ => D.analyticAt_srcFun b

/-- Uniform amplitude bound `|A_D(x)| ≤ ‖λ‖_TV` for `x ≥ 0`. -/
lemma abs_ampl_le {x : ℝ} (hx : 0 ≤ x) : |D.ampl x| ≤ D.tv := by
  unfold ampl ampA
  have h := abs_sInt_le D.supp (f := fun r => Real.exp (-4 * π * r * x)) (ε := 1) fun r hr => by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hrx : 0 ≤ r * x := mul_nonneg hr.1 hx
    nlinarith only [Real.pi_pos, hrx]
  rw [one_mul, ← D.tv_eq] at h
  exact h

lemma ampl_le_tv {x : ℝ} (hx : 0 ≤ x) : D.ampl x ≤ D.tv :=
  (le_abs_self _).trans (D.abs_ampl_le hx)

/-- Complex right half-plane bound `‖A_{D,ℂ}(b)‖ ≤ ‖λ‖_TV` for `Re b ≥ 0`. -/
lemma norm_amplC_le {b : ℂ} (hb : 0 ≤ b.re) : ‖D.amplC b‖ ≤ D.tv := by
  unfold amplC ampAC
  have h := norm_sIntC_le D.supp
    (f := fun r => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))) (ε := 1) fun r hr => by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (-(4 * (π : ℂ) * (r : ℂ) * b)).re = -4 * π * r * b.re := by
        have h1 : -(4 * (π : ℂ) * (r : ℂ) * b) = ((-4 * π * r : ℝ) : ℂ) * b := by push_cast; ring
        rw [h1, Complex.re_ofReal_mul]
      rw [hre]
      have hrb : 0 ≤ r * b.re := mul_nonneg hr.1 hb
      nlinarith only [Real.pi_pos, hrb]
  rw [one_mul, ← D.tv_eq] at h
  exact h

/-- Derivative bound `|A_D'(x)| ≤ 4π S ‖λ‖_TV` on `x ≥ 0`. -/
lemma abs_deriv_ampl_le {x : ℝ} (hx : 0 ≤ x) :
    |deriv D.ampl x| ≤ 4 * π * D.S * D.tv := by
  unfold ampl
  rw [congrFun (deriv_ampA D.supp) x]
  have h := abs_sInt_le D.supp
    (f := fun r => (-4 * π * r) * Real.exp (-4 * π * r * x))
    (ε := 4 * π * D.S) fun r hr => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-4 * π * r * x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hrx : 0 ≤ r * x := mul_nonneg hr.1 hx
        nlinarith only [Real.pi_pos, hrx]
      have habs : |-4 * π * r| ≤ 4 * π * D.S := by
        rw [show -4 * π * r = -(4 * π * r) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg (by positivity [Real.pi_pos]) hr.1)]
        exact mul_le_mul_of_nonneg_left hr.2 (by positivity [Real.pi_pos])
      calc |-4 * π * r| * Real.exp (-4 * π * r * x)
          ≤ (4 * π * D.S) * 1 := mul_le_mul habs hexp (Real.exp_pos _).le (by positivity [Real.pi_pos, D.hS])
        _ = 4 * π * D.S := mul_one _
  rw [← D.tv_eq] at h
  exact h

/-- Lipschitz bound `|A_D(x) - A_D(y)| ≤ 4π S ‖λ‖_TV |x - y|` for `x, y ≥ 0`. -/
lemma abs_ampl_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |D.ampl x - D.ampl y| ≤ 4 * π * D.S * D.tv * |x - y| := by
  have hdiff : Differentiable ℝ D.ampl := fun t => (D.analyticAt_ampl t).differentiableAt
  have hconv : Convex ℝ (Ici (0 : ℝ)) := convex_Ici 0
  have hbd : ∀ t ∈ Ici (0 : ℝ), ‖deriv D.ampl t‖ ≤ 4 * π * D.S * D.tv := fun t ht => by
    rw [Real.norm_eq_abs]; exact D.abs_deriv_ampl_le ht
  simpa only [Real.norm_eq_abs] using
    hconv.norm_image_sub_le_of_norm_deriv_le (fun t _ => hdiff t) hbd hy hx

/-! ### 3. Limit at infinity and fixed-charge Laplace floor (PM-S0 necessity) -/

private lemma tendsto_int_exp_atTop {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 D.S) :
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

/-- `A_D(x) → λ({0})` as `x → ∞`. -/
theorem tendsto_ampl_atTop : Tendsto D.ampl atTop (𝓝 D.zeroMass) := by
  rw [D.zeroMass_eq]
  exact (D.tendsto_int_exp_atTop D.ae_mem_Icc_posPart).sub
    (D.tendsto_int_exp_atTop D.ae_mem_Icc_negPart)

/-- **Fixed-charge amplitude floor** (`positive_mixtures.tex`, `pmix:weight` (b) & Proposition PM-S0
`pmix:floor-criterion`, necessity): under the fixed-charge floor `(H_{w, λ})` at a single charge
`D.a`, `D.d * Q₀(e^{-4π x}) ≤ A_D(x)` for every `x > 0`. -/
theorem ampl_ge_nullPoly {x : ℝ} (hx : 0 < x) :
    D.d * D.Q₀.nullPoly (Real.exp (-4 * π * x)) ≤ D.ampl x := by
  set β : ℝ := (2 * x)⁻¹ with hβdef
  have hβ : 0 < β := inv_pos.mpr (by linarith only [hx])
  have hβinv : β⁻¹ = 2 * x := by rw [hβdef, inv_inv]
  obtain ⟨hID, hLD⟩ := D.cardyV_laplace hβ
  obtain ⟨hIQ, hLQ⟩ := D.Q₀.cardyV_laplace D.a hβ
  rw [D.hQ₀_w] at hLQ
  have hmono : D.d * ∫ t in Ioi (0 : ℝ), D.Q₀.cardyV D.a t * Real.exp (-2 * π * β * t) ≤
      ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * β * t) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hIQ.const_mul D.d) hID measurableSet_Ioi fun t ht => ?_
    have hfl := mul_le_mul_of_nonneg_right (D.cardyV_floor ht) (Real.exp_pos (-2 * π * β * t)).le
    linarith only [hfl]
  have h2 : 2 * π * (D.d * ∫ t in Ioi (0 : ℝ), D.Q₀.cardyV D.a t * Real.exp (-2 * π * β * t)) ≤
      2 * π * ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * β * t) :=
    mul_le_mul_of_nonneg_left hmono (by positivity [Real.pi_pos])
  rw [mul_left_comm (2 * π) D.d, hLQ, hLD, hβinv, D.srcFun_two_mul] at h2
  have hdiv1 : 2 * π * D.a / β = 4 * π * D.a * x := by
    rw [div_eq_mul_inv, hβinv]; ring
  have hdiv2 : -2 * π / β = -4 * π * x := by
    rw [div_eq_mul_inv, hβinv]; ring
  rw [hdiv1, hdiv2] at h2
  have hpos : 0 < β ^ (-(D.w : ℝ)) * Real.exp (4 * π * D.a * x) :=
    mul_pos (Real.rpow_pos_of_pos hβ _) (Real.exp_pos _)
  refine le_of_mul_le_mul_left ?_ hpos
  linarith only [h2]

private lemma tendsto_nullPoly_exp_atTop (prob : FixedWeightProblem) :
    Tendsto (fun x : ℝ => prob.nullPoly (Real.exp (-4 * π * x))) atTop (𝓝 1) := by
  unfold FixedWeightProblem.nullPoly
  have key : Tendsto (fun x : ℝ => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * x) ^ prob.μ l))
      atTop (𝓝 (∏ _l : Fin prob.m, (1 - (0 : ℝ)))) := by
    refine tendsto_finsetProd _ fun l _ => ?_
    refine Filter.Tendsto.const_sub (1 : ℝ) ?_
    have hμ : 0 < prob.μ l := prob.hμ l
    have hneg : -4 * π * prob.μ l < 0 := by
      have h1 := mul_pos Real.pi_pos hμ
      linarith only [h1]
    refine (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)).congr fun x => ?_
    simp only [Function.comp, id_eq]
    rw [← Real.exp_mul]; congr 1; ring
  simpa using key

/-- **PM-S0 necessity (point mass at zero)** (`positive_mixtures.tex`, `pmix:floor-criterion`):
under fixed-charge `(H_{w, λ})`, `λ({0}) ≥ D.d`. -/
theorem zeroMass_ge : D.d ≤ D.zeroMass := by
  have h1 : Tendsto (fun x : ℝ => D.d * D.Q₀.nullPoly (Real.exp (-4 * π * x))) atTop
      (𝓝 (D.d * 1)) := (tendsto_nullPoly_exp_atTop D.Q₀).const_mul D.d
  have h2 := le_of_tendsto_of_tendsto h1 D.tendsto_ampl_atTop
    (eventually_atTop.mpr ⟨1, fun x hx => D.ampl_ge_nullPoly (by linarith only [hx])⟩)
  simpa only [mul_one] using h2

/-- **PM-S0 necessity for general signed Borel measures** (`positive_mixtures.tex`,
Proposition PM-S0 `pmix:floor-criterion`, `(ds:uniform-floor)`): under fixed-charge `(H_{w, λ})`,
`λ({0}) > 0` and `A_D(x) > 0` for all `x > 0`. -/
theorem pmix_floor_necessity_dom :
    0 < D.zeroMass ∧ ∀ x : ℝ, 0 < x → 0 < D.ampl x := by
  refine ⟨lt_of_lt_of_le D.hd D.zeroMass_ge, fun x hx => ?_⟩
  have hq1 : Real.exp (-4 * π * x) < 1 := by
    rw [Real.exp_lt_one_iff]
    have h1 := mul_pos Real.pi_pos hx
    linarith only [h1]
  exact lt_of_lt_of_le
    (mul_pos D.hd (nullPoly_pos_of_lt_one D.Q₀ (Real.exp_pos _) hq1))
    (D.ampl_ge_nullPoly hx)

/-! ### 4. Bridge to atomic sources via `DominatedSource.ofFloorAt` -/

section AtomicBridge

variable {src : ShiftSource} {Fl : FloorData src} {a : ℝ} {h : Fl.At a}

lemma ofFloorAt_ampl (x : ℝ) : (ofFloorAt Fl h).ampl x = src.ampl x :=
  src.integral_sub_eq fun r => Real.exp (-4 * π * r * x)

lemma ofFloorAt_amplC (b : ℂ) : (ofFloorAt Fl h).amplC b = src.amplC b := by
  have hre : (ofFloorAt Fl h).amplC b =
      ((((ofFloorAt Fl h).posPart.real univ) * 0 : ℝ) : ℂ) + (ofFloorAt Fl h).amplC b := by simp
  clear hre
  -- Compare real and imaginary parts via `ShiftSource.integral_sub_eq`.
  apply Complex.ext
  · unfold DominatedSource.amplC ampAC sIntC ShiftSource.amplC
    have hp : Integrable (fun r : ℝ => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)))
        (ofFloorAt Fl h).posPart :=
      integrable_of_contC (ofFloorAt Fl h).supp.p (by fun_prop)
    have hn : Integrable (fun r : ℝ => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)))
        (ofFloorAt Fl h).negPart :=
      integrable_of_contC (ofFloorAt Fl h).supp.n (by fun_prop)
    rw [Complex.sub_re, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hp, ← Complex.reCLM.integral_comp_comm hn]
    have hsum := src.integral_sub_eq fun r =>
      (Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))).re
    change (∫ r, (Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))).re
        ∂(src.lam).toJordanDecomposition.posPart) -
      (∫ r, (Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))).re
        ∂(src.lam).toJordanDecomposition.negPart) = _
    rw [hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : -(4 * (π : ℂ) * (src.shift j : ℂ) * b) =
        -4 * (π : ℂ) * (src.shift j : ℂ) * b := by ring
    rw [hexp, Complex.re_ofReal_mul]
  · unfold DominatedSource.amplC ampAC sIntC ShiftSource.amplC
    have hp : Integrable (fun r : ℝ => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)))
        (ofFloorAt Fl h).posPart :=
      integrable_of_contC (ofFloorAt Fl h).supp.p (by fun_prop)
    have hn : Integrable (fun r : ℝ => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)))
        (ofFloorAt Fl h).negPart :=
      integrable_of_contC (ofFloorAt Fl h).supp.n (by fun_prop)
    rw [Complex.sub_im, ← Complex.imCLM_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm hp, ← Complex.imCLM.integral_comp_comm hn]
    have hsum := src.integral_sub_eq fun r =>
      (Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))).im
    change (∫ r, (Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))).im
        ∂(src.lam).toJordanDecomposition.posPart) -
      (∫ r, (Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))).im
        ∂(src.lam).toJordanDecomposition.negPart) = _
    rw [hsum, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : -(4 * (π : ℂ) * (src.shift j : ℂ) * b) =
        -4 * (π : ℂ) * (src.shift j : ℂ) * b := by ring
    rw [hexp, Complex.im_ofReal_mul]

lemma ofFloorAt_zeroMass : (ofFloorAt Fl h).zeroMass = src.zeroMass := by
  rw [(ofFloorAt Fl h).zeroMass_eq]
  let ind : ℝ → ℝ := ({0} : Set ℝ).indicator fun _ => (1 : ℝ)
  have h1 := src.integral_sub_eq ind
  have hp : ∫ r, ind r ∂(src.lam).toJordanDecomposition.posPart =
      (ofFloorAt Fl h).posPart.real {0} := by
    simp only [ind, integral_indicator_const (1 : ℝ) (measurableSet_singleton (0 : ℝ)),
      smul_eq_mul, mul_one]; rfl
  have hn : ∫ r, ind r ∂(src.lam).toJordanDecomposition.negPart =
      (ofFloorAt Fl h).negPart.real {0} := by
    simp only [ind, integral_indicator_const (1 : ℝ) (measurableSet_singleton (0 : ℝ)),
      smul_eq_mul, mul_one]; rfl
  rw [hp, hn] at h1
  rw [h1]
  unfold ShiftSource.zeroMass
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : src.shift j = 0 <;> simp [ind, hj]

/-- Atomic `FloorData.At.criterion` re-derived directly from `pmix_floor_necessity_dom` via
`DominatedSource.ofFloorAt`. -/
theorem ofFloorAt_criterion (h : Fl.At a) :
    0 < src.zeroMass ∧ ∀ x : ℝ, 0 < x → 0 < src.ampl x := by
  obtain ⟨h0, hpos⟩ := (ofFloorAt Fl h).pmix_floor_necessity_dom
  rw [ofFloorAt_zeroMass] at h0
  exact ⟨h0, fun x hx => by simpa only [ofFloorAt_ampl] using hpos x hx⟩

end AtomicBridge

end FormalResearch.ModularBootstrap.Duality.DominatedSource

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.ampl_ge_nullPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.ampl_ge_nullPoly

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.zeroMass_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.zeroMass_ge

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_floor_necessity_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_floor_necessity_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.analyticOnNhd_srcFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.analyticOnNhd_srcFun
