module

public import FormalResearch.ModularBootstrap.Mixtures.DominatedAmplitude
public import FormalResearch.ModularBootstrap.Mixtures.WeightAxioms

/-!
# `pmix:weight` for general dominated sources `(H_{w, λ})`
(`positive_mixtures.tex`, Lemma PM.2 `pmix:weight`; `constant_term_universality.tex`, `ctu:weight`)

Proves the clauses of Lemma PM.2 (`pmix:weight`) for an arbitrary general dominated source
`D : DominatedSource` (a finite real signed Borel measure `λ` on `[0, D.S]` satisfying the Cardy
floor at charge `D.a`):

* `cardyVAt`, `cardyVCAt`: real and entire complex Cardy weights `∫_{[0, S]} K^{(w)}_{a' - r}(t) dλ(r)`
  at any charge `a'`, with `cardyVAt D.a = D.cardyV`, `cardyVCAt_ofReal`, and `cardyVCAt_entire`.
* **`pmix_weight_a_dom`** (`pmix:weight` (a)): Laplace identity, two-sided Cardy weight sandwich
  `D.d * V_{w, Q₀}(a, t) ≤ V(t) ≤ ‖λ‖_TV K_a^{(w)}(t)` and strict positivity on `(0, ∞)`,
  power-law floor `c₀ t^{m + w - 1} ≤ V(t)`, and continuous reduced extension `V(t) = t^{w - 1} V_red(t)`.
* **`pmix_weight_b_dom`** (`pmix:weight` (b)): uniform real Cardy asymptote on `x ≥ x₀` for `n ≥ n₀`
  with error `≤ Cx / n` (via `CtuWeightMeasure.ctu_weight_signed` and uniform boundedness of `ctuBS`
  on `[x₀, ∞)`), amplitude sandwich `D.d * Q₀(e^{-4π x₀}) ≤ A_D(x) ≤ ‖λ‖_TV` on `x ≥ x₀`,
  entire `A_{D,ℂ}` with `A_D(ξ_*) > 0`, zero-free disc `closedBall ξ_* r₁` (`r₁ ≤ min(1/10, ξ_*/2)`)
  with `|A_{D,ℂ}| ≥ A_D(ξ_*)/2`, and holomorphic Cardy asymptote on that disc with error `≤ Cc / n`
  (via `CtuWeightComplexMeasure.ctu_weight_signed_complex`).
* **`pmix_weight_c_testClass_dom`** (`pmix:weight` (c), test-class independence): at charges
  `D.cTilde ≥ c₀(Q₀)`, `D.TestClass g ↔ TestClass Q₀ D.a g ↔ TestClass (w, 1) D.a g`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Duality.DominatedSource

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Bessel
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure
open FormalResearch.ModularBootstrap.Mixtures

variable (D : DominatedSource)

/-! ### 1. Variable-charge real and entire complex Cardy weights of `(D.w, D.lam)` -/

/-- Real Cardy weight `V_{a'}(t) = ∫_{[0, S]} K^{(w)}_{a' - r}(t) dλ(r)` at charge `a'`. -/
noncomputable def cardyVAt (a' t : ℝ) : ℝ :=
  cardyVS D.w D.posPart D.negPart a' t

/-- Complex Cardy weight `V_{a',ℂ}(t) = ∫_{[0, S]} K^{(w)}_{a' - r}(t) dλ(r)` (`t : ℂ`). -/
noncomputable def cardyVCAt (a' : ℝ) (t : ℂ) : ℂ :=
  cardyVSC D.w D.posPart D.negPart a' t

@[simp] lemma cardyVAt_self (t : ℝ) : D.cardyVAt D.a t = D.cardyV t := rfl

lemma cardyVCAt_ofReal (a' t : ℝ) :
    D.cardyVCAt a' (t : ℂ) = (D.cardyVAt a' t : ℂ) := by
  unfold cardyVCAt cardyVSC sIntC cardyVAt cardyVS sInt
  have hfun : (fun r : ℝ => kernelKC D.w ((a' - r : ℝ) : ℂ) (t : ℂ)) =
      fun r : ℝ => Complex.ofRealCLM (kernelK D.w (a' - r) t) := by
    ext r
    simp only [Complex.ofRealCLM_apply, kernelKC_ofReal D.w D.hw]
  have hcont : Continuous fun r : ℝ => kernelK D.w (a' - r) t :=
    (continuous_kernelK_alpha D.w t).comp (continuous_const.sub continuous_id)
  rw [hfun, Complex.ofReal_sub,
    Complex.ofRealCLM.integral_comp_comm (D.integrable_of_continuous_posPart hcont),
    Complex.ofRealCLM.integral_comp_comm (D.integrable_of_continuous_negPart hcont)]
  simp only [Complex.ofRealCLM_apply]

private lemma differentiable_int_besselSC {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 D.S) (a' : ℝ) :
    Differentiable ℂ fun t : ℂ =>
      ∫ r, besselSC (D.w - 1) (4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) * t) ∂μ := by
  intro t₀
  let G : ℝ → ℂ → ℂ := fun r t =>
    4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) *
      deriv (besselSC (D.w - 1)) (4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) * t)
  have hS_entire : Differentiable ℂ (besselSC (D.w - 1)) := besselSC_entire (D.w - 1)
  have hS'_cont : Continuous (deriv (besselSC (D.w - 1))) :=
    (hS_entire.contDiff (n := 1)).continuous_deriv le_rfl
  have hG_cont : Continuous (Function.uncurry G) := by
    change Continuous fun p : ℝ × ℂ =>
      4 * (π : ℂ) ^ 2 * ((a' - p.1 : ℝ) : ℂ) *
        deriv (besselSC (D.w - 1)) (4 * (π : ℂ) ^ 2 * ((a' - p.1 : ℝ) : ℂ) * p.2)
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_fst)))).mul
      (hS'_cont.comp (((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_fst)))).mul continuous_snd))
  let K : Set (ℝ × ℂ) := Icc 0 D.S ×ˢ Metric.closedBall t₀ 1
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall t₀ 1)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hG_cont.continuousOn
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t r => besselSC (D.w - 1) (4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) * t))
    (F' := fun t r => G r t)
    (Metric.ball_mem_nhds t₀ zero_lt_one) ?_ ?_ ?_
    (bound := fun _ => B) ?_ (integrable_const B) ?_).2).differentiableAt
  · refine Eventually.of_forall fun t => ?_
    exact (hS_entire.continuous.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_id))).mul continuous_const)).aestronglyMeasurable
  · refine integrable_of_contC hsupp ?_
    exact hS_entire.continuous.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_id))).mul continuous_const)
  · exact (hG_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · filter_upwards [hsupp] with r hr t ht
    exact hB (r, t) ⟨hr, Metric.ball_subset_closedBall ht⟩
  · refine Eventually.of_forall fun r t _ => ?_
    have hlin : HasDerivAt (fun w : ℂ => 4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) * w)
        (4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ)) t :=
      ((hasDerivAt_id t).const_mul (4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ))).congr_deriv (mul_one _)
    have hcomp := ((hS_entire (4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) * t)).hasDerivAt).comp t hlin
    exact hcomp.congr_deriv (by dsimp only [G]; ring)

/-- `V_{a',ℂ}` is entire on `ℂ`. -/
lemma cardyVCAt_entire (a' : ℝ) : Differentiable ℂ (D.cardyVCAt a') := by
  have heq : D.cardyVCAt a' = fun t : ℂ =>
      (2 * (π : ℂ) * t) ^ (D.w - 1) *
        ((∫ r, besselSC (D.w - 1) (4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) * t) ∂D.posPart) -
          ∫ r, besselSC (D.w - 1) (4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) * t) ∂D.negPart) := by
    ext t
    unfold cardyVCAt cardyVSC sIntC kernelKC
    rw [integral_const_mul, integral_const_mul]
    ring
  rw [heq]
  exact ((differentiable_const _ |>.mul differentiable_id).pow (D.w - 1)).mul
    ((D.differentiable_int_besselSC D.ae_mem_Icc_posPart a').sub
      (D.differentiable_int_besselSC D.ae_mem_Icc_negPart a'))

/-! ### 2. `pmix:weight` (a) for general dominated sources -/

/-- **`pmix:weight` (a) for a general dominated source** (`positive_mixtures.tex`, Lemma PM.2 (a);
`dual_spectrum.tex`, `ds:source-floor`):
(1) Laplace identity `2π ∫₀^∞ V(t) e^{-2π β t} dt = β^{-w} v(1/β)`;
(2) Sandwich `D.d * V_{w, Q₀}(a, t) ≤ V(t) ≤ ‖λ‖_TV K_a^{(w)}(t)` and `0 < V(t)` on `t > 0`;
(3) Power-law floor `c₀ t^{m + w - 1} ≤ V(t)` on `t > 0`;
(4) Continuous reduced factorisation `V(t) = t^{w - 1} V_red(t)` on `ℝ`. -/
theorem pmix_weight_a_dom :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      (∀ {β : ℝ}, 0 < β →
        IntegrableOn (fun t => D.cardyV t * Real.exp (-2 * π * β * t)) (Ioi 0) ∧
        2 * π * ∫ t in Ioi 0, D.cardyV t * Real.exp (-2 * π * β * t) =
          β ^ (-(D.w : ℝ)) * D.srcFun β⁻¹) ∧
      (∀ {t : ℝ}, 0 < t →
        D.d * D.Q₀.cardyV D.a t ≤ D.cardyV t ∧
          D.cardyV t ≤ D.tv * kernelK D.w D.a t ∧ 0 < D.cardyV t) ∧
      (∀ {t : ℝ}, 0 < t → c₀ * t ^ ((D.Q₀.m + D.w - 1 : ℕ) : ℝ) ≤ D.cardyV t) ∧
      (Continuous D.cardyVReduced ∧ ∀ t : ℝ, D.cardyV t = t ^ (D.w - 1) * D.cardyVReduced t) := by
  obtain ⟨c_low, hc_low, hfl⟩ := cardyV_small_t_floor D.Q₀
  refine ⟨D.d * c_low, mul_pos D.hd hc_low,
    fun {β} hβ => D.cardyV_laplace hβ,
    fun {t} ht => ⟨D.cardyV_floor ht, D.cardyV_le ht.le, D.cardyV_pos ht⟩,
    fun {t} ht => ?_,
    D.continuous_cardyVReduced, D.cardyV_eq_pow_mul_reduced⟩
  have h1 := hfl (a := D.a) D.hQ₀_le ht
  rw [D.hQ₀_w] at h1
  have h2 : D.d * (c_low * t ^ ((D.Q₀.m + D.w - 1 : ℕ) : ℝ)) ≤ D.d * D.Q₀.cardyV D.a t :=
    mul_le_mul_of_nonneg_left h1 D.hd.le
  have h3 := D.cardyV_floor ht
  linarith only [h2, h3]

/-! ### 3. Uniform bound on `ctuBS` and `ctuBSC` and `pmix:weight` (b) -/

private lemma abs_ctuBS_le {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ CB : ℝ, 0 ≤ CB ∧ ∀ {x : ℝ}, x₀ ≤ x →
      |ctuBS D.w D.posPart D.negPart x| ≤ CB := by
  set C₁ : ℝ := (6 * ((D.w - 1 : ℕ) : ℝ) + 3) / (4 * π) * (4 * π * D.S * D.tv)
  set C₂ : ℝ := 3 * D.S * D.tv
  set C₃ : ℝ := |4 * ((D.w - 1 : ℕ) : ℝ) ^ 2 - 1| / (16 * π * x₀ / 3) * D.tv
  have hC₁ : 0 ≤ C₁ := by positivity [Real.pi_pos, D.hS, D.tv_nonneg]
  have hC₂ : 0 ≤ C₂ := by positivity [D.hS, D.tv_nonneg]
  have hC₃ : 0 ≤ C₃ := by positivity [Real.pi_pos, hx₀, D.tv_nonneg]
  refine ⟨C₁ + C₂ + C₃, by linarith only [hC₁, hC₂, hC₃], fun {x} hx => ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  unfold ctuBS
  have hd1 : |-(6 * ((D.w - 1 : ℕ) : ℝ) + 3) / (4 * π) * deriv (ampA D.posPart D.negPart) x| ≤ C₁ := by
    have hcoeff : |-(6 * ((D.w - 1 : ℕ) : ℝ) + 3) / (4 * π)| =
        (6 * ((D.w - 1 : ℕ) : ℝ) + 3) / (4 * π) := by
      rw [neg_div, abs_neg, abs_of_pos (by positivity [Real.pi_pos])]
    rw [abs_mul, hcoeff]
    exact mul_le_mul_of_nonneg_left (D.abs_deriv_ampl_le hx_pos.le) (by positivity [Real.pi_pos])
  have hd2 : |18 * (2 * π * x / 3) / (16 * π ^ 2) * deriv (deriv (ampA D.posPart D.negPart)) x| ≤ C₂ := by
    rw [deriv_deriv_ampA D.supp x]
    have hsimp : 18 * (2 * π * x / 3) / (16 * π ^ 2) = 3 * x / (4 * π) := by
      have hπ : π ≠ 0 := Real.pi_ne_zero
      field_simp; ring
    rw [hsimp, abs_mul, abs_of_pos (by positivity [Real.pi_pos, hx_pos] : 0 < 3 * x / (4 * π))]
    have hs : |sInt D.posPart D.negPart fun r => (-4 * π * r) ^ 2 * Real.exp (-4 * π * r * x)| ≤
        (4 * π * D.S / x) * D.tv := by
      have h := abs_sInt_le D.supp
        (f := fun r => (-4 * π * r) ^ 2 * Real.exp (-4 * π * r * x))
        (ε := 4 * π * D.S / x) fun r hr => by
          rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
          have hu_nn : 0 ≤ 4 * π * r * x := mul_nonneg (mul_nonneg (by positivity [Real.pi_pos]) hr.1) hx_pos.le
          have hexp_ge : 4 * π * r * x ≤ Real.exp (4 * π * r * x) :=
            (by linarith only : 4 * π * r * x ≤ 4 * π * r * x + 1).trans (Real.add_one_le_exp _)
          have hprod_le : (4 * π * r * x) * Real.exp (-4 * π * r * x) ≤ 1 := by
            have heq : Real.exp (-4 * π * r * x) = (Real.exp (4 * π * r * x))⁻¹ := by
              rw [show -4 * π * r * x = -(4 * π * r * x) by ring, Real.exp_neg]
            rw [heq, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
            exact hexp_ge
          have habs_r : |-4 * π * r| = 4 * π * r := by
            rw [show -4 * π * r = -(4 * π * r) by ring, abs_neg,
              abs_of_nonneg (mul_nonneg (by positivity [Real.pi_pos]) hr.1)]
          rw [habs_r, le_div_iff₀ hx_pos]
          have hid : (4 * π * r) ^ 2 * Real.exp (-4 * π * r * x) * x =
              (4 * π * r) * ((4 * π * r * x) * Real.exp (-4 * π * r * x)) := by ring
          rw [hid]
          calc (4 * π * r) * ((4 * π * r * x) * Real.exp (-4 * π * r * x))
              ≤ (4 * π * D.S) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (by positivity [Real.pi_pos]))
                  hprod_le (mul_nonneg hu_nn (Real.exp_pos _).le) (by positivity [Real.pi_pos, D.hS])
            _ = 4 * π * D.S := mul_one _
      rwa [← D.tv_eq] at h
    calc 3 * x / (4 * π) *
          |sInt D.posPart D.negPart fun r => (-4 * π * r) ^ 2 * Real.exp (-4 * π * r * x)|
        ≤ 3 * x / (4 * π) * (4 * π * D.S / x * D.tv) :=
          mul_le_mul_of_nonneg_left hs (by positivity [Real.pi_pos, hx_pos])
      _ = C₂ := by
          dsimp [C₂]
          have hπ : π ≠ 0 := Real.pi_ne_zero
          have hx0' : x ≠ 0 := hx_pos.ne'
          field_simp
  have hd3 : |(4 * ((D.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (8 * (2 * π * x / 3)) *
      ampA D.posPart D.negPart x| ≤ C₃ := by
    have hden_eq : 8 * (2 * π * x / 3) = 16 * π * x / 3 := by ring
    have hden0_pos : 0 < 16 * π * x₀ / 3 := by positivity [Real.pi_pos, hx₀]
    have hden_le : 16 * π * x₀ / 3 ≤ 16 * π * x / 3 := by
      have hπ : 0 ≤ 16 * π / 3 := by positivity [Real.pi_pos]
      nlinarith only [hπ, hx]
    rw [hden_eq, abs_mul, abs_div, abs_of_pos (lt_of_lt_of_le hden0_pos hden_le)]
    exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hden0_pos hden_le)
      (D.abs_ampl_le hx_pos.le) (abs_nonneg _) (by positivity [hden0_pos])
  set t1 := -(6 * ((D.w - 1 : ℕ) : ℝ) + 3) / (4 * π) * deriv (ampA D.posPart D.negPart) x
  set t2 := 18 * (2 * π * x / 3) / (16 * π ^ 2) * deriv (deriv (ampA D.posPart D.negPart)) x
  set t3 := (4 * ((D.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (8 * (2 * π * x / 3)) * ampA D.posPart D.negPart x
  have htri1 : |t1 - t2 - t3| ≤ |t1 - t2| + |t3| := abs_sub _ _
  have htri2 : |t1 - t2| ≤ |t1| + |t2| := abs_sub _ _
  linarith only [htri1, htri2, hd1, hd2, hd3]

private lemma continuousOn_ctuBSC {K : Set ℂ} (hK : ∀ b ∈ K, b ≠ 0) :
    ContinuousOn (ctuBSC D.w D.posPart D.negPart) K := by
  have hA0 : Continuous (ampAC D.posPart D.negPart) := D.amplC_entire.continuous
  have hA1 : Continuous (deriv (ampAC D.posPart D.negPart)) := by
    rw [deriv_ampAC D.supp]
    have hd : Differentiable ℂ fun b : ℂ => sIntC D.posPart D.negPart fun r =>
        ((-4 * π * r : ℝ) : ℂ) * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) := fun b => by
      have h := hasDerivAt_sIntC_exp D.supp 1 b
      simp only [pow_one] at h
      exact h.differentiableAt
    exact hd.continuous
  have hA2 : Continuous (deriv (deriv (ampAC D.posPart D.negPart))) := by
    have heq : deriv (deriv (ampAC D.posPart D.negPart)) =
        fun b : ℂ => sIntC D.posPart D.negPart fun r =>
          ((-4 * π * r : ℝ) : ℂ) ^ 2 * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) :=
      funext (deriv_deriv_ampAC D.supp)
    rw [heq]
    have hd : Differentiable ℂ fun b : ℂ => sIntC D.posPart D.negPart fun r =>
        ((-4 * π * r : ℝ) : ℂ) ^ 2 * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) := fun b =>
      (hasDerivAt_sIntC_exp D.supp 2 b).differentiableAt
    exact hd.continuous
  unfold ctuBSC
  have hc1 : ContinuousOn (fun b : ℂ =>
      -(6 * (((D.w - 1 : ℕ) : ℝ) : ℂ) + 3) / (4 * (π : ℂ)) *
        deriv (ampAC D.posPart D.negPart) b) K :=
    continuousOn_const.mul hA1.continuousOn
  have hc2 : ContinuousOn (fun b : ℂ =>
      18 * (2 * (π : ℂ) * b / 3) / (16 * (π : ℂ) ^ 2) *
        deriv (deriv (ampAC D.posPart D.negPart)) b) K :=
    ((continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).div_const (3 : ℂ))).div_const
      (16 * (π : ℂ) ^ 2)).mul hA2.continuousOn
  have hc3 : ContinuousOn (fun b : ℂ =>
      (4 * (((D.w - 1 : ℕ) : ℝ) : ℂ) ^ 2 - 1) / (8 * (2 * (π : ℂ) * b / 3)) *
        ampAC D.posPart D.negPart b) K := by
    refine (continuousOn_const.div
      (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).div_const (3 : ℂ))) ?_).mul
      hA0.continuousOn
    intro b hb
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hb0 : b ≠ 0 := hK b hb
    exact mul_ne_zero (by norm_num)
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hπ) hb0) (by norm_num))
  exact (hc1.sub hc2).sub hc3

/-- **`pmix:weight` (b) for a general dominated source** (`positive_mixtures.tex`, Lemma PM.2 (b)):
matches `Mixtures.pmix_weight_b` in full for an arbitrary finite signed Borel measure `λ` on
`[0, D.S]` satisfying fixed-charge `(H_{w, λ})`. -/
theorem pmix_weight_b_dom {x₀ : ℝ} (hx₀ : 0 < x₀) :
    (∃ Cx n₀ : ℝ, 0 ≤ Cx ∧ ∀ {n x : ℝ}, n₀ ≤ n → x₀ ≤ x →
      |D.cardyVAt (n / 12) (n * x ^ 2 / 3) /
          ((2 * x) ^ (D.w - 1) * besselAs (n * (2 * Real.pi * x / 3))) - D.ampl x| ≤ Cx / n) ∧
    (∀ {x : ℝ}, x₀ ≤ x →
      D.d * D.Q₀.nullPoly (Real.exp (-4 * Real.pi * x₀)) ≤ D.ampl x ∧
        D.ampl x ≤ D.tv) ∧
    Differentiable ℂ D.amplC ∧ 0 < D.ampl xiStar ∧
    (∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ min (1 / 10) (xiStar / 2) ∧
      (∀ {b : ℂ}, b ∈ Metric.closedBall (xiStar : ℂ) r₁ → D.ampl xiStar / 2 ≤ ‖D.amplC b‖) ∧
      ∃ Cc n₁ : ℝ, 0 ≤ Cc ∧ ∀ {n : ℝ}, n₁ ≤ n → ∀ {b : ℂ}, b ∈ Metric.closedBall (xiStar : ℂ) r₁ →
        ‖D.cardyVCAt (n / 12) ((n : ℂ) * b ^ 2 / 3) /
            ((2 * b) ^ (D.w - 1) * asC ((n : ℂ) * tipL b)) - D.amplC b‖ ≤ Cc / n) := by
  have hξ : 0 < xiStar := xiStar_pos
  have hA_ξ : 0 < D.ampl xiStar := D.pmix_floor_necessity_dom.2 xiStar hξ
  refine ⟨?_, ?_, D.amplC_entire, hA_ξ, ?_⟩
  · -- (1) Real Cardy asymptote on `x ≥ x₀`
    obtain ⟨c₀, C, hc₀, hC, hasym⟩ := ctu_weight_signed D.w D.hw D.hS D.supp hx₀
    obtain ⟨CB, hCB, hBbd⟩ := D.abs_ctuBS_le hx₀
    refine ⟨C / x₀ ^ 2 + CB, c₀, by positivity, fun {n x} hn hx => ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 (24 * D.S)).trans (hc₀.trans hn)
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
    have hstep := hasym hn hx
    set R := D.cardyVAt (n / 12) (n * x ^ 2 / 3) /
      ((2 * x) ^ (D.w - 1) * besselAs (n * (2 * π * x / 3)))
    set B := ctuBS D.w D.posPart D.negPart x
    have hid : R - D.ampl x = (R - (D.ampl x + B / n)) + B / n := by ring
    rw [hid]
    have h1 : |R - (D.ampl x + B / n)| ≤ (C / x₀ ^ 2) / n := by
      have hx2 : n * x₀ ^ 2 ≤ n ^ 2 * x ^ 2 := by
        have hnx : n ≤ n ^ 2 := by nlinarith only [hn1]
        have hxx : x₀ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hx₀.le hx 2
        exact mul_le_mul hnx hxx (sq_nonneg x₀) (sq_nonneg n)
      calc |R - (D.ampl x + B / n)| ≤ C / (n ^ 2 * x ^ 2) := hstep
        _ ≤ C / (n * x₀ ^ 2) :=
            div_le_div_of_nonneg_left hC (mul_pos hn_pos (pow_pos hx₀ 2)) hx2
        _ = (C / x₀ ^ 2) / n := by ring
    have h2 : |B / n| ≤ CB / n := by
      rw [abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right (hBbd hx) hn_pos.le
    calc |(R - (D.ampl x + B / n)) + B / n|
        ≤ |R - (D.ampl x + B / n)| + |B / n| := abs_add_le _ _
      _ ≤ (C / x₀ ^ 2) / n + CB / n := add_le_add h1 h2
      _ = (C / x₀ ^ 2 + CB) / n := by ring
  · -- (2) Amplitude sandwich on `x ≥ x₀`
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
    refine ⟨?_, D.ampl_le_tv hx_pos.le⟩
    obtain ⟨_, hnp⟩ := nullPoly_exp_bounds D.Q₀ hx₀
    exact (mul_le_mul_of_nonneg_left (hnp hx).1 D.hd.le).trans (D.ampl_ge_nullPoly hx_pos)
  · -- (3) Zero-free disc around `ξ_*` and locally holomorphic Cardy asymptote
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp D.amplC_entire.continuous.continuousAt
      (D.ampl xiStar / 2) (half_pos hA_ξ)
    set r₁ : ℝ := min (1 / 10) (min (xiStar / 2) (δ / 2))
    have hr₁_pos : 0 < r₁ := lt_min (by norm_num) (lt_min (half_pos hξ) (half_pos hδ))
    have hr₁_le : r₁ ≤ min (1 / 10) (xiStar / 2) :=
      min_le_min_left _ (min_le_left _ _)
    refine ⟨r₁, hr₁_pos, hr₁_le, ?_, ?_⟩
    · intro b hb
      have hdist : dist b (xiStar : ℂ) < δ :=
        lt_of_le_of_lt (mem_closedBall.mp hb)
          (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hδ))
      have hnear := hδ' hdist
      rw [D.amplC_ofReal, Complex.dist_eq] at hnear
      have htri : ‖(D.ampl xiStar : ℂ)‖ ≤
          ‖D.amplC b‖ + ‖D.amplC b - (D.ampl xiStar : ℂ)‖ := by
        calc ‖(D.ampl xiStar : ℂ)‖ = ‖D.amplC b - (D.amplC b - (D.ampl xiStar : ℂ))‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
      rw [Complex.norm_real, Real.norm_of_nonneg hA_ξ.le] at htri
      linarith only [hnear, htri]
    · let K : Set ℂ := Metric.closedBall (xiStar : ℂ) r₁
      have hKc : IsCompact K := isCompact_closedBall (xiStar : ℂ) r₁
      have hKre : ∀ b ∈ K, 0 < b.re := fun b hb => by
        have hr_half : r₁ ≤ xiStar / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hdist : ‖b - (xiStar : ℂ)‖ ≤ xiStar / 2 := by
          simpa only [Complex.dist_eq] using (mem_closedBall.mp hb).trans hr_half
        have hre_sub : |b.re - xiStar| ≤ ‖b - (xiStar : ℂ)‖ := by
          simpa only [Complex.sub_re, Complex.ofReal_re] using
            Complex.abs_re_le_norm (b - (xiStar : ℂ))
        have hlow := (abs_le.mp (hre_sub.trans hdist)).1
        linarith only [hlow, hξ]
      have hKne0 : ∀ b ∈ K, b ≠ 0 := fun b hb h0 => by
        have hpos := hKre b hb
        rw [h0, Complex.zero_re] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨c₀, C, hc₀, hC, hasymC⟩ :=
        ctu_weight_signed_complex D.w D.hw D.hS D.supp hKc hKre
      obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (D.continuousOn_ctuBSC hKne0)
      set B' : ℝ := max 0 B
      have hB'_nn : 0 ≤ B' := le_max_left 0 B
      refine ⟨C + B', c₀, add_nonneg hC hB'_nn, fun {n} hn {b} hb => ?_⟩
      have hn1 : 1 ≤ n := (le_max_left 1 (24 * D.S)).trans (hc₀.trans hn)
      have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
      have hstep := hasymC hn hb
      have hasC_eq : besselAsC ((n : ℂ) * (2 * (π : ℂ) * b / 3)) =
          asC ((n : ℂ) * tipL b) := by
        change besselAsC ((n : ℂ) * (2 * (π : ℂ) * b / 3)) = besselAsC ((n : ℂ) * tipL b)
        congr 1; unfold tipL; push_cast; ring
      rw [hasC_eq] at hstep
      set RC : ℂ := D.cardyVCAt (n / 12) ((n : ℂ) * b ^ 2 / 3) /
        ((2 * b) ^ (D.w - 1) * asC ((n : ℂ) * tipL b))
      set BC : ℂ := ctuBSC D.w D.posPart D.negPart b
      have hid : RC - D.amplC b = (RC - (D.amplC b + BC / (n : ℂ))) + BC / (n : ℂ) := by ring
      rw [hid]
      have h1 : ‖RC - (D.amplC b + BC / (n : ℂ))‖ ≤ C / n := by
        have hn2 : n ≤ n ^ 2 := by nlinarith only [hn1]
        exact hstep.trans (div_le_div_of_nonneg_left hC hn_pos hn2)
      have h2 : ‖BC / (n : ℂ)‖ ≤ B' / n := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn_pos.le]
        have hBC : ‖BC‖ ≤ B' := (hB b hb).trans (le_max_right 0 B)
        exact div_le_div_of_nonneg_right hBC hn_pos.le
      calc ‖(RC - (D.amplC b + BC / (n : ℂ))) + BC / (n : ℂ)‖
          ≤ ‖RC - (D.amplC b + BC / (n : ℂ))‖ + ‖BC / (n : ℂ)‖ := norm_add_le _ _
        _ ≤ C / n + B' / n := add_le_add h1 h2
        _ = (C + B') / n := by ring

/-! ### 4. `pmix:weight` (c) test-class comparisons and large-charge independence of `λ` -/

/-- Any test function for the trivial comparison problem `(w, 1)` at charge `D.a` lies in
`D.TestClass`, with `M_D[g] ≤ ‖λ‖_TV M_{(w,1)}[g]`. -/
lemma testClass_of_trivial {g : ℝ → ℝ}
    (hg : Crossing.TestClass (trivialProductProblem D.w D.hw) D.a g) :
    D.TestClass g ∧
      D.cardyNorm g ≤ D.tv * (trivialProductProblem D.w D.hw).cardyNorm D.a g := by
  have hKint : IntegrableOn (fun t => |g t| * kernelK D.w D.a t) (Ioi 0) :=
    hg.int_cardy.congr_fun (fun t _ => by simp only [trivial_cardyV]) measurableSet_Ioi
  have hcont : ContinuousOn (fun t => |g t| * D.cardyV t) (Ioi 0) :=
    (hg.cont.abs.mono Ioi_subset_Ici_self).mul D.continuous_cardyV.continuousOn
  have hint : IntegrableOn (fun t => |g t| * D.cardyV t) (Ioi 0) := by
    refine (hKint.const_mul D.tv).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (D.cardyV_pos ht).le)]
    have hup := mul_le_mul_of_nonneg_left (D.cardyV_le (le_of_lt ht)) (abs_nonneg (g t))
    linarith only [hup]
  refine ⟨⟨hg.cont, hg.int_lift, hg.fourier_odd, hint⟩, ?_⟩
  unfold cardyNorm FixedWeightProblem.cardyNorm
  rw [← integral_const_mul]
  refine setIntegral_mono_on hint
    ((hg.int_cardy.const_mul D.tv)) measurableSet_Ioi fun t ht => ?_
  simp only [trivial_cardyV]
  have hup := mul_le_mul_of_nonneg_left (D.cardyV_le (le_of_lt ht)) (abs_nonneg (g t))
  linarith only [hup]

/-- **`pmix:weight` (c), test-class independence of `λ`** (`positive_mixtures.tex`, Lemma PM.2 (c)):
for every comparison product `Q₀`, there exists `c₀ > 0` such that every general dominated source
`D` with comparison product `Q₀` and `D.cTilde ≥ c₀` satisfies
`D.TestClass g ↔ TestClass Q₀ D.a g ↔ TestClass (w, 1) D.a g`. -/
theorem pmix_weight_c_testClass_dom (Q₀ : FixedWeightProblem) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (D : DominatedSource), D.Q₀ = Q₀ → c₀ ≤ D.cTilde → ∀ {g : ℝ → ℝ},
      (D.TestClass g ↔ Crossing.TestClass D.Q₀ D.a g) ∧
      (D.TestClass g ↔ Crossing.TestClass (trivialProductProblem D.w D.hw) D.a g) := by
  obtain ⟨_, c₀, _, hc₀, hK⟩ := testClass_integral_kernelK_le Q₀
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hc₀
  refine ⟨c₀, hc₀_pos, fun D hDQ hc {g} => ?_⟩
  have hK' : ∀ {g : ℝ → ℝ}, Crossing.TestClass D.Q₀ D.a g →
      IntegrableOn (fun t => |g t| * kernelK D.w D.a t) (Ioi 0) := fun {g} hg => by
    subst hDQ
    have h1 := (hK (c' := D.cTilde) hc (by simpa only [D.cTilde_div_12] using hg)).1
    simpa only [D.hQ₀_w, D.cTilde_div_12] using h1
  have toTriv : Crossing.TestClass D.Q₀ D.a g →
      Crossing.TestClass (trivialProductProblem D.w D.hw) D.a g := fun hg => by
    refine ⟨hg.cont, ?_, ?_, ?_⟩
    · change Integrable (radialLift D.w g)
      rw [← D.hQ₀_w]; exact hg.int_lift
    · change FourierTransform.fourier (radialLift D.w g) = -(radialLift D.w g)
      rw [← D.hQ₀_w]; exact hg.fourier_odd
    · exact (hK' hg).congr_fun (fun t _ => by simp only [trivial_cardyV]) measurableSet_Ioi
  have e1 : D.TestClass g ↔ Crossing.TestClass D.Q₀ D.a g :=
    ⟨fun hg => (D.testClass_toQ₀ hg).1, fun hg => (D.testClass_of_trivial (toTriv hg)).1⟩
  refine ⟨e1, ⟨fun hg => toTriv (e1.mp hg), fun hg => (D.testClass_of_trivial hg).1⟩⟩

/-! ### 5. Bridge to atomic sources via `DominatedSource.ofFloorAt` -/

section AtomicBridge

variable {src : ShiftSource} {Fl : FloorData src} {a : ℝ} {h : Fl.At a}

lemma ofFloorAt_cardyVAt (a' t : ℝ) : (ofFloorAt Fl h).cardyVAt a' t = src.cardyV a' t :=
  src.integral_sub_eq fun r => kernelK src.w (a' - r) t

lemma ofFloorAt_cardyVCAt (a' : ℝ) (t : ℂ) :
    (ofFloorAt Fl h).cardyVCAt a' t = src.cardyVC a' t := by
  apply Complex.ext
  · unfold cardyVCAt cardyVSC sIntC ShiftSource.cardyVC
    have hcont : Continuous fun r : ℝ => kernelKC src.w ((a' - r : ℝ) : ℂ) t :=
      (kernelKC_entire_alpha src.w t).continuous.comp (by fun_prop)
    have hp : Integrable (fun r : ℝ => kernelKC src.w ((a' - r : ℝ) : ℂ) t)
        (ofFloorAt Fl h).posPart :=
      integrable_of_contC (ofFloorAt Fl h).supp.p hcont
    have hn : Integrable (fun r : ℝ => kernelKC src.w ((a' - r : ℝ) : ℂ) t)
        (ofFloorAt Fl h).negPart :=
      integrable_of_contC (ofFloorAt Fl h).supp.n hcont
    change (∫ r, kernelKC src.w ((a' - r : ℝ) : ℂ) t ∂(ofFloorAt Fl h).posPart -
        ∫ r, kernelKC src.w ((a' - r : ℝ) : ℂ) t ∂(ofFloorAt Fl h).negPart).re = _
    rw [Complex.sub_re, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hp, ← Complex.reCLM.integral_comp_comm hn]
    have hsum := src.integral_sub_eq fun r => (kernelKC src.w ((a' - r : ℝ) : ℂ) t).re
    change (∫ r, (kernelKC src.w ((a' - r : ℝ) : ℂ) t).re
        ∂(src.lam).toJordanDecomposition.posPart) -
      (∫ r, (kernelKC src.w ((a' - r : ℝ) : ℂ) t).re
        ∂(src.lam).toJordanDecomposition.negPart) = _
    rw [hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_ofReal_mul]
  · unfold cardyVCAt cardyVSC sIntC ShiftSource.cardyVC
    have hcont : Continuous fun r : ℝ => kernelKC src.w ((a' - r : ℝ) : ℂ) t :=
      (kernelKC_entire_alpha src.w t).continuous.comp (by fun_prop)
    have hp : Integrable (fun r : ℝ => kernelKC src.w ((a' - r : ℝ) : ℂ) t)
        (ofFloorAt Fl h).posPart :=
      integrable_of_contC (ofFloorAt Fl h).supp.p hcont
    have hn : Integrable (fun r : ℝ => kernelKC src.w ((a' - r : ℝ) : ℂ) t)
        (ofFloorAt Fl h).negPart :=
      integrable_of_contC (ofFloorAt Fl h).supp.n hcont
    change (∫ r, kernelKC src.w ((a' - r : ℝ) : ℂ) t ∂(ofFloorAt Fl h).posPart -
        ∫ r, kernelKC src.w ((a' - r : ℝ) : ℂ) t ∂(ofFloorAt Fl h).negPart).im = _
    rw [Complex.sub_im, ← Complex.imCLM_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm hp, ← Complex.imCLM.integral_comp_comm hn]
    have hsum := src.integral_sub_eq fun r => (kernelKC src.w ((a' - r : ℝ) : ℂ) t).im
    change (∫ r, (kernelKC src.w ((a' - r : ℝ) : ℂ) t).im
        ∂(src.lam).toJordanDecomposition.posPart) -
      (∫ r, (kernelKC src.w ((a' - r : ℝ) : ℂ) t).im
        ∂(src.lam).toJordanDecomposition.negPart) = _
    rw [hsum, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.im_ofReal_mul]

end AtomicBridge

end FormalResearch.ModularBootstrap.Duality.DominatedSource

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_weight_a_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_weight_a_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_weight_b_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_weight_b_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_weight_c_testClass_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_weight_c_testClass_dom
