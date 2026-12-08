module

public import FormalResearch.ModularBootstrap.Mixtures.Source
public import FormalResearch.ModularBootstrap.WeightAxioms.Axioms

/-!
# Cardy asymptotes of a shift source (`pmix:weight` (b))

`pmix:weight` (b) (`positive_mixtures.tex`, Lemma PM.2 (b)): for every fixed `x₀ > 0`, uniformly on `x ≥ x₀`,
`V_mix(n x²/3) = (2x)^{w-1} as(n L(x)) [A(x) + ε_mix(x)]`, `|ε_mix| ≤ C_{x₀}/n`, and the same holomorphically
on a disc about `ξ_*`, with `A(b) = ∫ e^{-4π r b} dλ(r)`.

For a general finite signed Borel measure `λ = μp - μn` on `[0, S]` this is the absolute Cardy expansion
`ctu:V-exp-A` (`FiveTerm.CtuWeightMeasure.ctu_weight_signed`, `ctu_weight_signed_complex`) together with a uniform bound
on its first-order coefficient `B` (`ctuBS`, `ctuBSC`) on `x ≥ x₀`, resp. on a compact box.

* `ShiftSource.cardyVC`: the entire extension of `V_a` to complex `t`.
* `ShiftSource.real_asymp`, `ShiftSource.complex_asymp`: the source asymptotes, for charges `c' ≥ c₀` with
  `c₀ ≥ max 1 (24 S)` (real) resp. on the sectorial box `Box m₀ M₀` (complex).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.Bessel
  FormalResearch.ModularBootstrap.ComplexBessel FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
  FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure

/-- The box on which the complex asymptote is controlled (`cardyErrC_bound_on_box`). -/
def Box (m₀ M₀ : ℝ) : Set ℂ := {b : ℂ | m₀ ≤ b.re ∧ |b.im| ≤ b.re ∧ ‖b‖ ≤ M₀}

lemma isCompact_Box (m₀ M₀ : ℝ) : IsCompact (Box m₀ M₀) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : Box m₀ M₀ = {b : ℂ | m₀ ≤ b.re} ∩ {b : ℂ | |b.im| ≤ b.re} ∩ {b : ℂ | ‖b‖ ≤ M₀} := by
      ext b; simp [Box, and_assoc]
    rw [this]
    exact ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) Complex.continuous_re)).inter
      (isClosed_le continuous_norm continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := M₀)).subset fun b hb => by
      simpa using hb.2.2

/-! ### The one-factor product `Q = 1 - q^r` -/

/-- The one-factor fixed-weight problem `Q(q) = 1 - q^r` (`m = 1`, `μ = r > 0`). -/
def oneShift (w : ℕ) (hw : 1 ≤ w) (r : ℝ) (hr : 0 < r) : FixedWeightProblem where
  w := w
  hw := hw
  m := 1
  μ := fun _ => r
  hμ := fun _ => hr

private lemma univ_finset_fin_one : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide

private lemma univ_finset_fin_zero : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide

lemma oneShift_totalShift (w : ℕ) (hw : 1 ≤ w) {r : ℝ} (hr : 0 < r) :
    (oneShift w hw r hr).totalShift = r := by
  unfold FixedWeightProblem.totalShift oneShift
  simp

lemma oneShift_cardyV (w : ℕ) (hw : 1 ≤ w) {r : ℝ} (hr : 0 < r) (a t : ℝ) :
    (oneShift w hw r hr).cardyV a t = kernelK w a t - kernelK w (a - r) t := by
  unfold FixedWeightProblem.cardyV
  show ∑ s : Finset (Fin 1), (-1 : ℝ) ^ s.card * kernelK w (a - ∑ l ∈ s, r) t = _
  rw [univ_finset_fin_one, Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg]

lemma oneShift_nullPoly (w : ℕ) (hw : 1 ≤ w) {r : ℝ} (hr : 0 < r) (q : ℝ) :
    (oneShift w hw r hr).nullPoly q = 1 - q ^ r := by
  unfold FixedWeightProblem.nullPoly oneShift
  simp

lemma oneShift_cardyVC (w : ℕ) (hw : 1 ≤ w) {r : ℝ} (hr : 0 < r) (a : ℝ) (t : ℂ) :
    cardyVC (oneShift w hw r hr) a t = kernelKC w (a : ℂ) t - kernelKC w ((a - r : ℝ) : ℂ) t := by
  unfold cardyVC
  show ∑ s : Finset (Fin 1), (-1 : ℂ) ^ s.card * kernelKC w ((a - ∑ l ∈ s, r : ℝ) : ℂ) t = _
  rw [univ_finset_fin_one, Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg]

lemma oneShift_nullPolyExpC (w : ℕ) (hw : 1 ≤ w) {r : ℝ} (hr : 0 < r) (b : ℂ) :
    nullPolyExpC (oneShift w hw r hr) b = 1 - Complex.exp (-4 * (Real.pi : ℂ) * (r : ℂ) * b) := by
  unfold nullPolyExpC oneShift
  simp

@[simp] lemma trivialProductProblem_w (w : ℕ) (hw : 1 ≤ w) : (trivialProductProblem w hw).w = w := rfl

lemma trivial_cardyV (w : ℕ) (hw : 1 ≤ w) (a t : ℝ) :
    (trivialProductProblem w hw).cardyV a t = kernelK w a t := by
  unfold FixedWeightProblem.cardyV
  show ∑ s : Finset (Fin 0), (-1 : ℝ) ^ s.card * kernelK w (a - ∑ l ∈ s, (Fin.elim0 l : ℝ)) t = _
  rw [univ_finset_fin_zero, Finset.sum_singleton]
  simp

lemma trivial_cardyVC (w : ℕ) (hw : 1 ≤ w) (a : ℝ) (t : ℂ) :
    cardyVC (trivialProductProblem w hw) a t = kernelKC w (a : ℂ) t := by
  unfold cardyVC
  show ∑ s : Finset (Fin 0), (-1 : ℂ) ^ s.card *
    kernelKC w ((a - ∑ l ∈ s, (Fin.elim0 l : ℝ) : ℝ) : ℂ) t = _
  rw [univ_finset_fin_zero, Finset.sum_singleton]
  simp

lemma trivial_nullPolyExpC (w : ℕ) (hw : 1 ≤ w) (b : ℂ) :
    nullPolyExpC (trivialProductProblem w hw) b = 1 := by
  unfold nullPolyExpC trivialProductProblem
  simp

/-! ### The complex Cardy weight -/

namespace ShiftSource

variable (src : ShiftSource)

/-- Entire extension of `V_a` to complex `t`. -/
noncomputable def cardyVC (a : ℝ) (t : ℂ) : ℂ :=
  cardyVSC src.w src.μp src.μn a t

lemma cardyVC_ofReal (a t : ℝ) : src.cardyVC a (t : ℂ) = (src.cardyV a t : ℂ) := by
  unfold cardyVC cardyVSC sIntC cardyV cardyVS sInt
  have hfun : (fun r : ℝ => kernelKC src.w ((a - r : ℝ) : ℂ) (t : ℂ)) =
      fun r : ℝ => Complex.ofRealCLM (kernelK src.w (a - r) t) := by
    ext r
    simp only [Complex.ofRealCLM_apply, kernelKC_ofReal src.w src.hw]
  have hcont : Continuous fun r : ℝ => kernelK src.w (a - r) t :=
    (continuous_kernelK_alpha src.w t).comp (continuous_const.sub continuous_id)
  rw [hfun, Complex.ofReal_sub,
    Complex.ofRealCLM.integral_comp_comm (src.integrable_p hcont),
    Complex.ofRealCLM.integral_comp_comm (src.integrable_n hcont)]
  simp only [Complex.ofRealCLM_apply]

private lemma differentiable_int_besselSC {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 src.S) (a' : ℝ) :
    Differentiable ℂ fun t : ℂ =>
      ∫ r, besselSC (src.w - 1) (4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) * t) ∂μ := by
  intro t₀
  let G : ℝ → ℂ → ℂ := fun r t =>
    4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) *
      deriv (besselSC (src.w - 1)) (4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) * t)
  have hS_entire : Differentiable ℂ (besselSC (src.w - 1)) := besselSC_entire (src.w - 1)
  have hS'_cont : Continuous (deriv (besselSC (src.w - 1))) :=
    (hS_entire.contDiff (n := 1)).continuous_deriv le_rfl
  have hG_cont : Continuous (Function.uncurry G) := by
    change Continuous fun p : ℝ × ℂ =>
      4 * (π : ℂ) ^ 2 * ((a' - p.1 : ℝ) : ℂ) *
        deriv (besselSC (src.w - 1)) (4 * (π : ℂ) ^ 2 * ((a' - p.1 : ℝ) : ℂ) * p.2)
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_fst)))).mul
      (hS'_cont.comp (((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_fst)))).mul continuous_snd))
  let K : Set (ℝ × ℂ) := Icc 0 src.S ×ˢ Metric.closedBall t₀ 1
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall t₀ 1)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hG_cont.continuousOn
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t r => besselSC (src.w - 1) (4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) * t))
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
lemma cardyVC_entire (a' : ℝ) : Differentiable ℂ (src.cardyVC a') := by
  have heq : src.cardyVC a' = fun t : ℂ =>
      (2 * (π : ℂ) * t) ^ (src.w - 1) *
        ((∫ r, besselSC (src.w - 1) (4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) * t) ∂src.μp) -
          ∫ r, besselSC (src.w - 1) (4 * (π : ℂ) ^ 2 * ((a' - r : ℝ) : ℂ) * t) ∂src.μn) := by
    ext t
    unfold cardyVC cardyVSC sIntC kernelKC
    rw [integral_const_mul, integral_const_mul]
    ring
  rw [heq]
  exact ((differentiable_const _ |>.mul differentiable_id).pow (src.w - 1)).mul
    ((src.differentiable_int_besselSC src.supp.p a').sub
      (src.differentiable_int_besselSC src.supp.n a'))


end ShiftSource

lemma ofProblem_cardyVC (prob : FixedWeightProblem) (a : ℝ) (t : ℂ) :
    (ShiftSource.ofProblem prob).cardyVC a t = cardyVC prob a t := by
  unfold ShiftSource.cardyVC ShiftSource.ofProblem ShiftSource.ofAtoms cardyVC cardyVSC
  rw [sIntC_atoms]
  refine Finset.sum_congr rfl fun s _ => ?_
  push_cast
  rfl

namespace ShiftSource

variable (src : ShiftSource)

/-! ### The first-order coefficient `B` is uniformly bounded -/

private lemma abs_ctuBS_le {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ CB : ℝ, 0 ≤ CB ∧ ∀ {x : ℝ}, x₀ ≤ x →
      |ctuBS src.w src.μp src.μn x| ≤ CB := by
  set C₁ : ℝ := (6 * ((src.w - 1 : ℕ) : ℝ) + 3) / (4 * π) * (4 * π * src.S * src.tv)
  set C₂ : ℝ := 3 * src.S * src.tv
  set C₃ : ℝ := |4 * ((src.w - 1 : ℕ) : ℝ) ^ 2 - 1| / (16 * π * x₀ / 3) * src.tv
  have hC₁ : 0 ≤ C₁ := by positivity [Real.pi_pos, src.hS, src.tv_nonneg]
  have hC₂ : 0 ≤ C₂ := by positivity [src.hS, src.tv_nonneg]
  have hC₃ : 0 ≤ C₃ := by positivity [Real.pi_pos, hx₀, src.tv_nonneg]
  refine ⟨C₁ + C₂ + C₃, by linarith only [hC₁, hC₂, hC₃], fun {x} hx => ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  unfold ctuBS
  have hd1 : |-(6 * ((src.w - 1 : ℕ) : ℝ) + 3) / (4 * π) * deriv (ampA src.μp src.μn) x| ≤ C₁ := by
    have hcoeff : |-(6 * ((src.w - 1 : ℕ) : ℝ) + 3) / (4 * π)| =
        (6 * ((src.w - 1 : ℕ) : ℝ) + 3) / (4 * π) := by
      rw [neg_div, abs_neg, abs_of_pos (by positivity [Real.pi_pos])]
    rw [abs_mul, hcoeff]
    exact mul_le_mul_of_nonneg_left (src.abs_deriv_ampl_le hx_pos.le) (by positivity [Real.pi_pos])
  have hd2 : |18 * (2 * π * x / 3) / (16 * π ^ 2) * deriv (deriv (ampA src.μp src.μn)) x| ≤ C₂ := by
    rw [deriv_deriv_ampA src.supp x]
    have hsimp : 18 * (2 * π * x / 3) / (16 * π ^ 2) = 3 * x / (4 * π) := by
      have hπ : π ≠ 0 := Real.pi_ne_zero
      field_simp; ring
    rw [hsimp, abs_mul, abs_of_pos (by positivity [Real.pi_pos, hx_pos] : 0 < 3 * x / (4 * π))]
    have hs : |sInt src.μp src.μn fun r => (-4 * π * r) ^ 2 * Real.exp (-4 * π * r * x)| ≤
        (4 * π * src.S / x) * src.tv := by
      have h := abs_sInt_le src.supp
        (f := fun r => (-4 * π * r) ^ 2 * Real.exp (-4 * π * r * x))
        (ε := 4 * π * src.S / x) fun r hr => by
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
              ≤ (4 * π * src.S) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (by positivity [Real.pi_pos]))
                  hprod_le (mul_nonneg hu_nn (Real.exp_pos _).le) (by positivity [Real.pi_pos, src.hS])
            _ = 4 * π * src.S := mul_one _
      exact h
    calc 3 * x / (4 * π) *
          |sInt src.μp src.μn fun r => (-4 * π * r) ^ 2 * Real.exp (-4 * π * r * x)|
        ≤ 3 * x / (4 * π) * (4 * π * src.S / x * src.tv) :=
          mul_le_mul_of_nonneg_left hs (by positivity [Real.pi_pos, hx_pos])
      _ = C₂ := by
          dsimp [C₂]
          have hπ : π ≠ 0 := Real.pi_ne_zero
          have hx0' : x ≠ 0 := hx_pos.ne'
          field_simp
  have hd3 : |(4 * ((src.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (8 * (2 * π * x / 3)) *
      ampA src.μp src.μn x| ≤ C₃ := by
    have hden_eq : 8 * (2 * π * x / 3) = 16 * π * x / 3 := by ring
    have hden0_pos : 0 < 16 * π * x₀ / 3 := by positivity [Real.pi_pos, hx₀]
    have hden_le : 16 * π * x₀ / 3 ≤ 16 * π * x / 3 := by
      have hπ : 0 ≤ 16 * π / 3 := by positivity [Real.pi_pos]
      nlinarith only [hπ, hx]
    rw [hden_eq, abs_mul, abs_div, abs_of_pos (lt_of_lt_of_le hden0_pos hden_le)]
    exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hden0_pos hden_le)
      (src.abs_ampl_le hx_pos.le) (abs_nonneg _) (by positivity [hden0_pos])
  set t1 := -(6 * ((src.w - 1 : ℕ) : ℝ) + 3) / (4 * π) * deriv (ampA src.μp src.μn) x
  set t2 := 18 * (2 * π * x / 3) / (16 * π ^ 2) * deriv (deriv (ampA src.μp src.μn)) x
  set t3 := (4 * ((src.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (8 * (2 * π * x / 3)) * ampA src.μp src.μn x
  have htri1 : |t1 - t2 - t3| ≤ |t1 - t2| + |t3| := abs_sub _ _
  have htri2 : |t1 - t2| ≤ |t1| + |t2| := abs_sub _ _
  linarith only [htri1, htri2, hd1, hd2, hd3]

private lemma continuousOn_ctuBSC {K : Set ℂ} (hK : ∀ b ∈ K, b ≠ 0) :
    ContinuousOn (ctuBSC src.w src.μp src.μn) K := by
  have hA0 : Continuous (ampAC src.μp src.μn) := src.amplC_entire.continuous
  have hA1 : Continuous (deriv (ampAC src.μp src.μn)) := by
    rw [deriv_ampAC src.supp]
    have hd : Differentiable ℂ fun b : ℂ => sIntC src.μp src.μn fun r =>
        ((-4 * π * r : ℝ) : ℂ) * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) := fun b => by
      have h := hasDerivAt_sIntC_exp src.supp 1 b
      simp only [pow_one] at h
      exact h.differentiableAt
    exact hd.continuous
  have hA2 : Continuous (deriv (deriv (ampAC src.μp src.μn))) := by
    have heq : deriv (deriv (ampAC src.μp src.μn)) =
        fun b : ℂ => sIntC src.μp src.μn fun r =>
          ((-4 * π * r : ℝ) : ℂ) ^ 2 * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) :=
      funext (deriv_deriv_ampAC src.supp)
    rw [heq]
    have hd : Differentiable ℂ fun b : ℂ => sIntC src.μp src.μn fun r =>
        ((-4 * π * r : ℝ) : ℂ) ^ 2 * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) := fun b =>
      (hasDerivAt_sIntC_exp src.supp 2 b).differentiableAt
    exact hd.continuous
  unfold ctuBSC
  have hc1 : ContinuousOn (fun b : ℂ =>
      -(6 * (((src.w - 1 : ℕ) : ℝ) : ℂ) + 3) / (4 * (π : ℂ)) *
        deriv (ampAC src.μp src.μn) b) K :=
    continuousOn_const.mul hA1.continuousOn
  have hc2 : ContinuousOn (fun b : ℂ =>
      18 * (2 * (π : ℂ) * b / 3) / (16 * (π : ℂ) ^ 2) *
        deriv (deriv (ampAC src.μp src.μn)) b) K :=
    ((continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).div_const (3 : ℂ))).div_const
      (16 * (π : ℂ) ^ 2)).mul hA2.continuousOn
  have hc3 : ContinuousOn (fun b : ℂ =>
      (4 * (((src.w - 1 : ℕ) : ℝ) : ℂ) ^ 2 - 1) / (8 * (2 * (π : ℂ) * b / 3)) *
        ampAC src.μp src.μn b) K := by
    refine (continuousOn_const.div
      (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).div_const (3 : ℂ))) ?_).mul
      hA0.continuousOn
    intro b hb
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hb0 : b ≠ 0 := hK b hb
    exact mul_ne_zero (by norm_num)
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hπ) hb0) (by norm_num))
  exact (hc1.sub hc2).sub hc3


/-- **`pmix:weight` (b), real line** (`pmix:Vasym`): for every `x₀ > 0` and `S ≥ S_λ` there are `C` and `c₁ ≥ max 1 (24 S)`
with, for all `c' ≥ c₁` and `x ≥ x₀`,
`|V(c' x²/3) / ((2x)^{w-1} as(c' L(x))) - A(x)| ≤ C / c'`. -/
theorem real_asymp {S : ℝ} (hS : src.S ≤ S) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C c₁ : ℝ, max 1 (24 * S) ≤ c₁ ∧ 0 ≤ C ∧ ∀ {c' x : ℝ}, c₁ ≤ c' → x₀ ≤ x →
      |src.cardyV (c' / 12) (c' * x ^ 2 / 3) /
          ((2 * x) ^ (src.w - 1) * besselAs (c' * (2 * Real.pi * x / 3))) - src.ampl x| ≤ C / c' := by
  obtain ⟨c₀, C, hc₀, hC, hasym⟩ := ctu_weight_signed src.w src.hw src.hS src.supp hx₀
  obtain ⟨CB, hCB, hBbd⟩ := src.abs_ctuBS_le hx₀
  refine ⟨C / x₀ ^ 2 + CB, max c₀ (max 1 (24 * S)), le_max_right _ _, by positivity,
    fun {n x} hn hx => ?_⟩
  have hn₀ : c₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_left 1 (24 * src.S)).trans (hc₀.trans hn₀)
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  have hstep := hasym hn₀ hx
  set R := src.cardyV (n / 12) (n * x ^ 2 / 3) /
    ((2 * x) ^ (src.w - 1) * besselAs (n * (2 * π * x / 3)))
  set B := ctuBS src.w src.μp src.μn x
  have hid : R - src.ampl x = (R - (src.ampl x + B / n)) + B / n := by ring
  rw [hid]
  have h1 : |R - (src.ampl x + B / n)| ≤ (C / x₀ ^ 2) / n := by
    have hx2 : n * x₀ ^ 2 ≤ n ^ 2 * x ^ 2 := by
      have hnx : n ≤ n ^ 2 := by nlinarith only [hn1]
      have hxx : x₀ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hx₀.le hx 2
      exact mul_le_mul hnx hxx (sq_nonneg x₀) (sq_nonneg n)
    calc |R - (src.ampl x + B / n)| ≤ C / (n ^ 2 * x ^ 2) := hstep
      _ ≤ C / (n * x₀ ^ 2) :=
          div_le_div_of_nonneg_left hC (mul_pos hn_pos (pow_pos hx₀ 2)) hx2
      _ = (C / x₀ ^ 2) / n := by ring
  have h2 : |B / n| ≤ CB / n := by
    rw [abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (hBbd hx) hn_pos.le
  calc |(R - (src.ampl x + B / n)) + B / n|
      ≤ |R - (src.ampl x + B / n)| + |B / n| := abs_add_le _ _
    _ ≤ (C / x₀ ^ 2) / n + CB / n := add_le_add h1 h2
    _ = (C / x₀ ^ 2 + CB) / n := by ring

/-- **`pmix:weight` (b), complex box** (holomorphic form of `pmix:Vasym`): for every box `Box m₀ M₀` and `S ≥ S_λ`
there are `C, c₀ ≥ max 1 (24 S)` with, for all `c' ≥ c₀` and `b` in the box,
`‖V_C(c' b²/3) / ((2b)^{w-1} as(c' L(b))) - A(b)‖ ≤ C / c'`. -/
theorem complex_asymp {S : ℝ} (hS : src.S ≤ S) {m₀ M₀ : ℝ} (hm : 0 < m₀) (hM : 0 ≤ M₀) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ max 1 (24 * S) ≤ c₀ ∧ ∀ {c' : ℝ}, c₀ ≤ c' → ∀ {b : ℂ}, b ∈ Box m₀ M₀ →
      ‖src.cardyVC (c' / 12) ((c' : ℂ) * b ^ 2 / 3) /
          ((2 * b) ^ (src.w - 1) * asC ((c' : ℂ) * tipL b)) - src.amplC b‖ ≤ C / c' := by
  have hKc : IsCompact (Box m₀ M₀) := isCompact_Box m₀ M₀
  have hKre : ∀ b ∈ Box m₀ M₀, 0 < b.re := fun b hb => lt_of_lt_of_le hm hb.1
  have hKne0 : ∀ b ∈ Box m₀ M₀, b ≠ 0 := fun b hb h0 => by
    have hpos := hKre b hb
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨c₀, C, hc₀, hC, hasymC⟩ :=
    ctu_weight_signed_complex src.w src.hw src.hS src.supp hKc hKre
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (src.continuousOn_ctuBSC hKne0)
  set B' : ℝ := max 0 B
  have hB'_nn : 0 ≤ B' := le_max_left 0 B
  refine ⟨C + B', max c₀ (max 1 (24 * S)), add_nonneg hC hB'_nn, le_max_right _ _,
    fun {n} hn {b} hb => ?_⟩
  have hn₀ : c₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_left 1 (24 * src.S)).trans (hc₀.trans hn₀)
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  have hstep := hasymC hn₀ hb
  have hasC_eq : besselAsC ((n : ℂ) * (2 * (π : ℂ) * b / 3)) =
      asC ((n : ℂ) * tipL b) := by
    change besselAsC ((n : ℂ) * (2 * (π : ℂ) * b / 3)) = besselAsC ((n : ℂ) * tipL b)
    congr 1; unfold tipL; push_cast; ring
  rw [hasC_eq] at hstep
  set RC : ℂ := src.cardyVC (n / 12) ((n : ℂ) * b ^ 2 / 3) /
    ((2 * b) ^ (src.w - 1) * asC ((n : ℂ) * tipL b))
  set BC : ℂ := ctuBSC src.w src.μp src.μn b
  have hid : RC - src.amplC b = (RC - (src.amplC b + BC / (n : ℂ))) + BC / (n : ℂ) := by ring
  rw [hid]
  have h1 : ‖RC - (src.amplC b + BC / (n : ℂ))‖ ≤ C / n := by
    have hn2 : n ≤ n ^ 2 := by nlinarith only [hn1]
    exact hstep.trans (div_le_div_of_nonneg_left hC hn_pos hn2)
  have h2 : ‖BC / (n : ℂ)‖ ≤ B' / n := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn_pos.le]
    have hBC : ‖BC‖ ≤ B' := (hB b hb).trans (le_max_right 0 B)
    exact div_le_div_of_nonneg_right hBC hn_pos.le
  calc ‖(RC - (src.amplC b + BC / (n : ℂ))) + BC / (n : ℂ)‖
      ≤ ‖RC - (src.amplC b + BC / (n : ℂ))‖ + ‖BC / (n : ℂ)‖ := norm_add_le _ _
    _ ≤ C / n + B' / n := add_le_add h1 h2
    _ = (C + B') / n := by ring

end ShiftSource

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ShiftSource.real_asymp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShiftSource.real_asymp

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ShiftSource.complex_asymp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShiftSource.complex_asymp

end FormalResearch.ModularBootstrap.Mixtures
