module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity
public import FormalResearch.ModularBootstrap.WeightAxioms.ComplexAsymptotics

/-! The smooth relative Cardy error on compact positive (x)-intervals. -/

@[expose] public section

open Set Metric Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy

open UpperDesign OuterStrip UpperE3 UpperA5WindowDensity WeightAxioms Crossing

/-- General-weight relative Cardy error `Re(cardyErrC D.prob c x) / Q_D(e^{-4πx})`
(`cts:upper-vac`, `n1:L4`(f)). -/
noncomputable def windowCardyRelativeOf (D : UpperDatum) (c x : ℝ) : ℝ :=
  (cardyErrC D.prob c (x : ℂ)).re / D.prob.nullPoly (Real.exp (-(4 * π * x)))

noncomputable def windowCardyRelative (c x : ℝ) : ℝ :=
  (cardyErrC virasoroProblem c (x : ℂ)).re / Qfun x

lemma windowCardyRelativeOf_virasoro :
    windowCardyRelativeOf virasoroUpperDatum = windowCardyRelative := by
  ext c x
  unfold windowCardyRelativeOf windowCardyRelative
  simp [virasoroUpperDatum, Crossing.virasoroProblem_nullPoly, Qfun]

/-- Positivity of `prob.nullPoly (exp(-(4π x)))` for `x > 0`. -/
lemma nullPoly_exp_pos (prob : FixedWeightProblem) {x : ℝ} (hx : 0 < x) :
    0 < prob.nullPoly (Real.exp (-(4 * π * x))) :=
  prob.nullPoly_pos (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))

/-- Product form of `prob.nullPoly (exp(-(4π x)))`. -/
lemma nullPoly_exp_eq_prod (prob : FixedWeightProblem) (x : ℝ) :
    prob.nullPoly (Real.exp (-(4 * π * x))) =
      ∏ l : Fin prob.m, (1 - Real.exp (-(4 * π * prob.μ l * x))) := by
  unfold FixedWeightProblem.nullPoly
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← Real.exp_mul]
  congr 2; ring

/-- Smoothness of `x ↦ prob.nullPoly (exp(-(4π x)))` on `ℝ` (`n1:L4`(f)). -/
lemma nullPoly_exp_contDiff (prob : FixedWeightProblem) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ => prob.nullPoly (Real.exp (-(4 * π * x)))) := by
  have heq : (fun x : ℝ => prob.nullPoly (Real.exp (-(4 * π * x)))) =
      fun x : ℝ => ∏ l : Fin prob.m, (1 - Real.exp (-(4 * π * prob.μ l * x))) :=
    funext (nullPoly_exp_eq_prod prob)
  rw [heq]
  fun_prop

/-- Exact general-weight Cardy density with a relative remainder (`cts:upper-vac`, `ctu:V-exp`,
`n1:L4`(f)). -/
theorem window_cardy_relative_eqOf (D : UpperDatum) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    VkerOf D c (c * x ^ 2 / 3) * Real.exp (-(c * Lfun x)) * (2 * c * x / 3) / FcOf D c =
      windowCardyDensityOf D c x * (1 + windowCardyRelativeOf D c x) := by
  let v := VkerOf D c (c * x ^ 2 / 3)
  let z := c * Lfun x
  let a := Real.exp z / √(2 * π * z)
  let Q := D.prob.nullPoly (Real.exp (-(4 * π * x)))
  let P := (2 * x) ^ (D.prob.w - 1)
  have hz : 0 < z := by dsimp only [z]; unfold Lfun; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  have hQpos : 0 < Q := nullPoly_exp_pos D.prob hx
  have hPpos : 0 < P := by dsimp only [P]; positivity
  have hcarg : (c : ℂ) * tipL (x : ℂ) = (z : ℂ) := by
    dsimp only [z, tipL, Lfun]
    push_cast
    ring
  have has : asC ((c : ℂ) * tipL (x : ℂ)) = (a : ℂ) := by
    rw [hcarg]
    unfold asC a
    have hbase : (2 : ℂ) * (π : ℂ) * (z : ℂ) = ((2 * π * z : ℝ) : ℂ) := by push_cast; rfl
    rw [hbase, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    push_cast
    rfl
  have hv : cardyVC D.prob (c / 12) ((c : ℂ) * (x : ℂ) ^ 2 / 3) = (v : ℂ) := by
    rw [show (c : ℂ) * (x : ℂ) ^ 2 / 3 = ((c * x ^ 2 / 3 : ℝ) : ℂ) by push_cast; rfl,
      cardyVC_ofReal]
    rfl
  have hQ : nullPolyExpC D.prob (x : ℂ) = (Q : ℂ) := by
    rw [nullPolyExpC_ofReal]
    dsimp only [Q]
    congr 3; ring
  have hP : (2 * (x : ℂ)) ^ (D.prob.w - 1) = (P : ℂ) := by
    dsimp only [P]; push_cast; rfl
  have hErr : (cardyErrC D.prob c (x : ℂ)).re = v / (P * a) - Q := by
    unfold cardyErrC
    rw [hv, has, hQ, hP, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_sub,
      Complex.ofReal_re]
  unfold windowCardyRelativeOf windowCardyDensityOf
  rw [hErr]
  change v * Real.exp (-z) * (2 * c * x / 3) / FcOf D c =
    P * Q / √(2 * π * z) * (2 * c * x / 3) / FcOf D c * (1 + (v / (P * a) - Q) / Q)
  have he : 1 + (v / (P * a) - Q) / Q = v / (P * a) / Q := by
    field_simp [hQpos.ne']
    ring
  rw [he]
  dsimp only [a]
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero _, hQpos.ne', hPpos.ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π * z)).ne']

/-- The exact Cardy density with a relative remainder. -/
theorem window_cardy_relative_eq {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Vker c (c * x ^ 2 / 3) * Real.exp (-(c * Lfun x)) * (2 * c * x / 3) / FcVir c =
      windowCardyDensity c x * (1 + windowCardyRelative c x) := by
  have h := window_cardy_relative_eqOf virasoroUpperDatum hc hx
  rwa [VkerOf_virasoro, FcOf_virasoro, windowCardyDensityOf_virasoro,
    windowCardyRelativeOf_virasoro] at h

/-- The general-weight relative Cardy error and its first derivative are uniformly
`O(c⁻¹)` on each compact positive interval `[a, b] ⊂ (0, ∞)` (`cts:upper-vac`, `n1:L4`(f)). -/
theorem window_cardy_c1Of (D : UpperDatum) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C c₀ : ℝ, 0 < C ∧ 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      ∀ x ∈ Icc a b, DifferentiableAt ℝ (windowCardyRelativeOf D c) x ∧
        |windowCardyRelativeOf D c x| + |deriv (windowCardyRelativeOf D c) x| ≤ C / c := by
  obtain ⟨ε, hε, C, c₀, hC, hc₀, hval, hder⟩ :=
    cardyComplexExpansion D.prob (Icc a b) isCompact_Icc (fun _ hx => ha.trans_le hx.1)
  obtain ⟨C₁, hC₁, hder'⟩ := hder 1
  let Q : ℝ → ℝ := fun x => D.prob.nullPoly (Real.exp (-(4 * π * x)))
  have hq : ContDiff ℝ 2 Q := nullPoly_exp_contDiff D.prob 2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hq.continuous_deriv (by norm_num)).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB a ⟨le_rfl, hab⟩)
  have hqa : 0 < Q a := nullPoly_exp_pos D.prob ha
  obtain ⟨_, hQbounds⟩ := nullPoly_exp_bounds D.prob ha
  refine ⟨1 + (C + C₁) / Q a + C * B / Q a ^ 2, c₀, by positivity,
    (le_max_left _ _).trans hc₀, ?_⟩
  intro c hc x hx
  have hc0 : 0 < c := zero_lt_one.trans_le ((le_max_left _ _).trans (hc₀.trans hc))
  have hx0 : 0 < x := ha.trans_le hx.1
  have hqx : 0 < Q x := nullPoly_exp_pos D.prob hx0
  have hqa' : Q a ≤ Q x := by
    have := (hQbounds hx.1).1
    simpa only [Q, show -4 * π * a = -(4 * π * a) by ring, show -4 * π * x = -(4 * π * x) by ring]
      using this
  let E : ℝ → ℝ := fun x => (cardyErrC D.prob c (x : ℂ)).re
  have hdiff : DifferentiableAt ℂ (cardyErrC D.prob c) (x : ℂ) :=
    (cardyErrC_differentiableOn D.prob hc0).differentiableAt
      (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds
        (by change 0 < (x : ℂ).re; rwa [Complex.ofReal_re]))
  have hd := hdiff.hasDerivAt.real_of_complex
  have hQ := ((hq.differentiable (by norm_num)) x).hasDerivAt
  have hratio := hd.div hQ hqx.ne'
  change HasDerivAt (windowCardyRelativeOf D c) _ x at hratio
  refine ⟨hratio.differentiableAt, ?_⟩
  have hval' := (Complex.abs_re_le_norm _).trans
    (hval hc (x : ℂ) ⟨x, hx, by rw [sub_self, norm_zero]; exact hε⟩)
  have hder'' := (Complex.abs_re_le_norm _).trans (hder' hc x hx)
  rw [iteratedDeriv_one] at hder''
  have hB' := hB x hx
  rw [Real.norm_eq_abs] at hB'
  have hqBound : 0 < Q a ^ 2 := pow_pos hqa 2
  have hr₀ : |windowCardyRelativeOf D c x| ≤ C / c / Q a := by
    unfold windowCardyRelativeOf
    rw [abs_div, abs_of_pos hqx]
    exact (div_le_div_of_nonneg_right hval' hqx.le).trans
      (div_le_div_of_nonneg_left (by positivity) hqa hqa')
  have hr₁ : |deriv (windowCardyRelativeOf D c) x| ≤ C₁ / c / Q a + (C / c * B) / Q a ^ 2 := by
    rw [hratio.deriv]
    change |((deriv (cardyErrC D.prob c) (x : ℂ)).re * Q x - E x * deriv Q x) / Q x ^ 2| ≤ _
    rw [sub_div, show (deriv (cardyErrC D.prob c) (x : ℂ)).re * Q x / Q x ^ 2 =
        (deriv (cardyErrC D.prob c) (x : ℂ)).re / Q x by field_simp]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_mul, abs_of_pos hqx, abs_of_pos (pow_pos hqx 2)]
    exact add_le_add
      ((div_le_div_of_nonneg_right hder'' hqx.le).trans (div_le_div_of_nonneg_left (by positivity) hqa hqa'))
      ((div_le_div_of_nonneg_right (mul_le_mul hval' hB' (abs_nonneg _) (by positivity)) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hqBound (pow_le_pow_left₀ hqa.le hqa' 2)))
  refine (add_le_add hr₀ hr₁).trans ?_
  have hnonneg : 0 ≤ 1 / c := by positivity
  simp only [div_eq_mul_inv] at hnonneg ⊢
  linarith only [hnonneg]

/-- The relative Cardy error and its first derivative are uniformly
(O(c^{-1})) on each compact positive interval. -/
theorem window_cardy_c1 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C c₀ : ℝ, 0 < C ∧ 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      ∀ x ∈ Icc a b, DifferentiableAt ℝ (windowCardyRelative c) x ∧
        |windowCardyRelative c x| + |deriv (windowCardyRelative c) x| ≤ C / c := by
  simpa only [windowCardyRelativeOf_virasoro] using window_cardy_c1Of virasoroUpperDatum ha hab

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy.window_cardy_relative_eqOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_cardy_relative_eqOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy.window_cardy_c1Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_cardy_c1Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy.window_cardy_relative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_cardy_relative_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy.window_cardy_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_cardy_c1

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy
