module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity
public import FormalResearch.ModularBootstrap.WeightAxioms.ComplexAsymptotics

/-! The smooth relative Cardy error on compact positive (x)-intervals. -/

@[expose] public section

open Set Metric Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy

open UpperDesign UpperE3 UpperA5WindowDensity WeightAxioms Crossing

noncomputable def windowCardyRelative (c x : ℝ) : ℝ :=
  (cardyErrC virasoroProblem c (x : ℂ)).re / Qfun x

private theorem qfun_pos {x : ℝ} (hx : 0 < x) : 0 < Qfun x := by
  unfold Qfun
  exact pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))) _

/-- The exact Cardy density with a relative remainder. -/
theorem window_cardy_relative_eq {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Vker c (c * x ^ 2 / 3) * Real.exp (-(c * Lfun x)) * (2 * c * x / 3) / FcVir c =
      windowCardyDensity c x * (1 + windowCardyRelative c x) := by
  let v := Vker c (c * x ^ 2 / 3)
  let z := c * Lfun x
  let a := Real.exp z / √(2 * π * z)
  have hz : 0 < z := by dsimp only [z]; unfold Lfun; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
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
  have hv : cardyVC virasoroProblem (c / 12) ((c : ℂ) * (x : ℂ) ^ 2 / 3) = (v : ℂ) := by
    rw [show (c : ℂ) * (x : ℂ) ^ 2 / 3 = ((c * x ^ 2 / 3 : ℝ) : ℂ) by push_cast; rfl,
      cardyVC_ofReal]
    rfl
  have hQ : nullPolyExpC virasoroProblem (x : ℂ) = (Qfun x : ℂ) := by
    rw [nullPolyExpC_ofReal, virasoroProblem_nullPoly]
    unfold Qfun
    ring_nf
  have hErr : (cardyErrC virasoroProblem c (x : ℂ)).re = v / a - Qfun x := by
    unfold cardyErrC
    rw [hv, has, hQ, virasoroProblem_w, Nat.sub_self, pow_zero, one_mul,
      ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re]
  unfold windowCardyRelative windowCardyDensity
  rw [hErr]
  change v * Real.exp (-z) * (2 * c * x / 3) / FcVir c =
    Qfun x / √(2 * π * z) * (2 * c * x / 3) / FcVir c * (1 + (v / a - Qfun x) / Qfun x)
  have he : 1 + (v / a - Qfun x) / Qfun x = (v / a) / Qfun x := by
    field_simp [(qfun_pos hx).ne']
    ring
  rw [he]
  dsimp only [a]
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero _, (qfun_pos hx).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π * z)).ne']

/-- The relative Cardy error and its first derivative are uniformly
(O(c^{-1})) on each compact positive interval. -/
theorem window_cardy_c1 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C c₀ : ℝ, 0 < C ∧ 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      ∀ x ∈ Icc a b, DifferentiableAt ℝ (windowCardyRelative c) x ∧
        |windowCardyRelative c x| + |deriv (windowCardyRelative c) x| ≤ C / c := by
  obtain ⟨ε, hε, C, c₀, hC, hc₀, hval, hder⟩ :=
    cardyComplexExpansion virasoroProblem (Icc a b) isCompact_Icc (fun _ hx => ha.trans_le hx.1)
  obtain ⟨C₁, hC₁, hder'⟩ := hder 1
  have hq : ContDiff ℝ 2 Qfun := by unfold Qfun; fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hq.continuous_deriv (by norm_num)).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB a ⟨le_rfl, hab⟩)
  have hqa : 0 < Qfun a := qfun_pos ha
  refine ⟨1 + (C + C₁) / Qfun a + C * B / Qfun a ^ 2, c₀, by positivity,
    (le_max_left _ _).trans hc₀, ?_⟩
  intro c hc x hx
  have hc0 : 0 < c := zero_lt_one.trans_le ((le_max_left _ _).trans (hc₀.trans hc))
  have hx0 : 0 < x := ha.trans_le hx.1
  have hqx : 0 < Qfun x := qfun_pos hx0
  have hqa' : Qfun a ≤ Qfun x := by
    unfold Qfun
    have h : Real.exp (-(4 * π * x)) ≤ Real.exp (-(4 * π * a)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx.1 (by positivity)))
    have h0 : 0 ≤ 1 - Real.exp (-(4 * π * a)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    exact pow_le_pow_left₀ h0 (sub_le_sub_left h 1) 2
  let E : ℝ → ℝ := fun x => (cardyErrC virasoroProblem c (x : ℂ)).re
  have hdiff : DifferentiableAt ℂ (cardyErrC virasoroProblem c) (x : ℂ) :=
    (cardyErrC_differentiableOn virasoroProblem hc0).differentiableAt
      (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds (by change 0 < (x : ℂ).re; rwa [Complex.ofReal_re]))
  have hd := hdiff.hasDerivAt.real_of_complex
  have hQ := ((hq.differentiable (by norm_num)) x).hasDerivAt
  have hratio := hd.div hQ hqx.ne'
  change HasDerivAt (windowCardyRelative c) _ x at hratio
  refine ⟨hratio.differentiableAt, ?_⟩
  have hval' := (Complex.abs_re_le_norm _).trans
    (hval hc (x : ℂ) ⟨x, hx, by rw [sub_self, norm_zero]; exact hε⟩)
  have hder'' := (Complex.abs_re_le_norm _).trans (hder' hc x hx)
  rw [iteratedDeriv_one] at hder''
  have hB' := hB x hx
  rw [Real.norm_eq_abs] at hB'
  have hqBound : 0 < Qfun a ^ 2 := pow_pos hqa 2
  have hr₀ : |windowCardyRelative c x| ≤ C / c / Qfun a := by
    unfold windowCardyRelative
    rw [abs_div, abs_of_pos hqx]
    exact (div_le_div_of_nonneg_right hval' hqx.le).trans
      (div_le_div_of_nonneg_left (by positivity) hqa hqa')
  have hr₁ : |deriv (windowCardyRelative c) x| ≤ C₁ / c / Qfun a + (C / c * B) / Qfun a ^ 2 := by
    rw [hratio.deriv]
    change |((deriv (cardyErrC virasoroProblem c) (x : ℂ)).re * Qfun x - E x * deriv Qfun x) / Qfun x ^ 2| ≤ _
    rw [sub_div, show (deriv (cardyErrC virasoroProblem c) (x : ℂ)).re * Qfun x / Qfun x ^ 2 =
        (deriv (cardyErrC virasoroProblem c) (x : ℂ)).re / Qfun x by field_simp]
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

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy.window_cardy_relative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_cardy_relative_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy.window_cardy_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_cardy_c1

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy
