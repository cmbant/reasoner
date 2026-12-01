/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.UctCeBandRef
public import FormalResearch.SignUncertainty.FctWarpMidAiry

/-!
# `ĥ` middle band: the exact regularised Bleistein identity (`fct:hhat-ref-cfu`, `fct:ce-band`)

Source: `constant_terms_five.tex`, proof of `fct:ce-band`, middle band `[π² S_w c^{-2/3}, ¾ δ_L]`.  In the Bleistein variable `u`
(`s = 2^{-2/3} c^{-1/3} u`, the chart `T = fctInnerT` of the star pipeline) the regularised kernel of the paper is
`f_ρ(v) = (ρ + i v)^{-1/2} exp((ρ + i v)³ / 12)`, `ρ = ρ₀ = 2^{2/3} c^{1/3} ε₀`, and `(fct:hhat-ref-cfu)` is the exact identity
`(2π)⁻¹ ∫ f_ρ(v) e^{-i v x} dv = 2 √π e^{ρ x} Ai(x)²` (`airySquare_fourier_ref_general`).  Differentiating twice in `x` (dominated
differentiation under the integral; `f_ρ` decays like `e^{-ρ v²/4}`) gives the exact evaluation of the quadratic Bleistein amplitude
`1 + A v² + i B v` against `f_ρ`:

`hhatReg_bleistein`: `∫ f_ρ(v) e^{-i v x} (1 + A v² + i B v) dv = 4 π^{3/2} e^{ρ x} ((1 - A ρ² - 2 A x - B ρ) Ai(x)² - (4 A ρ + 2 B) Ai(x) Ai'(x) - 2 A Ai'(x)²)`.

`hhatReg_energy_lower` is the Airy-energy lower bound for the right-hand side with `x = -w`, `A ≤ 0`, `-2 A w ≤ 1/4`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real
open FormalResearch.Special

namespace FormalResearch.SignUncertainty

/-- The regularised kernel `f_ρ(v) = (ρ + i v)^{-1/2} exp((ρ + i v)³ / 12)` of `(fct:hhat-ref-cfu)` (in the Bleistein variable). -/
noncomputable def hhatRefF (ρ v : ℝ) : ℂ :=
  ((ρ : ℂ) + (v : ℂ) * I) ^ (-(1 / 2 : ℂ)) * Complex.exp (((ρ : ℂ) + (v : ℂ) * I) ^ 3 / 12)

/-- Dominated differentiation of `x ↦ ∫ g(v) e^{-i v x} dv`. -/
lemma hasDerivAt_integral_exp_neg_mul {g : ℝ → ℂ} (hg : AEStronglyMeasurable g volume) (h0 : Integrable g)
    (h1 : Integrable (fun v : ℝ => (v : ℂ) * g v)) (x : ℝ) :
    Integrable (fun v : ℝ => g v * ((-(I * (v : ℂ))) * Complex.exp (-(I * ((v * x : ℝ) : ℂ))))) ∧
    HasDerivAt (fun x : ℝ => ∫ v : ℝ, g v * Complex.exp (-(I * ((v * x : ℝ) : ℂ))))
      (∫ v : ℝ, g v * ((-(I * (v : ℂ))) * Complex.exp (-(I * ((v * x : ℝ) : ℂ))))) x := by
  have hexp : ∀ v y : ℝ, ‖Complex.exp (-(I * ((v * y : ℝ) : ℂ)))‖ = 1 := by
    intro v y
    rw [Complex.norm_exp]; simp
  have hcont : ∀ v : ℝ, Continuous fun y : ℝ => Complex.exp (-(I * ((v * y : ℝ) : ℂ))) := fun v => by fun_prop
  have hmeas : ∀ y : ℝ, AEStronglyMeasurable (fun v : ℝ => g v * Complex.exp (-(I * ((v * y : ℝ) : ℂ)))) volume := by
    intro y
    refine hg.mul ?_
    exact (by fun_prop : Continuous fun v : ℝ => Complex.exp (-(I * ((v * y : ℝ) : ℂ)))).aestronglyMeasurable
  have hF'meas : AEStronglyMeasurable (fun v : ℝ => g v * ((-(I * (v : ℂ))) * Complex.exp (-(I * ((v * x : ℝ) : ℂ))))) volume := by
    refine hg.mul ?_
    exact (by fun_prop : Continuous fun v : ℝ => (-(I * (v : ℂ))) * Complex.exp (-(I * ((v * x : ℝ) : ℂ)))).aestronglyMeasurable
  have hnorm : ∀ v y : ℝ, ‖g v * ((-(I * (v : ℂ))) * Complex.exp (-(I * ((v * y : ℝ) : ℂ))))‖ = ‖(v : ℂ) * g v‖ := by
    intro v y
    simp only [norm_mul, norm_neg, Complex.norm_I, hexp, one_mul, mul_one]; ring
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (bound := fun v : ℝ => ‖(v : ℂ) * g v‖) univ_mem
    (Eventually.of_forall hmeas) ?_ hF'meas (Eventually.of_forall fun v y _ => (hnorm v y).le) h1.norm
    (Eventually.of_forall fun v y _ => ?_)
  · refine h0.norm.mono' (hmeas x) (Eventually.of_forall fun v => ?_)
    rw [norm_mul, hexp, mul_one]
  · have h1 : HasDerivAt (fun y : ℝ => ((v * y : ℝ) : ℂ)) (v : ℂ) y := by
      simpa using (((hasDerivAt_id y).const_mul v).ofReal_comp)
    have h2 := ((h1.const_mul I).neg.cexp).const_mul (g v)
    convert h2 using 1
    simp only [Pi.neg_apply]; ring

lemma hhatRefF_norm_le {ρ : ℝ} (hρ : 0 < ρ) (v : ℝ) :
    ‖hhatRefF ρ v‖ ≤ ρ ^ (-(1 / 2 : ℝ)) * Real.exp (ρ ^ 3 / 12) * Real.exp (-(ρ / 4) * v ^ 2) := by
  have hz : ((ρ : ℂ) + (v : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hρ.ne' this
  have hn : ρ ≤ ‖((ρ : ℂ) + (v : ℂ) * I)‖ := by
    calc ρ = |((ρ : ℂ) + (v : ℂ) * I).re| := by simp [abs_of_pos hρ]
      _ ≤ _ := Complex.abs_re_le_norm _
  unfold hhatRefF
  rw [norm_mul, Complex.norm_cpow_of_ne_zero hz, Complex.norm_exp]
  have hre : (((ρ : ℂ) + (v : ℂ) * I) ^ 3 / 12).re = (ρ ^ 3 - 3 * ρ * v ^ 2) / 12 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have harg : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by simp
  have him : (-(1 / 2 : ℂ)).im = 0 := by simp
  rw [hre, him, harg]
  simp only [mul_zero, Real.exp_zero, div_one]
  have h1 : ‖((ρ : ℂ) + (v : ℂ) * I)‖ ^ (-(1 / 2 : ℝ)) ≤ ρ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hρ hn (by norm_num)
  have h2 : Real.exp ((ρ ^ 3 - 3 * ρ * v ^ 2) / 12) = Real.exp (ρ ^ 3 / 12) * Real.exp (-(ρ / 4) * v ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (Real.exp_pos _).le

lemma gauss_pow_integrable {b : ℝ} (hb : 0 < b) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun v : ℝ => v ^ k * Real.exp (-b * v ^ 2)) := by
  interval_cases k
  · simpa using integrable_exp_neg_mul_sq hb
  · simpa using integrable_mul_exp_neg_mul_sq hb
  · have := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
    simpa [Real.rpow_two] using this

lemma continuous_hhatRefF (ρ : ℝ) (hρ : 0 < ρ) : Continuous (hhatRefF ρ) := by
  unfold hhatRefF
  refine Continuous.mul ?_ (by fun_prop)
  refine Continuous.cpow (by fun_prop) continuous_const fun v => ?_
  left; simpa using hρ

lemma hhatRefF_pow_integrable {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun v : ℝ => (v : ℂ) ^ k * hhatRefF ρ v) := by
  have hb : 0 < ρ / 4 := by positivity
  have hg := (gauss_pow_integrable hb k hk).norm.const_mul (ρ ^ (-(1 / 2 : ℝ)) * Real.exp (ρ ^ 3 / 12))
  refine hg.mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact ((by fun_prop : Continuous fun v : ℝ => (v : ℂ) ^ k).mul (continuous_hhatRefF ρ hρ)).aestronglyMeasurable
  · rw [norm_mul, norm_pow, Complex.norm_real]
    have := hhatRefF_norm_le hρ v
    have h2 : ‖v ^ k * Real.exp (-(ρ / 4) * v ^ 2)‖ = ‖v‖ ^ k * Real.exp (-(ρ / 4) * v ^ 2) := by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h2]
    calc ‖v‖ ^ k * ‖hhatRefF ρ v‖ ≤ ‖v‖ ^ k * (ρ ^ (-(1 / 2 : ℝ)) * Real.exp (ρ ^ 3 / 12) * Real.exp (-(ρ / 4) * v ^ 2)) := by
          gcongr
      _ = _ := by ring

private lemma pi_mul_sqrt_pi' : π * √π = π ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' Real.pi_pos.le (by norm_num)]
  norm_num

/-- `(fct:hhat-ref-cfu)` in the Bleistein variable: `∫ f_ρ(v) e^{-i v x} dv = 4 π^{3/2} e^{ρ x} Ai(x)²`. -/
lemma hhatRef_I0 {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    ∫ v : ℝ, hhatRefF ρ v * Complex.exp (-(I * ((v * x : ℝ) : ℂ))) =
      ((4 * π ^ (3 / 2 : ℝ) * Real.exp (ρ * x) * airyAi x ^ 2 : ℝ) : ℂ) := by
  have h := airySquare_fourier_ref_general hρ x
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hint : ∫ v : ℝ, hhatRefF ρ v * Complex.exp (-(I * ((v * x : ℝ) : ℂ))) =
      ∫ v : ℝ, ((ρ : ℂ) + (v : ℂ) * I) ^ (-(1 / 2 : ℂ)) * Complex.exp (((ρ : ℂ) + (v : ℂ) * I) ^ 3 / 12) *
        Complex.exp (-(((v * x : ℝ) : ℂ) * I)) := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hhatRefF]; rw [mul_comm I]
  rw [hint]
  have h2 : (((1 / (2 * π) : ℝ) : ℂ)) ≠ 0 := by
    have : (1 / (2 * π) : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have key : ((1 / (2 * π) : ℝ) : ℂ) * ∫ v : ℝ, ((ρ : ℂ) + (v : ℂ) * I) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (((ρ : ℂ) + (v : ℂ) * I) ^ 3 / 12) * Complex.exp (-(((v * x : ℝ) : ℂ) * I)) =
      ((1 / (2 * π) : ℝ) : ℂ) * ((4 * π ^ (3 / 2 : ℝ) * Real.exp (ρ * x) * airyAi x ^ 2 : ℝ) : ℂ) := by
    rw [h, ← Complex.ofReal_mul]
    congr 1
    rw [← pi_mul_sqrt_pi']
    field_simp
    ring
  exact mul_left_cancel₀ h2 key

/-- `Q = 4 π^{3/2} e^{ρ x} Ai(x)²`. -/
noncomputable def hhatQ0 (ρ x : ℝ) : ℝ := 4 * π ^ (3 / 2 : ℝ) * Real.exp (ρ * x) * airyAi x ^ 2

/-- `Q' = 4 π^{3/2} e^{ρ x}(ρ Ai² + 2 Ai Ai')`. -/
noncomputable def hhatQ1 (ρ x : ℝ) : ℝ :=
  4 * π ^ (3 / 2 : ℝ) * Real.exp (ρ * x) * (ρ * airyAi x ^ 2 + 2 * (airyAi x * airyAi' x))

/-- `Q'' = 4 π^{3/2} e^{ρ x}(ρ² Ai² + 4 ρ Ai Ai' + 2 Ai'² + 2 x Ai²)`. -/
noncomputable def hhatQ2 (ρ x : ℝ) : ℝ :=
  4 * π ^ (3 / 2 : ℝ) * Real.exp (ρ * x) *
    (ρ ^ 2 * airyAi x ^ 2 + 4 * ρ * (airyAi x * airyAi' x) + 2 * airyAi' x ^ 2 + 2 * x * airyAi x ^ 2)

lemma hasDerivAt_hhatQ0 (ρ x : ℝ) : HasDerivAt (hhatQ0 ρ) (hhatQ1 ρ x) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (ρ * x)) (Real.exp (ρ * x) * ρ) x := by
    simpa using ((hasDerivAt_id x).const_mul ρ).exp
  have h2 := ((hasDerivAt_airyAi x).pow 2)
  have := (h1.mul h2).const_mul (4 * π ^ (3 / 2 : ℝ))
  unfold hhatQ0 hhatQ1
  convert this using 1
  · funext y; simp [mul_assoc]
  · simp; ring

lemma hasDerivAt_hhatQ1 (ρ x : ℝ) : HasDerivAt (hhatQ1 ρ) (hhatQ2 ρ x) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (ρ * x)) (Real.exp (ρ * x) * ρ) x := by
    simpa using ((hasDerivAt_id x).const_mul ρ).exp
  have hA := hasDerivAt_airyAi x
  have hA' := hasDerivAt_airyAi' x
  have h2 := ((hA.pow 2).const_mul ρ).add ((hA.mul hA').const_mul 2)
  have := (h1.mul h2).const_mul (4 * π ^ (3 / 2 : ℝ))
  unfold hhatQ1 hhatQ2
  convert this using 1
  · funext y; simp [mul_assoc]
  · simp; ring

lemma integrable_hhatRefF_mul_pow {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun v : ℝ => hhatRefF ρ v * (-(I * (v : ℂ))) ^ k) := by
  have := (hhatRefF_pow_integrable hρ k hk).const_mul ((-I) ^ k)
  refine this.congr (Eventually.of_forall fun v => ?_)
  show (-I) ^ k * ((v : ℂ) ^ k * hhatRefF ρ v) = hhatRefF ρ v * (-(I * (v : ℂ))) ^ k
  rw [show -(I * (v : ℂ)) = (-I) * (v : ℂ) by ring, mul_pow]
  ring

lemma aesm_hhatRefF_mul_pow {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    AEStronglyMeasurable (fun v : ℝ => hhatRefF ρ v * (-(I * (v : ℂ))) ^ k) volume :=
  ((continuous_hhatRefF ρ hρ).mul (by fun_prop : Continuous fun v : ℝ => (-(I * (v : ℂ))) ^ k)).aestronglyMeasurable

/-- First derivative: `∫ f_ρ(v) (-i v) e^{-i v x} dv = Q'(x)`. -/
lemma hhatRef_I1 {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    ∫ v : ℝ, hhatRefF ρ v * (-(I * (v : ℂ))) * Complex.exp (-(I * ((v * x : ℝ) : ℂ))) =
      ((hhatQ1 ρ x : ℝ) : ℂ) := by
  have hd := (hasDerivAt_integral_exp_neg_mul (continuous_hhatRefF ρ hρ).aestronglyMeasurable
    (by simpa using hhatRefF_pow_integrable hρ 0 (by norm_num))
    (by simpa using hhatRefF_pow_integrable hρ 1 (by norm_num)) x).2
  have hfun : (fun x : ℝ => ∫ v : ℝ, hhatRefF ρ v * Complex.exp (-(I * ((v * x : ℝ) : ℂ)))) =
      fun x => ((hhatQ0 ρ x : ℝ) : ℂ) := by
    funext y; simpa [hhatQ0] using hhatRef_I0 hρ y
  rw [hfun] at hd
  have hq := (hasDerivAt_hhatQ0 ρ x).ofReal_comp
  have := hd.unique hq
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [mul_assoc]

/-- Second derivative: `∫ f_ρ(v) (-i v)² e^{-i v x} dv = Q''(x)`. -/
lemma hhatRef_I2 {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    ∫ v : ℝ, hhatRefF ρ v * (-(I * (v : ℂ))) ^ 2 * Complex.exp (-(I * ((v * x : ℝ) : ℂ))) =
      ((hhatQ2 ρ x : ℝ) : ℂ) := by
  have hd := (hasDerivAt_integral_exp_neg_mul (g := fun v : ℝ => hhatRefF ρ v * (-(I * (v : ℂ))))
    (by simpa using aesm_hhatRefF_mul_pow hρ 1)
    (by simpa using integrable_hhatRefF_mul_pow hρ 1 (by norm_num))
    (by
      have := (hhatRefF_pow_integrable hρ 2 (by norm_num)).const_mul (-I)
      refine this.congr (Eventually.of_forall fun v => ?_)
      simp only [neg_mul]; ring) x).2
  have hfun : (fun x : ℝ => ∫ v : ℝ, hhatRefF ρ v * (-(I * (v : ℂ))) * Complex.exp (-(I * ((v * x : ℝ) : ℂ)))) =
      fun x => ((hhatQ1 ρ x : ℝ) : ℂ) := by
    funext y; exact hhatRef_I1 hρ y
  rw [hfun] at hd
  have hq := (hasDerivAt_hhatQ1 ρ x).ofReal_comp
  have := hd.unique hq
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [pow_two]; ring

lemma integrable_mul_expPhase {g : ℝ → ℂ} (hg : Integrable g) (x : ℝ) :
    Integrable (fun v : ℝ => g v * Complex.exp (-(I * ((v * x : ℝ) : ℂ)))) := by
  refine hg.norm.mono' (hg.aestronglyMeasurable.mul
    (by fun_prop : Continuous fun v : ℝ => Complex.exp (-(I * ((v * x : ℝ) : ℂ)))).aestronglyMeasurable)
    (Eventually.of_forall fun v => ?_)
  rw [norm_mul]
  have : ‖Complex.exp (-(I * ((v * x : ℝ) : ℂ)))‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [this, mul_one]

/-- **Exact regularised Bleistein identity** (`(fct:hhat-ref-cfu)` differentiated twice in `x`): for `ρ > 0` and real `A, B`,
`∫ f_ρ(v) e^{-i v x} (1 + A v² + i B v) dv = 4 π^{3/2} e^{ρ x} ((1 - A ρ² - 2 A x - B ρ) Ai(x)² - (4 A ρ + 2 B) Ai(x) Ai'(x) - 2 A Ai'(x)²)`. -/
theorem hhatReg_bleistein {ρ : ℝ} (hρ : 0 < ρ) (x A B : ℝ) :
    ∫ v : ℝ, hhatRefF ρ v * Complex.exp (-(I * ((v * x : ℝ) : ℂ))) *
        (1 + (A : ℂ) * (v : ℂ) ^ 2 + I * (B : ℂ) * (v : ℂ)) =
      ((4 * π ^ (3 / 2 : ℝ) * Real.exp (ρ * x) *
        ((1 - A * ρ ^ 2 - 2 * A * x - B * ρ) * airyAi x ^ 2 - (4 * A * ρ + 2 * B) * (airyAi x * airyAi' x) -
          2 * A * airyAi' x ^ 2) : ℝ) : ℂ) := by
  set F0 : ℝ → ℂ := fun v => hhatRefF ρ v * Complex.exp (-(I * ((v * x : ℝ) : ℂ))) with hF0
  set F1 : ℝ → ℂ := fun v => hhatRefF ρ v * (-(I * (v : ℂ))) * Complex.exp (-(I * ((v * x : ℝ) : ℂ))) with hF1
  set F2 : ℝ → ℂ := fun v => hhatRefF ρ v * (-(I * (v : ℂ))) ^ 2 * Complex.exp (-(I * ((v * x : ℝ) : ℂ))) with hF2
  have i0 : Integrable F0 := by
    have := integrable_mul_expPhase (g := fun v : ℝ => hhatRefF ρ v * (-(I * (v : ℂ))) ^ 0)
      (integrable_hhatRefF_mul_pow hρ 0 (by norm_num)) x
    simpa [hF0] using this
  have i1 : Integrable F1 := by
    have := integrable_mul_expPhase (g := fun v : ℝ => hhatRefF ρ v * (-(I * (v : ℂ))) ^ 1)
      (integrable_hhatRefF_mul_pow hρ 1 (by norm_num)) x
    refine this.congr (Eventually.of_forall fun v => ?_)
    simp only [hF1, pow_one]
  have i2 : Integrable F2 := integrable_mul_expPhase (g := fun v : ℝ => hhatRefF ρ v * (-(I * (v : ℂ))) ^ 2)
      (integrable_hhatRefF_mul_pow hρ 2 (by norm_num)) x
  have hsplit : (fun v : ℝ => hhatRefF ρ v * Complex.exp (-(I * ((v * x : ℝ) : ℂ))) *
        (1 + (A : ℂ) * (v : ℂ) ^ 2 + I * (B : ℂ) * (v : ℂ))) =
      fun v => F0 v + (((-A : ℝ) : ℂ) * F2 v + ((-B : ℝ) : ℂ) * F1 v) := by
    funext v
    simp only [hF0, hF1, hF2]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have j2 : Integrable (fun v : ℝ => ((-A : ℝ) : ℂ) * F2 v) := i2.const_mul _
  have j1 : Integrable (fun v : ℝ => ((-B : ℝ) : ℂ) * F1 v) := i1.const_mul _
  have h12 : Integrable (fun v : ℝ => ((-A : ℝ) : ℂ) * F2 v + ((-B : ℝ) : ℂ) * F1 v) := j2.add j1
  rw [hsplit, integral_add i0 h12, integral_add j2 j1, integral_const_mul, integral_const_mul]
  have e0 : ∫ v, F0 v = ((hhatQ0 ρ x : ℝ) : ℂ) := by simpa [hF0, hhatQ0] using hhatRef_I0 hρ x
  rw [e0, show (∫ v, F1 v) = ((hhatQ1 ρ x : ℝ) : ℂ) from hhatRef_I1 hρ x,
    show (∫ v, F2 v) = ((hhatQ2 ρ x : ℝ) : ℂ) from hhatRef_I2 hρ x]
  unfold hhatQ0 hhatQ1 hhatQ2
  push_cast
  ring

/-- Algebra of the Airy-energy lower bound (`s = √w`, `a = -A`): the quadratic form dominates `a (s² p² + q²)`. -/
lemma hhatEnergy_alg {a ρ B p q s : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (_hs : 0 < s) (hP : 4 * a * s ^ 2 ≤ 1 / 2)
    (hB : |B| * ρ ≤ 1 / 4) (hsm : 4 * a * ρ + 2 * |B| ≤ 2 * a * s) :
    a * (s ^ 2 * p ^ 2 + q ^ 2) ≤
      (1 + a * ρ ^ 2 - 2 * a * s ^ 2 - B * ρ) * p ^ 2 + (4 * a * ρ - 2 * B) * (p * q) + 2 * a * q ^ 2 := by
  have h1 : 2 * s * |p * q| ≤ s ^ 2 * p ^ 2 + q ^ 2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (s * |p| - |q|), sq_abs p, sq_abs q]
  have h2 : |(4 * a * ρ - 2 * B) * (p * q)| ≤ (4 * a * ρ + 2 * |B|) * |p * q| := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |4 * a * ρ - 2 * B| ≤ |4 * a * ρ| + |2 * B| := abs_sub _ _
      _ = 4 * a * ρ + 2 * |B| := by
        rw [abs_of_nonneg (by positivity), abs_mul, abs_two]
  have h3 : -(4 * a * ρ + 2 * |B|) * |p * q| ≤ (4 * a * ρ - 2 * B) * (p * q) := by
    have := neg_abs_le ((4 * a * ρ - 2 * B) * (p * q))
    nlinarith only [this, h2]
  have h4 : (4 * a * ρ + 2 * |B|) * |p * q| ≤ 2 * a * s * |p * q| :=
    mul_le_mul_of_nonneg_right hsm (abs_nonneg _)
  have h5 : a * (2 * s * |p * q|) ≤ a * (s ^ 2 * p ^ 2 + q ^ 2) := mul_le_mul_of_nonneg_left h1 ha
  have h6 : (1 - 4 * a * s ^ 2 - |B| * ρ) * p ^ 2 ≥ 0 := by
    refine mul_nonneg (by linarith only [hP, hB]) (sq_nonneg _)
  have h7 : -(|B| * ρ) ≤ -B * ρ := by
    have := le_abs_self B
    nlinarith only [this, hρ]
  have h8 : 0 ≤ a * ρ ^ 2 * p ^ 2 := by positivity
  nlinarith only [h3, h4, h5, h6, h7, h8, mul_le_mul_of_nonneg_right h7 (sq_nonneg p)]

/-- The lower bound for the regularised quadratic Bleistein transform on the Airy side, in the real form of
`hhatReg_bleistein` with `x = -s²`, `A = -a`. -/
lemma hhatReg_rhs_lower {ρ a B s cA : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (hs : 0 < s) (hP : 4 * a * s ^ 2 ≤ 1 / 2)
    (hB : |B| * ρ ≤ 1 / 4) (hsm : 4 * a * ρ + 2 * |B| ≤ 2 * a * s)
    (hE : cA * s ≤ s ^ 2 * airyAi (-s ^ 2) ^ 2 + airyAi' (-s ^ 2) ^ 2) :
    4 * π ^ (3 / 2 : ℝ) * Real.exp (-(ρ * s ^ 2)) * (a * (cA * s)) ≤
      4 * π ^ (3 / 2 : ℝ) * Real.exp (ρ * (-s ^ 2)) *
        ((1 - (-a) * ρ ^ 2 - 2 * (-a) * (-s ^ 2) - B * ρ) * airyAi (-s ^ 2) ^ 2 -
          (4 * (-a) * ρ + 2 * B) * (airyAi (-s ^ 2) * airyAi' (-s ^ 2)) - 2 * (-a) * airyAi' (-s ^ 2) ^ 2) := by
  have hX := hhatEnergy_alg (p := airyAi (-s ^ 2)) (q := airyAi' (-s ^ 2)) ha hρ hs hP hB hsm
  have hpos : 0 < 4 * π ^ (3 / 2 : ℝ) * Real.exp (ρ * (-s ^ 2)) := by positivity
  have : ρ * (-s ^ 2) = -(ρ * s ^ 2) := by ring
  rw [this] at hpos ⊢
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  have h2 : a * (cA * s) ≤ a * (s ^ 2 * airyAi (-s ^ 2) ^ 2 + airyAi' (-s ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hE ha
  nlinarith only [hX, h2]

/-- The Airy energy `w Ai(-w)² + Ai'(-w)²` is bounded below by `c_A √w` on `[w_min, ∞)` for every `w_min > 0`
(`airyEnergy_two_sided` on `[1, ∞)`, monotonicity of the diagonal kernel below). -/
lemma hhatAiry_energy_lower {wmin : ℝ} (hw : 0 < wmin) :
    ∃ cA : ℝ, 0 < cA ∧ ∀ {w : ℝ}, wmin ≤ w → cA * Real.sqrt w ≤ w * airyAi (-w) ^ 2 + airyAi' (-w) ^ 2 := by
  obtain ⟨c1, C1, hc1, -, h1⟩ := airyEnergy_two_sided
  have hm : 0 < airyKer (-wmin) (-wmin) := airyKer_diag_pos _
  refine ⟨min c1 (airyKer (-wmin) (-wmin)), lt_min hc1 hm, fun {w} hw' => ?_⟩
  have hw0 : 0 < w := lt_of_lt_of_le hw hw'
  have heq : w * airyAi (-w) ^ 2 + airyAi' (-w) ^ 2 = airyKer (-w) (-w) := by
    rw [airyKer_self]; ring
  rcases le_or_gt 1 w with h | h
  · calc min c1 (airyKer (-wmin) (-wmin)) * Real.sqrt w ≤ c1 * Real.sqrt w :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
      _ ≤ _ := (h1 h).1
  · have hsq : Real.sqrt w ≤ 1 := by
      rw [Real.sqrt_le_one]; exact h.le
    have hmono : airyKer (-wmin) (-wmin) ≤ airyKer (-w) (-w) := antitone_airyKer_diag (by linarith only [hw'])
    rw [heq]
    calc min c1 (airyKer (-wmin) (-wmin)) * Real.sqrt w ≤ airyKer (-wmin) (-wmin) * 1 :=
          mul_le_mul (min_le_right _ _) hsq (Real.sqrt_nonneg _) hm.le
      _ ≤ _ := by linarith only [hmono]

/-! ### The kernel in the Bleistein phase form, conjugate symmetry, and the half-line real part -/

/-- The regularised weight `k_ρ(v) = (ρ + i v)^{-1/2} e^{-ρ v²/4}` (the Gaussian is `e^{-c ε₀ s²}` of `(fct:hhat-ref-cfu)`). -/
noncomputable def hhatKer (ρ v : ℝ) : ℂ :=
  ((ρ : ℂ) + (v : ℂ) * I) ^ (-(1 / 2 : ℂ)) * Complex.exp (((-(ρ * v ^ 2 / 4) : ℝ) : ℂ))

/-- `f_ρ(v) e^{-i v (û + ρ²/4)} = e^{ρ³/12} k_ρ(v) e^{-i (û v + v³/12)}`: the exact kernel of `(fct:hhat-ref-cfu)` in the Bleistein phase. -/
lemma hhatRefF_phase (ρ û v : ℝ) :
    hhatRefF ρ v * Complex.exp (-(I * ((v * (û + ρ ^ 2 / 4) : ℝ) : ℂ))) =
      Complex.exp ((ρ ^ 3 / 12 : ℝ) : ℂ) * hhatKer ρ v * Complex.exp (-(I * ((û * v + v ^ 3 / 12 : ℝ) : ℂ))) := by
  unfold hhatRefF hhatKer
  have : Complex.exp (((ρ : ℂ) + (v : ℂ) * I) ^ 3 / 12) * Complex.exp (-(I * ((v * (û + ρ ^ 2 / 4) : ℝ) : ℂ))) =
      Complex.exp ((ρ ^ 3 / 12 : ℝ) : ℂ) * Complex.exp (((-(ρ * v ^ 2 / 4) : ℝ) : ℂ)) *
        Complex.exp (-(I * ((û * v + v ^ 3 / 12 : ℝ) : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
    ring_nf
    simp only [Complex.I_sq, hI3]
    ring
  calc _ = ((ρ : ℂ) + (v : ℂ) * I) ^ (-(1 / 2 : ℂ)) * (Complex.exp (((ρ : ℂ) + (v : ℂ) * I) ^ 3 / 12) *
        Complex.exp (-(I * ((v * (û + ρ ^ 2 / 4) : ℝ) : ℂ)))) := by ring
    _ = _ := by rw [this]; ring

lemma cpow_negHalf_conj {z : ℂ} (hz : 0 < z.re) :
    (starRingEnd ℂ z) ^ (-(1 / 2 : ℂ)) = (starRingEnd ℂ) (z ^ (-(1 / 2 : ℂ))) := by
  have harg : z.arg ≠ π := by
    intro h
    rw [Complex.arg_eq_pi_iff] at h
    linarith [h.1]
  have := Complex.cpow_conj z (-(1 / 2 : ℂ)) harg
  have hn : (starRingEnd ℂ) (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
    apply Complex.ext <;> simp
  rw [hn] at this
  rw [this, Complex.conj_conj]

/-- Conjugate symmetry `f_ρ(-v) = conj f_ρ(v)` (`ρ > 0`). -/
lemma hhatRefF_neg {ρ : ℝ} (hρ : 0 < ρ) (v : ℝ) : hhatRefF ρ (-v) = (starRingEnd ℂ) (hhatRefF ρ v) := by
  unfold hhatRefF
  have hz : ((ρ : ℂ) + ((-v : ℝ) : ℂ) * I) = (starRingEnd ℂ) ((ρ : ℂ) + (v : ℂ) * I) := by
    simp
  have hre : 0 < ((ρ : ℂ) + (v : ℂ) * I).re := by simpa using hρ
  have h12 : (starRingEnd ℂ) (12 : ℂ) = 12 := by
    have := Complex.conj_ofReal (12 : ℝ)
    simpa using this
  rw [hz, map_mul, cpow_negHalf_conj hre]
  congr 1
  rw [← Complex.exp_conj, map_div₀, map_pow, h12]

/-- The quadratic Bleistein integrand `f_ρ(v) e^{-i v x} (1 + A v² + i B v)`. -/
noncomputable def hhatBleinInt (ρ x A B v : ℝ) : ℂ :=
  hhatRefF ρ v * Complex.exp (-(I * ((v * x : ℝ) : ℂ))) * (1 + (A : ℂ) * (v : ℂ) ^ 2 + I * (B : ℂ) * (v : ℂ))

lemma hhatBleinInt_neg {ρ : ℝ} (hρ : 0 < ρ) (x A B v : ℝ) :
    hhatBleinInt ρ x A B (-v) = (starRingEnd ℂ) (hhatBleinInt ρ x A B v) := by
  unfold hhatBleinInt
  rw [hhatRefF_neg hρ, map_mul, map_mul, ← Complex.exp_conj]
  congr 2
  · congr 1
    apply Complex.ext <;> simp
  · apply Complex.ext <;> simp [pow_two]

lemma integrable_hhatBleinInt {ρ : ℝ} (hρ : 0 < ρ) (x A B : ℝ) : Integrable (hhatBleinInt ρ x A B) := by
  have i0 := integrable_mul_expPhase (g := fun v : ℝ => hhatRefF ρ v * (-(I * (v : ℂ))) ^ 0)
    (integrable_hhatRefF_mul_pow hρ 0 (by norm_num)) x
  have i1 := integrable_mul_expPhase (g := fun v : ℝ => hhatRefF ρ v * (-(I * (v : ℂ))) ^ 1)
    (integrable_hhatRefF_mul_pow hρ 1 (by norm_num)) x
  have i2 := integrable_mul_expPhase (g := fun v : ℝ => hhatRefF ρ v * (-(I * (v : ℂ))) ^ 2)
    (integrable_hhatRefF_mul_pow hρ 2 (by norm_num)) x
  have := i0.add ((i2.const_mul (((-A : ℝ) : ℂ))).add (i1.const_mul (((-B : ℝ) : ℂ))))
  refine this.congr (Eventually.of_forall fun v => ?_)
  simp only [hhatBleinInt, Pi.add_apply]
  push_cast
  ring_nf
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  simp only [Complex.I_sq]
  ring

/-- **Half-line real part of the model transform**: `Re ∫_{(0,∞)} f_ρ(v) e^{-i v x}(1 + A v² + i B v) dv` is half the exact
closed form of `hhatReg_bleistein` (the integrand is conjugate-symmetric, so the full line is `2 Re` of the half line). -/
theorem hhatReg_halfline_re {ρ : ℝ} (hρ : 0 < ρ) (x A B : ℝ) :
    (∫ v in Ioi (0 : ℝ), hhatBleinInt ρ x A B v).re =
      1 / 2 * (4 * π ^ (3 / 2 : ℝ) * Real.exp (ρ * x) *
        ((1 - A * ρ ^ 2 - 2 * A * x - B * ρ) * airyAi x ^ 2 - (4 * A * ρ + 2 * B) * (airyAi x * airyAi' x) -
          2 * A * airyAi' x ^ 2)) := by
  have hint := integrable_hhatBleinInt hρ x A B
  have htot : ∫ v : ℝ, hhatBleinInt ρ x A B v = ((4 * π ^ (3 / 2 : ℝ) * Real.exp (ρ * x) *
        ((1 - A * ρ ^ 2 - 2 * A * x - B * ρ) * airyAi x ^ 2 - (4 * A * ρ + 2 * B) * (airyAi x * airyAi' x) -
          2 * A * airyAi' x ^ 2) : ℝ) : ℂ) := hhatReg_bleistein hρ x A B
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (f := hhatBleinInt ρ x A B) (b := 0)
    hint.integrableOn hint.integrableOn
  have hneg : ∫ v in Iic (0 : ℝ), hhatBleinInt ρ x A B v =
      (starRingEnd ℂ) (∫ v in Ioi (0 : ℝ), hhatBleinInt ρ x A B v) := by
    rw [← integral_conj]
    have := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := hhatBleinInt ρ x A B)
    rw [neg_zero] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    exact hhatBleinInt_neg hρ x A B v
  rw [hneg, htot] at hsplit
  have := congrArg Complex.re hsplit
  rw [Complex.add_re, Complex.conj_re, Complex.ofReal_re] at this
  linarith

/-! ### Comparison of the regularised weight with the Abel weight `e^{-iπ/4} u^{-1/2}` -/

lemma cpow_mul_I_negHalf {u : ℝ} (hu : 0 < u) :
    ((u : ℂ) * I) ^ (-(1 / 2 : ℂ)) = Complex.exp (((-(π / 4) : ℝ) : ℂ) * I) * ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hne : ((u : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hu.ne') Complex.I_ne_zero
  rw [Complex.cpow_def_of_ne_zero hne, Complex.log_ofReal_mul hu Complex.I_ne_zero, Complex.log_I,
    Real.rpow_def_of_pos hu]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma hhatKer0_diff_le {ρ u : ℝ} (hρ : 0 ≤ ρ) (hu : 0 < u) :
    ‖((ρ : ℂ) + (u : ℂ) * I) ^ (-(1 / 2 : ℂ)) - ((u : ℂ) * I) ^ (-(1 / 2 : ℂ))‖ ≤ ρ / 2 * u ^ (-(3 / 2 : ℝ)) := by
  set F : ℝ → ℂ := fun r => ((r : ℂ) + (u : ℂ) * I) ^ (-(1 / 2 : ℂ)) with hF
  have hslit : ∀ r : ℝ, ((r : ℂ) + (u : ℂ) * I) ∈ Complex.slitPlane := by
    intro r
    right
    simpa using hu.ne'
  have hder : ∀ r ∈ Icc (0 : ℝ) ρ, HasDerivWithinAt F ((-(1 / 2 : ℂ)) * ((r : ℂ) + (u : ℂ) * I) ^ (-(1 / 2 : ℂ) - 1)) (Icc 0 ρ) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) + (u : ℂ) * I) 1 r := by
      simpa using ((hasDerivAt_id r).ofReal_comp).add_const ((u : ℂ) * I)
    have hg := (Complex.hasStrictDerivAt_cpow_const (c := (-(1 / 2 : ℂ))) (hslit r)).hasDerivAt
    have := hg.scomp r h1
    simpa [hF, Function.comp_def] using this.hasDerivWithinAt
  have hbd : ∀ r ∈ Icc (0 : ℝ) ρ, ‖(-(1 / 2 : ℂ)) * ((r : ℂ) + (u : ℂ) * I) ^ (-(1 / 2 : ℂ) - 1)‖ ≤ 1 / 2 * u ^ (-(3 / 2 : ℝ)) := by
    intro r hr
    have hz : ((r : ℂ) + (u : ℂ) * I) ≠ 0 := Complex.slitPlane_ne_zero (hslit r)
    rw [norm_mul, Complex.norm_cpow_of_ne_zero hz]
    have hn : u ≤ ‖((r : ℂ) + (u : ℂ) * I)‖ := by
      calc u = |((r : ℂ) + (u : ℂ) * I).im| := by simp [abs_of_pos hu]
        _ ≤ _ := Complex.abs_im_le_norm _
    have hre : (-(1 / 2 : ℂ) - 1).re = -(3 / 2 : ℝ) := by simp; norm_num
    have him : (-(1 / 2 : ℂ) - 1).im = 0 := by simp
    rw [hre, him]
    simp only [mul_zero, Real.exp_zero, div_one]
    have h1 : ‖((r : ℂ) + (u : ℂ) * I)‖ ^ (-(3 / 2 : ℝ)) ≤ u ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hu hn (by norm_num)
    have h2 : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (s := Icc (0 : ℝ) ρ) hder hbd
    (convex_Icc 0 ρ) (⟨le_rfl, hρ⟩ : (0 : ℝ) ∈ Icc 0 ρ) (⟨hρ, le_rfl⟩ : ρ ∈ Icc (0 : ℝ) ρ)
  have h0 : F 0 = ((u : ℂ) * I) ^ (-(1 / 2 : ℂ)) := by simp [hF]
  simp only [hF] at hmv
  have e : F ρ - F 0 = ((ρ : ℂ) + (u : ℂ) * I) ^ (-(1 / 2 : ℂ)) - ((u : ℂ) * I) ^ (-(1 / 2 : ℂ)) := by
    simp [hF]
  rw [← e]
  calc _ ≤ 1 / 2 * u ^ (-(3 / 2 : ℝ)) * ‖ρ - 0‖ := hmv
    _ = ρ / 2 * u ^ (-(3 / 2 : ℝ)) := by
      rw [sub_zero, Real.norm_of_nonneg hρ]; ring

/-- **Regularised weight versus Abel weight**: `‖k_ρ(u) - e^{-iπ/4} u^{-1/2}‖ ≤ (ρ/4) u^{3/2} + (ρ/2) u^{-3/2}` for `u > 0`.
Used to compare the regularised transform of a remainder with its Abel transform (`fctS`): the difference is absolutely small. -/
lemma hhatKer_sub_abel_le {ρ u : ℝ} (hρ : 0 ≤ ρ) (hu : 0 < u) :
    ‖hhatKer ρ u - Complex.exp (((-(π / 4) : ℝ) : ℂ) * I) * ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤
      ρ / 4 * u ^ (3 / 2 : ℝ) + ρ / 2 * u ^ (-(3 / 2 : ℝ)) := by
  rw [← cpow_mul_I_negHalf hu]
  have hz : ((ρ : ℂ) + (u : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; exact hu.ne' this
  have hn : u ≤ ‖((ρ : ℂ) + (u : ℂ) * I)‖ := by
    calc u = |((ρ : ℂ) + (u : ℂ) * I).im| := by simp [abs_of_pos hu]
      _ ≤ _ := Complex.abs_im_le_norm _
  have hnorm : ‖((ρ : ℂ) + (u : ℂ) * I) ^ (-(1 / 2 : ℂ))‖ ≤ u ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_of_ne_zero hz]
    have : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by simp
    have him : (-(1 / 2 : ℂ)).im = 0 := by simp
    rw [this, him]
    simpa using Real.rpow_le_rpow_of_nonpos hu hn (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hexp : ‖Complex.exp (((-(ρ * u ^ 2 / 4) : ℝ) : ℂ)) - 1‖ ≤ ρ * u ^ 2 / 4 := by
    have ht : 0 ≤ ρ * u ^ 2 / 4 := by positivity
    have h1 : Real.exp (-(ρ * u ^ 2 / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr h1)]
    have := Real.one_sub_le_exp_neg (ρ * u ^ 2 / 4)
    linarith
  have hsplit : hhatKer ρ u - ((u : ℂ) * I) ^ (-(1 / 2 : ℂ)) =
      ((ρ : ℂ) + (u : ℂ) * I) ^ (-(1 / 2 : ℂ)) * (Complex.exp (((-(ρ * u ^ 2 / 4) : ℝ) : ℂ)) - 1) +
        (((ρ : ℂ) + (u : ℂ) * I) ^ (-(1 / 2 : ℂ)) - ((u : ℂ) * I) ^ (-(1 / 2 : ℂ))) := by
    unfold hhatKer; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hhatKer0_diff_le hρ hu))
  rw [norm_mul]
  calc _ ≤ u ^ (-(1 / 2 : ℝ)) * (ρ * u ^ 2 / 4) :=
        mul_le_mul hnorm hexp (norm_nonneg _) (Real.rpow_nonneg hu.le _)
    _ = ρ / 4 * u ^ (3 / 2 : ℝ) := by
      have : u ^ (3 / 2 : ℝ) = u ^ (-(1 / 2 : ℝ)) * u ^ 2 := by
        rw [show (3 / 2 : ℝ) = -(1 / 2 : ℝ) + 2 by norm_num, Real.rpow_add hu, Real.rpow_two]
      rw [this]; ring

/-- info: 'FormalResearch.SignUncertainty.hhatReg_bleistein' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatReg_bleistein

/-- info: 'FormalResearch.SignUncertainty.hhatReg_halfline_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatReg_halfline_re

/-- info: 'FormalResearch.SignUncertainty.hhatKer_sub_abel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatKer_sub_abel_le

/-- info: 'FormalResearch.SignUncertainty.hhatReg_rhs_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatReg_rhs_lower

/-- info: 'FormalResearch.SignUncertainty.hhatAiry_energy_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatAiry_energy_lower

end FormalResearch.SignUncertainty
