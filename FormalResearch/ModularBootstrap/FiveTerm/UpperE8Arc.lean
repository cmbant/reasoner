module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Local

/-!
# FIVE-U package E8, part 18: tools for the circle estimate of `E8 (iv)`

* `norm_prod_sub_one_le`: `‖∏ (1 + g_i) - 1‖ ≤ exp(∑ ‖g_i‖) - 1` for complex `g_i`;
* `airyProdTail_sub_one_le`: `‖T(u) - 1‖ ≤ exp S - 1` for the infinite Airy product tail `T`, whenever the factors
  satisfy `‖factor_m - 1‖ ≤ b_m` with all finite partial sums of `b` at most `S`;
* `arc_integral`: `∫_a^b dθ/(A² + β²(θ-π)²) ≤ π/(Aβ)`;
* `circle_dist_sq`: for `θ ∈ [0, 2π]`, `‖R e^{iθ} + r‖² ≥ (R - r)² + (4Rr/π²)(θ - π)²`;
* `factor_sub_one_norm`: `‖((u - v)² + ε²)/(u - a)² - 1‖ ≤ 2|a - v|/D + ((a - v)² + ε²)/D²`, `D = ‖u - a‖`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set intervalIntegral
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.Special

/-- `‖∏ (1 + g_i) - 1‖ ≤ exp(∑ ‖g_i‖) - 1` (complex). -/
lemma norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ‖∏ i ∈ s, (1 + g i) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖g i‖) - 1 := by
  classical
  have key : ∀ s : Finset ι, ‖∏ i ∈ s, (1 + g i) - 1‖ ≤ ∏ i ∈ s, (1 + ‖g i‖) - 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      have e : (1 + g j) * ∏ i ∈ s, (1 + g i) - 1 = (1 + g j) * (∏ i ∈ s, (1 + g i) - 1) + g j := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h1 : ‖1 + g j‖ ≤ 1 + ‖g j‖ := (norm_add_le _ _).trans (by simp)
      have h2 : 0 ≤ ∏ i ∈ s, (1 + ‖g i‖) - 1 := by
        have : ∏ i ∈ s, (1 : ℝ) ≤ ∏ i ∈ s, (1 + ‖g i‖) :=
          Finset.prod_le_prod₀ (fun i _ => zero_le_one) (fun i _ => by linarith [norm_nonneg (g i)])
        simp only [Finset.prod_const_one] at this
        linarith
      nlinarith [mul_le_mul h1 ih (norm_nonneg _) (by linarith [norm_nonneg (g j)])]
  refine (key s).trans ?_
  have : ∏ i ∈ s, (1 + ‖g i‖) ≤ Real.exp (∑ i ∈ s, ‖g i‖) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => by linarith [norm_nonneg (g i)])
      (fun i _ => by linarith [Real.add_one_le_exp ‖g i‖])
  linarith

/-- **The Airy product tail is close to `1`**. -/
lemma airyProdTail_sub_one_le {f : ℕ} {uSite epsU : ℕ → ℝ} (hH : AiryProdTailHypothesis f uSite epsU) {u : ℂ}
    (hu : ∀ k : ℕ, f < k → u ≠ (airyZero k : ℂ)) {b : ℕ → ℝ} {S : ℝ}
    (hb : ∀ m : ℕ, ‖airyProdFactor uSite epsU (f + 1 + m) u - 1‖ ≤ b m)
    (hS : ∀ s : Finset ℕ, ∑ m ∈ s, b m ≤ S) :
    ‖airyProdTail f uSite epsU u - 1‖ ≤ Real.exp S - 1 := by
  have hp := hasProd_airyProdTail hH hu
  have ht : Tendsto (fun s : Finset ℕ => ‖∏ m ∈ s, airyProdFactor uSite epsU (f + 1 + m) u - 1‖) atTop
      (𝓝 ‖airyProdTail f uSite epsU u - 1‖) :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).tendsto _).comp hp
  refine le_of_tendsto' ht fun s => ?_
  have h := norm_prod_sub_one_le s (fun m => airyProdFactor uSite epsU (f + 1 + m) u - 1)
  simp only [add_sub_cancel] at h
  refine h.trans ?_
  have : ∑ m ∈ s, ‖airyProdFactor uSite epsU (f + 1 + m) u - 1‖ ≤ S :=
    (Finset.sum_le_sum fun m _ => hb m).trans (hS s)
  linarith [Real.exp_le_exp.mpr this]

/-- `∫_a^b dθ/(A² + β²(θ-π)²) ≤ π/(Aβ)`. -/
lemma arc_integral {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) {a b : ℝ} (_hab : a ≤ b) :
    ∫ θ in a..b, 1 / (A ^ 2 + β ^ 2 * (θ - π) ^ 2) ≤ π / (A * β) := by
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => Real.arctan (β * (θ - π) / A) / (A * β))
      (1 / (A ^ 2 + β ^ 2 * (θ - π) ^ 2)) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => β * (θ - π) / A) (β / A) θ := by
      have := ((hasDerivAt_id θ).sub_const π).const_mul β |>.div_const A
      simpa using this
    have h2 := (h1.arctan).div_const (A * β)
    convert h2 using 1
    have hq : 0 < A ^ 2 + β ^ 2 * (θ - π) ^ 2 := by positivity
    field_simp
  have hcont : Continuous fun θ : ℝ => 1 / (A ^ 2 + β ^ 2 * (θ - π) ^ 2) := by
    refine Continuous.div continuous_const (by fun_prop) fun θ => by positivity
  rw [integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) (hcont.intervalIntegrable _ _)]
  have h1 := Real.arctan_lt_pi_div_two (β * (b - π) / A)
  have h2 := Real.neg_pi_div_two_lt_arctan (β * (a - π) / A)
  rw [← sub_div]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  linarith

/-- `‖R e^{iθ} + r‖² ≥ (R - r)² + (4Rr/π²)(θ - π)²` for `θ ∈ [0, 2π]`. -/
lemma circle_dist_sq {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ ≤ 2 * π) :
    (R - r) ^ 2 + 4 * R * r / π ^ 2 * (θ - π) ^ 2 ≤ ‖circleMap 0 R θ - ((-r : ℝ) : ℂ)‖ ^ 2 := by
  have hpi := Real.pi_pos
  have hnsq : ‖circleMap 0 R θ - ((-r : ℝ) : ℂ)‖ ^ 2 = (R * Real.cos θ + r) ^ 2 + (R * Real.sin θ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [circleMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [hnsq]
  have hc : Real.cos θ = 2 * Real.sin ((π - θ) / 2) ^ 2 - 1 := by
    have : θ = π - 2 * ((π - θ) / 2) := by ring
    conv_lhs => rw [this]
    rw [Real.cos_pi_sub, Real.cos_two_mul, Real.cos_sq']
    ring
  have hsin : ((θ - π) / π) ^ 2 ≤ Real.sin ((π - θ) / 2) ^ 2 := by
    have hx : |(π - θ) / 2| ≤ π / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hs := Real.mul_le_sin (x := |(π - θ) / 2|) (abs_nonneg _) hx
    have hsa : Real.sin |(π - θ) / 2| ^ 2 = Real.sin ((π - θ) / 2) ^ 2 := by
      rcases abs_cases ((π - θ) / 2) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, Real.sin_neg]; ring
    rw [← hsa]
    have h3 : 0 ≤ 2 / π * |(π - θ) / 2| := by positivity
    have : ((θ - π) / π) ^ 2 = (2 / π * |(π - θ) / 2|) ^ 2 := by
      rw [mul_pow, sq_abs]; field_simp; ring
    rw [this]
    exact pow_le_pow_left₀ h3 hs 2
  have hs2 := Real.sin_sq_add_cos_sq θ
  have hRr : 0 ≤ R * r := mul_nonneg hR hr
  have e1 : (R * Real.cos θ + r) ^ 2 + (R * Real.sin θ) ^ 2 =
      (R - r) ^ 2 + 4 * (R * r) * Real.sin ((π - θ) / 2) ^ 2 := by
    linear_combination R ^ 2 * hs2 + 2 * R * r * hc
  rw [e1]
  have : 4 * R * r / π ^ 2 * (θ - π) ^ 2 = 4 * (R * r) * ((θ - π) / π) ^ 2 := by
    field_simp
  rw [this]
  nlinarith only [mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ 4 * (R * r))]

/-- The size of a normalised factor minus one. -/
lemma factor_sub_one_norm {u : ℂ} {a v e : ℝ} (hu : u ≠ (a : ℂ)) :
    ‖((u - (v : ℂ)) ^ 2 + (e : ℂ) ^ 2) / (u - (a : ℂ)) ^ 2 - 1‖ ≤
      2 * |a - v| / ‖u - (a : ℂ)‖ + ((a - v) ^ 2 + e ^ 2) / ‖u - (a : ℂ)‖ ^ 2 := by
  have hne : u - (a : ℂ) ≠ 0 := sub_ne_zero.mpr hu
  have hD : 0 < ‖u - (a : ℂ)‖ := norm_pos_iff.mpr hne
  have e1 : ((u - (v : ℂ)) ^ 2 + (e : ℂ) ^ 2) / (u - (a : ℂ)) ^ 2 - 1 =
      (2 * (a - v : ℝ) * (u - (a : ℂ)) + (((a - v : ℝ) : ℂ) ^ 2 + (e : ℂ) ^ 2)) / (u - (a : ℂ)) ^ 2 := by
    field_simp
    push_cast
    ring
  rw [e1, norm_div, norm_pow]
  have h1 : ‖2 * ((a - v : ℝ) : ℂ) * (u - (a : ℂ)) + (((a - v : ℝ) : ℂ) ^ 2 + (e : ℂ) ^ 2)‖ ≤
      2 * |a - v| * ‖u - (a : ℂ)‖ + ((a - v) ^ 2 + e ^ 2) := by
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖2 * ((a - v : ℝ) : ℂ) * (u - (a : ℂ))‖ = 2 * |a - v| * ‖u - (a : ℂ)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; simp
    have h3 : ‖((a - v : ℝ) : ℂ) ^ 2 + (e : ℂ) ^ 2‖ ≤ (a - v) ^ 2 + e ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    linarith
  rw [div_le_iff₀ (by positivity)]
  have : (2 * |a - v| / ‖u - (a : ℂ)‖ + ((a - v) ^ 2 + e ^ 2) / ‖u - (a : ℂ)‖ ^ 2) * ‖u - (a : ℂ)‖ ^ 2 =
      2 * |a - v| * ‖u - (a : ℂ)‖ + ((a - v) ^ 2 + e ^ 2) := by
    field_simp
  rw [this]
  exact h1

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
