module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# FIVE-U package E6, step S4: the Euler product of the hole with a rate
(Lemma C12 (1), `cts:regII-fl`, TeX lines 1017-1027: "Euler's product then gives `cos(2πu')`")

For the equispaced hole `m = 0, ±1, …, ±M` around a point `ς` with width `s`,
`G_M(ς, s) = (ς² + s²) ∏_{m=1}^{M} ((m-ς)² + s²)((m+ς)² + s²)` is `∏_{|m| ≤ M} ((m-ς)² + s²)`.
Euler's sine product, with the rate coming from the tail estimate `‖∏_{m>M}(1 - w²/m²) - 1‖ ≤ e^{|w|²/M} - 1`, gives
`(cosh 2πs - cos 2πς)/2 = |sin π(ς + i s)|² ≍ π² G_M/(M!)⁴` up to the factors `E^{±2}`, `E = e^{(ς²+s²)/M}`.
This is the exact origin of `cosh(2πη_II) - cos(2πu')` in `cts:regII-2side`.  Class: proved.

* `sin_sq_norm`: `|sin π(ς + i s)|² = (cosh 2πs - cos 2πς)/2`.
* `euler_tail`: `‖sin(π w) - π w ∏_{j<M}(1 - w²/(j+1)²)‖ ≤ ‖π w ∏_{j<M}(...)‖ (e^{‖w‖²/M} - 1)`.
* `euler_hole`: the two-sided bound in terms of `G_M`.
-/

@[expose] public section

open Filter Topology Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

/-- `|sin(a + i b)|² = sin² a + sinh² b`. -/
lemma norm_sin_add_mul_I_sq (a b : ℝ) :
    ‖Complex.sin ((a : ℂ) + b * Complex.I)‖ ^ 2 = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.sin_add_mul_I, Complex.sq_norm, Complex.normSq_apply]
  simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  have h1 := Real.cosh_sq b
  have h2 := Real.sin_sq_add_cos_sq a
  linear_combination (Real.sin a ^ 2) * h1 + (Real.sinh b ^ 2) * h2

/-- `|sin π(ς + i s)|² = (cosh 2πs - cos 2πς)/2`. -/
lemma sin_sq_norm (ς s : ℝ) :
    ‖Complex.sin ((π : ℂ) * ((ς : ℂ) + s * Complex.I))‖ ^ 2 =
      (Real.cosh (2 * π * s) - Real.cos (2 * π * ς)) / 2 := by
  have h : (π : ℂ) * ((ς : ℂ) + s * Complex.I) = ((π * ς : ℝ) : ℂ) + ((π * s : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, norm_sin_add_mul_I_sq]
  have e1 : Real.sin (π * ς) ^ 2 = (1 - Real.cos (2 * π * ς)) / 2 := by
    have := Real.cos_sq' (π * ς)
    have h2 := Real.cos_two_mul (π * ς)
    rw [show 2 * π * ς = 2 * (π * ς) by ring, h2]
    nlinarith [Real.sin_sq_add_cos_sq (π * ς)]
  have e2 : Real.sinh (π * s) ^ 2 = (Real.cosh (2 * π * s) - 1) / 2 := by
    rw [show 2 * π * s = 2 * (π * s) by ring, Real.cosh_two_mul]
    nlinarith [Real.cosh_sq (π * s)]
  rw [e1, e2]; ring

/-- The partial Euler product `∏_{j<n} (1 - w²/(j+1)²)`. -/
noncomputable def eulerP (w : ℂ) (n : ℕ) : ℂ := ∏ j ∈ range n, ((1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2)

lemma sum_inv_sq_Ico_le (M : ℕ) (hM : 1 ≤ M) (n : ℕ) (hMn : M ≤ n) :
    ∑ j ∈ Ico M n, 1 / (((j : ℝ) + 1) ^ 2) ≤ 1 / (M : ℝ) - 1 / (n : ℝ) := by
  induction n, hMn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le hM hk)
    have : 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hk0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hk0]
    linarith

/-- The tail of the Euler product: `‖P_n - P_M‖ ≤ ‖P_M‖ (e^{‖w‖²/M} - 1)` for `n ≥ M ≥ 1`. -/
lemma eulerP_tail (w : ℂ) (M n : ℕ) (hM : 1 ≤ M) (hMn : M ≤ n) :
    ‖eulerP w n - eulerP w M‖ ≤ ‖eulerP w M‖ * (Real.exp (‖w‖ ^ 2 / M) - 1) := by
  have hsplit : eulerP w n = eulerP w M * ∏ j ∈ Ico M n, ((1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2) := by
    unfold eulerP; rw [Finset.prod_range_mul_prod_Ico _ hMn]
  have h1 : eulerP w n - eulerP w M =
      eulerP w M * (∏ j ∈ Ico M n, (1 + (-(w ^ 2 / ((j : ℂ) + 1) ^ 2))) - 1) := by
    rw [hsplit]; simp only [← sub_eq_add_neg]; ring
  rw [h1, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (Finset.norm_prod_one_add_sub_one_le (Ico M n) _).trans ?_
  have hsum : ∑ j ∈ Ico M n, ‖-(w ^ 2 / ((j : ℂ) + 1) ^ 2)‖ ≤ ‖w‖ ^ 2 / M := by
    have : ∀ j ∈ Ico M n, ‖-(w ^ 2 / ((j : ℂ) + 1) ^ 2)‖ = ‖w‖ ^ 2 * (1 / (((j : ℝ) + 1) ^ 2)) := by
      intro j _
      rw [norm_neg, norm_div, norm_pow, norm_pow]
      have : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
        rw [show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [this]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    have h2 := sum_inv_sq_Ico_le M hM n hMn
    have h3 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    calc ‖w‖ ^ 2 * ∑ j ∈ Ico M n, 1 / (((j : ℝ) + 1) ^ 2) ≤ ‖w‖ ^ 2 * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ‖w‖ ^ 2 / M := by ring
  have := Real.exp_le_exp.mpr hsum
  linarith

/-- **The rate in Euler's sine product**: `‖sin(πw) - πw P_M‖ ≤ ‖πw P_M‖ (e^{‖w‖²/M} - 1)`. -/
theorem euler_tail (w : ℂ) (M : ℕ) (hM : 1 ≤ M) :
    ‖Complex.sin (π * w) - π * w * eulerP w M‖ ≤
      ‖π * w * eulerP w M‖ * (Real.exp (‖w‖ ^ 2 / M) - 1) := by
  have hlim : Tendsto (fun n : ℕ => ‖π * w * eulerP w n - π * w * eulerP w M‖) atTop
      (𝓝 ‖Complex.sin (π * w) - π * w * eulerP w M‖) :=
    ((Complex.tendsto_euler_sin_prod w).sub_const _).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop M] with n hn
  have := eulerP_tail w M n hM hn
  calc ‖π * w * eulerP w n - π * w * eulerP w M‖ = ‖π * w‖ * ‖eulerP w n - eulerP w M‖ := by
        rw [← mul_sub, norm_mul]
    _ ≤ ‖π * w‖ * (‖eulerP w M‖ * (Real.exp (‖w‖ ^ 2 / M) - 1)) :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = ‖π * w * eulerP w M‖ * (Real.exp (‖w‖ ^ 2 / M) - 1) := by rw [norm_mul (π * w)]; ring

/-- `G_M(ς, s) = ∏_{|m| ≤ M} ((m-ς)² + s²)`, written as `(ς²+s²) ∏_{m=1}^{M} ((m-ς)²+s²)((m+ς)²+s²)`. -/
noncomputable def holeG (M : ℕ) (ς s : ℝ) : ℝ :=
  (ς ^ 2 + s ^ 2) * ∏ m ∈ range M, ((((m : ℝ) + 1) - ς) ^ 2 + s ^ 2) * ((((m : ℝ) + 1) + ς) ^ 2 + s ^ 2)

/-- `(M!)⁴ = ∏_{m=1}^{M} (m²)²`. -/
noncomputable def holeD (M : ℕ) : ℝ := ∏ m ∈ range M, (((m : ℝ) + 1) ^ 2) ^ 2

lemma holeD_pos (M : ℕ) : 0 < holeD M := Finset.prod_pos fun m _ => by positivity

lemma norm_factor_sq (ς s a : ℝ) (ha : a ≠ 0) :
    ‖(1 : ℂ) - ((ς : ℂ) + s * Complex.I) ^ 2 / (a : ℂ) ^ 2‖ ^ 2 =
      (((a - ς) ^ 2 + s ^ 2) * ((a + ς) ^ 2 + s ^ 2)) / (a ^ 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h : (1 : ℂ) - ((ς : ℂ) + s * Complex.I) ^ 2 / (a : ℂ) ^ 2 =
      (((1 - (ς ^ 2 - s ^ 2) / a ^ 2 : ℝ) : ℂ)) + ((-(2 * ς * s) / a ^ 2 : ℝ) : ℂ) * Complex.I := by
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    push_cast
    field_simp
    linear_combination (-(s : ℂ) ^ 2) * Complex.I_sq
  rw [h]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

/-- `‖π w P_M‖² = π² G_M / D_M` for `w = ς + i s`. -/
lemma norm_euler_sq (ς s : ℝ) (M : ℕ) :
    ‖(π : ℂ) * ((ς : ℂ) + s * Complex.I) * eulerP ((ς : ℂ) + s * Complex.I) M‖ ^ 2 =
      π ^ 2 * holeG M ς s / holeD M := by
  set w : ℂ := (ς : ℂ) + s * Complex.I with hw
  have hP : ‖eulerP w M‖ ^ 2 = (∏ m ∈ range M, ((((m : ℝ) + 1) - ς) ^ 2 + s ^ 2) *
      ((((m : ℝ) + 1) + ς) ^ 2 + s ^ 2)) / holeD M := by
    unfold eulerP holeD
    rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    have := norm_factor_sq ς s ((m : ℝ) + 1) (by positivity)
    rw [hw]
    simpa using this
  have hπ : ‖(π : ℂ)‖ = π := by simp [abs_of_pos Real.pi_pos]
  have hw2 : ‖w‖ ^ 2 = ς ^ 2 + s ^ 2 := by
    rw [hw, Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  rw [norm_mul, norm_mul, hπ, mul_pow, mul_pow, hw2, hP]
  unfold holeG
  ring

/-- **The Euler product of the hole with a rate.**  For `E = e^{(ς²+s²)/M} < 2`:
`(cosh 2πs - cos 2πς)/2 ≤ E² π² G_M/D_M` and `π² G_M/D_M ≤ (2-E)⁻² (cosh 2πs - cos 2πς)/2`. -/
theorem euler_hole (ς s : ℝ) (M : ℕ) (hM : 1 ≤ M) (hE : Real.exp ((ς ^ 2 + s ^ 2) / M) < 2) :
    (Real.cosh (2 * π * s) - Real.cos (2 * π * ς)) / 2 ≤
        Real.exp ((ς ^ 2 + s ^ 2) / M) ^ 2 * (π ^ 2 * holeG M ς s / holeD M) ∧
      π ^ 2 * holeG M ς s / holeD M ≤
        (Real.cosh (2 * π * s) - Real.cos (2 * π * ς)) / 2 / (2 - Real.exp ((ς ^ 2 + s ^ 2) / M)) ^ 2 := by
  set w : ℂ := (ς : ℂ) + s * Complex.I with hw
  have hw2 : ‖w‖ ^ 2 = ς ^ 2 + s ^ 2 := by
    rw [hw, Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have ht := euler_tail w M hM
  rw [hw2] at ht
  set E := Real.exp ((ς ^ 2 + s ^ 2) / M) with hEdef
  have hsin := sin_sq_norm ς s
  have hp := norm_euler_sq ς s M
  set S := ‖Complex.sin ((π : ℂ) * w)‖ with hS
  set p := ‖(π : ℂ) * w * eulerP w M‖ with hpdef
  have hS0 : 0 ≤ S := norm_nonneg _
  have hp0 : 0 ≤ p := norm_nonneg _
  have h1 : S ≤ E * p := by
    have := norm_le_norm_add_norm_sub' (Complex.sin ((π : ℂ) * w)) ((π : ℂ) * w * eulerP w M)
    nlinarith only [this, ht]
  have h2 : p * (2 - E) ≤ S := by
    have := norm_sub_norm_le ((π : ℂ) * w * eulerP w M) (Complex.sin ((π : ℂ) * w))
    rw [norm_sub_rev] at this
    nlinarith only [this, ht]
  have hE0 : 0 < 2 - E := by linarith
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  constructor
  · rw [← hsin, ← hp]
    nlinarith only [h1, hS0, hp0, hE1]
  · rw [← hsin, ← hp, le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (mul_nonneg hp0 hE0.le) h2 2
    nlinarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.euler_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms euler_tail

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.euler_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms euler_hole

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
