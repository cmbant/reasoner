module

public import Mathlib

/-!
# SPIN-Z: the chiral cosine kernel and its shift bound `isl:eq-F9`

Paper II, `spinning_integer_poincare.tex`, `isl:F1`(2).  `C_c(A, t) = cos((4 pi / c) sqrt(A t))` (`chiC`,
well defined for every `A, t in C`: the cosine is even, so the branch of the square root is irrelevant
(`chiC_eq_cos_of_sq`)), and `K_N^{(c)}(w; u) = C_c(2 a w^2, u/2) - C_c(2 a w^2 + N, u/2)`.

Proved: `eq:F9`, `|K_N^{(c)}(w; u)| <= min(2, 4 pi^2 N u / c^2) exp(4 pi sqrt(a) |Im w| sqrt(u) / c)`
(`norm_chiC_sub_le`), for every `w in C`, `a, c > 0`, `N, u >= 0`.  The proof avoids derivatives: with
`x = (4 pi/c) sqrt(a u) w`, `y = (4 pi/c) sqrt(a u) w'`, `w'^2 = w^2 + N/(2a)`, one has
`cos x - cos y = -2 sin p sin q` with `p q = (x^2 - y^2)/4` a constant, `|sin z| <= |z| e^{|Im z|}`
(`norm_sin_le`) and `|Im p| + |Im q| = max(|Im x|, |Im y|) = |Im x|` (`abs_im_le_of_sq_add`).
-/

@[expose] public section

open Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `|cos x| <= exp |Im x|`. -/
lemma norm_cos_le (x : ℂ) : ‖Complex.cos x‖ ≤ Real.exp |x.im| := by
  rw [Complex.cos, norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have e1 : (x * Complex.I).re = -x.im := by simp
  have e2 : (-x * Complex.I).re = x.im := by simp
  rw [e1, e2]
  have h1 : Real.exp (-x.im) ≤ Real.exp |x.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have h3 : Real.exp x.im ≤ Real.exp |x.im| := Real.exp_le_exp.mpr (le_abs_self _)
  linarith

/-- `sin p = p * int_0^1 cos (s p) ds`. -/
lemma sin_eq_mul_integral (p : ℂ) :
    Complex.sin p = p * ∫ s in (0 : ℝ)..1, Complex.cos ((s : ℂ) * p) := by
  by_cases hp : p = 0
  · simp [hp]
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.sin ((s : ℂ) * p) / p) (Complex.cos ((s : ℂ) * p)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * p) p s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const p
    have h2 := (Complex.hasDerivAt_sin ((s : ℂ) * p)).scomp s h1
    have h3 := h2.div_const p
    have e : p • Complex.cos ((s : ℂ) * p) / p = Complex.cos ((s : ℂ) * p) := by
      rw [smul_eq_mul, mul_div_cancel_left₀ _ hp]
    rw [e] at h3
    exact h3
  have hc : Continuous fun s : ℝ => Complex.cos ((s : ℂ) * p) := by fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [this]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, Complex.sin_zero,
    zero_div, sub_zero]
  field_simp

/-- `|sin p| <= |p| exp |Im p|`. -/
lemma norm_sin_le (p : ℂ) : ‖Complex.sin p‖ ≤ ‖p‖ * Real.exp |p.im| := by
  rw [sin_eq_mul_integral p, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => Complex.cos ((s : ℂ) * p)) (C := Real.exp |p.im|) (fun s hs => by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le zero_le_one] using
        (Set.Ioc_subset_Icc_self hs)
      refine (norm_cos_le _).trans (Real.exp_le_exp.mpr ?_)
      have : ((s : ℂ) * p).im = s * p.im := by simp
      rw [this, abs_mul, abs_of_nonneg hs'.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hs'.2)
  simpa using h

/-- For `w'^2 = w^2 + s`, `s >= 0`: `|Im w'| <= |Im w|` (`|Im w|^2 = (|w^2| - Re w^2)/2`). -/
lemma abs_im_le_of_sq_add {w w' : ℂ} {s : ℝ} (hs : 0 ≤ s) (h : w' ^ 2 = w ^ 2 + s) :
    |w'.im| ≤ |w.im| := by
  have key : ∀ v : ℂ, v.im ^ 2 = (‖v ^ 2‖ - (v ^ 2).re) / 2 := by
    intro v
    have h1 : ‖v ^ 2‖ = v.re ^ 2 + v.im ^ 2 := by
      rw [norm_pow, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
      ring
    have h2 : (v ^ 2).re = v.re ^ 2 - v.im ^ 2 := by simp [sq]
    rw [h1, h2]; ring
  have htri : ‖w ^ 2 + (s : ℂ)‖ ≤ ‖w ^ 2‖ + s := by
    refine (norm_add_le _ _).trans ?_
    simp [abs_of_nonneg hs]
  have hre : (w ^ 2 + (s : ℂ)).re = (w ^ 2).re + s := by simp
  have : w'.im ^ 2 ≤ w.im ^ 2 := by
    rw [key w', key w, h, hre]
    linarith
  exact sq_le_sq.mp this

/-- `|cos x - cos y| <= (1/2) |x^2 - y^2| exp |Im x|` when `|Im y| <= |Im x|`
(`cos x - cos y = -2 sin p sin q`, `p q = (x^2 - y^2)/4`). -/
lemma norm_cos_sub_cos_le {x y : ℂ} (h : |y.im| ≤ |x.im|) :
    ‖Complex.cos x - Complex.cos y‖ ≤ (1 / 2) * ‖x ^ 2 - y ^ 2‖ * Real.exp |x.im| := by
  set p := (x + y) / 2 with hp
  set q := (x - y) / 2 with hq
  have e1 : Complex.cos x - Complex.cos y = -2 * Complex.sin p * Complex.sin q := by
    rw [Complex.cos_sub_cos]
  have e2 : p * q = (x ^ 2 - y ^ 2) / 4 := by rw [hp, hq]; ring
  have hsum : |p.im| + |q.im| ≤ |x.im| := by
    have : p.im = (x.im + y.im) / 2 := by simp [hp]
    have h' : q.im = (x.im - y.im) / 2 := by simp [hq]
    rw [this, h']
    have := abs_le.mp h
    rcases abs_cases x.im with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases ((x.im + y.im) / 2) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases abs_cases ((x.im - y.im) / 2) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith [this.1, this.2]
  have hs1 := norm_sin_le p
  have hs2 := norm_sin_le q
  rw [e1, norm_mul, norm_mul]
  have h2n : ‖(-2 : ℂ)‖ = 2 := by simp
  rw [h2n]
  have hpq : ‖p‖ * ‖q‖ = ‖x ^ 2 - y ^ 2‖ / 4 := by
    rw [← norm_mul, e2, norm_div]; norm_num
  have hexp : Real.exp |p.im| * Real.exp |q.im| ≤ Real.exp |x.im| := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hsum
  calc 2 * ‖Complex.sin p‖ * ‖Complex.sin q‖
      ≤ 2 * (‖p‖ * Real.exp |p.im|) * (‖q‖ * Real.exp |q.im|) := by
        gcongr
    _ = 2 * (‖p‖ * ‖q‖) * (Real.exp |p.im| * Real.exp |q.im|) := by ring
    _ ≤ 2 * (‖x ^ 2 - y ^ 2‖ / 4) * Real.exp |x.im| := by
        rw [hpq]; gcongr
    _ = (1 / 2) * ‖x ^ 2 - y ^ 2‖ * Real.exp |x.im| := by ring

/-- `C_c(A, t) = cos((4 pi / c) sqrt(A t))`. -/
noncomputable def chiC (c : ℝ) (A t : ℂ) : ℂ :=
  Complex.cos ((4 * π / c : ℝ) * (A * t) ^ ((2 : ℂ)⁻¹))

/-- The branch of the square root is irrelevant. -/
lemma chiC_eq_cos_of_sq {c : ℝ} {A t r : ℂ} (h : r ^ 2 = A * t) :
    chiC c A t = Complex.cos ((4 * π / c : ℝ) * r) := by
  unfold chiC
  have hs : ((A * t) ^ ((2 : ℂ)⁻¹)) ^ 2 = A * t := Complex.cpow_ofNat_inv_pow _ 2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans h.symm) with h1 | h1
  · rw [h1]
  · rw [h1, mul_neg, Complex.cos_neg]

/-- **`isl:eq-F9`**: the chiral shift bound
`|C_c(2 a w^2, u/2) - C_c(2 a w^2 + N, u/2)| <= min(2, 4 pi^2 N u/c^2) exp(4 pi sqrt a |Im w| sqrt u / c)`. -/
theorem norm_chiC_sub_le {a c N u : ℝ} (ha : 0 < a) (hc : 0 < c) (hN : 0 ≤ N) (hu : 0 ≤ u)
    (w : ℂ) :
    ‖chiC c (2 * a * w ^ 2) ((u : ℂ) / 2) - chiC c (2 * a * w ^ 2 + N) ((u : ℂ) / 2)‖ ≤
      min 2 (4 * π ^ 2 * N * u / c ^ 2) * Real.exp (4 * π * Real.sqrt a * |w.im| * Real.sqrt u / c) := by
  set w' : ℂ := ((w ^ 2 + (N / (2 * a) : ℝ) : ℂ)) ^ ((2 : ℂ)⁻¹) with hw'
  have hw'2 : w' ^ 2 = w ^ 2 + ((N / (2 * a) : ℝ) : ℂ) := Complex.cpow_ofNat_inv_pow _ 2
  set κ : ℝ := 4 * π / c * Real.sqrt (a * u) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hau : Real.sqrt (a * u) ^ 2 = a * u := Real.sq_sqrt (by positivity)
  have hr : ((Real.sqrt (a * u) : ℝ) * w) ^ 2 = 2 * a * w ^ 2 * ((u : ℂ) / 2) := by
    have : ((Real.sqrt (a * u) : ℝ) : ℂ) ^ 2 = ((a * u : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hau]
    rw [mul_pow, this]; push_cast; ring
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hsq : ((Real.sqrt (a * u) : ℝ) : ℂ) ^ 2 = ((a * u : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, hau]
  have hr' : ((Real.sqrt (a * u) : ℝ) * w') ^ 2 = (2 * a * w ^ 2 + N) * ((u : ℂ) / 2) := by
    rw [mul_pow, hsq, hw'2]; push_cast; field_simp
  have e1 := chiC_eq_cos_of_sq (c := c) hr
  have e2 := chiC_eq_cos_of_sq (c := c) hr'
  rw [e1, e2]
  set x : ℂ := ((4 * π / c : ℝ) : ℂ) * (((Real.sqrt (a * u) : ℝ) : ℂ) * w) with hx
  set y : ℂ := ((4 * π / c : ℝ) : ℂ) * (((Real.sqrt (a * u) : ℝ) : ℂ) * w') with hy
  have hxi : x.im = κ * w.im := by simp [hx, hκ, mul_assoc]
  have hyi : y.im = κ * w'.im := by simp [hy, hκ, mul_assoc]
  have hw'im : |w'.im| ≤ |w.im| := abs_im_le_of_sq_add (by positivity) hw'2
  have himy : |y.im| ≤ |x.im| := by
    rw [hxi, hyi, abs_mul κ w'.im, abs_mul κ w.im, abs_of_nonneg hκ0]
    exact mul_le_mul_of_nonneg_left hw'im hκ0
  have hexp : |x.im| = 4 * π * Real.sqrt a * |w.im| * Real.sqrt u / c := by
    rw [hxi, abs_mul κ w.im, abs_of_nonneg hκ0, hκ, Real.sqrt_mul ha.le]
    field_simp
  have hxy : x ^ 2 - y ^ 2 = (((-(8 * π ^ 2 * N * u / c ^ 2)) : ℝ) : ℂ) := by
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [hx, hy, mul_pow, mul_pow, mul_pow, mul_pow, hsq, hw'2]
    push_cast
    field_simp
    ring
  rw [← hexp]
  have hA : ‖Complex.cos x - Complex.cos y‖ ≤ 2 * Real.exp |x.im| := by
    have h1 := norm_cos_le x
    have h2 := norm_cos_le y
    have h3 : Real.exp |y.im| ≤ Real.exp |x.im| := Real.exp_le_exp.mpr himy
    calc ‖Complex.cos x - Complex.cos y‖ ≤ ‖Complex.cos x‖ + ‖Complex.cos y‖ := norm_sub_le _ _
      _ ≤ 2 * Real.exp |x.im| := by linarith
  have hB : ‖Complex.cos x - Complex.cos y‖ ≤ (4 * π ^ 2 * N * u / c ^ 2) * Real.exp |x.im| := by
    refine (norm_cos_sub_cos_le himy).trans (le_of_eq ?_)
    rw [hxy, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * π ^ 2 * N * u / c ^ 2)]
    ring
  rcases le_total 2 (4 * π ^ 2 * N * u / c ^ 2) with h | h
  · rw [min_eq_left h]; exact hA
  · rw [min_eq_right h]; exact hB

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_sin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_sin_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_chiC_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_chiC_sub_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
