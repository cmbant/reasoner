module

public import Mathlib

/-!
# SPIN-Z Part A: the Virasoro density `rho_V` and the bounds on `D_a` (`isl:I2`(1), `eq:L10`)

Paper II, `spinning_integer_poincare.tex`, `isl:I2`(1), and `spinning_integer_liouville.tex`,
`spinnotes:L2`(1).  For `a >= 2`, `u >= 0`
`D_a(u) = cosh(2 pi sqrt(a u)) - cosh(2 pi sqrt((a-2)u))`, `D_0(u) = 2 sin^2(pi sqrt(2u))`, and
`rho_V(E,J) = 2/sqrt(E^2-J^2) [D_a(E+J) D_a(E-J) - D_0(E+J) D_0(E-J)]` (`eq:L10`, `2 t_{L,R} = E +- J`).

Proved (all `a >= 2`; the paper states `a >= 4`):
* `Da_eq`: `D_a(u) = (1/2) e^x (1 - e^{-(x-y)})(1 - e^{-(x+y)})`, `x = 2 pi sqrt(a u)`, `y = 2 pi sqrt((a-2)u)`;
* `Da_le`: `D_a(u) <= 4 pi^2 u e^{2 pi sqrt(a u)}` (upper bound of `isl:I2`(1));
* `Da_ge_quad`: `D_a(u) >= 4 pi^2 u`; `D0_le`: `0 <= D_0(u) <= min(2, 4 pi^2 u)`;
* `Da_lower` (`isl:I2`(1) lower bound): `D_a(u) >= c_6 a^{-1/2} min(1,u) e^{2 pi sqrt(a u)}`,
  `c_6 = (1 - e^{-1})^2/2`, for `a >= 2`, `u >= 0`;
* `rhoV_pos`: `rho_V > 0` for `E > |J|`; `rhoV_ge`: `rho_V >= D_a(E+J) D_a(E-J)/sqrt(E^2-J^2)` when
  `max(t_L, t_R) >= 1`.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `D_a(u) = cosh(2 pi sqrt(a u)) - cosh(2 pi sqrt((a-2) u))`. -/
noncomputable def Da (a u : ℝ) : ℝ :=
  Real.cosh (2 * π * Real.sqrt (a * u)) - Real.cosh (2 * π * Real.sqrt ((a - 2) * u))

/-- `D_0(u) = 2 sin^2(pi sqrt(2u))`. -/
noncomputable def D0 (u : ℝ) : ℝ := 2 * Real.sin (π * Real.sqrt (2 * u)) ^ 2

/-- The Virasoro density `rho_V(E, J)` of `eq:L10`. -/
noncomputable def rhoV (a E : ℝ) (J : ℤ) : ℝ :=
  2 / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
    (Da a (E + J) * Da a (E - J) - D0 (E + J) * D0 (E - J))

lemma cosh_sub_cosh_eq (x y : ℝ) :
    Real.cosh x - Real.cosh y =
      (1 / 2) * Real.exp x * (1 - Real.exp (-(x - y))) * (1 - Real.exp (-(x + y))) := by
  have e1 : Real.exp (-(x - y)) = Real.exp y / Real.exp x := by
    rw [neg_sub, Real.exp_sub]
  have e2 : Real.exp (-(x + y)) = 1 / (Real.exp x * Real.exp y) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]; field_simp
  rw [Real.cosh_eq, Real.cosh_eq, e1, e2, Real.exp_neg, Real.exp_neg]
  have hx := Real.exp_pos x
  have hy := Real.exp_pos y
  field_simp
  ring

section aux

variable {a u : ℝ}

lemma sqrt_sq_data (ha : 2 ≤ a) (hu : 0 ≤ u) :
    (2 * π * Real.sqrt (a * u)) ^ 2 - (2 * π * Real.sqrt ((a - 2) * u)) ^ 2 = 8 * π ^ 2 * u := by
  have h1 : Real.sqrt (a * u) ^ 2 = a * u := Real.sq_sqrt (by nlinarith)
  have h2 : Real.sqrt ((a - 2) * u) ^ 2 = (a - 2) * u := Real.sq_sqrt (by nlinarith)
  linear_combination (4 * π ^ 2) * h1 - (4 * π ^ 2) * h2

lemma sqrt_le_data (hu : 0 ≤ u) :
    2 * π * Real.sqrt ((a - 2) * u) ≤ 2 * π * Real.sqrt (a * u) :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by positivity)

end aux

/-- **Upper bound of `isl:I2`(1)**: `D_a(u) <= 4 pi^2 u e^{2 pi sqrt(a u)}`. -/
theorem Da_le {a u : ℝ} (ha : 2 ≤ a) (hu : 0 ≤ u) :
    Da a u ≤ 4 * π ^ 2 * u * Real.exp (2 * π * Real.sqrt (a * u)) := by
  unfold Da
  set x := 2 * π * Real.sqrt (a * u) with hx
  set y := 2 * π * Real.sqrt ((a - 2) * u) with hy
  have hxy : y ≤ x := sqrt_le_data hu
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hq : x ^ 2 - y ^ 2 = 8 * π ^ 2 * u := sqrt_sq_data ha hu
  rw [cosh_sub_cosh_eq]
  have h1 : 1 - Real.exp (-(x - y)) ≤ x - y := by
    linarith [Real.add_one_le_exp (-(x - y))]
  have h2 : 1 - Real.exp (-(x + y)) ≤ x + y := by
    linarith [Real.add_one_le_exp (-(x + y))]
  have h1' : 0 ≤ 1 - Real.exp (-(x - y)) := by
    have : Real.exp (-(x - y)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h2' : 0 ≤ 1 - Real.exp (-(x + y)) := by
    have : Real.exp (-(x + y)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hE := Real.exp_pos x
  calc 1 / 2 * Real.exp x * (1 - Real.exp (-(x - y))) * (1 - Real.exp (-(x + y)))
      ≤ 1 / 2 * Real.exp x * (x - y) * (x + y) := by
        gcongr
    _ = 1 / 2 * Real.exp x * (x ^ 2 - y ^ 2) := by ring
    _ = _ := by rw [hq]; ring

/-- `D_a(u) > 4 pi^2 u` for `u > 0` (`cosh x - cosh y > (x^2 - y^2)/2` for `0 <= y < x`). -/
theorem Da_gt_quad {a u : ℝ} (ha : 2 ≤ a) (hu : 0 < u) : 4 * π ^ 2 * u < Da a u := by
  unfold Da
  set x := 2 * π * Real.sqrt (a * u) with hx
  set y := 2 * π * Real.sqrt ((a - 2) * u) with hy
  have hxy : y ≤ x := sqrt_le_data hu.le
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hq : x ^ 2 - y ^ 2 = 8 * π ^ 2 * u := sqrt_sq_data ha hu.le
  have hlt : y < x := by
    by_contra h
    have : x = y := le_antisymm (not_lt.mp h) hxy
    have h0 : x ^ 2 - y ^ 2 = 0 := by rw [this]; ring
    have : 0 < 8 * π ^ 2 * u := by positivity
    linarith
  have hmono : StrictMonoOn (fun t : ℝ => Real.cosh t - t ^ 2 / 2) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) ?_
    intro t ht
    rw [interior_Ici] at ht
    have hd : deriv (fun t : ℝ => Real.cosh t - t ^ 2 / 2) t = Real.sinh t - t := by
      have : HasDerivAt (fun t : ℝ => Real.cosh t - t ^ 2 / 2) (Real.sinh t - t) t := by
        have h1 := Real.hasDerivAt_cosh t
        have h2 := (hasDerivAt_pow 2 t).div_const 2
        convert h1.sub h2 using 1; simp
      exact this.deriv
    rw [hd]
    exact sub_pos.mpr ((Real.self_lt_sinh_iff).mpr ht)
  have := hmono (Set.mem_Ici.mpr hy0) (Set.mem_Ici.mpr (hy0.trans hxy)) hlt
  simp only at this
  nlinarith

/-- `D_a(u) >= 4 pi^2 u` for `u >= 0`. -/
theorem Da_ge_quad {a u : ℝ} (ha : 2 ≤ a) (hu : 0 ≤ u) : 4 * π ^ 2 * u ≤ Da a u := by
  rcases hu.eq_or_lt with h | h
  · subst h; simp [Da]
  · exact (Da_gt_quad ha h).le

/-- `0 <= D_0(u) <= min(2, 4 pi^2 u)` for `u >= 0`. -/
theorem D0_le {u : ℝ} (hu : 0 ≤ u) : 0 ≤ D0 u ∧ D0 u ≤ 2 ∧ D0 u ≤ 4 * π ^ 2 * u := by
  unfold D0
  refine ⟨by positivity, ?_, ?_⟩
  · have := Real.sin_sq_le_one (π * Real.sqrt (2 * u)); linarith
  · have h := Real.abs_sin_le_abs (x := π * Real.sqrt (2 * u))
    have h2 : Real.sin (π * Real.sqrt (2 * u)) ^ 2 ≤ (π * Real.sqrt (2 * u)) ^ 2 :=
      sq_le_sq.mpr h
    have h3 : (π * Real.sqrt (2 * u)) ^ 2 = 2 * π ^ 2 * u := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    nlinarith

/-- `1 - e^{-v} >= (1 - e^{-1}) min(1, v)` for `v >= 0`. -/
lemma one_sub_exp_neg_ge {v : ℝ} (hv : 0 ≤ v) :
    (1 - Real.exp (-1)) * min 1 v ≤ 1 - Real.exp (-v) := by
  have he : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  rcases le_total v 1 with h | h
  · rw [min_eq_right h]
    -- convexity of `exp`: `e^{-v} <= (1 - v) + v e^{-1}`
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (sub_nonneg.mpr h) hv (by ring : (1 - v) + v = 1)
    simp only [smul_eq_mul, Real.exp_zero, mul_zero, mul_neg, mul_one] at hc
    have : Real.exp (-v) ≤ (1 - v) + v * Real.exp (-1) := by simpa using hc
    nlinarith
  · rw [min_eq_left h]
    have : Real.exp (-v) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    linarith

/-- `(1/r) min(1, s^2) <= min(1, s/r) min(1, r s)` for `r >= 1`, `s >= 0`. -/
lemma min_mul_min_ge {r s : ℝ} (hr : 1 ≤ r) (hs : 0 ≤ s) :
    1 / r * min 1 (s ^ 2) ≤ min 1 (s / r) * min 1 (r * s) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
  rcases le_total 1 s with h1 | h1
  · have hrs : 1 ≤ r * s := by nlinarith
    have hsr : 1 / r ≤ s / r := by gcongr
    rw [min_eq_left (by nlinarith : 1 ≤ s ^ 2), min_eq_left hrs, mul_one, mul_one]
    exact le_min hr1 hsr
  · have hs2 : s ^ 2 ≤ 1 := by nlinarith
    rw [min_eq_right hs2]
    rcases le_total 1 (r * s) with h2 | h2
    · rw [min_eq_left h2, mul_one]
      have : s ^ 2 / r ≤ s / r := by gcongr; nlinarith
      rw [one_div_mul_eq_div]
      refine le_min ?_ this
      calc s ^ 2 / r ≤ 1 / r := by gcongr
        _ ≤ 1 := hr1
    · have hsr : s / r ≤ 1 := by rw [div_le_one hr0]; nlinarith
      rw [min_eq_right hsr, min_eq_right h2]
      have : s / r * (r * s) = s ^ 2 := by field_simp
      rw [this, one_div_mul_eq_div]
      calc s ^ 2 / r ≤ s ^ 2 / 1 := by gcongr
        _ = s ^ 2 := div_one _

/-- **Lower bound of `isl:I2`(1)**: `D_a(u) >= c_6 a^{-1/2} min(1,u) e^{2 pi sqrt(a u)}` with
`c_6 = (1 - e^{-1})^2/2`, for `a >= 2`, `u >= 0` (the paper states `a >= 4`). -/
theorem Da_lower {a u : ℝ} (ha : 2 ≤ a) (hu : 0 ≤ u) :
    (1 - Real.exp (-1)) ^ 2 / 2 * (1 / Real.sqrt a) * min 1 u * Real.exp (2 * π * Real.sqrt (a * u))
      ≤ Da a u := by
  have ha0 : 0 ≤ a := by linarith
  have hra : 1 ≤ Real.sqrt a := by
    rw [Real.one_le_sqrt]; linarith
  have hr2 : 0 ≤ Real.sqrt (a - 2) := Real.sqrt_nonneg _
  unfold Da
  set r := Real.sqrt a with hr
  set s := Real.sqrt u with hs
  set q := Real.sqrt (a - 2) with hq
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have e1 : Real.sqrt (a * u) = r * s := Real.sqrt_mul ha0 u
  have e2 : Real.sqrt ((a - 2) * u) = q * s := Real.sqrt_mul (by linarith) u
  have hu2 : u = s ^ 2 := (Real.sq_sqrt hu).symm
  have hrr : r ^ 2 = a := Real.sq_sqrt ha0
  have hqq : q ^ 2 = a - 2 := Real.sq_sqrt (by linarith)
  have hqr : q ≤ r := Real.sqrt_le_sqrt (by linarith)
  -- `r - q >= 1/r`
  have hdiff : 1 / r ≤ r - q := by
    have : (r - q) * (r + q) = 2 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [e1, e2]
  set x := 2 * π * (r * s) with hx
  set y := 2 * π * (q * s) with hy
  have hxy : x - y ≥ s / r := by
    have h1 : x - y = 2 * π * ((r - q) * s) := by rw [hx, hy]; ring
    have h2 : s / r ≤ (r - q) * s := by
      calc s / r = 1 / r * s := by ring
        _ ≤ (r - q) * s := by gcongr
    have : 0 ≤ (r - q) * s := by nlinarith
    rw [h1]; nlinarith [Real.pi_gt_three]
  have hxx : x + y ≥ r * s := by
    have : 0 ≤ y := by rw [hy]; positivity
    have : r * s ≤ x := by rw [hx]; nlinarith [Real.pi_gt_three, mul_nonneg (by linarith : 0 ≤ r) hs0]
    linarith
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  rw [cosh_sub_cosh_eq]
  have hA := one_sub_exp_neg_ge (v := x - y) (by nlinarith [div_nonneg hs0 (by linarith : 0 ≤ r)])
  have hB := one_sub_exp_neg_ge (v := x + y) (by nlinarith [mul_nonneg (by linarith : 0 ≤ r) hs0])
  have hA' : (1 - Real.exp (-1)) * min 1 (s / r) ≤ 1 - Real.exp (-(x - y)) :=
    le_trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl hxy)
      (by have : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
          linarith)) hA
  have hB' : (1 - Real.exp (-1)) * min 1 (r * s) ≤ 1 - Real.exp (-(x + y)) :=
    le_trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl hxx)
      (by have : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
          linarith)) hB
  have hm := min_mul_min_ge hra hs0
  have hmin_u : min 1 u = min 1 (s ^ 2) := by rw [← hu2]
  have he1 : 0 ≤ 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    linarith
  have hnA : 0 ≤ (1 - Real.exp (-1)) * min 1 (s / r) :=
    mul_nonneg he1 (le_min zero_le_one (div_nonneg hs0 (by linarith)))
  have hP : (1 - Real.exp (-1)) * min 1 (s / r) * ((1 - Real.exp (-1)) * min 1 (r * s))
      ≤ (1 - Real.exp (-(x - y))) * (1 - Real.exp (-(x + y))) :=
    mul_le_mul hA' hB' (mul_nonneg he1 (le_min zero_le_one (mul_nonneg (by linarith) hs0))) (hnA.trans hA')
  have hE := Real.exp_pos x
  rw [hmin_u]
  calc (1 - Real.exp (-1)) ^ 2 / 2 * (1 / r) * min 1 (s ^ 2) * Real.exp x
      = 1 / 2 * Real.exp x * ((1 - Real.exp (-1)) ^ 2 * (1 / r * min 1 (s ^ 2))) := by ring
    _ ≤ 1 / 2 * Real.exp x * ((1 - Real.exp (-1)) ^ 2 * (min 1 (s / r) * min 1 (r * s))) := by
        gcongr
    _ = 1 / 2 * Real.exp x * ((1 - Real.exp (-1)) * min 1 (s / r) *
          ((1 - Real.exp (-1)) * min 1 (r * s))) := by ring
    _ ≤ 1 / 2 * Real.exp x * ((1 - Real.exp (-(x - y))) * (1 - Real.exp (-(x + y)))) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = 1 / 2 * Real.exp x * (1 - Real.exp (-(x - y))) * (1 - Real.exp (-(x + y))) := by ring

/-- `rho_V > 0` on `E > |J|` (`a >= 2`). -/
theorem rhoV_pos {a E : ℝ} (ha : 2 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| < E) : 0 < rhoV a E J := by
  have h1 := abs_lt.mp hEJ
  have hr : 0 < Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hu : 0 < E + J := by linarith
  have hv : 0 < E - J := by linarith
  obtain ⟨hu0, -, hu2⟩ := D0_le hu.le
  obtain ⟨hv0, -, hv2⟩ := D0_le hv.le
  have hlu := (hu2.trans_lt (Da_gt_quad ha hu))
  have hlv := (hv2.trans_lt (Da_gt_quad ha hv))
  unfold rhoV
  have : D0 (E + J) * D0 (E - J) < Da a (E + J) * Da a (E - J) :=
    mul_lt_mul'' hlu hlv hu0 hv0
  exact mul_pos (by positivity) (by linarith)

/-- `rho_V >= D_a(E+J) D_a(E-J)/sqrt(E^2-J^2)` when `max(t_L, t_R) >= 1`, i.e. `E + J >= 2` or
`E - J >= 2` (`a >= 2`). -/
theorem rhoV_ge {a E : ℝ} (ha : 2 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| < E)
    (hmax : 2 ≤ E + J ∨ 2 ≤ E - J) :
    Da a (E + J) * Da a (E - J) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) ≤ rhoV a E J := by
  have h1 := abs_lt.mp hEJ
  have hr : 0 < Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hu : 0 < E + J := by linarith
  have hv : 0 < E - J := by linarith
  obtain ⟨hu0, hu1, hu2⟩ := D0_le hu.le
  obtain ⟨hv0, hv1, hv2⟩ := D0_le hv.le
  have hgu := Da_ge_quad ha hu.le
  have hgv := Da_ge_quad ha hv.le
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have key : D0 (E + J) * D0 (E - J) ≤ 1 / 2 * (Da a (E + J) * Da a (E - J)) := by
    rcases hmax with h | h
    · have hdu : D0 (E + J) ≤ 1 / 2 * Da a (E + J) := by nlinarith [sq_nonneg π]
      have hdv : D0 (E - J) ≤ Da a (E - J) := hv2.trans hgv
      calc D0 (E + J) * D0 (E - J) ≤ (1 / 2 * Da a (E + J)) * D0 (E - J) :=
            mul_le_mul_of_nonneg_right hdu hv0
        _ ≤ (1 / 2 * Da a (E + J)) * Da a (E - J) :=
            mul_le_mul_of_nonneg_left hdv (by nlinarith [sq_nonneg π])
        _ = _ := by ring
    · have hdv : D0 (E - J) ≤ 1 / 2 * Da a (E - J) := by nlinarith [sq_nonneg π]
      have hdu : D0 (E + J) ≤ Da a (E + J) := hu2.trans hgu
      calc D0 (E + J) * D0 (E - J) ≤ Da a (E + J) * D0 (E - J) :=
            mul_le_mul_of_nonneg_right hdu hv0
        _ ≤ Da a (E + J) * (1 / 2 * Da a (E - J)) :=
            mul_le_mul_of_nonneg_left hdv (by nlinarith [sq_nonneg π])
        _ = _ := by ring
  unfold rhoV
  rw [div_le_iff₀ hr]
  have : 2 / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
      (Da a (E + J) * Da a (E - J) - D0 (E + J) * D0 (E - J)) *
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) =
      2 * (Da a (E + J) * Da a (E - J) - D0 (E + J) * D0 (E - J)) := by
    field_simp
  rw [this]
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.Da_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.Da_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.Da_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.Da_lower

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoV_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoV_pos

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoV_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoV_ge

end FormalResearch.ModularBootstrap.Spin.SpinZ
