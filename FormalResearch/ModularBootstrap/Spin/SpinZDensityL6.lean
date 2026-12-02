module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZDensityFactor

/-!
# SPIN-Z Part A: the bounds `isl:eq-F10` and `eq:L6` for `c in {1,2,3}`

Paper II, `isl:F1`(2) and `spinnotes:L1`(1).  For `c | N` with `c <= 3` and `N >= 1`
(so that `4 pi^2 N/c^2 >= 2` and `min(2, alpha u) <= alpha min(1,u)`), the factorisation `rhoC_factor`
and `|S| <= c` give, for every `b in C` and `E > |J|` (`norm_rhoC_le_of_dvd`)

`|rho^{(8,N,M,c)}_{b,j}(E,J)| <= 64 pi^4 N^2 min(1,E+J) min(1,E-J)/(c^4 sqrt(E^2-J^2)) exp(Z/c)`.

* `eq:L6` (`norm_rhoC_le_L6`): with `|Im b| <= 1/2` and `Y = Y_L + Y_R`, `Y_i = pi sqrt(2 a t_i)`,
  `t_{L,R} = (E +- J)/2`, the exponent `Z/c <= 2Y/c`.
* `eq:F10` (`norm_rhoC_le_F10`): `c = 1`, `N = 1`.
-/

@[expose] public section

open Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.NumberTheory

/-- `Y = Y_L + Y_R`, `Y_i = pi sqrt(2 a t_i)`, `t_{L,R} = (E +- J)/2`. -/
noncomputable def yExp (a : ℝ) (E : ℝ) (J : ℤ) : ℝ :=
  π * Real.sqrt (2 * a * ((E + J) / 2)) + π * Real.sqrt (2 * a * ((E - J) / 2))

lemma yExp_eq {a : ℝ} (ha : 0 ≤ a) (E : ℝ) (J : ℤ) :
    yExp a E J = π * Real.sqrt a * (Real.sqrt (E + J) + Real.sqrt (E - J)) := by
  unfold yExp
  have h1 : 2 * a * ((E + J) / 2) = a * (E + J) := by ring
  have h2 : 2 * a * ((E - J) / 2) = a * (E - J) := by ring
  rw [h1, h2]
  rw [Real.sqrt_mul ha, Real.sqrt_mul ha]; ring

lemma yExp_nonneg (a E : ℝ) (J : ℤ) : 0 ≤ yExp a E J := by
  unfold yExp; positivity

/-- `Z <= 2 Y` when `|Im b| <= 1/2`. -/
lemma zExp_le_two_yExp {a : ℝ} (ha : 0 ≤ a) {b : ℂ} (hb : |b.im| ≤ 1 / 2) (E : ℝ) (J : ℤ) :
    zExp a b E J ≤ 2 * yExp a E J := by
  rw [yExp_eq ha]; unfold zExp
  have : 0 ≤ π * Real.sqrt a * (Real.sqrt (E + J) + Real.sqrt (E - J)) := by positivity
  nlinarith

/-- `min(2, alpha u) <= alpha min(1, u)` for `alpha >= 2`. -/
lemma min_two_le_mul_min {α u : ℝ} (hα : 2 ≤ α) :
    min 2 (α * u) ≤ α * min 1 u := by
  rcases le_total u 1 with h | h
  · rw [min_eq_right h]; exact min_le_right _ _
  · rw [min_eq_left h]; linarith [min_le_left 2 (α * u)]

/-- **`|rho^{(c)}|` for `c | N`, `c <= 3`** (the `c`-dependent form of `eq:L6` and `isl:eq-F10`). -/
theorem norm_rhoC_le_of_dvd {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (c : ℕ+)
    (hcN : (c : ℕ) ∣ N) (hc3 : (c : ℕ) ≤ 3) (j : ℕ) (b : ℂ) {E : ℝ} {J : ℤ}
    (hEJ : |(J : ℝ)| < E) :
    ‖rhoC a N M c j b E J‖ ≤
      64 * π ^ 4 * (N : ℝ) ^ 2 * (min 1 (E + J) * min 1 (E - J)) /
        ((c : ℝ) ^ 4 * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (zExp a b E J / c) := by
  have hc : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c.pos
  have hc3' : ((c : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hc3
  have h1 := abs_lt.mp hEJ
  have hr : 0 < Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
    apply Real.sqrt_pos.mpr
    nlinarith
  set r := Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) with hrdef
  set α : ℝ := 4 * π ^ 2 * N / ((c : ℕ) : ℝ) ^ 2 with hα
  have hπ : (3 : ℝ) < π := Real.pi_gt_three
  have hα2 : 2 ≤ α := by
    rw [hα, le_div_iff₀ (by positivity)]
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [sq_nonneg π, mul_nonneg hc.le hc.le, sq_nonneg ((c : ℕ) : ℝ)]
  rw [rhoC_factor N M c hcN]
  set eℓL := Real.exp (4 * π * Real.sqrt a * |b.im| * Real.sqrt (E + J) / ((c : ℕ) : ℝ)) with heL
  set eℓR := Real.exp (4 * π * Real.sqrt a * |b.im| * Real.sqrt (E - J) / ((c : ℕ) : ℝ)) with heR
  have hexp : Real.exp (zExp a b E J / ((c : ℕ) : ℝ)) = eℓL * eℓR := by
    rw [heL, heR, ← Real.exp_add]; congr 1; unfold zExp; ring
  have bnd : ∀ (k : ℝ) (u : ℝ), 0 ≤ k → 0 ≤ u →
      ‖chiS a (c : ℕ) k N b u‖ ≤ α * min 1 u *
        Real.exp (4 * π * Real.sqrt a * |b.im| * Real.sqrt u / ((c : ℕ) : ℝ)) := by
    intro k u hk hu
    refine (norm_chiS_le ha hc hk (by positivity) hu b).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := min_two_le_mul_min (u := u) hα2
    have e : 4 * π ^ 2 * (N : ℝ) * u / ((c : ℕ) : ℝ) ^ 2 = α * u := by rw [hα]; ring
    rw [e]; exact this
  have hu1 : 0 ≤ E + J := by linarith
  have hu2 : 0 ≤ E - J := by linarith
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hjM : (0 : ℝ) ≤ (j : ℝ) + M := by positivity
  have b1 := bnd j (E + J) hj hu1
  have b2 := bnd 0 (E - J) le_rfl hu2
  have b3 := bnd ((j : ℝ) + M) (E + J) hjM hu1
  have b4 := bnd (M : ℝ) (E - J) (Nat.cast_nonneg _) hu2
  rw [← heL] at b1 b3
  rw [← heR] at b2 b4
  set m1 := min 1 (E + J)
  set m2 := min 1 (E - J)
  have hm1 : 0 ≤ m1 := le_min zero_le_one hu1
  have hm2 : 0 ≤ m2 := le_min zero_le_one hu2
  have hS := norm_kloo_le (c : ℕ) j J
  have hX : ‖chiS a (c : ℕ) j N b (E + J) * chiS a (c : ℕ) 0 N b (E - J)
        - chiS a (c : ℕ) ((j : ℝ) + M) N b (E + J) * chiS a (c : ℕ) M N b (E - J)‖
      ≤ 2 * ((α * m1 * eℓL) * (α * m2 * eℓR)) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
    have := mul_le_mul b3 b4 (norm_nonneg _) (by positivity)
    linarith
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (((c : ℕ) : ℝ) * r)), hexp]
  calc 2 / (((c : ℕ) : ℝ) * r) * ‖kloo (c : ℕ) j J‖ * _
      ≤ 2 / (((c : ℕ) : ℝ) * r) * ((c : ℕ) : ℝ) * (2 * ((α * m1 * eℓL) * (α * m2 * eℓR))) := by
        gcongr
    _ = 64 * π ^ 4 * (N : ℝ) ^ 2 * (m1 * m2) / (((c : ℕ) : ℝ) ^ 4 * r) * (eℓL * eℓR) := by
        rw [hα]; field_simp; ring

/-- **`eq:L6`** (`c in {1,2,3}`, `c | N`, `|Im b| <= 1/2`, `Y = yExp`). -/
theorem norm_rhoC_le_L6 {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (c : ℕ+)
    (hcN : (c : ℕ) ∣ N) (hc3 : (c : ℕ) ≤ 3) (j : ℕ) {b : ℂ} (hb : |b.im| ≤ 1 / 2) {E : ℝ} {J : ℤ}
    (hEJ : |(J : ℝ)| < E) :
    ‖rhoC a N M c j b E J‖ ≤
      64 * π ^ 4 * (N : ℝ) ^ 2 * (min 1 (E + J) * min 1 (E - J)) /
        ((c : ℝ) ^ 4 * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (2 / (c : ℝ) * yExp a E J) := by
  refine (norm_rhoC_le_of_dvd ha hN M c hcN hc3 j b hEJ).trans ?_
  have hc : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c.pos
  have h1 := abs_lt.mp hEJ
  have hr : 0 < Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hm : 0 ≤ min 1 (E + J) * min 1 (E - J) :=
    mul_nonneg (le_min zero_le_one (by linarith)) (le_min zero_le_one (by linarith))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have := zExp_le_two_yExp ha.le hb E J
  rw [div_le_iff₀ hc]
  calc zExp a b E J ≤ 2 * yExp a E J := this
    _ = 2 / (c : ℝ) * yExp a E J * (c : ℝ) := by field_simp

/-- **`isl:eq-F10`** (`c = 1`, `N = 1`). -/
theorem norm_rhoC_le_F10 {a : ℝ} (ha : 0 < a) (M : ℕ) (j : ℕ) (b : ℂ) {E : ℝ} {J : ℤ}
    (hEJ : |(J : ℝ)| < E) :
    ‖rhoC a 1 M 1 j b E J‖ ≤
      64 * π ^ 4 * (min 1 (E + J) * min 1 (E - J)) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
        Real.exp (zExp a b E J) := by
  have := norm_rhoC_le_of_dvd ha (le_refl 1) M 1 (one_dvd _) (by simp) j b hEJ
  simpa using this

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_rhoC_le_L6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_rhoC_le_L6

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_rhoC_le_F10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_rhoC_le_F10

end FormalResearch.ModularBootstrap.Spin.SpinZ
