module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZDensityL6

/-!
# SPIN-Z Part A: the tail bound `eq:L7`

Paper II, `spinning_integer_liouville.tex`, `spinnotes:L1`(1).  For `a >= 1`, `|Im b| <= 1/2`, `M >= 1`,
`E > |J|` and `Y = Y_L + Y_R`:
`sum_{c >= 4} |rho^{(8,N,M,c)}_{b,j}(E,J)| <= C_0 M min(1,E) e^{Y/2}/sqrt(E^2 - J^2)`,
with the explicit constant `C_0 = 3200 pi^2/3` (`rhoC_tail_four_le`).  The proof follows the paper:
the crude bound `norm_rhoC_le` (`eq:F-common` with `|S| <= c`), `Z/c <= 2Y/c`, the `c = 4` term
`min(2, pi^2 M E/2) <= (pi^2/2) M min(1,E)`, and for `c >= 5` the factor `e^{2Y/c} <= e^{Y/2} e^{-Y/10}`
with `E e^{-Y/10} <= (100/pi^2) min(1,E)` (from `Y^2 >= 2 pi^2 E`, i.e. `Y >= pi sqrt(2 a E)`, `a >= 1`).
The tail is indexed by `n = c - 4`.
-/

@[expose] public section

open Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `E e^{-Y/10} <= (100/pi^2) min(1, E)` when `Y^2 >= 2 pi^2 E`. -/
lemma mul_exp_neg_le {Y E : ℝ} (hY : 0 ≤ Y) (hE : 0 ≤ E) (hYE : 2 * π ^ 2 * E ≤ Y ^ 2) :
    E * Real.exp (-(Y / 10)) ≤ 100 / π ^ 2 * min 1 E := by
  have hπ : 0 < π ^ 2 := by positivity
  have hπ2 : π ^ 2 ≤ 100 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hq := Real.quadratic_le_exp_of_nonneg (x := Y / 10) (by positivity)
  have hexp := Real.exp_pos (Y / 10)
  have hE1 : E ≤ 100 / π ^ 2 * Real.exp (Y / 10) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
    nlinarith [sq_nonneg Y]
  have hneg : Real.exp (-(Y / 10)) = (Real.exp (Y / 10))⁻¹ := Real.exp_neg _
  have hle1 : Real.exp (-(Y / 10)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rcases le_total E 1 with h | h
  · rw [min_eq_right h]
    calc E * Real.exp (-(Y / 10)) ≤ E * 1 := by gcongr
      _ ≤ 100 / π ^ 2 * E := by
        rw [mul_one, div_mul_eq_mul_div, le_div_iff₀ hπ]; nlinarith
  · rw [min_eq_left h]
    calc E * Real.exp (-(Y / 10)) ≤ 100 / π ^ 2 * Real.exp (Y / 10) * Real.exp (-(Y / 10)) := by
          gcongr
      _ = 100 / π ^ 2 * 1 := by rw [mul_assoc, ← Real.exp_add]; simp

/-- Real-variable form of the `c >= 4` term bound. -/
lemma tail_term_real {c : ℕ} (hc : 4 ≤ c) {M E Y Z : ℝ} (hM : 1 ≤ M) (hE : 0 ≤ E) (hY : 0 ≤ Y)
    (hYE : 2 * π ^ 2 * E ≤ Y ^ 2) (hZY : Z ≤ 2 * Y) :
    8 * (min 2 (8 * π ^ 2 * M * E / (c : ℝ) ^ 2) * Real.exp (Z / c)) ≤
      6400 * M * min 1 E * Real.exp (Y / 2) * (1 / (c : ℝ) ^ 2) := by
  have hc' : (4 : ℝ) ≤ c := by exact_mod_cast hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hπ : (3 : ℝ) < π := Real.pi_gt_three
  have hπ4 : π < 4 := Real.pi_lt_four
  have hM0 : 0 ≤ M := by linarith
  rcases Nat.eq_or_lt_of_le hc with h4 | h5
  · -- c = 4
    subst h4
    have hZ4 : Z / ((4 : ℕ) : ℝ) ≤ Y / 2 := by
      push_cast; rw [div_le_iff₀ (by norm_num)]; linarith
    have hexp : Real.exp (Z / ((4 : ℕ) : ℝ)) ≤ Real.exp (Y / 2) := Real.exp_le_exp.mpr hZ4
    have hmin : min 2 (8 * π ^ 2 * M * E / ((4 : ℕ) : ℝ) ^ 2) ≤ π ^ 2 / 2 * M * min 1 E := by
      have e : 8 * π ^ 2 * M * E / ((4 : ℕ) : ℝ) ^ 2 = (π ^ 2 / 2 * M) * E := by
        push_cast; ring
      rw [e]
      have hα : 2 ≤ π ^ 2 / 2 * M := by nlinarith
      have := min_two_le_mul_min (u := E) hα
      linarith
    have hm0 : 0 ≤ min 1 E := le_min zero_le_one hE
    calc 8 * (min 2 (8 * π ^ 2 * M * E / ((4 : ℕ) : ℝ) ^ 2) * Real.exp (Z / ((4 : ℕ) : ℝ)))
        ≤ 8 * ((π ^ 2 / 2 * M * min 1 E) * Real.exp (Y / 2)) := by gcongr
      _ = 4 * π ^ 2 * M * min 1 E * Real.exp (Y / 2) := by ring
      _ ≤ 6400 * M * min 1 E * Real.exp (Y / 2) * (1 / ((4 : ℕ) : ℝ) ^ 2) := by
        push_cast
        have : 0 ≤ M * min 1 E * Real.exp (Y / 2) := by positivity
        nlinarith [mul_nonneg this (sq_nonneg (π - 4)), sq_nonneg π]
  · -- c >= 5
    have hc5 : (5 : ℝ) ≤ c := by exact_mod_cast h5
    have hZc : Z / (c : ℝ) ≤ Y / 2 - Y / 10 := by
      rw [div_le_iff₀ hcpos]
      have : (Y / 2 - Y / 10) * c ≥ (Y / 2 - Y / 10) * 5 :=
        mul_le_mul_of_nonneg_left hc5 (by linarith)
      linarith
    have hexp : Real.exp (Z / (c : ℝ)) ≤ Real.exp (Y / 2) * Real.exp (-(Y / 10)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hmin : min 2 (8 * π ^ 2 * M * E / (c : ℝ) ^ 2) ≤ 8 * π ^ 2 * M * E / (c : ℝ) ^ 2 :=
      min_le_right _ _
    have hX : 0 ≤ 8 * π ^ 2 * M * E / (c : ℝ) ^ 2 := by positivity
    have hd := mul_exp_neg_le hY hE hYE
    calc 8 * (min 2 (8 * π ^ 2 * M * E / (c : ℝ) ^ 2) * Real.exp (Z / c))
        ≤ 8 * ((8 * π ^ 2 * M * E / (c : ℝ) ^ 2) * (Real.exp (Y / 2) * Real.exp (-(Y / 10)))) := by
          gcongr
      _ = 64 * π ^ 2 * M * Real.exp (Y / 2) * (E * Real.exp (-(Y / 10))) * (1 / (c : ℝ) ^ 2) := by
          field_simp; ring
      _ ≤ 64 * π ^ 2 * M * Real.exp (Y / 2) * (100 / π ^ 2 * min 1 E) * (1 / (c : ℝ) ^ 2) := by
          gcongr
      _ = 6400 * M * min 1 E * Real.exp (Y / 2) * (1 / (c : ℝ) ^ 2) := by
          field_simp; ring

/-- `Y^2 >= 2 pi^2 a E` (`Y = yExp a E J`, `E >= |J|`, `a >= 0`). -/
lemma yExp_sq_ge_mul {a E : ℝ} (ha0 : 0 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    2 * π ^ 2 * a * E ≤ yExp a E J ^ 2 := by
  have h1 := abs_le.mp hEJ
  rw [yExp_eq ha0]
  set x := Real.sqrt (E + J)
  set y := Real.sqrt (E - J)
  have hx : x ^ 2 = E + J := Real.sq_sqrt (by linarith)
  have hy : y ^ 2 = E - J := Real.sq_sqrt (by linarith)
  have hxy : 0 ≤ x * y := by positivity
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
  have : (π * Real.sqrt a * (x + y)) ^ 2 = π ^ 2 * a * (x ^ 2 + y ^ 2 + 2 * (x * y)) := by
    rw [mul_pow, mul_pow, hs]; ring
  rw [this, hx, hy]
  have hπa : 0 ≤ π ^ 2 * a := by positivity
  nlinarith [mul_nonneg hπa hxy]

/-- `Y^2 >= 2 pi^2 E` for `a >= 1`. -/
lemma yExp_sq_ge {a E : ℝ} (ha : 1 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    2 * π ^ 2 * E ≤ yExp a E J ^ 2 := by
  have h := yExp_sq_ge_mul (a := a) (by linarith) hEJ
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hEJ
  nlinarith [mul_nonneg (sq_nonneg π) (mul_nonneg hE0 (sub_nonneg.mpr ha))]

/-- **`eq:L7`**: `sum_{c >= 4} |rho^{(8,N,M,c)}| <= (3200 pi^2/3) M min(1,E) e^{Y/2}/sqrt(E^2-J^2)`
(`n = c - 4`; `a >= 1`, `|Im b| <= 1/2`, `M >= 1`). -/
theorem rhoC_tail_four_le {a : ℝ} (ha : 1 ≤ a) (N M : ℕ) (hM : 1 ≤ M) (j : ℕ) {b : ℂ}
    (hb : |b.im| ≤ 1 / 2) {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| < E) :
    Summable (fun n : ℕ => ‖rhoC a N M (n + 3).succPNat j b E J‖) ∧
      ∑' n : ℕ, ‖rhoC a N M (n + 3).succPNat j b E J‖ ≤
        3200 * π ^ 2 / 3 * M * min 1 E * Real.exp (yExp a E J / 2) /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hEJ' : |(J : ℝ)| ≤ E := hEJ.le
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hEJ'
  have hr : 0 < Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
    have h1 := abs_lt.mp hEJ
    exact Real.sqrt_pos.mpr (by nlinarith)
  set r := Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) with hrdef
  set K := 6400 * (M : ℝ) * min 1 E * Real.exp (yExp a E J / 2) / r with hK
  have hterm : ∀ n : ℕ, ‖rhoC a N M (n + 3).succPNat j b E J‖ ≤ K * (1 / ((n : ℝ) + 4) ^ 2) := by
    intro n
    have h1 := norm_rhoC_le ha0 N M (n + 3).succPNat j b hEJ'
    have hc : (((n + 3).succPNat : ℕ) : ℝ) = (n : ℝ) + 4 := by simp; ring
    have hcn : (((n + 3).succPNat : ℕ)) = n + 4 := by simp
    have hz := tail_term_real (c := ((n + 3).succPNat : ℕ)) (by omega) (M := (M : ℝ)) (E := E)
      (Y := yExp a E J) (Z := zExp a b E J) (by exact_mod_cast hM) hE0 (yExp_nonneg a E J)
      (yExp_sq_ge ha hEJ') (zExp_le_two_yExp ha0.le hb E J)
    rw [hc] at hz h1
    rw [← hrdef] at h1
    calc ‖rhoC a N M (n + 3).succPNat j b E J‖
        ≤ 8 * (min 2 (8 * π ^ 2 * M * E / ((n : ℝ) + 4) ^ 2) * Real.exp (zExp a b E J / ((n : ℝ) + 4))) / r := h1
      _ ≤ (6400 * M * min 1 E * Real.exp (yExp a E J / 2) * (1 / ((n : ℝ) + 4) ^ 2)) / r :=
          div_le_div_of_nonneg_right hz hr.le
      _ = K * (1 / ((n : ℝ) + 4) ^ 2) := by rw [hK]; ring
  have hs4 : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 4) ^ 2)
      (π ^ 2 / 6 - ∑ i ∈ Finset.range 4, 1 / (i : ℝ) ^ 2) := by
    have := (hasSum_nat_add_iff' 4).mpr hasSum_zeta_two
    simpa using this
  have hsum : Summable (fun n : ℕ => K * (1 / ((n : ℝ) + 4) ^ 2)) := hs4.summable.mul_left K
  have hs : Summable (fun n : ℕ => ‖rhoC a N M (n + 3).succPNat j b E J‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  refine ⟨hs, ?_⟩
  have hK0 : 0 ≤ K := by
    rw [hK]; have := yExp_nonneg a E J; positivity
  have hpart : 0 ≤ ∑ i ∈ Finset.range 4, 1 / (i : ℝ) ^ 2 := by positivity
  calc ∑' n : ℕ, ‖rhoC a N M (n + 3).succPNat j b E J‖ ≤ ∑' n : ℕ, K * (1 / ((n : ℝ) + 4) ^ 2) :=
        hs.tsum_le_tsum hterm hsum
    _ = K * (π ^ 2 / 6 - ∑ i ∈ Finset.range 4, 1 / (i : ℝ) ^ 2) := by
        rw [tsum_mul_left, hs4.tsum_eq]
    _ ≤ K * (π ^ 2 / 6) := mul_le_mul_of_nonneg_left (by linarith) hK0
    _ = _ := by rw [hK]; ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoC_tail_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoC_tail_four_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
