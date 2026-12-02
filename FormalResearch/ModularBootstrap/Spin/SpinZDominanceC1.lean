module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZDominanceLow

/-!
# SPIN-Z Part A: `eq:L11`, first line (`c = 1`), on all of `E > |J|`

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`(2).  For `a >= 100`, `N >= 1`,
`|Im b| <= 1/2`, every `E > |J|` and any `rho_B` dominating the Narain fibre densities
(`NarainDominates`):
`|rho^{(8,N,M,1)}_{b,j}(E,J)| <= 2304 pi^4 N^2 a (rho_V + rho_B)`.

* if `max(t_L, t_R) >= 1` (`2 <= E + J` or `2 <= E - J`): `eq:L6` and the lower bound `rhoV_lower`
  (`rho_V r >= (1/36) a^{-1} min(1,E+J) min(1,E-J) e^{2Y}`, from `Da_lower` and `rhoV_ge`) give
  `|rho^{(1)}| <= 2304 pi^4 N^2 a rho_V`;
* otherwise `J = 0`, `E < 2`, `Y <= 2 pi sqrt(2a) <= gamma a` and the `(1,0)` fibre floor
  `rho_B >= Lambda_a/32` absorb the bound `64 pi^4 N^2 e^{2Y}` (the paper's "spin-zero floor absorbs
  the `c = 1` bound").
The paper states this for `Y >= gamma a` and, via the same two cases, for `t_L >= 1`, `Y < gamma a`;
no regime split is needed.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `gamma = (1/8) log 1728 > 9/10`. -/
lemma gammaK_gt : (9 : ℝ) / 10 < gammaK := by
  have h : Real.exp (36 / 5) < 1728 := by
    by_contra hc
    have hc := not_lt.mp hc
    have h5 : (1728 : ℝ) ^ 5 ≤ Real.exp (36 / 5) ^ 5 := pow_le_pow_left₀ (by norm_num) hc 5
    rw [← Real.exp_nat_mul] at h5
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 36 = Real.exp 1 ^ 36 := by rw [← Real.exp_nat_mul]; norm_num
    have : Real.exp ((5 : ℕ) * (36 / 5)) = Real.exp 36 := by norm_num
    rw [this, h2] at h5
    have h3 : Real.exp 1 ^ 36 < 2.7182818286 ^ 36 := by gcongr
    have : (2.7182818286 : ℝ) ^ 36 < 1728 ^ 5 := by norm_num
    linarith
  have := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 1728)).mpr h
  unfold gammaK
  linarith

/-- `c_6 = (1 - e^{-1})^2/2 >= 1/6`. -/
lemma c6_ge : (1 : ℝ) / 6 ≤ (1 - Real.exp (-1)) ^ 2 / 2 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp (-1) < 0.38 := by
    rw [Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  nlinarith

lemma min_mul_min_le {E : ℝ} (hE : 0 ≤ E) : min 1 E * min 1 E ≤ E := by
  rcases le_total E 1 with h | h
  · rw [min_eq_right h]; nlinarith only [h, hE]
  · rw [min_eq_left h]; linarith only [h]

/-- `rho_V r >= (1/36) a^{-1} min(1,E+J) min(1,E-J) e^{2Y}` when `max(t_L, t_R) >= 1`
(`isl:I2`(1) lower bound for both factors of `eq:L10`). -/
theorem rhoV_lower {a E : ℝ} (ha : 2 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| < E)
    (hmax : 2 ≤ E + J ∨ 2 ≤ E - J) :
    1 / 36 / a * (min 1 (E + J) * min 1 (E - J)) * Real.exp (2 * yExp a E J) /
      Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) ≤ rhoV a E J := by
  have h1 := abs_lt.mp hEJ
  have ha0 : 0 < a := by linarith
  have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
  have hu : 0 ≤ E + J := by linarith
  have hv : 0 ≤ E - J := by linarith
  refine le_trans ?_ (rhoV_ge ha hEJ hmax)
  refine div_le_div_of_nonneg_right ?_ hr.le
  have hA := Da_lower ha hu
  have hB := Da_lower ha hv
  set c6 := (1 - Real.exp (-1)) ^ 2 / 2 with hc6
  have hc6 := c6_ge
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hm1 : 0 ≤ min 1 (E + J) := le_min zero_le_one hu
  have hm2 : 0 ≤ min 1 (E - J) := le_min zero_le_one hv
  have hc6pos : 0 < c6 := by linarith
  have hP := mul_le_mul hA hB (mul_nonneg (mul_nonneg (mul_nonneg hc6pos.le (by positivity)) hm2)
    (Real.exp_pos _).le) (le_trans (by positivity) hA)
  have hexp : Real.exp (2 * π * Real.sqrt (a * (E + J))) * Real.exp (2 * π * Real.sqrt (a * (E - J))) =
      Real.exp (2 * yExp a E J) := by
    rw [← Real.exp_add, yExp_eq ha0.le, Real.sqrt_mul ha0.le, Real.sqrt_mul ha0.le]
    congr 1; ring
  have hsq : (1 / Real.sqrt a) * (1 / Real.sqrt a) = 1 / a := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt ha0.le]
  have e1 : c6 * (1 / Real.sqrt a) * min 1 (E + J) * Real.exp (2 * π * Real.sqrt (a * (E + J))) *
        (c6 * (1 / Real.sqrt a) * min 1 (E - J) * Real.exp (2 * π * Real.sqrt (a * (E - J)))) =
      c6 ^ 2 * (1 / a) * (min 1 (E + J) * min 1 (E - J)) * Real.exp (2 * yExp a E J) := by
    rw [← hexp, ← hsq]; ring
  rw [e1] at hP
  refine le_trans ?_ hP
  have hpos : 0 ≤ 1 / a * (min 1 (E + J) * min 1 (E - J)) * Real.exp (2 * yExp a E J) := by
    positivity
  have hc2 : 1 / 36 ≤ c6 ^ 2 := by nlinarith
  calc 1 / 36 / a * (min 1 (E + J) * min 1 (E - J)) * Real.exp (2 * yExp a E J)
      = 1 / 36 * (1 / a * (min 1 (E + J) * min 1 (E - J)) * Real.exp (2 * yExp a E J)) := by ring
    _ ≤ c6 ^ 2 * (1 / a * (min 1 (E + J) * min 1 (E - J)) * Real.exp (2 * yExp a E J)) :=
        mul_le_mul_of_nonneg_right hc2 hpos
    _ = _ := by ring

/-- `g_sing(R) > 0` for `R > 0`. -/
lemma gSing_pos {R : ℝ} (hR : 0 < R) : 0 < gSing R :=
  lt_of_lt_of_le (gNar_pos hR) (gSing_ge_gNar R)

/-- A Narain density dominating the fibre densities is strictly positive on `E > |J|`. -/
theorem rhoB_pos {a E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| < E) {ρB : ℝ → ℤ → ℝ}
    (hd : NarainDominates a ρB) : 0 < ρB E J := by
  have hE0 : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  have hΛ := lamA_pos a
  by_cases hJ : J = 0
  · subst hJ
    have hf := hd.fib_10 E hE0
    have hR : 0 < Rone E := inv_pos.mpr (Real.sqrt_pos.mpr hE0)
    have hm := rhoFib_Rone_mul (a := a) hE0
    have : 0 < rhoFib Rone a E * E := by
      rw [hm]; have := gSing_pos hR; positivity
    have : 0 < rhoFib Rone a E := (pos_iff_pos_of_mul_pos this).mpr hE0
    linarith
  · have hJ1 := Int.one_le_abs hJ
    have hf := hd.fib_J1 E J hJ1 hEJ
    have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
    have hR := Rplus_pos hEJ
    have hm := rhoFib_J1_mul_sqrt (a := a) hEJ
    have : 0 < rhoFib (fun E => Rplus E (J : ℝ)) a E * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
      rw [hm]; have := gSing_pos hR; positivity
    have : 0 < rhoFib (fun E => Rplus E (J : ℝ)) a E := (pos_iff_pos_of_mul_pos this).mpr hr
    linarith

/-- If `max(t_L, t_R) < 1` (both `E + J < 2` and `E - J < 2`) then `J = 0` and `E < 2`. -/
lemma J_zero_of_not_max {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| < E) (h1 : ¬ 2 ≤ E + J) (h2 : ¬ 2 ≤ E - J) :
    J = 0 ∧ E < 2 := by
  have h1 := not_le.mp h1
  have h2 := not_le.mp h2
  have hab := abs_lt.mp hEJ
  have hJ : J = 0 := by
    by_contra hJ
    rcases lt_or_gt_of_ne hJ with hn | hp
    · have : J ≤ -1 := by omega
      have : (J : ℝ) ≤ -1 := by exact_mod_cast this
      linarith
    · have : 1 ≤ J := by omega
      have : (1 : ℝ) ≤ J := by exact_mod_cast this
      linarith
  subst hJ
  refine ⟨rfl, ?_⟩
  simp at h1
  exact h1

/-- `c = 1` when `max(t_L, t_R) >= 1`: the bound is absorbed by `rho_V` alone. -/
lemma rhoC_one_le_of_max {a E : ℝ} {J : ℤ} (ha : 2 ≤ a) {N : ℕ} (hN : 1 ≤ N) (M j : ℕ) {b : ℂ}
    (hb : |b.im| ≤ 1 / 2) (hEJ : |(J : ℝ)| < E) (hmax : 2 ≤ E + J ∨ 2 ≤ E - J) :
    ‖rhoC a N M 1 j b E J‖ ≤ 2304 * π ^ 4 * (N : ℝ) ^ 2 * a * rhoV a E J := by
  have ha0 : 0 < a := by linarith
  have h1 := abs_lt.mp hEJ
  have hL6 := norm_rhoC_le_L6 ha0 hN M 1 (one_dvd _) (by simp) j hb hEJ
  simp only [PNat.one_coe, Nat.cast_one, one_pow, one_mul, div_one] at hL6
  have hlow := rhoV_lower ha hEJ hmax
  refine hL6.trans ?_
  set m := min 1 (E + J) * min 1 (E - J) with hm
  set r := Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) with hrdef
  have hr : 0 < r := sqrt_E2_pos hEJ
  have e : 64 * π ^ 4 * (N : ℝ) ^ 2 * m / r * Real.exp (2 * yExp a E J) =
      2304 * π ^ 4 * (N : ℝ) ^ 2 * a * (1 / 36 / a * m * Real.exp (2 * yExp a E J) / r) := by
    field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hlow (by positivity)

/-- `c = 1` when `max(t_L, t_R) < 1`, i.e. `J = 0`, `E < 2`: the `(1,0)` fibre floor absorbs
`64 pi^4 N^2 e^{2Y}` (`Y <= gamma a` for `a >= 100`). -/
lemma rhoC_one_le_of_small {a E : ℝ} (ha : 100 ≤ a) {N : ℕ} (hN : 1 ≤ N) (M j : ℕ) {b : ℂ}
    (hb : |b.im| ≤ 1 / 2) (hE0 : 0 < E) (hE2 : E < 2) {ρB : ℝ → ℤ → ℝ}
    (hd : NarainDominates a ρB) :
    ‖rhoC a N M 1 j b E 0‖ ≤ 2304 * π ^ 4 * (N : ℝ) ^ 2 * a * ρB E 0 := by
  have ha0 : 0 < a := by linarith
  have hEJ : |((0 : ℤ) : ℝ)| < E := by simpa using hE0
  have hL6 := norm_rhoC_le_L6 ha0 hN M 1 (one_dvd _) (by simp) j hb hEJ
  simp only [PNat.one_coe, Nat.cast_one, one_pow, one_mul, div_one, Int.cast_zero, add_zero,
    sub_zero] at hL6
  have hB := rhoB_pos hEJ hd
  have hY : yExp a E 0 ≤ gammaK * a := by
    have hy : yExp a E 0 = 2 * π * Real.sqrt (a * E) := by
      rw [yExp_eq ha0.le]
      simp only [Int.cast_zero, add_zero, sub_zero]
      rw [Real.sqrt_mul ha0.le]; ring
    have hsq : (2 * π * Real.sqrt (a * E)) ^ 2 = 4 * π ^ 2 * (a * E) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hg := gammaK_gt
    have hp := Real.pi_lt_d2
    have hp0 := Real.pi_pos
    rw [hy]
    by_contra hc
    have hc := not_le.mp hc
    have h0 : 0 ≤ gammaK * a := by nlinarith
    have : (gammaK * a) ^ 2 < (2 * π * Real.sqrt (a * E)) ^ 2 := by nlinarith
    rw [hsq] at this
    have hπ2 : π ^ 2 < 9.93 := by nlinarith
    have h1 : 4 * π ^ 2 * (a * E) < 8 * π ^ 2 * a := by
      nlinarith [mul_pos hp0 hp0, mul_pos (mul_pos hp0 hp0) ha0]
    have h2 : 0.81 * a ^ 2 ≤ (gammaK * a) ^ 2 := by
      have h9 : 0.9 * a ≤ gammaK * a := by nlinarith
      have := pow_le_pow_left₀ (by positivity) h9 2
      nlinarith
    nlinarith [mul_pos ha0 ha0]
  have hex : Real.exp (2 * yExp a E 0) ≤ lamA a := by
    unfold lamA; exact Real.exp_le_exp.mpr (by nlinarith)
  have h10 := rhoFib_10_ge (a := a) (s := E / 2) (by linarith)
  have e2 : 2 * (E / 2) = E := by ring
  rw [e2] at h10
  have hd10 := hd.fib_10 E hE0
  have hmin : min 1 (E / 2) = E / 2 := min_eq_right (by linarith)
  rw [hmin] at h10
  have hden : (1 + E / 2) ^ 2 ≤ 4 := by nlinarith
  have hΛ := lamA_pos a
  have h3 : E / 32 ≤ 1 / 4 * (E / 2) / (1 + E / 2) ^ 2 := by
    have : 1 / 4 * (E / 2) / 4 ≤ 1 / 4 * (E / 2) / (1 + E / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    linarith
  have hfl : E / 32 * lamA a ≤ ρB E 0 * E :=
    calc E / 32 * lamA a ≤ 1 / 4 * (E / 2) / (1 + E / 2) ^ 2 * lamA a :=
          mul_le_mul_of_nonneg_right h3 hΛ.le
      _ ≤ rhoFib Rone a E * E := h10
      _ ≤ ρB E 0 * E := mul_le_mul_of_nonneg_right hd10 hE0.le
  have hfl' : lamA a / 32 ≤ ρB E 0 := by
    have : E * (lamA a / 32) ≤ E * ρB E 0 := by linarith
    exact le_of_mul_le_mul_left this hE0
  have hm : min 1 E * min 1 E ≤ E := min_mul_min_le hE0.le
  refine hL6.trans ?_
  have hsqrt : Real.sqrt (E ^ 2 - 0 ^ 2) = E := by
    rw [show E ^ 2 - (0 : ℝ) ^ 2 = E ^ 2 by ring, Real.sqrt_sq hE0.le]
  rw [hsqrt]
  have h1' : 64 * π ^ 4 * (N : ℝ) ^ 2 * (min 1 E * min 1 E) / E * Real.exp (2 * yExp a E 0) ≤
      64 * π ^ 4 * (N : ℝ) ^ 2 * lamA a := by
    have : 64 * π ^ 4 * (N : ℝ) ^ 2 * (min 1 E * min 1 E) / E ≤ 64 * π ^ 4 * (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ hE0]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    calc _ ≤ 64 * π ^ 4 * (N : ℝ) ^ 2 * Real.exp (2 * yExp a E 0) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)
  refine h1'.trans ?_
  set P := π ^ 4 * (N : ℝ) ^ 2 with hP
  have hP0 : 0 ≤ P := by positivity
  have e3 : 64 * π ^ 4 * (N : ℝ) ^ 2 * lamA a = 64 * P * lamA a := by rw [hP]; ring
  have e4 : 2304 * π ^ 4 * (N : ℝ) ^ 2 * a * ρB E 0 = 2304 * P * a * ρB E 0 := by rw [hP]; ring
  rw [e3, e4]
  have s1 : 64 * P * lamA a ≤ 64 * P * (32 * ρB E 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have s2 := mul_nonneg (mul_nonneg hP0 hB.le) (by linarith : (0 : ℝ) ≤ 2304 * a - 2048)
  linarith only [s1, s2]

/-- **`eq:L11`, first line (`c = 1`)**: for `a >= 100`, `N >= 1`, `|Im b| <= 1/2`, all `E > |J|`,
`|rho^{(8,N,M,1)}_{b,j}(E,J)| <= 2304 pi^4 N^2 a (rho_V + rho_B)`, `rho_B` dominating the Narain
fibre densities. -/
theorem rhoC_one_le {a E : ℝ} {J : ℤ} (ha : 100 ≤ a) {N : ℕ} (hN : 1 ≤ N) (M j : ℕ) {b : ℂ}
    (hb : |b.im| ≤ 1 / 2) (hEJ : |(J : ℝ)| < E) {ρB : ℝ → ℤ → ℝ} (hd : NarainDominates a ρB) :
    ‖rhoC a N M 1 j b E J‖ ≤ 2304 * π ^ 4 * (N : ℝ) ^ 2 * a * (rhoV a E J + ρB E J) := by
  have ha2 : 2 ≤ a := by linarith
  have hB := rhoB_pos hEJ hd
  have hV := rhoV_pos ha2 hEJ
  have hc : 0 ≤ 2304 * π ^ 4 * (N : ℝ) ^ 2 * a := by positivity
  by_cases hmax : 2 ≤ E + J ∨ 2 ≤ E - J
  · have := rhoC_one_le_of_max ha2 hN M j hb hEJ hmax
    nlinarith only [this, mul_nonneg hc hB.le]
  · push Not at hmax
    obtain ⟨hJ, hE2⟩ := J_zero_of_not_max hEJ (not_le.mpr hmax.1) (not_le.mpr hmax.2)
    subst hJ
    have hE0 : 0 < E := by simpa using hEJ
    have := rhoC_one_le_of_small ha hN M j hb hE0 hE2 hd
    nlinarith only [this, mul_nonneg hc hV.le]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoC_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoC_one_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
