module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZDominanceSing

/-!
# SPIN-Z Part A: `eq:L11`, `c >= 2`, on the high-`Y` regime `{Y > gamma a}`

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`(2).  Let `a >= 100`, `Y = yExp a E J > gamma a`,
`E > |J|`, `|Im b| <= 1/2`, `N, M >= 1`, `6 | N`, and `rho_B` dominating the Narain fibre densities.
Then `E > 2` (so `max(t_L, t_R) >= 1`; `Y^2 <= 4 pi^2 a E`, `yExp_sq_le`), and

* `c = 2, 3`: `|rho^{(c)}| <= 144 pi^4 N^2 a e^{-Y} rho_V` (`norm_rhoC_two_three_le`: `eq:L6` against the
  lower bound `rhoV_lower`, the common factor `min(1,E+J) min(1,E-J)` cancels);
* `c >= 4`: `(rho_V + rho_B) sqrt(E^2-J^2) >= e^{Y/2 + gamma a}/a^2` (`key_high`), so by `eq:L7`
  `sum_{c >= 4} |rho^{(c)}| <= (3200 pi^2/3) M a^2 e^{-gamma a} (rho_V + rho_B)`.  `key_high` has the paper's
  two cases: `t_R >= 1/(128 J)` or `J = 0`, where `rho_V` alone gives ratio `<= C M a (1 + J) e^{-3Y/2}`
  (`key_regular`), and `J >= 1`, `0 < s < 1/(128 J)`, where `eq:L15` and `rho_V` are combined
  (`key_singular`, via `sing_absorb`).

`rhoGe2_le_high`: `sum_{c >= 2} |rho^{(8,N,M,c)}| <= C_1 (N^2 + M) a^2 e^{-gamma a} (rho_V + rho_B)` with
`C_1 = 102400 pi^2/3` (the constant of `rhoGe2_le_low`).
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `Y^2 <= 4 pi^2 a E` for `|J| <= E`, `a >= 0`. -/
lemma yExp_sq_le {a E : ℝ} (ha0 : 0 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    yExp a E J ^ 2 ≤ 4 * π ^ 2 * a * E := by
  have h1 := abs_le.mp hEJ
  rw [yExp_eq ha0]
  set p := Real.sqrt (E + J)
  set q := Real.sqrt (E - J)
  have hp : p ^ 2 = E + J := Real.sq_sqrt (by linarith)
  have hq : q ^ 2 = E - J := Real.sq_sqrt (by linarith)
  have : (p + q) ^ 2 ≤ 4 * E := by nlinarith [sq_nonneg (p - q)]
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
  calc (π * Real.sqrt a * (p + q)) ^ 2 = π ^ 2 * Real.sqrt a ^ 2 * (p + q) ^ 2 := by ring
    _ = π ^ 2 * a * (p + q) ^ 2 := by rw [hs]
    _ ≤ π ^ 2 * a * (4 * E) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

lemma ninety_lt_Y {a E : ℝ} {J : ℤ} (ha : 100 ≤ a) (hY : gammaK * a < yExp a E J) :
    90 < yExp a E J := by
  have := gammaK_gt
  nlinarith

/-- `Y > gamma a`, `a >= 100` force `E > 2`. -/
lemma E_gt_two {a E : ℝ} {J : ℤ} (ha : 100 ≤ a) (hEJ : |(J : ℝ)| < E)
    (hY : gammaK * a < yExp a E J) : 2 < E := by
  have ha0 : 0 < a := by linarith
  have h := yExp_sq_le ha0.le hEJ.le
  have hg := gammaK_gt
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have h9 : 0.9 * a < yExp a E J := by nlinarith
  have hsq : (0.9 * a) ^ 2 < yExp a E J ^ 2 := by
    have := pow_lt_pow_left₀ h9 (by positivity) (two_ne_zero)
    exact this
  by_contra hc
  have hc := not_lt.mp hc
  have hπ2 : π ^ 2 < 9.93 := by nlinarith
  have h1 : 4 * π ^ 2 * a * E ≤ 4 * 9.93 * a * 2 := by
    have : 4 * π ^ 2 * a * E ≤ 4 * π ^ 2 * a * 2 := by gcongr
    nlinarith [mul_pos ha0 ha0]
  nlinarith [mul_pos ha0 ha0]

lemma hmax_of_two_lt {E : ℝ} {J : ℤ} (hE : 2 < E) : 2 ≤ E + J ∨ 2 ≤ E - J := by
  rcases le_total 0 (J : ℝ) with h | h
  · left; linarith
  · right; linarith

/-- `1 + |J| <= Y^2` on `{Y > gamma a}`, `a >= 100`. -/
lemma one_add_abs_le_sq {a E : ℝ} {J : ℤ} (ha : 100 ≤ a) (hEJ : |(J : ℝ)| < E)
    (hY : gammaK * a < yExp a E J) : 1 + |(J : ℝ)| ≤ yExp a E J ^ 2 := by
  have ha0 : 0 < a := by linarith
  have h := yExp_sq_ge_mul (a := a) ha0.le hEJ.le
  have hY90 := ninety_lt_Y ha hY
  have hp := Real.pi_gt_three
  have hπ2 : 9 ≤ π ^ 2 := by nlinarith
  have hE0 : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  have h1 : 1800 * E ≤ yExp a E J ^ 2 := by
    have : 2 * 9 * 100 * E ≤ 2 * π ^ 2 * a * E := by
      have h2 : 9 * 100 ≤ π ^ 2 * a := mul_le_mul hπ2 ha (by norm_num) (by positivity)
      nlinarith
    nlinarith
  nlinarith

/-- `Y^2 <= (1/1000) e^{Y/2}` for `Y >= 90`. -/
lemma exp_half_ge {Y : ℝ} (hY : 90 ≤ Y) : 1000 * Y ^ 2 ≤ Real.exp (Y / 2) := by
  have h := Real.pow_div_factorial_le_exp (x := Y / 2) (by linarith) 6
  have h6 : (Y / 2) ^ 6 / (Nat.factorial 6 : ℝ) = Y ^ 6 / (64 * 720) := by
    simp [Nat.factorial]; ring
  rw [h6] at h
  have h2 : 8100 ≤ Y ^ 2 := by nlinarith
  have h4 : 8100 ^ 2 ≤ Y ^ 4 := by
    calc (8100 : ℝ) ^ 2 ≤ (Y ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
      _ = Y ^ 4 := by ring
  have : 1000 * Y ^ 2 ≤ Y ^ 6 / (64 * 720) := by
    rw [le_div_iff₀ (by norm_num)]
    have : Y ^ 6 = Y ^ 2 * Y ^ 4 := by ring
    rw [this]
    nlinarith [mul_pos (by positivity : (0 : ℝ) < Y ^ 2) (by norm_num : (0 : ℝ) < 1)]
  linarith

/-- The product `min(1,E+J) min(1,E-J)` is symmetric in `J -> -J`: it equals the `|J|` form. -/
lemma min_prod_abs (E : ℝ) (J : ℤ) :
    min 1 (E + J) * min 1 (E - J) = min 1 (E - |(J : ℝ)|) * min 1 (E + |(J : ℝ)|) := by
  rcases abs_cases (J : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; ring
  · rw [h]; ring_nf

/-- Regular case: `min(1,E+J) min(1,E-J) >= 1/(64(1+|J|))` if `E > 2` and `E - |J| >= 1/(64|J|)`. -/
lemma min_prod_ge {E : ℝ} {J : ℤ} (hE : 2 < E) (hEJ : |(J : ℝ)| < E)
    (h : 1 / (64 * |(J : ℝ)|) ≤ E - |(J : ℝ)|) :
    1 / (64 * (1 + |(J : ℝ)|)) ≤ min 1 (E + J) * min 1 (E - J) := by
  rw [min_prod_abs]
  have hn0 : 0 ≤ |(J : ℝ)| := abs_nonneg _
  have hy : min 1 (E + |(J : ℝ)|) = 1 := min_eq_left (by linarith)
  rw [hy, mul_one]
  by_cases hJ : J = 0
  · subst hJ
    simp only [Int.cast_zero, abs_zero, add_zero, sub_zero, mul_zero, div_zero] at *
    rw [min_eq_left (by linarith)]; norm_num
  · have hJ1 : (1 : ℝ) ≤ |(J : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hJ
    have h1 : 1 / (64 * (1 + |(J : ℝ)|)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h2 : 1 / (64 * (1 + |(J : ℝ)|)) ≤ E - |(J : ℝ)| := by
      refine le_trans ?_ h
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    exact le_min h1 h2

/-- Regular case of the `c >= 4` absorption: `rho_V sqrt(E^2-J^2) >= e^{Y/2 + gamma a}/a^2`. -/
theorem key_regular {a E : ℝ} {J : ℤ} (ha : 100 ≤ a) (hEJ : |(J : ℝ)| < E)
    (hY : gammaK * a < yExp a E J)
    (h : 1 / (64 * |(J : ℝ)|) ≤ E - |(J : ℝ)|) :
    Real.exp (yExp a E J / 2 + gammaK * a) / a ^ 2 ≤ rhoV a E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hE2 := E_gt_two ha hEJ hY
  have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
  have hlow := rhoV_lower (by linarith : 2 ≤ a) hEJ (hmax_of_two_lt hE2)
  have hm := min_prod_ge hE2 hEJ h
  have hY90 := ninety_lt_Y ha hY
  have hn := one_add_abs_le_sq ha hEJ hY
  have hexp := exp_half_ge hY90.le
  set Y := yExp a E J with hYdef
  set m := min 1 (E + J) * min 1 (E - J) with hmdef
  set r := Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) with hrdef
  set n := |(J : ℝ)| with hndef
  have hn0 : 0 ≤ n := abs_nonneg _
  -- `rho_V r >= (1/36) a^{-1} m e^{2Y}`
  have h1 : 1 / 36 / a * m * Real.exp (2 * Y) ≤ rhoV a E J * r := by
    have := mul_le_mul_of_nonneg_right hlow hr.le
    rwa [div_mul_cancel₀ _ hr.ne'] at this
  have hmY : 1 / 36 / a * (1 / (64 * (1 + n))) * Real.exp (2 * Y) ≤ 1 / 36 / a * m * Real.exp (2 * Y) := by
    gcongr
  refine le_trans ?_ (hmY.trans h1)
  -- `e^{Y/2 + gamma a}/a^2 <= e^{2Y}/(2304 a (1+n))`
  have e2 : Real.exp (2 * Y) = Real.exp (Y / 2 + gammaK * a) * Real.exp (3 / 2 * Y - gammaK * a) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (Y / 2) ≤ Real.exp (3 / 2 * Y - gammaK * a) :=
    Real.exp_le_exp.mpr (by linarith)
  set T := Real.exp (Y / 2 + gammaK * a) with hT
  have hTp : 0 < T := Real.exp_pos _
  have hq : 1000 * Y ^ 2 ≤ Real.exp (3 / 2 * Y - gammaK * a) := le_trans hexp h3
  rw [e2, div_le_iff₀ (by positivity)]
  have hpos : 0 < 1 + n := by linarith
  have : 1 / 36 / a * (1 / (64 * (1 + n))) * (T * Real.exp (3 / 2 * Y - gammaK * a)) * a ^ 2 =
      T * Real.exp (3 / 2 * Y - gammaK * a) * a / (2304 * (1 + n)) := by
    field_simp; ring
  rw [this, le_div_iff₀ (by positivity)]
  have hY2 : 0 ≤ Y ^ 2 := sq_nonneg _
  have h4 : 2304 * (1 + n) ≤ 1000 * Y ^ 2 * a := by nlinarith
  calc T * (2304 * (1 + n)) ≤ T * (1000 * Y ^ 2 * a) := mul_le_mul_of_nonneg_left h4 hTp.le
    _ ≤ T * (Real.exp (3 / 2 * Y - gammaK * a) * a) := by gcongr
    _ = _ := by ring

lemma Da_prod_abs (a E : ℝ) (J : ℤ) :
    Da a (E + J) * Da a (E - J) = Da a (E + |(J : ℝ)|) * Da a (E - |(J : ℝ)|) := by
  rcases abs_cases (J : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h]; ring_nf

lemma sqrt_sum_abs (E : ℝ) (J : ℤ) :
    Real.sqrt (E + J) + Real.sqrt (E - J) = Real.sqrt (E + |(J : ℝ)|) + Real.sqrt (E - |(J : ℝ)|) := by
  rcases abs_cases (J : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h]; ring_nf

/-- Singular case of the `c >= 4` absorption: `J != 0`, `0 < s = (E-|J|)/2 < 1/(128|J|)`,
`rho_V` and the `(J,1)` fibre (`eq:L15`) together give `e^{Y/2 + gamma a}/a^2 <= (rho_V + rho_B) r`. -/
theorem key_singular {a E : ℝ} {J : ℤ} (ha : 100 ≤ a) (hEJ : |(J : ℝ)| < E)
    (hJ : J ≠ 0) (h : E - |(J : ℝ)| < 1 / (64 * |(J : ℝ)|)) {ρB : ℝ → ℤ → ℝ}
    (hd : NarainDominates a ρB) :
    Real.exp (yExp a E J / 2 + gammaK * a) / a ^ 2 ≤
      (rhoV a E J + ρB E J) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have ha0 : 0 < a := by linarith
  have ha2 : 2 ≤ a := by linarith
  have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
  set n := J.natAbs with hndef
  have hn1 : 1 ≤ n := by have := Int.natCast_natAbs J; omega
  have hnR : (n : ℝ) = |(J : ℝ)| := by rw [hndef, Nat.cast_natAbs, Int.cast_abs]
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set s := (E - n) / 2 with hs
  have hEn : E = n + 2 * s := by rw [hs]; ring
  have hs0 : 0 < s := by
    have : (n : ℝ) < E := by rw [hnR]; exact hEJ
    rw [hs]; linarith
  have hsn : s < 1 / (128 * (n : ℝ)) := by
    rw [hnR]
    have : 2 * s < 1 / (64 * |(J : ℝ)|) := by rw [hs, hnR]; linarith
    have e : 1 / (128 * |(J : ℝ)|) = 1 / (64 * |(J : ℝ)|) / 2 := by
      rw [hnR] at hn0; field_simp; ring
    rw [e]; linarith
  have hsn1 : 2 * s < 1 := by
    have : 1 / (128 * (n : ℝ)) ≤ 1 / 128 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
    linarith
  set YL := π * Real.sqrt a * Real.sqrt (2 * n + 2 * s) with hYL
  set YR := π * Real.sqrt a * Real.sqrt (2 * s) with hYR
  have hYsum : yExp a E J = YL + YR := by
    rw [yExp_eq ha0.le, sqrt_sum_abs, ← hnR, hEn, hYL, hYR]
    have e1 : (n : ℝ) + 2 * s + n = 2 * n + 2 * s := by ring
    have e2 : (n : ℝ) + 2 * s - n = 2 * s := by ring
    rw [e1, e2]; ring
  -- lower bound for `rho_V r`
  have hA : s * Real.exp (2 * YL) / (18 * a) ≤ rhoV a E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
    have hmax : 2 ≤ E + J ∨ 2 ≤ E - J := by
      rcases abs_cases (J : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩
      · left; rw [← hnR] at h1; linarith
      · right; rw [← hnR] at h1; linarith
    have hv := rhoV_ge ha2 hEJ hmax
    have hprod := mul_le_mul_of_nonneg_right hv hr.le
    rw [div_mul_cancel₀ _ hr.ne', Da_prod_abs, ← hnR] at hprod
    refine le_trans ?_ hprod
    have hu : (n : ℝ) + 2 * s + n = 2 * n + 2 * s := by ring
    have hv' : (n : ℝ) + 2 * s - n = 2 * s := by ring
    rw [hEn, hu, hv']
    have hDu := Da_lower ha2 (by positivity : (0 : ℝ) ≤ 2 * n + 2 * s)
    have hDv := Da_lower ha2 (by positivity : (0 : ℝ) ≤ 2 * s)
    have hmu : min 1 (2 * (n : ℝ) + 2 * s) = 1 := min_eq_left (by linarith)
    have hmv : min 1 (2 * s) = 2 * s := min_eq_right hsn1.le
    rw [hmu] at hDu
    rw [hmv] at hDv
    set c6 := (1 - Real.exp (-1)) ^ 2 / 2 with hc6
    have hc6' := c6_ge
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
    have hexpu : Real.exp (2 * π * Real.sqrt (a * (2 * n + 2 * s))) = Real.exp (2 * YL) := by
      rw [hYL, Real.sqrt_mul ha0.le]; congr 1; ring
    have hexpv : 1 ≤ Real.exp (2 * π * Real.sqrt (a * (2 * s))) :=
      Real.one_le_exp (by positivity)
    rw [hexpu] at hDu
    have hDv' : c6 * (1 / Real.sqrt a) * (2 * s) ≤ Da a (2 * s) := by
      refine le_trans ?_ hDv
      have : 0 ≤ c6 * (1 / Real.sqrt a) * (2 * s) := by positivity
      nlinarith
    have hP := mul_le_mul hDu hDv' (by positivity) (le_trans (by positivity) hDu)
    refine le_trans ?_ hP
    have hsq : (1 / Real.sqrt a) * (1 / Real.sqrt a) = 1 / a := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt ha0.le]
    have hex := Real.exp_pos (2 * YL)
    have e : c6 * (1 / Real.sqrt a) * 1 * Real.exp (2 * YL) * (c6 * (1 / Real.sqrt a) * (2 * s)) =
        c6 ^ 2 * (1 / a) * (2 * s) * Real.exp (2 * YL) := by rw [← hsq]; ring
    rw [e]
    have hc2 : 1 / 36 ≤ c6 ^ 2 := by nlinarith
    have : 0 ≤ 1 / a * (2 * s) * Real.exp (2 * YL) := by positivity
    calc s * Real.exp (2 * YL) / (18 * a) = 1 / 36 * (1 / a * (2 * s) * Real.exp (2 * YL)) := by
          field_simp; ring
      _ ≤ c6 ^ 2 * (1 / a * (2 * s) * Real.exp (2 * YL)) := mul_le_mul_of_nonneg_right hc2 this
      _ = _ := by ring
  -- lower bound for `rho_B r` (`eq:L15`)
  have hB : Real.sqrt 2 * 2 ^ (-(6 / 5 : ℝ)) * (n : ℝ) ^ (-(5 / 2 : ℝ)) * s ^ (-(2 / 5 : ℝ)) *
      lamA a ≤ ρB E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
    have h15 := rhoFib_J1_sing_ge (a := a) hn1 hs0 hsn
    have hdJ := hd.fib_J1 E J (Int.one_le_abs hJ) hEJ
    have hfun : (fun E => Rplus E (n : ℝ)) = fun E => Rplus E (J : ℝ) := by
      funext x; rw [hnR, Rplus_abs]
    rw [hfun, ← hEn] at h15
    have hsq : (E ^ 2 - (n : ℝ) ^ 2) = E ^ 2 - (J : ℝ) ^ 2 := by rw [hnR, sq_abs]
    rw [hsq] at h15
    exact h15.trans (mul_le_mul_of_nonneg_right hdJ hr.le)
  have := sing_absorb ha hn1 hs0 hsn hA hB
  rw [hYsum, add_mul]
  exact this

/-- The key lower bound of the high-`Y` regime: for `a >= 100`, `Y > gamma a`, `E > |J|` and `rho_B`
dominating the Narain fibres, `(rho_V + rho_B) sqrt(E^2-J^2) >= e^{Y/2 + gamma a}/a^2`. -/
theorem key_high {a E : ℝ} {J : ℤ} (ha : 100 ≤ a) (hEJ : |(J : ℝ)| < E)
    (hY : gammaK * a < yExp a E J) {ρB : ℝ → ℤ → ℝ} (hd : NarainDominates a ρB) :
    Real.exp (yExp a E J / 2 + gammaK * a) / a ^ 2 ≤
      (rhoV a E J + ρB E J) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
  have hB := rhoB_pos hEJ hd
  by_cases hreg : 1 / (64 * |(J : ℝ)|) ≤ E - |(J : ℝ)|
  · have := key_regular ha hEJ hY hreg
    nlinarith [mul_pos hB hr]
  · have hJ : J ≠ 0 := by
      rintro rfl
      apply hreg
      have : 0 ≤ E := by simpa using hEJ.le
      simpa using this
    exact key_singular ha hEJ hJ (not_le.mp hreg) hd

/-- `c = 2, 3` in the high regime: `|rho^{(c)}| <= 144 pi^4 N^2 a e^{-Y} rho_V`. -/
theorem norm_rhoC_two_three_le {a E : ℝ} {J : ℤ} (ha : 2 ≤ a) {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    (M j : ℕ) {b : ℂ} (hb : |b.im| ≤ 1 / 2) (hEJ : |(J : ℝ)| < E)
    (hmax : 2 ≤ E + J ∨ 2 ≤ E - J) (c : ℕ+) (hc : (c : ℕ) = 2 ∨ (c : ℕ) = 3) :
    ‖rhoC a N M c j b E J‖ ≤
      144 * π ^ 4 * (N : ℝ) ^ 2 * a * Real.exp (-(yExp a E J)) * rhoV a E J := by
  have ha0 : 0 < a := by linarith
  have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
  have h1 := abs_lt.mp hEJ
  have hc2 : 2 ≤ (c : ℕ) := by omega
  have hc3 : (c : ℕ) ≤ 3 := by omega
  have hcN : (c : ℕ) ∣ N := by
    rcases hc with h | h <;> rw [h] <;> exact (Nat.dvd_trans (by norm_num) hN)
  have hL6 := norm_rhoC_le_L6 ha0 hN1 M c hcN hc3 j hb hEJ
  have hlow := rhoV_lower ha hEJ hmax
  have hcr : (2 : ℝ) ≤ (c : ℕ) := by exact_mod_cast hc2
  have hc4 : (16 : ℝ) ≤ ((c : ℕ) : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hcr 4
    norm_num at this; exact this
  have hY0 := yExp_nonneg a E J
  have hexp : Real.exp (2 / ((c : ℕ) : ℝ) * yExp a E J) ≤ Real.exp (yExp a E J) := by
    refine Real.exp_le_exp.mpr ?_
    have : 2 / ((c : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hcr
    nlinarith
  set Y := yExp a E J with hYdef
  set m := min 1 (E + J) * min 1 (E - J) with hmdef
  set r := Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) with hrdef
  have hm0 : 0 ≤ m := mul_nonneg (le_min zero_le_one (by linarith)) (le_min zero_le_one (by linarith))
  have hq : 64 * π ^ 4 * (N : ℝ) ^ 2 * m / (((c : ℕ) : ℝ) ^ 4 * r) ≤ 4 * π ^ 4 * (N : ℝ) ^ 2 * m / r := by
    rw [div_le_div_iff₀ (by positivity) hr]
    have hP : 0 ≤ 4 * π ^ 4 * (N : ℝ) ^ 2 * m * r := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc4 hP]
  have e : 4 * π ^ 4 * (N : ℝ) ^ 2 * m / r * Real.exp Y =
      144 * π ^ 4 * (N : ℝ) ^ 2 * a * Real.exp (-Y) * (1 / 36 / a * m * Real.exp (2 * Y) / r) := by
    have h2 : Real.exp (2 * Y) = Real.exp Y * Real.exp Y := by rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (-Y) = (Real.exp Y)⁻¹ := Real.exp_neg Y
    have := Real.exp_pos Y
    rw [h2, h3]; field_simp; ring
  calc ‖rhoC a N M c j b E J‖
      ≤ 64 * π ^ 4 * (N : ℝ) ^ 2 * m / (((c : ℕ) : ℝ) ^ 4 * r) * Real.exp (2 / ((c : ℕ) : ℝ) * Y) := hL6
    _ ≤ 4 * π ^ 4 * (N : ℝ) ^ 2 * m / r * Real.exp Y :=
        mul_le_mul hq hexp (Real.exp_pos _).le (by positivity)
    _ = 144 * π ^ 4 * (N : ℝ) ^ 2 * a * Real.exp (-Y) * (1 / 36 / a * m * Real.exp (2 * Y) / r) := e
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- Constant bookkeeping for `rhoGe2_le_high`: `2 (144 pi^4 N^2 a X) + (3200 pi^2/3) M a^2 X <= C_1 (N^2+M) a^2 X`. -/
lemma high_combine {N2 M a X : ℝ} (hN2 : 0 ≤ N2) (hM0 : 0 ≤ M) (ha : 1 ≤ a) (hX : 0 ≤ X) :
    144 * π ^ 4 * N2 * a * X + (144 * π ^ 4 * N2 * a * X + 3200 * π ^ 2 / 3 * M * (a ^ 2 * X)) ≤
      102400 * π ^ 2 / 3 * (N2 + M) * a ^ 2 * X := by
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have hπ2 : π ^ 2 ≤ 10 := by nlinarith
  have hπ4 : π ^ 4 = π ^ 2 * π ^ 2 := by ring
  have hC : 288 * π ^ 4 ≤ 102400 * π ^ 2 / 3 := by
    rw [hπ4]; nlinarith [sq_nonneg π]
  have hXa : 0 ≤ a ^ 2 * X := by positivity
  have haa : a * X ≤ a ^ 2 * X := mul_le_mul_of_nonneg_right (by nlinarith) hX
  have h1 : 288 * π ^ 4 * N2 * (a * X) ≤ 102400 * π ^ 2 / 3 * N2 * (a ^ 2 * X) := by
    calc 288 * π ^ 4 * N2 * (a * X) ≤ 288 * π ^ 4 * N2 * (a ^ 2 * X) :=
          mul_le_mul_of_nonneg_left haa (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hN2) hXa
  have h2 : 3200 * π ^ 2 / 3 * M * (a ^ 2 * X) ≤ 102400 * π ^ 2 / 3 * M * (a ^ 2 * X) := by
    apply mul_le_mul_of_nonneg_right _ hXa
    apply mul_le_mul_of_nonneg_right _ hM0
    nlinarith [sq_nonneg π]
  calc _ = 288 * π ^ 4 * N2 * (a * X) + 3200 * π ^ 2 / 3 * M * (a ^ 2 * X) := by ring
    _ ≤ 102400 * π ^ 2 / 3 * N2 * (a ^ 2 * X) + 102400 * π ^ 2 / 3 * M * (a ^ 2 * X) := add_le_add h1 h2
    _ = _ := by ring

/-- The exponential comparison `e^{Y/2} <= a^2 e^{-gamma a} (rho_V + rho_B) r` from `key_high`. -/
lemma exp_half_le_of_key {a Y Q r : ℝ} (ha0 : 0 < a)
    (hkey : Real.exp (Y / 2 + gammaK * a) / a ^ 2 ≤ Q * r) :
    Real.exp (Y / 2) ≤ a ^ 2 * Real.exp (-(gammaK * a)) * (Q * r) := by
  have h := hkey
  rw [div_le_iff₀ (by positivity)] at h
  have e : Real.exp (Y / 2 + gammaK * a) = Real.exp (Y / 2) * Real.exp (gammaK * a) := Real.exp_add _ _
  have hn : Real.exp (-(gammaK * a)) * Real.exp (gammaK * a) = 1 := by
    rw [← Real.exp_add]; simp
  rw [e] at h
  have hp := Real.exp_pos (-(gammaK * a))
  calc Real.exp (Y / 2) = Real.exp (-(gammaK * a)) * (Real.exp (Y / 2) * Real.exp (gammaK * a)) := by
        rw [← mul_assoc, mul_comm (Real.exp (-(gammaK * a))), mul_assoc, hn, mul_one]
    _ ≤ Real.exp (-(gammaK * a)) * (Q * r * a ^ 2) := mul_le_mul_of_nonneg_left h hp.le
    _ = _ := by ring

/-- **`eq:L11`, second line, on `{Y > gamma a}`**: `a >= 100`, `N, M >= 1`, `6 | N`, `|Im b| <= 1/2`,
`rho_B` dominating the Narain fibre densities:
`sum_{c >= 2} |rho^{(8,N,M,c)}_{b,j}(E,J)| <= C_1 (N^2 + M) a^2 e^{-gamma a} (rho_V + rho_B)`,
`C_1 = 102400 pi^2/3`. -/
theorem rhoGe2_le_high {a E : ℝ} {J : ℤ} (ha : 100 ≤ a) {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) {M : ℕ}
    (hM : 1 ≤ M) (j : ℕ) {b : ℂ} (hb : |b.im| ≤ 1 / 2) (hEJ : |(J : ℝ)| < E)
    (hY : gammaK * a < yExp a E J) {ρB : ℝ → ℤ → ℝ} (hd : NarainDominates a ρB) :
    rhoGe2 a N M j b E J ≤ 102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * a ^ 2 *
      Real.exp (-(gammaK * a)) * (rhoV a E J + ρB E J) := by
  have ha1 : 1 ≤ a := by linarith
  have ha2 : 2 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
  have hE2 := E_gt_two ha hEJ hY
  have hmax := hmax_of_two_lt (J := J) hE2
  have hV := rhoV_pos ha2 hEJ
  have hB := rhoB_pos hEJ hd
  have hkey := key_high ha hEJ hY hd
  obtain ⟨hs4, hsum4⟩ := rhoC_tail_four_le ha1 N M hM j hb hEJ
  obtain ⟨hs2, -⟩ := rhoC_tail_two_le ha0 N M j b hEJ.le
  have hc23 := fun c : ℕ+ => norm_rhoC_two_three_le ha2 hN hN1 M j hb hEJ hmax c
  have hs2' : Summable (fun n : ℕ => ‖rhoC a N M (n + 1 + 1).succPNat j b E J‖) :=
    (summable_nat_add_iff 1).mpr hs2
  unfold rhoGe2
  rw [hs2.tsum_eq_zero_add, hs2'.tsum_eq_zero_add]
  have hf0 := hc23 (0 + 1).succPNat (Or.inl (by simp))
  have hf1 := hc23 (1 + 1).succPNat (Or.inr (by simp))
  have hexpY : Real.exp (-(yExp a E J)) ≤ Real.exp (-(gammaK * a)) :=
    Real.exp_le_exp.mpr (by linarith)
  set r := Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) with hrdef
  set Y := yExp a E J with hYdef
  set Q := (rhoV a E J + ρB E J) with hQ
  have hQ0 : 0 < Q := by rw [hQ]; linarith
  set X := Real.exp (-(gammaK * a)) * Q with hX
  have hX0 : 0 ≤ X := by positivity
  have hE12 := exp_half_le_of_key ha0 hkey
  have htail' : ∑' n : ℕ, ‖rhoC a N M (n + 1 + 1 + 1).succPNat j b E J‖ ≤
      3200 * π ^ 2 / 3 * M * (a ^ 2 * X) := by
    refine hsum4.trans ?_
    have hm : min 1 E ≤ 1 := min_le_left _ _
    calc 3200 * π ^ 2 / 3 * M * min 1 E * Real.exp (Y / 2) / r
        ≤ 3200 * π ^ 2 / 3 * M * 1 * Real.exp (Y / 2) / r := by gcongr
      _ ≤ 3200 * π ^ 2 / 3 * M * 1 * (a ^ 2 * Real.exp (-(gammaK * a)) * (Q * r)) / r := by gcongr
      _ = _ := by rw [hX]; field_simp
  have hc2 : ∀ x : ℝ, x = 144 * π ^ 4 * (N : ℝ) ^ 2 * a * Real.exp (-Y) * rhoV a E J →
      x ≤ 144 * π ^ 4 * (N : ℝ) ^ 2 * a * X := by
    intro x hx
    rw [hx]
    have h0 : 0 ≤ 144 * π ^ 4 * (N : ℝ) ^ 2 * a := by positivity
    calc _ ≤ 144 * π ^ 4 * (N : ℝ) ^ 2 * a * Real.exp (-(gammaK * a)) * rhoV a E J := by gcongr
      _ ≤ 144 * π ^ 4 * (N : ℝ) ^ 2 * a * (Real.exp (-(gammaK * a)) * Q) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by positivity); rw [hQ]; linarith
  have f0 := (hf0.trans (hc2 _ rfl))
  have f1 := (hf1.trans (hc2 _ rfl))
  have := add_le_add f0 (add_le_add f1 htail')
  refine this.trans ?_
  have hcomb := high_combine (N2 := (N : ℝ) ^ 2) (M := M) (by positivity) (by positivity) ha1 hX0
  calc _ ≤ 102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * a ^ 2 * X := hcomb
    _ = _ := by rw [hX]; ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoGe2_le_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoGe2_le_high

end FormalResearch.ModularBootstrap.Spin.SpinZ
