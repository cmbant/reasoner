module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Polynomial Root Factorization and Odd-Order Exponential Taylor Remainder

Elementary real-analysis helpers supporting `lem:airy-even-node-obstruction`
(`CFT/sign_uncertainty/paper/ce_airy_lp_proofs.tex`, lines 772–789):

* `real_poly_factor_pos_part`: any real polynomial `R` with positive leading coefficient factors
  as `R(u) = (∏_{r ∈ L} (u - r)) Q(u)` with `L.length ≤ R.natDegree` and `Q > 0` on `ℝ`.
* `expTaylorRem`, `expTaylorRem_eq_integral`, `expTaylorRem_nonneg_of_odd`,
  `expTaylorRem_lower_of_odd`, `expTaylorRem_le_of_odd`: integral form and two-sided bounds for
  `E_M(t) = e^t - ∑_{ℓ=0}^M t^ℓ / ℓ!` when `M` is odd.
-/

@[expose] public section

open Polynomial MeasureTheory Filter Topology Metric Set intervalIntegral
open scoped Real

namespace FormalResearch.SignUncertainty

/-! ### Part 2: Factoring out real roots of a polynomial with positive leading coefficient -/

/-- Any real polynomial `R` with positive leading coefficient factors as
`R(u) = (∏_{r ∈ L} (u - r)) Q(u)` with `L.length ≤ R.natDegree` and `Q(u) > 0` for all `u : ℝ`. -/
theorem real_poly_factor_pos_part :
    ∀ (d : ℕ) (R : ℝ[X]), R.natDegree ≤ d → 0 < R.leadingCoeff →
      ∃ (L : List ℝ) (Q : ℝ[X]), L.length ≤ R.natDegree ∧ (∀ u : ℝ, 0 < Q.eval u) ∧
        ∀ u : ℝ, R.eval u = (L.map (fun r => u - r)).prod * Q.eval u := by
  intro d
  induction d with
  | zero =>
    intro R hdeg hlc
    have hd0 : R.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    refine ⟨[], R, by simp, fun u => ?_, fun u => by simp⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eval_C]
    rwa [Polynomial.leadingCoeff, hd0] at hlc
  | succ d ih =>
    intro R hdeg hlc
    by_cases hroot : ∃ a : ℝ, R.eval a = 0
    · obtain ⟨a, ha⟩ := hroot
      have hdvd : (Polynomial.X - Polynomial.C a) ∣ R := Polynomial.dvd_iff_isRoot.mpr ha
      obtain ⟨R₁, hR₁⟩ := hdvd
      have hRne : R ≠ 0 := by intro h0; rw [h0] at hlc; simp at hlc
      have hR₁ne : R₁ ≠ 0 := by intro h0; apply hRne; rw [hR₁, h0, mul_zero]
      have hlin_ne : (Polynomial.X - Polynomial.C a : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero a
      have hdeg_add : R.natDegree = 1 + R₁.natDegree := by
        rw [hR₁, Polynomial.natDegree_mul hlin_ne hR₁ne, Polynomial.natDegree_X_sub_C]
      have hlc₁ : 0 < R₁.leadingCoeff := by
        have hlc_eq : R.leadingCoeff = R₁.leadingCoeff := by
          rw [hR₁, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul]
        linarith only [hlc, hlc_eq]
      obtain ⟨L₁, Q, hL₁, hQpos, hQeq⟩ := ih R₁ (by omega) hlc₁
      refine ⟨a :: L₁, Q, by simp; omega, hQpos, fun u => ?_⟩
      rw [hR₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        hQeq u, List.map_cons, List.prod_cons]
      ring
    · push Not at hroot
      have hRne : R ≠ 0 := by intro h0; rw [h0] at hlc; simp at hlc
      -- Since `R.leadingCoeff > 0`, `R(x) > 0` for large `x`.
      have hpos_large : ∃ x₁ : ℝ, 0 < R.eval x₁ := by
        rcases Nat.eq_zero_or_pos R.natDegree with hd0 | hdpos
        · refine ⟨0, ?_⟩
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eval_C]
          rwa [Polynomial.leadingCoeff, hd0] at hlc
        · have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := R) (by
            rw [Polynomial.degree_eq_natDegree hRne]; exact_mod_cast hdpos) hlc.le
          obtain ⟨x₁, hx₁⟩ := (htend.eventually (eventually_gt_atTop (0 : ℝ))).exists
          exact ⟨x₁, hx₁⟩
      obtain ⟨x₁, hx₁⟩ := hpos_large
      have hpos_all : ∀ u : ℝ, 0 < R.eval u := by
        intro u
        by_contra hle
        have hneg : R.eval u < 0 := lt_of_le_of_ne (not_lt.mp hle) (hroot u)
        rcases le_total u x₁ with hux | hxu
        · have hmem : (0 : ℝ) ∈ Icc (R.eval u) (R.eval x₁) := ⟨hneg.le, hx₁.le⟩
          obtain ⟨c, -, hc⟩ := intermediate_value_Icc hux (Polynomial.continuous R).continuousOn hmem
          exact hroot c hc
        · have hmem : (0 : ℝ) ∈ Icc (R.eval u) (R.eval x₁) := ⟨hneg.le, hx₁.le⟩
          obtain ⟨c, -, hc⟩ := intermediate_value_Icc' hxu (Polynomial.continuous R).continuousOn hmem
          exact hroot c hc
      exact ⟨[], R, by simp, hpos_all, fun u => by simp⟩


/-! ### Part 4: Odd-order Taylor remainder for `e^t` -/

/-- The `M`-th exponential Taylor remainder `E_M(t) = e^t - ∑_{ℓ=0}^M t^ℓ / ℓ!`. -/
noncomputable def expTaylorRem (M : ℕ) (t : ℝ) : ℝ :=
  Real.exp t - ∑ ℓ ∈ Finset.range (M + 1), t ^ ℓ / (ℓ.factorial : ℝ)

/-- Integral form of the Taylor remainder:
`e^t - ∑_{ℓ=0}^M t^ℓ / ℓ! = (t^{M+1} / M!) ∫_0^1 (1 - θ)^M e^{θ t} dθ`. -/
theorem expTaylorRem_eq_integral (M : ℕ) (t : ℝ) :
    expTaylorRem M t =
      (t ^ (M + 1) / (M.factorial : ℝ)) * ∫ θ in (0 : ℝ)..1, (1 - θ) ^ M * Real.exp (θ * t) := by
  induction M with
  | zero =>
    simp [expTaylorRem]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Real.exp (x * t)) (t * Real.exp (θ * t)) θ := fun θ _ => by
      have h1 : HasDerivAt (fun x : ℝ => x * t) t θ := by simpa using (hasDerivAt_id θ).mul_const t
      simpa [mul_comm] using h1.exp
    have hint : IntervalIntegrable (fun θ : ℝ => t * Real.exp (θ * t)) volume 0 1 :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    simp only [one_mul, zero_mul, Real.exp_zero] at hftc
    linarith only [hftc]
  | succ M ih =>
    -- Integration by parts: `d/dθ (-(1 - θ)^{M+1}/(M+1) * e^{θ t}) = (1 - θ)^M e^{θ t} - t/(M+1) (1 - θ)^{M+1} e^{θ t}`.
    let G : ℝ → ℝ := fun θ => -((1 - θ) ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) * Real.exp (θ * t)
    have hM1 : (((M + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G ((1 - θ) ^ M * Real.exp (θ * t) -
          (t / ((M + 1 : ℕ) : ℝ)) * ((1 - θ) ^ (M + 1) * Real.exp (θ * t))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) θ := by
        have h := (hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)
        simpa using h
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (M + 1))
          (((M + 1 : ℕ) : ℝ) * (1 - θ) ^ M * (-1)) θ := by
        convert h1.pow (M + 1) using 1
        simp only [Nat.add_sub_cancel]
      have h3 : HasDerivAt (fun x : ℝ => -((1 - x) ^ (M + 1) / ((M + 1 : ℕ) : ℝ)))
          ((1 - θ) ^ M) θ := by
        have h := (h2.div_const ((M + 1 : ℕ) : ℝ)).neg
        refine h.congr_deriv ?_
        field_simp [hM1]
      have h4 : HasDerivAt (fun x : ℝ => Real.exp (x * t)) (t * Real.exp (θ * t)) θ := by
        simpa [mul_comm] using ((hasDerivAt_id θ).mul_const t).exp
      refine (h3.mul h4).congr_deriv ?_
      ring
    have hc1 : IntervalIntegrable (fun θ : ℝ => (1 - θ) ^ M * Real.exp (θ * t)) volume 0 1 :=
      (((continuous_const.sub continuous_id).pow M).mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun θ : ℝ => (1 - θ) ^ (M + 1) * Real.exp (θ * t)) volume 0 1 :=
      (((continuous_const.sub continuous_id).pow (M + 1)).mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc1.sub (hc2.const_mul _))
    rw [intervalIntegral.integral_sub hc1 (hc2.const_mul _), intervalIntegral.integral_const_mul] at hftc
    have hG1 : G 1 = 0 := by simp [G]
    have hG0 : G 0 = -(1 / ((M + 1 : ℕ) : ℝ)) := by simp [G]
    rw [hG1, hG0, zero_sub, neg_neg] at hftc
    unfold expTaylorRem
    rw [Finset.sum_range_succ]
    have hsplit : Real.exp t - ((∑ ℓ ∈ Finset.range (M + 1), t ^ ℓ / (ℓ.factorial : ℝ)) +
        t ^ (M + 1) / ((M + 1).factorial : ℝ)) =
        expTaylorRem M t - t ^ (M + 1) / ((M + 1).factorial : ℝ) := by
      unfold expTaylorRem; ring
    rw [hsplit, ih]
    have hfac : ((M + 1).factorial : ℝ) = ((M + 1 : ℕ) : ℝ) * (M.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hMfac : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
    rw [hfac, pow_succ]
    have hI : ∫ θ in (0 : ℝ)..1, (1 - θ) ^ M * Real.exp (θ * t) =
        1 / ((M + 1 : ℕ) : ℝ) +
          (t / ((M + 1 : ℕ) : ℝ)) * ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (M + 1) * Real.exp (θ * t) := by
      linarith only [hftc]
    rw [hI]
    field_simp [hM1, hMfac]
    ring

private lemma integral_one_sub_pow_unit (M : ℕ) :
    ∫ θ in (0 : ℝ)..1, (1 - θ) ^ M = 1 / ((M + 1 : ℕ) : ℝ) := by
  have hM1 : (((M + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -((1 - x) ^ (M + 1) / ((M + 1 : ℕ) : ℝ))) ((1 - θ) ^ M) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) θ := by
      have h := (hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)
      simpa using h
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (M + 1))
        (((M + 1 : ℕ) : ℝ) * (1 - θ) ^ M * (-1)) θ := by
      convert h1.pow (M + 1) using 1
      simp only [Nat.add_sub_cancel]
    refine ((h2.div_const ((M + 1 : ℕ) : ℝ)).neg).congr_deriv ?_
    field_simp [hM1]
  have hint : IntervalIntegrable (fun θ : ℝ => (1 - θ) ^ M) volume 0 1 :=
    ((continuous_const.sub continuous_id).pow M).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [sub_self, zero_pow (Nat.succ_ne_zero M), zero_div, neg_zero, sub_zero, one_pow,
    zero_sub, neg_neg] at h
  exact h

/-- When `M` is odd, `E_M(t) ≥ 0` for all `t ∈ ℝ`. -/
theorem expTaylorRem_nonneg_of_odd {M : ℕ} (hM : Odd M) (t : ℝ) : 0 ≤ expTaylorRem M t := by
  rw [expTaylorRem_eq_integral]
  obtain ⟨k, rfl⟩ := hM
  have htpow : 0 ≤ t ^ (2 * k + 1 + 1) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
    exact pow_nonneg (sq_nonneg t) _
  have hint : 0 ≤ ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (2 * k + 1) * Real.exp (θ * t) :=
    intervalIntegral.integral_nonneg zero_le_one fun θ hθ =>
      mul_nonneg (pow_nonneg (by linarith only [hθ.2]) _) (Real.exp_pos _).le
  positivity

/-- When `M` is odd and `t ∈ [-2, -1]`, `E_M(t) ≥ e^{-2} / (M + 1)!`. -/
theorem expTaylorRem_lower_of_odd {M : ℕ} (hM : Odd M) {t : ℝ} (ht1 : -2 ≤ t) (ht2 : t ≤ -1) :
    Real.exp (-2) / ((M + 1).factorial : ℝ) ≤ expTaylorRem M t := by
  rw [expTaylorRem_eq_integral]
  obtain ⟨k, rfl⟩ := hM
  have htpow : 1 ≤ t ^ (2 * k + 1 + 1) := by
    have hsq : 1 ≤ t ^ 2 := by nlinarith only [ht2]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
    exact one_le_pow₀ hsq
  have hc1 : IntervalIntegrable (fun θ : ℝ => (1 - θ) ^ (2 * k + 1) * Real.exp (-2)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow _).mul continuous_const).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun θ : ℝ => (1 - θ) ^ (2 * k + 1) * Real.exp (θ * t)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow _).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
  have hmono : ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (2 * k + 1) * Real.exp (-2) ≤
      ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (2 * k + 1) * Real.exp (θ * t) :=
    intervalIntegral.integral_mono_on zero_le_one hc1 hc2 fun θ hθ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hθ.1, hθ.2, ht1]))
        (pow_nonneg (by linarith only [hθ.2]) _)
  rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_unit] at hmono
  have hfac : ((2 * k + 1 + 1).factorial : ℝ) = ((2 * k + 1 + 1 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac_pos : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hM1_pos : (0 : ℝ) < ((2 * k + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have h1 : 1 / ((2 * k + 1).factorial : ℝ) * (1 / ((2 * k + 1 + 1 : ℕ) : ℝ) * Real.exp (-2)) ≤
      (t ^ (2 * k + 1 + 1) / ((2 * k + 1).factorial : ℝ)) *
        ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (2 * k + 1) * Real.exp (θ * t) :=
    mul_le_mul (div_le_div_of_nonneg_right htpow hfac_pos.le) hmono (by positivity) (by positivity)
  refine (le_of_eq ?_).trans h1
  rw [hfac]; field_simp [hfac_pos.ne', hM1_pos.ne']

/-- When `M` is odd, `E_M(t) ≤ |t|^{M+1} e^{t_+} / (M + 1)!` for all `t ∈ ℝ`. -/
theorem expTaylorRem_le_of_odd {M : ℕ} (hM : Odd M) (t : ℝ) :
    expTaylorRem M t ≤ |t| ^ (M + 1) * Real.exp (max t 0) / ((M + 1).factorial : ℝ) := by
  rw [expTaylorRem_eq_integral]
  obtain ⟨k, rfl⟩ := hM
  have htpow : t ^ (2 * k + 1 + 1) = |t| ^ (2 * k + 1 + 1) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, pow_mul, sq_abs]
  rw [htpow]
  have hc1 : IntervalIntegrable (fun θ : ℝ => (1 - θ) ^ (2 * k + 1) * Real.exp (θ * t)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow _).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun θ : ℝ => (1 - θ) ^ (2 * k + 1) * Real.exp (max t 0)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow _).mul continuous_const).intervalIntegrable _ _
  have hmono : ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (2 * k + 1) * Real.exp (θ * t) ≤
      ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (2 * k + 1) * Real.exp (max t 0) :=
    intervalIntegral.integral_mono_on zero_le_one hc1 hc2 fun θ hθ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have h1 : θ * t ≤ θ * max t 0 := mul_le_mul_of_nonneg_left (le_max_left t 0) hθ.1
        have h2 : θ * max t 0 ≤ 1 * max t 0 := mul_le_mul_of_nonneg_right hθ.2 (le_max_right t 0)
        linarith only [h1, h2])) (pow_nonneg (by linarith only [hθ.2]) _)
  rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_unit] at hmono
  have hfac : ((2 * k + 1 + 1).factorial : ℝ) = ((2 * k + 1 + 1 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac_pos : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hM1_pos : (0 : ℝ) < ((2 * k + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  calc |t| ^ (2 * k + 1 + 1) / ((2 * k + 1).factorial : ℝ) *
        ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (2 * k + 1) * Real.exp (θ * t)
      ≤ |t| ^ (2 * k + 1 + 1) / ((2 * k + 1).factorial : ℝ) *
          (1 / ((2 * k + 1 + 1 : ℕ) : ℝ) * Real.exp (max t 0)) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = |t| ^ (2 * k + 1 + 1) * Real.exp (max t 0) / ((2 * k + 1 + 1).factorial : ℝ) := by
        rw [hfac]; field_simp [hfac_pos.ne', hM1_pos.ne']

/-- info: 'FormalResearch.SignUncertainty.real_poly_factor_pos_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.real_poly_factor_pos_part

/-- info: 'FormalResearch.SignUncertainty.expTaylorRem_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.expTaylorRem_eq_integral

end FormalResearch.SignUncertainty
