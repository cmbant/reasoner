/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacModel

/-!
# Macroscopic band `fct:warp-asymp` (3): the algebra of the endpoint expansion

Elementary estimates used to compare `g₁ Q e^{-iζ} e^{w}` with the model `(2e^{-τ} - e^{-2τ})(1 + (b₂+1)τ² - iζ - ζ²/2)`,
`ζ = (π²/36) c τ³`:

* `farModel_two_exp_expand`: `|(2e^{-τ} - e^{-2τ}) - 1 + τ²| ≤ 3τ³` for `0 ≤ τ ≤ 1`;
* `exp_neg_I_expand`: `‖e^{-iζ} - (1 - iζ - ζ²/2)‖ ≤ ζ³/6` for `0 ≤ ζ ≤ 1`... (constant `2/9` from `Complex.exp_bound`);
* `norm_mul4_sub_le`: `‖a₁a₂a₃a₄ - b₁b₂b₃b₄‖ ≤ R³ Σ ‖aᵢ - bᵢ‖` when all norms are `≤ R`;
* `mac_alg`: the combined comparison.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real

namespace FormalResearch.SignUncertainty

/-- `|(2e^{-τ} - e^{-2τ}) - 1 + τ²| ≤ 3τ³` for `0 ≤ τ ≤ 1`. -/
lemma farModel_two_exp_expand {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    |(2 * Real.exp (-τ) - Real.exp (-(2 * τ))) - 1 + τ ^ 2| ≤ 3 * τ ^ 3 := by
  set E := Real.exp (-τ) with hE
  have h2 : Real.exp (-(2 * τ)) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hE0 : 0 ≤ 1 - E := by
    have := Real.add_one_le_exp (-τ)
    have h1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hrb : |E - 1 + τ| ≤ τ ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := -τ) (by rw [abs_neg, abs_of_nonneg hτ0]; exact hτ1)
    rw [← hE, show E - 1 - -τ = E - 1 + τ by ring, neg_sq] at this
    exact this
  set r : ℝ := E - 1 + τ with hr
  have hr0 : 0 ≤ r := by
    have := Real.add_one_le_exp (-τ)
    rw [← hE] at this
    rw [hr]; linarith
  have hr2 : r ≤ τ ^ 2 := (le_abs_self r).trans hrb
  have h1E : 1 - E = τ - r := by rw [hr]; ring
  have key : (2 * E - E ^ 2) - 1 + τ ^ 2 = τ ^ 2 - (τ - r) ^ 2 := by
    have : 2 * E - E ^ 2 - 1 = -(1 - E) ^ 2 := by ring
    rw [this, h1E]; ring
  rw [h2, key]
  have : τ ^ 2 - (τ - r) ^ 2 = 2 * τ * r - r ^ 2 := by ring
  rw [this]
  have hrτ : r ^ 2 ≤ τ ^ 3 := by
    calc r ^ 2 ≤ (τ ^ 2) ^ 2 := pow_le_pow_left₀ hr0 hr2 2
      _ = τ ^ 4 := by ring
      _ ≤ τ ^ 3 := pow_le_pow_of_le_one hτ0 hτ1 (by norm_num)
  have h2τr : 2 * τ * r ≤ 2 * τ ^ 3 := by
    calc 2 * τ * r ≤ 2 * τ * τ ^ 2 := mul_le_mul_of_nonneg_left hr2 (by positivity)
      _ = 2 * τ ^ 3 := by ring
  rw [abs_le]
  constructor
  · nlinarith only [hrτ, mul_nonneg hτ0 hr0, pow_nonneg hτ0 3]
  · nlinarith only [h2τr, sq_nonneg r, pow_nonneg hτ0 3]

/-- `‖e^{-iζ} - (1 - iζ - ζ²/2)‖ ≤ (2/9) ζ³` for `0 ≤ ζ ≤ 1`. -/
lemma exp_neg_I_expand {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    ‖Complex.exp (-(Complex.I * (ζ : ℂ))) - (1 - Complex.I * (ζ : ℂ) - ((ζ ^ 2 / 2 : ℝ) : ℂ))‖ ≤ 2 / 9 * ζ ^ 3 := by
  have hn : ‖-(Complex.I * (ζ : ℂ))‖ = ζ := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hζ0]
  have h := Complex.exp_bound (x := -(Complex.I * (ζ : ℂ))) (by rw [hn]; exact hζ1) (n := 3) (by norm_num)
  rw [hn] at h
  have hsum : ∑ m ∈ Finset.range 3, (-(Complex.I * (ζ : ℂ))) ^ m / (m.factorial : ℂ) =
      1 - Complex.I * (ζ : ℂ) - ((ζ ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one, pow_two]
    push_cast
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsum] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]
  ring

/-- Telescoping bound for four factors. -/
lemma norm_mul4_sub_le {a1 a2 a3 a4 b1 b2 b3 b4 : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (ha2 : ‖a2‖ ≤ R) (ha3 : ‖a3‖ ≤ R) (hb2 : ‖b2‖ ≤ R) (hb3 : ‖b3‖ ≤ R)
    (hb1 : ‖b1‖ ≤ R) (ha4 : ‖a4‖ ≤ R) :
    ‖a1 * a2 * a3 * a4 - b1 * b2 * b3 * b4‖ ≤
      R ^ 3 * (‖a1 - b1‖ + ‖a2 - b2‖ + ‖a3 - b3‖ + ‖a4 - b4‖) := by
  have e : a1 * a2 * a3 * a4 - b1 * b2 * b3 * b4 =
      (a1 - b1) * (a2 * a3 * a4) + b1 * ((a2 - b2) * (a3 * a4)) + b1 * b2 * ((a3 - b3) * a4) +
        b1 * b2 * b3 * (a4 - b4) := by ring
  rw [e]
  have n234 : ‖a2 * a3 * a4‖ ≤ R ^ 3 := by
    rw [norm_mul, norm_mul]; exact (by gcongr : ‖a2‖ * ‖a3‖ * ‖a4‖ ≤ R * R * R).trans (by ring_nf; rfl)
  have n34 : ‖a3 * a4‖ ≤ R ^ 2 := by rw [norm_mul]; exact (by gcongr : ‖a3‖ * ‖a4‖ ≤ R * R).trans (by ring_nf; rfl)
  have n12 : ‖b1 * b2‖ ≤ R ^ 2 := by rw [norm_mul]; exact (by gcongr : ‖b1‖ * ‖b2‖ ≤ R * R).trans (by ring_nf; rfl)
  have n123 : ‖b1 * b2 * b3‖ ≤ R ^ 3 := by
    rw [norm_mul, norm_mul]; exact (by gcongr : ‖b1‖ * ‖b2‖ * ‖b3‖ ≤ R * R * R).trans (by ring_nf; rfl)
  have t1 : ‖(a1 - b1) * (a2 * a3 * a4)‖ ≤ ‖a1 - b1‖ * R ^ 3 := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left n234 (norm_nonneg _)
  have t2 : ‖b1 * ((a2 - b2) * (a3 * a4))‖ ≤ R * (‖a2 - b2‖ * R ^ 2) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul hb1 (mul_le_mul_of_nonneg_left n34 (norm_nonneg _)) (by positivity) hR
  have t3 : ‖b1 * b2 * ((a3 - b3) * a4)‖ ≤ R ^ 2 * (‖a3 - b3‖ * R) := by
    rw [norm_mul (b1 * b2), norm_mul (a3 - b3)]
    exact mul_le_mul n12 (mul_le_mul_of_nonneg_left ha4 (norm_nonneg _)) (by positivity) (by positivity)
  have t4 : ‖b1 * b2 * b3 * (a4 - b4)‖ ≤ R ^ 3 * ‖a4 - b4‖ := by
    rw [norm_mul (b1 * b2 * b3)]; exact mul_le_mul_of_nonneg_right n123 (norm_nonneg _)
  calc _ ≤ ‖(a1 - b1) * (a2 * a3 * a4)‖ + ‖b1 * ((a2 - b2) * (a3 * a4))‖ + ‖b1 * b2 * ((a3 - b3) * a4)‖ +
        ‖b1 * b2 * b3 * (a4 - b4)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖a1 - b1‖ * R ^ 3 + R * (‖a2 - b2‖ * R ^ 2) + R ^ 2 * (‖a3 - b3‖ * R) + R ^ 3 * ‖a4 - b4‖ := by
        gcongr
    _ = R ^ 3 * (‖a1 - b1‖ + ‖a2 - b2‖ + ‖a3 - b3‖ + ‖a4 - b4‖) := by ring


/-- **The combined endpoint comparison.**  With `Z = 1 - iζ - ζ²/2`, `A = 1 + βτ²`:
`‖(A + r_g)(1 + r_Q)(Z + s₂)(1 + r_w) - (1 - τ² + ρ)(Z + (β+1)τ²)‖ ≤
  64 (e_g + e_Q + ζ³ + e_w) + (|β|+1)(2ζτ² + τ⁴) + 3τ³ (3 + |β|)`. -/
lemma mac_alg {τ ζ β eg eQ ew : ℝ} {rg rQ s2 rw ρ : ℂ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hβ : |β| * τ ^ 2 ≤ 1 / 2) (hrg : ‖rg‖ ≤ eg) (hrQ : ‖rQ‖ ≤ eQ) (hs2 : ‖s2‖ ≤ ζ ^ 3) (hrw : ‖rw‖ ≤ ew)
    (_heg : eg ≤ 1) (heQ : eQ ≤ 1) (hew : ew ≤ 1) (hρ : ‖ρ‖ ≤ 3 * τ ^ 3) :
    ‖((1 + ((β * τ ^ 2 : ℝ) : ℂ) + rg) * (1 + rQ) *
          ((1 - Complex.I * (ζ : ℂ) - ((ζ ^ 2 / 2 : ℝ) : ℂ)) + s2) * (1 + rw)) -
        ((1 - ((τ ^ 2 : ℝ) : ℂ) + ρ) *
          ((1 - Complex.I * (ζ : ℂ) - ((ζ ^ 2 / 2 : ℝ) : ℂ)) + (((β + 1) * τ ^ 2 : ℝ) : ℂ)))‖ ≤
      64 * (eg + eQ + ζ ^ 3 + ew) + (|β| + 1) * (2 * ζ * τ ^ 2 + τ ^ 4) + 3 * τ ^ 3 * (3 + |β|) := by
  set Z : ℂ := 1 - Complex.I * (ζ : ℂ) - ((ζ ^ 2 / 2 : ℝ) : ℂ) with hZ
  set A : ℂ := 1 + ((β * τ ^ 2 : ℝ) : ℂ) with hA
  have hZn : ‖Z‖ ≤ 5 / 2 := by
    have h1 : ‖Z‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (ζ : ℂ)‖ + ‖((ζ ^ 2 / 2 : ℝ) : ℂ)‖ := by
      refine (norm_sub_le _ _).trans ?_
      gcongr
      exact norm_sub_le _ _
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hζ0,
      Real.norm_of_nonneg (by positivity), norm_one] at h1
    nlinarith only [h1, hζ0, hζ1]
  have hAn : ‖A‖ ≤ 3 / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg τ)]
    linarith only [hβ]
  have hZ1 : ‖Z - 1‖ ≤ 3 / 2 * ζ := by
    have e : Z - 1 = -(Complex.I * (ζ : ℂ)) - ((ζ ^ 2 / 2 : ℝ) : ℂ) := by rw [hZ]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hζ0,
      Real.norm_of_nonneg (by positivity), one_mul]
    nlinarith only [hζ0, hζ1]
  -- the product comparison
  have hprod := norm_mul4_sub_le (a1 := A + rg) (a2 := 1 + rQ) (a3 := Z + s2) (a4 := 1 + rw)
    (b1 := A) (b2 := 1) (b3 := Z) (b4 := 1) (R := 4) (by norm_num)
    (by refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith only [hrQ, heQ])
    (by refine (norm_add_le _ _).trans ?_; have : ζ ^ 3 ≤ 1 := pow_le_one₀ hζ0 hζ1
        linarith only [hs2, hZn, this])
    (by rw [norm_one]; norm_num) (by linarith only [hZn])
    (by linarith only [hAn]) (by refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith only [hrw, hew])
  have d1 : ‖(A + rg) - A‖ = ‖rg‖ := by rw [add_sub_cancel_left]
  have d2 : ‖(1 + rQ) - 1‖ = ‖rQ‖ := by rw [add_sub_cancel_left]
  have d3 : ‖(Z + s2) - Z‖ = ‖s2‖ := by rw [add_sub_cancel_left]
  have d4 : ‖(1 + rw) - 1‖ = ‖rw‖ := by rw [add_sub_cancel_left]
  rw [d1, d2, d3, d4] at hprod
  have hU : ‖(A + rg) * (1 + rQ) * (Z + s2) * (1 + rw) - A * 1 * Z * 1‖ ≤ 64 * (eg + eQ + ζ ^ 3 + ew) := by
    refine hprod.trans ?_
    have : (4 : ℝ) ^ 3 = 64 := by norm_num
    rw [this]
    gcongr
  -- `A Z - (1 - τ²) Pol`
  have hB : ‖A * 1 * Z * 1 - (1 - ((τ ^ 2 : ℝ) : ℂ)) * (Z + (((β + 1) * τ ^ 2 : ℝ) : ℂ))‖ ≤
      (|β| + 1) * (2 * ζ * τ ^ 2 + τ ^ 4) := by
    have e : A * 1 * Z * 1 - (1 - ((τ ^ 2 : ℝ) : ℂ)) * (Z + (((β + 1) * τ ^ 2 : ℝ) : ℂ)) =
        (((β + 1) * τ ^ 2 : ℝ) : ℂ) * (Z - 1) + (((β + 1) * τ ^ 4 : ℝ) : ℂ) := by
      rw [hA]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg τ), abs_of_nonneg (by positivity : (0 : ℝ) ≤ τ ^ 4)]
    have hb1 : |β + 1| ≤ |β| + 1 := by
      calc |β + 1| ≤ |β| + |1| := abs_add_le _ _
        _ = |β| + 1 := by rw [abs_one]
    have hb0 : 0 ≤ |β + 1| := abs_nonneg _
    have e1 : |β + 1| * τ ^ 2 * ‖Z - 1‖ ≤ (|β| + 1) * (2 * ζ * τ ^ 2) := by
      calc |β + 1| * τ ^ 2 * ‖Z - 1‖ ≤ |β + 1| * τ ^ 2 * (3 / 2 * ζ) :=
            mul_le_mul_of_nonneg_left hZ1 (by positivity)
        _ = |β + 1| * (3 / 2 * ζ * τ ^ 2) := by ring
        _ ≤ (|β| + 1) * (2 * ζ * τ ^ 2) := by
            have : 3 / 2 * ζ * τ ^ 2 ≤ 2 * ζ * τ ^ 2 := by nlinarith only [mul_nonneg hζ0 (sq_nonneg τ)]
            exact mul_le_mul hb1 this (by positivity) (by positivity)
    have e2 : |β + 1| * τ ^ 4 ≤ (|β| + 1) * τ ^ 4 := mul_le_mul_of_nonneg_right hb1 (by positivity)
    nlinarith only [e1, e2]
  -- the remainder `ρ · Pol`
  have hC : ‖ρ * (Z + (((β + 1) * τ ^ 2 : ℝ) : ℂ))‖ ≤ 3 * τ ^ 3 * (3 + |β|) := by
    rw [norm_mul]
    have hP : ‖Z + (((β + 1) * τ ^ 2 : ℝ) : ℂ)‖ ≤ 3 + |β| := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg τ)]
      have hb1 : |β + 1| ≤ |β| + 1 := by
        calc |β + 1| ≤ |β| + |1| := abs_add_le _ _
          _ = |β| + 1 := by rw [abs_one]
      have : τ ^ 2 ≤ 1 / 4 := by nlinarith only [hτ0, hτ]
      nlinarith only [hZn, hb1, this, abs_nonneg β, abs_nonneg (β + 1)]
    exact mul_le_mul hρ hP (norm_nonneg _) (by positivity)
  have e : ((A + rg) * (1 + rQ) * (Z + s2) * (1 + rw)) - ((1 - ((τ ^ 2 : ℝ) : ℂ) + ρ) * (Z + (((β + 1) * τ ^ 2 : ℝ) : ℂ))) =
      ((A + rg) * (1 + rQ) * (Z + s2) * (1 + rw) - A * 1 * Z * 1) +
        (A * 1 * Z * 1 - (1 - ((τ ^ 2 : ℝ) : ℂ)) * (Z + (((β + 1) * τ ^ 2 : ℝ) : ℂ))) -
        ρ * (Z + (((β + 1) * τ ^ 2 : ℝ) : ℂ)) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h3 := norm_add_le ((A + rg) * (1 + rQ) * (Z + s2) * (1 + rw) - A * 1 * Z * 1)
    (A * 1 * Z * 1 - (1 - ((τ ^ 2 : ℝ) : ℂ)) * (Z + (((β + 1) * τ ^ 2 : ℝ) : ℂ)))
  linarith only [h3, hU, hB, hC]

/-- info: 'FormalResearch.SignUncertainty.mac_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mac_alg

end FormalResearch.SignUncertainty
