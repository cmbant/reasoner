/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarAmp
public import FormalResearch.CohnElkies.FresnelBranch

/-!
# Far band `fct:warp-asymp` (4): the model cusp amplitude and its exact Fourier transform

`farModelAmp τ = (π²/12) τ^{-1/2} (2 e^{-τ} - e^{-2τ})` is a model for the edge amplitude
`a(τ) = (π²/12) τ^{-1/2} (1 + O(τ²))`: `2 e^{-τ} - e^{-2τ} = 1 - (1 - e^{-τ})²` agrees with `1` to second order.
Its half-line Fourier transform is exact (two complex-rate Gamma integrals at `1/2`,
`CohnElkies.integral_rpow_neg_half_exp`):

`∫₀^∞ farModelAmp(τ) e^{iyτ} dτ = (π²/12) (2 √(π/(1 - iy)) - √(π/(2 - iy)))`,

which equals `(π²/12) e^{iπ/4} √(π/y)` up to `O(y^{-3/2})` (`farModel_integral_close`).  It lies in the shoulder amplitude class
(`farModel_symbol`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- The model cusp amplitude `(π²/12) τ^{-1/2} (2 e^{-τ} - e^{-2τ})`. -/
noncomputable def farModelAmp (τ : ℝ) : ℂ :=
  (((π ^ 2 / 12) * τ ^ (-(1 / 2 : ℝ)) * (2 * Real.exp (-τ) - Real.exp (-(2 * τ))) : ℝ) : ℂ)

/-- `|(2 e^{-τ} - e^{-2τ}) - 1| = (1 - e^{-τ})² ≤ τ²`. -/
lemma farModel_two_exp_sub_one_le {τ : ℝ} (hτ : 0 ≤ τ) :
    |(2 * Real.exp (-τ) - Real.exp (-(2 * τ))) - 1| ≤ τ ^ 2 := by
  have h2 : Real.exp (-(2 * τ)) = Real.exp (-τ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have he0 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he1 : 1 - τ ≤ Real.exp (-τ) := by linarith [Real.add_one_le_exp (-τ)]
  have hepos : 0 < Real.exp (-τ) := Real.exp_pos _
  have hsq : (2 * Real.exp (-τ) - Real.exp (-(2 * τ))) - 1 = -(1 - Real.exp (-τ)) ^ 2 := by
    rw [h2]; ring
  rw [hsq, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have h3 : 1 - Real.exp (-τ) ≤ τ := by linarith
  have h4 : 0 ≤ 1 - Real.exp (-τ) := by linarith
  nlinarith only [h3, h4]

/-- `‖farModelAmp τ - (π²/12) τ^{-1/2}‖ ≤ (π²/12) τ^{-1/2} τ²`. -/
lemma farModel_sub_cusp_le {τ : ℝ} (hτ : 0 < τ) :
    ‖farModelAmp τ - (((π ^ 2 / 12) * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤ (π ^ 2 / 12) * τ ^ (-(1 / 2 : ℝ)) * τ ^ 2 := by
  unfold farModelAmp
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h1 : (π ^ 2 / 12) * τ ^ (-(1 / 2 : ℝ)) * (2 * Real.exp (-τ) - Real.exp (-(2 * τ))) -
      (π ^ 2 / 12) * τ ^ (-(1 / 2 : ℝ)) =
      (π ^ 2 / 12) * τ ^ (-(1 / 2 : ℝ)) * ((2 * Real.exp (-τ) - Real.exp (-(2 * τ))) - 1) := by ring
  rw [h1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (π ^ 2 / 12) * τ ^ (-(1 / 2 : ℝ)))]
  exact mul_le_mul_of_nonneg_left (farModel_two_exp_sub_one_le hτ.le) (by positivity)

/-! ### Symbol bounds -/

lemma farModel_rpow_deriv_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → |iteratedDeriv k (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) τ| ≤
      C * τ ^ (-(1 / 2 : ℝ)) * edgeW τ ^ (-(k : ℤ)) := by
  refine ⟨(k.factorial : ℝ), by positivity, fun τ hτ => ?_⟩
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, abs_mul]
  have hprod : |(descPochhammer ℝ k).eval (-(1 / 2 : ℝ))| ≤ (k.factorial : ℝ) := by
    clear hτ
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_natCast, abs_mul, Nat.factorial_succ]
      have h : |(-(1 / 2 : ℝ)) - k| ≤ k + 1 := by
        rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      push_cast
      calc _ ≤ (k.factorial : ℝ) * (k + 1) := mul_le_mul ih h (abs_nonneg _) (by positivity)
        _ = _ := by ring
  have hpow : |τ ^ (-(1 / 2 : ℝ) - (k : ℝ))| ≤ τ ^ (-(1 / 2 : ℝ)) * edgeW τ ^ (-(k : ℤ)) := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hτ _), Real.rpow_sub hτ, Real.rpow_natCast, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ.le _)
    rw [zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos (edgeW_pos hτ.ne') k) (pow_le_pow_left₀ (edgeW_pos hτ.ne').le
      ((edgeW_le_abs τ).trans (le_of_eq (abs_of_pos hτ))) k)
  calc |(descPochhammer ℝ k).eval (-(1 / 2 : ℝ))| * |τ ^ (-(1 / 2 : ℝ) - (k : ℝ))|
      ≤ (k.factorial : ℝ) * (τ ^ (-(1 / 2 : ℝ)) * edgeW τ ^ (-(k : ℤ))) :=
        mul_le_mul hprod hpow (abs_nonneg _) (by positivity)
    _ = (k.factorial : ℝ) * τ ^ (-(1 / 2 : ℝ)) * edgeW τ ^ (-(k : ℤ)) := by ring

/-- `e^{-τ} ≤ 2 (1 + τ)^{-2}` for `τ ≥ 0`. -/
lemma farModel_exp_neg_le {τ : ℝ} (hτ : 0 ≤ τ) : Real.exp (-τ) ≤ 2 * (1 + τ) ^ (-2 : ℤ) := by
  have h1 : 1 + τ + τ ^ 2 / 2 ≤ Real.exp τ := Real.quadratic_le_exp_of_nonneg hτ
  have h2 : (1 + τ) ^ 2 ≤ 2 * Real.exp τ := by nlinarith only [h1, sq_nonneg τ]
  have hp1 : 0 < (1 + τ) ^ 2 := by positivity
  have hpos : 0 < Real.exp τ := Real.exp_pos τ
  rw [zpow_neg, show (1 + τ) ^ (2 : ℤ) = (1 + τ) ^ 2 by norm_cast, Real.exp_neg]
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hpos hp1]
  linarith

lemma farModel_exp_deriv_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ →
      |iteratedDeriv k (fun t : ℝ => (π ^ 2 / 12) * (2 * Real.exp (-t) - Real.exp (-(2 * t)))) τ| ≤
        C * (1 + τ) ^ (-2 : ℤ) * edgeW τ ^ (-(k : ℤ)) := by
  refine ⟨(π ^ 2 / 12) * (2 + 2 ^ k) * 2, by positivity, fun τ hτ => ?_⟩
  have hc1 : ContDiffAt ℝ k (fun t : ℝ => 2 * Real.exp (-t)) τ :=
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).contDiffAt
  have hc2 : ContDiffAt ℝ k (fun t : ℝ => Real.exp (-(2 * t))) τ :=
    (Real.contDiff_exp.comp (contDiff_neg.comp (contDiff_const.mul contDiff_id))).contDiffAt
  have e1 : iteratedDeriv k (fun t : ℝ => Real.exp (-t)) = fun t => (-1) ^ k * Real.exp (-t) := by
    have := iteratedDeriv_exp_const_mul k (-1 : ℝ)
    simpa using this
  have e2 : iteratedDeriv k (fun t : ℝ => Real.exp (-(2 * t))) = fun t => (-2) ^ k * Real.exp (-(2 * t)) := by
    have := iteratedDeriv_exp_const_mul k (-2 : ℝ)
    simpa [neg_mul] using this
  have hsum : iteratedDeriv k (fun t : ℝ => (π ^ 2 / 12) * (2 * Real.exp (-t) - Real.exp (-(2 * t)))) τ =
      (π ^ 2 / 12) * (2 * ((-1) ^ k * Real.exp (-τ)) - (-2) ^ k * Real.exp (-(2 * τ))) := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hc1 hc2, iteratedDeriv_const_mul_field, e1, e2]
  rw [hsum]
  have hE1 : Real.exp (-τ) ≤ 2 * (1 + τ) ^ (-2 : ℤ) := farModel_exp_neg_le hτ.le
  have hE2 : Real.exp (-(2 * τ)) ≤ Real.exp (-τ) := Real.exp_le_exp.mpr (by linarith)
  have hw1 : 1 ≤ edgeW τ ^ (-(k : ℤ)) := one_le_edgeW_inv hτ.ne' k
  have hpos : 0 < (1 + τ) ^ (-2 : ℤ) := zpow_pos (by linarith) _
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have habs : |2 * ((-1 : ℝ) ^ k * Real.exp (-τ)) - (-2) ^ k * Real.exp (-(2 * τ))| ≤ (2 + 2 ^ k) * Real.exp (-τ) := by
    have a1 : |2 * ((-1 : ℝ) ^ k * Real.exp (-τ))| = 2 * Real.exp (-τ) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _), abs_two]
    have a2 : |(-2 : ℝ) ^ k * Real.exp (-(2 * τ))| = 2 ^ k * Real.exp (-(2 * τ)) := by
      rw [abs_mul, abs_pow, abs_neg, abs_two, abs_of_pos (Real.exp_pos _)]
    calc |2 * ((-1 : ℝ) ^ k * Real.exp (-τ)) - (-2) ^ k * Real.exp (-(2 * τ))|
        ≤ |2 * ((-1 : ℝ) ^ k * Real.exp (-τ))| + |(-2 : ℝ) ^ k * Real.exp (-(2 * τ))| := abs_sub _ _
      _ = 2 * Real.exp (-τ) + 2 ^ k * Real.exp (-(2 * τ)) := by rw [a1, a2]
      _ ≤ (2 + 2 ^ k) * Real.exp (-τ) := by nlinarith only [hE2, h2k]
  rw [abs_mul, abs_of_pos (by positivity : 0 < π ^ 2 / 12)]
  calc π ^ 2 / 12 * |2 * ((-1 : ℝ) ^ k * Real.exp (-τ)) - (-2) ^ k * Real.exp (-(2 * τ))|
      ≤ π ^ 2 / 12 * ((2 + 2 ^ k) * Real.exp (-τ)) := mul_le_mul_of_nonneg_left habs (by positivity)
    _ ≤ π ^ 2 / 12 * ((2 + 2 ^ k) * (2 * (1 + τ) ^ (-2 : ℤ))) := by gcongr
    _ = π ^ 2 / 12 * (2 + 2 ^ k) * 2 * (1 + τ) ^ (-2 : ℤ) * 1 := by ring
    _ ≤ π ^ 2 / 12 * (2 + 2 ^ k) * 2 * (1 + τ) ^ (-2 : ℤ) * edgeW τ ^ (-(k : ℤ)) :=
        mul_le_mul_of_nonneg_left hw1 (by positivity)

/-- `farModelAmp` is a shoulder amplitude: `C^n` on `(0, ∞)` with
`‖∂^k a‖ ≤ A · edgeW^{-k} · τ^{-1/2} (1 + τ)^{-2}`. -/
theorem farModel_symbol (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ContDiffOn ℝ (n : ℕ) farModelAmp (Ioi 0) ∧
      ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
        ‖iteratedDeriv k farModelAmp τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by
  choose Cf hCf0 hCf using farModel_rpow_deriv_bound
  choose Cg hCg0 hCg using farModel_exp_deriv_bound
  have hS : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hS0 : ∀ τ ∈ Ioi (0 : ℝ), τ ≠ 0 := fun τ hτ => (mem_Ioi.mp hτ).ne'
  let f : ℝ → ℂ := fun t => ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let g : ℝ → ℂ := fun t => (((π ^ 2 / 12) * (2 * Real.exp (-t) - Real.exp (-(2 * t))) : ℝ) : ℂ)
  have hfr : ContDiffOn ℝ ∞ (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioi 0) := fun t ht =>
    (Real.contDiffAt_rpow_const_of_ne (n := ∞) (p := -(1 / 2 : ℝ)) (ne_of_gt (mem_Ioi.mp ht))).contDiffWithinAt
  have hgr : ContDiff ℝ ∞ (fun t : ℝ => (π ^ 2 / 12) * (2 * Real.exp (-t) - Real.exp (-(2 * t)))) :=
    contDiff_const.mul ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).sub
      (Real.contDiff_exp.comp (contDiff_neg.comp (contDiff_const.mul contDiff_id))))
  have hf_cd : ContDiffOn ℝ (n : ℕ) f (Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hfr).of_le (by exact_mod_cast le_top)
  have hg_cd : ContDiffOn ℝ (n : ℕ) g (Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hgr.contDiffOn).of_le (by exact_mod_cast le_top)
  have hf_bd : ∀ k ≤ n, ∀ τ ∈ Ioi (0 : ℝ), ‖iteratedDeriv k f τ‖ ≤ Cf k * τ ^ (-(1 / 2 : ℝ)) * edgeW τ ^ (-(k : ℤ)) :=
    farAmp_ofReal_edge_bounds hS hfr (fun k _ τ hτ => hCf k τ hτ)
  have hg_bd : ∀ k ≤ n, ∀ τ ∈ Ioi (0 : ℝ), ‖iteratedDeriv k g τ‖ ≤ Cg k * (1 + τ) ^ (-2 : ℤ) * edgeW τ ^ (-(k : ℤ)) :=
    farAmp_ofReal_edge_bounds hS hgr.contDiffOn (fun k _ τ hτ => hCg k τ hτ)
  have hfg : farModelAmp = fun t => f t * g t := by
    ext t; unfold farModelAmp; dsimp only [f, g]; push_cast; ring
  have hmul := iteratedDeriv_mul_edgeW hS hS0 hf_cd hg_cd
    (wf := fun t => t ^ (-(1 / 2 : ℝ))) (wg := fun t => (1 + t) ^ (-2 : ℤ))
    (fun τ hτ => Real.rpow_nonneg (mem_Ioi.mp hτ).le _)
    (fun τ hτ => zpow_nonneg (by linarith [mem_Ioi.mp hτ]) _)
    (fun k _ => hCf0 k) (fun k _ => hCg0 k) hf_bd hg_bd
  let Kk : ℕ → ℝ := fun k => ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * Cf j * Cg (k - j)
  have hKk0 : ∀ k, 0 ≤ Kk k := fun k => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCf0 j)) (hCg0 _)
  refine ⟨∑ k ∈ range (n + 1), Kk k, Finset.sum_nonneg fun k _ => hKk0 k, ?_, ?_⟩
  · rw [hfg]; exact hf_cd.mul hg_cd
  · intro k hk τ hτ
    have hτ0 : 0 < τ := hτ
    rw [hfg]
    have hle : Kk k ≤ ∑ k ∈ range (n + 1), Kk k :=
      Finset.single_le_sum (fun j _ => hKk0 j) (Finset.mem_range.mpr (by omega))
    have hw : 0 ≤ τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) :=
      mul_nonneg (Real.rpow_nonneg hτ0.le _) (zpow_nonneg (by linarith) _)
    have hwk : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ0.ne').le _
    calc ‖iteratedDeriv k (fun t => f t * g t) τ‖
        ≤ Kk k * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ)) := hmul k hk τ hτ
      _ ≤ (∑ k ∈ range (n + 1), Kk k) * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hw) hwk
      _ = (∑ k ∈ range (n + 1), Kk k) * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by ring

/-- info: 'FormalResearch.SignUncertainty.farModel_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farModel_symbol

end FormalResearch.SignUncertainty
