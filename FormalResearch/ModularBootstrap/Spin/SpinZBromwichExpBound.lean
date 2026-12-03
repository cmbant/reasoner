module

public import Mathlib

/-!
# SPIN-Z: the sharp bound on `1 - e^{-2 pi N/z}` for `Re z > 0`

Paper II, `spinning_integer_multipliers.tex`, the `N`-step Bromwich identities `isl:eq-H8`, `isl:eq-H9` with the factor
`1 - e^{-2 pi N/z}` (`SpinZBromwichSeries`, `SpinZBromwichSubtract`).  For `Re b <= 0`, `|1 - e^b| <= |b|`
(`norm_one_sub_cexp_le_norm_of_re_nonpos`: the segment `s b`, `s in [0,1]`, stays in the closed left half-plane, where
`|e^{s b}| <= 1`).  Hence for `N : ℕ` and `Re z > 0`:
`|1 - e^{-2 pi N/z}| <= min(2, 2 pi N/|z|)` (`norm_one_sub_cexp_neg_le`); the bound `2` is `|e^b| <= 1`
(`norm_cexp_neg_two_pi_nat_div_le_one`).  No `N >= 1` is needed.
-/

@[expose] public section

open Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- For `Re b <= 0`, `|1 - e^b| <= |b|`. -/
lemma norm_one_sub_cexp_le_norm_of_re_nonpos {b : ℂ} (hb : b.re ≤ 0) :
    ‖1 - cexp b‖ ≤ ‖b‖ := by
  set f : ℝ → ℂ := fun s => cexp ((s : ℂ) * b) with hf
  set f' : ℝ → ℂ := fun s => cexp ((s : ℂ) * b) * b with hf'
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Set.Icc (0 : ℝ) 1) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * b) b s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const b
    exact (h1.cexp).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f' s‖ ≤ ‖b‖ := by
    intro s hs
    have hre : ((s : ℂ) * b).re ≤ 0 := by
      rw [Complex.re_ofReal_mul]
      nlinarith [hs.1]
    have hexp : ‖cexp ((s : ℂ) * b)‖ ≤ 1 := by
      rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hre
    simp only [hf', norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hexp
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (s := Set.Icc (0 : ℝ) 1) (x := 0) (y := 1) (C := ‖b‖) hderiv hbound (convex_Icc 0 1)
    (by simp) (by simp)
  simp only [hf, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.ofReal_one, one_mul,
    sub_zero, norm_one, mul_one] at key
  rw [norm_sub_rev]
  exact key

/-- For `Re z > 0` and `N : ℕ`, the real part of `-(2 pi N)/z` is `<= 0`. -/
lemma re_neg_two_pi_nat_div_nonpos {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    (-(2 * π * (N : ℂ)) / z).re ≤ 0 := by
  have h1z : 0 ≤ (1 / z).re := by
    rw [one_div, Complex.inv_re]; exact div_nonneg hz.le (Complex.normSq_nonneg _)
  have hb' : -(2 * π * (N : ℂ)) / z = ((-(2 * π * (N : ℝ)) : ℝ) : ℂ) * (1 / z) := by
    push_cast; ring
  rw [hb', Complex.re_ofReal_mul]
  have : 0 ≤ 2 * π * (N : ℝ) * (1 / z).re := mul_nonneg (by positivity) h1z
  nlinarith

/-- `|e^{-2 pi N/z}| <= 1` for `Re z > 0` and `N : ℕ`. -/
lemma norm_cexp_neg_two_pi_nat_div_le_one {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    ‖cexp (-(2 * π * (N : ℂ)) / z)‖ ≤ 1 := by
  rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (re_neg_two_pi_nat_div_nonpos hz N)

/-- **`N`-step Bromwich factor bound.**  For `Re z > 0` and `N : ℕ`,
`|1 - e^{-2 pi N/z}| <= min(2, 2 pi N/|z|)`. -/
lemma norm_one_sub_cexp_neg_le {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    ‖1 - cexp (-(2 * π * (N : ℂ)) / z)‖ ≤ min 2 (2 * π * (N : ℝ) / ‖z‖) := by
  have hre := re_neg_two_pi_nat_div_nonpos hz N
  have hb' : -(2 * π * (N : ℂ)) / z = ((-(2 * π * (N : ℝ)) : ℝ) : ℂ) * (1 / z) := by
    push_cast; ring
  have hnb : ‖-(2 * π * (N : ℂ)) / z‖ = 2 * π * (N : ℝ) / ‖z‖ := by
    rw [hb', norm_mul, Complex.norm_real, norm_div, norm_one, Real.norm_eq_abs,
      abs_of_nonpos (by nlinarith [Real.pi_pos, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) ]
    · ring
  refine le_min ?_ ?_
  · calc ‖1 - cexp (-(2 * π * (N : ℂ)) / z)‖
        ≤ ‖(1 : ℂ)‖ + ‖cexp (-(2 * π * (N : ℂ)) / z)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one]; linarith [norm_cexp_neg_two_pi_nat_div_le_one hz N]
  · rw [← hnb]; exact norm_one_sub_cexp_le_norm_of_re_nonpos hre

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_one_sub_cexp_neg_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_one_sub_cexp_neg_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
