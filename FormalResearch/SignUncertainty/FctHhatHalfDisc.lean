/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatAmpReg
public import FormalResearch.SignUncertainty.FctHhatPhiBand
public import FormalResearch.SignUncertainty.FctHhatEven
public import FormalResearch.SignUncertainty.FctHhatBinetLin
public import FormalResearch.SignUncertainty.FctHhatDQuad

/-!
# Half-disc extension of the combined amplitude `A` (`fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`")

`fctHhatHalfDisc_ce`: for the CE datum there are `r₀ > 0`, `C_A`, `c₁` such that for `c ≥ c₁` the amplitude `A = hhatAmpCE h c` extends to
`A_ext(z) = e^{B_c(iz)} D(iz) Φ̂_c(1 - iz) · cosh⁻²(πz/2) F(z)^{1/2}`, continuous on `{‖z‖ ≤ r₀, Im z ≤ 0}`, holomorphic on `{‖z‖ < r₀, Im z < 0}`, equal to
`A` on `[-r₀, r₀]`, with `‖A_ext(z) - 1‖ ≤ C_A (c^{-2/3}‖z‖ + ‖z‖²)`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.Asymptotics FormalResearch.SignUncertainty.CtOuter

/-- Telescoping bound for a product of four factors close to one. -/
lemma norm_prod4_sub_one_le {X1 X2 X3 X4 : ℂ} {d1 d2 d3 d4 K2 K3 K4 : ℝ}
    (h1 : ‖X1 - 1‖ ≤ d1) (h2 : ‖X2 - 1‖ ≤ d2) (h3 : ‖X3 - 1‖ ≤ d3) (h4 : ‖X4 - 1‖ ≤ d4)
    (k2 : ‖X2‖ ≤ K2) (k3 : ‖X3‖ ≤ K3) (k4 : ‖X4‖ ≤ K4) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) :
    ‖X1 * X2 * X3 * X4 - 1‖ ≤ K2 * K3 * K4 * d1 + K3 * K4 * d2 + K4 * d3 + d4 := by
  have e : X1 * X2 * X3 * X4 - 1 = (X1 - 1) * X2 * X3 * X4 + (X2 - 1) * X3 * X4 + (X3 - 1) * X4 + (X4 - 1) := by ring
  have hd1 : 0 ≤ d1 := (norm_nonneg _).trans h1
  have hd2 : 0 ≤ d2 := (norm_nonneg _).trans h2
  have hd3 : 0 ≤ d3 := (norm_nonneg _).trans h3
  have a1 : ‖(X1 - 1) * X2 * X3 * X4‖ ≤ d1 * K2 * K3 * K4 := by
    simp only [norm_mul]
    gcongr
  have a2 : ‖(X2 - 1) * X3 * X4‖ ≤ d2 * K3 * K4 := by
    simp only [norm_mul]
    gcongr
  have a3 : ‖(X3 - 1) * X4‖ ≤ d3 * K4 := by
    simp only [norm_mul]
    gcongr
  rw [e]
  have n1 := norm_add_le ((X1 - 1) * X2 * X3 * X4 + (X2 - 1) * X3 * X4 + (X3 - 1) * X4) (X4 - 1)
  have n2 := norm_add_le ((X1 - 1) * X2 * X3 * X4 + (X2 - 1) * X3 * X4) ((X3 - 1) * X4)
  have n3 := norm_add_le ((X1 - 1) * X2 * X3 * X4) ((X2 - 1) * X3 * X4)
  nlinarith

lemma re_I_mul' (z : ℂ) : (Complex.I * z).re = -z.im := by simp
lemma re_mul_I' (z : ℂ) : (z * Complex.I).re = -z.im := by simp
lemma re_one_sub_mul_I' (z : ℂ) : (1 - z * Complex.I).re = 1 + z.im := by simp

lemma norm_le_sub_one_add {a : ℂ} : ‖a‖ ≤ ‖a - 1‖ + 1 := by
  have := norm_le_insert' a 1
  rw [norm_one] at this; linarith

/-- **Half-disc extension of the amplitude `A` of `ĥ_c` (CE datum)** (`fct:ce-band`, Airy window).  Proved. -/
theorem fctHhatHalfDisc_ce {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ r₀ C_A c₁ : ℝ, 0 < r₀ ∧ 0 ≤ C_A ∧ ∀ c : ℝ, c₁ ≤ c → ∃ A_ext : ℂ → ℂ,
      ContinuousOn A_ext {z : ℂ | ‖z‖ ≤ r₀ ∧ z.im ≤ 0} ∧
      DifferentiableOn ℂ A_ext {z : ℂ | ‖z‖ < r₀ ∧ z.im < 0} ∧
      (∀ τ : ℝ, |τ| ≤ r₀ → A_ext (τ : ℂ) = hhatAmpCE h c τ) ∧
      (∀ z : ℂ, ‖z‖ ≤ r₀ → z.im ≤ 0 → ‖A_ext z - 1‖ ≤ C_A * (c ^ (-(2 / 3 : ℝ)) * ‖z‖ + ‖z‖ ^ 2)) := by
  have hD := fctDescent_uncondK .ce hK4 h
  obtain ⟨MΦ, cΦ, hMΦ, hΦ⟩ := fctPhiHat_band_taylorK .ce hK4 hD
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨MD, cD, hDq⟩ := fctDcomp_quadK .ce hK4 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  obtain ⟨c0s, B, hSetup⟩ := fctSplitting_setupK .ce hK4 hD
  obtain ⟨re, Me, hre0, hre8, hMe, ⟨r', hr', hEd⟩, hEreal, hEq⟩ := hhatEvenExt_data
  set MD' : ℝ := |MD| with hMD'
  set X2 : ℝ := 1 + MD' with hX2e
  set X3 : ℝ := 1 + MΦ with hX3e
  set X4 : ℝ := 1 + Me with hX4e
  have hMD'0 : 0 ≤ MD' := abs_nonneg _
  set C_A : ℝ := X2 * X3 * X4 * (Real.exp (1 / 12) / 3) + X3 * X4 * MD' + X4 * MΦ + Me with hCA
  refine ⟨re, C_A, max (max cΦ cD) (max c0s 1), hre0, by positivity, fun c hc => ?_⟩
  have hcΦ : cΦ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcD : cD ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc0s : c0s ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  obtain ⟨hΦd, -, -, hΦq, -⟩ := hΦ (-1) c hε hcΦ
  obtain ⟨-, hDhol, hDcont, -, -, -⟩ := hSetup (-1) c hε hc0s
  have hDq' := hDq (-1) c hε hcD
  set Df : ℂ → ℂ := fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c) with hDf
  set Φ : ℂ → ℂ := fctPhiHatK .ce h (-1) c with hΦdef
  refine ⟨fun z => Complex.exp (binetDiff c (Complex.I * z)) * Df (z * Complex.I) * Φ (1 - z * Complex.I) * hhatEvenExt z,
    ?_, ?_, ?_, ?_⟩
  · -- continuity on the closed half disc
    have hbin : DifferentiableOn ℂ (binetDiff c) {z : ℂ | z.re < 1} := binetDiff_differentiableOn hc0
    have hS1 : ∀ z : ℂ, ‖z‖ ≤ re → z.im ≤ 0 → |z.im| ≤ re := fun z hz _ =>
      (Complex.abs_im_le_norm z).trans hz
    refine ((ContinuousOn.cexp (hbin.continuousOn.comp (continuousOn_const.mul continuousOn_id) ?_)).mul
      (hDcont.comp (continuousOn_id.mul continuousOn_const) ?_)).mul
      (hΦd.continuousOn.comp (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) ?_) |>.mul
      (hEd.continuousOn.mono ?_)
    · intro z hz; have h2 := abs_le.mp (hS1 z hz.1 hz.2)
      show (Complex.I * z).re < 1
      rw [re_I_mul']; linarith [h2.1, hre8]
    · intro z hz; have h2 := abs_le.mp (hS1 z hz.1 hz.2)
      show 0 ≤ (z * Complex.I).re ∧ (z * Complex.I).re ≤ 1
      rw [re_mul_I']; constructor <;> linarith [h2.1, h2.2, hz.2, hre8]
    · intro z hz; have h2 := abs_le.mp (hS1 z hz.1 hz.2)
      show 7 / 16 < (1 - z * Complex.I).re
      rw [re_one_sub_mul_I']; linarith [h2.1, h2.2, hre8]
    · intro z hz; rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz.1 hr'
  · -- holomorphy on the open half disc
    have hbin : DifferentiableOn ℂ (binetDiff c) {z : ℂ | z.re < 1} := binetDiff_differentiableOn hc0
    have hS1 : ∀ z : ℂ, ‖z‖ < re → |z.im| < re := fun z hz => (Complex.abs_im_le_norm z).trans_lt hz
    refine ((DifferentiableOn.cexp (hbin.comp (differentiableOn_const _ |>.mul differentiableOn_id) ?_)).mul
      (hDhol.comp (differentiableOn_id.mul (differentiableOn_const _)) ?_)).mul
      (hΦd.comp (differentiableOn_const _ |>.sub (differentiableOn_id.mul (differentiableOn_const _))) ?_) |>.mul
      (hEd.mono ?_)
    · intro z hz; have h2 := abs_lt.mp (hS1 z hz.1)
      show (Complex.I * z).re < 1
      rw [re_I_mul']; linarith [h2.1, hre8]
    · intro z hz; have h2 := abs_lt.mp (hS1 z hz.1)
      show 0 < (z * Complex.I).re ∧ (z * Complex.I).re < 1
      rw [re_mul_I']; constructor <;> linarith [h2.1, h2.2, hz.2, hre8]
    · intro z hz; have h2 := abs_lt.mp (hS1 z hz.1)
      show 7 / 16 < (1 - z * Complex.I).re
      rw [re_one_sub_mul_I']; linarith [h2.1, h2.2, hre8]
    · intro z hz; rw [mem_ball_zero_iff]; exact lt_trans hz.1 hr'
  · intro τ hτ
    have hτ' : |τ| < 1 / 4 := by linarith
    have hE := hEreal τ hτ
    unfold hhatAmpCE hhatAmp
    simp only []
    rw [hE]
    simp only [hDf, hΦdef, fctPhiHatK]
    rfl
  · intro z hz hzim
    have hz8 : ‖z‖ ≤ 1 / 8 := hz.trans hre8
    have hre_z : (Complex.I * z).re ≤ 1 / 2 := by
      simp; have := (abs_le.mp ((Complex.abs_im_le_norm z).trans hz8)); linarith [this.1]
    have hX1 := norm_exp_binetDiff_sub_one_le hc1 hre_z (by simpa using hz8.trans (by norm_num))
    rw [norm_mul, Complex.norm_I, one_mul] at hX1
    have hzI : z * Complex.I ∈ closedStrip := by
      have := (abs_le.mp ((Complex.abs_im_le_norm z).trans hz8))
      simp only [closedStrip, mem_setOf_eq, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, sub_zero]
      constructor <;> linarith [this.1, this.2]
    have hX2 := (hDq' (z * Complex.I) hzI).1
    rw [norm_mul, Complex.norm_I, mul_one] at hX2
    have hw : ‖-(z * Complex.I)‖ ≤ 1 / 4 := by rw [norm_neg, norm_mul, Complex.norm_I, mul_one]; linarith
    have hX3 := hΦq (-(z * Complex.I)) hw
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one] at hX3
    have hX3' : ‖Φ (1 - z * Complex.I) - 1‖ ≤ MΦ * ‖z‖ ^ 2 := by
      have e : (1 : ℂ) - z * Complex.I = 1 + -(z * Complex.I) := by ring
      rw [e]
      refine hX3.trans ?_
      have hci : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
      have h0 : 0 ≤ MΦ * ‖z‖ ^ 2 := by positivity
      calc MΦ * c⁻¹ * ‖z‖ ^ 2 = (MΦ * ‖z‖ ^ 2) * c⁻¹ := by ring
        _ ≤ (MΦ * ‖z‖ ^ 2) * 1 := mul_le_mul_of_nonneg_left hci h0
        _ = MΦ * ‖z‖ ^ 2 := mul_one _
    have hX4 := hEq z (by rw [mem_closedBall, dist_zero_right]; exact hz)
    have hn2 : ‖z‖ ^ 2 ≤ 1 / 64 := by nlinarith [norm_nonneg z]
    have hzn : 0 ≤ ‖z‖ := norm_nonneg z
    have hcc : c⁻¹ ≤ c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    -- norm bounds of the factors
    have kD : ‖Df (z * Complex.I)‖ ≤ X2 := by
      have := norm_sub_norm_le (Df (z * Complex.I)) 1
      have h1 : ‖Df (z * Complex.I)‖ ≤ ‖Df (z * Complex.I) - 1‖ + 1 := by
        exact norm_le_sub_one_add
      have : ‖Df (z * Complex.I) - 1‖ ≤ MD' * (1 / 64) := by
        refine hX2.trans ?_
        calc MD * ‖z‖ ^ 2 ≤ |MD| * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ MD' * (1 / 64) := by rw [hMD']; exact mul_le_mul_of_nonneg_left hn2 (abs_nonneg _)
      rw [hX2e]; linarith
    have kΦ : ‖Φ (1 - z * Complex.I)‖ ≤ X3 := by
      have h1 : ‖Φ (1 - z * Complex.I)‖ ≤ ‖Φ (1 - z * Complex.I) - 1‖ + 1 := by
        exact norm_le_sub_one_add
      have : ‖Φ (1 - z * Complex.I) - 1‖ ≤ MΦ * (1 / 64) :=
        hX3'.trans (mul_le_mul_of_nonneg_left hn2 hMΦ)
      rw [hX3e]; nlinarith [hMΦ]
    have kE : ‖hhatEvenExt z‖ ≤ X4 := by
      have h1 : ‖hhatEvenExt z‖ ≤ ‖hhatEvenExt z - 1‖ + 1 := by
        exact norm_le_sub_one_add
      have : ‖hhatEvenExt z - 1‖ ≤ Me * (1 / 64) :=
        hX4.trans (mul_le_mul_of_nonneg_left hn2 hMe)
      rw [hX4e]; nlinarith [hMe]
    have hX2n : 0 ≤ X2 := by rw [hX2e]; linarith
    have hX3n : 0 ≤ X3 := by rw [hX3e]; linarith
    have hX4n : 0 ≤ X4 := by rw [hX4e]; linarith
    have hz2 : 0 ≤ ‖z‖ ^ 2 := by positivity
    have hMD'q : MD * ‖z‖ ^ 2 ≤ MD' * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) hz2
    have b2 : ‖Df (z * Complex.I) - 1‖ ≤ MD' * ‖z‖ ^ 2 := hX2.trans hMD'q
    have key := norm_prod4_sub_one_le hX1 b2 hX3' hX4 kD kΦ kE hX2n hX3n hX4n
    refine key.trans ?_
    have hP : 0 ≤ X2 * X3 * X4 := by positivity
    have e1 : X2 * X3 * X4 * (Real.exp (1 / 12) * (‖z‖ / (3 * c))) ≤
        X2 * X3 * X4 * (Real.exp (1 / 12) / 3) * (c ^ (-(2 / 3 : ℝ)) * ‖z‖) := by
      have : ‖z‖ / (3 * c) = (c⁻¹ * ‖z‖) / 3 := by field_simp
      rw [this]
      have h2 : c⁻¹ * ‖z‖ ≤ c ^ (-(2 / 3 : ℝ)) * ‖z‖ := mul_le_mul_of_nonneg_right hcc hzn
      have h3 : 0 ≤ X2 * X3 * X4 * (Real.exp (1 / 12) / 3) := by positivity
      calc X2 * X3 * X4 * (Real.exp (1 / 12) * (c⁻¹ * ‖z‖ / 3))
          = X2 * X3 * X4 * (Real.exp (1 / 12) / 3) * (c⁻¹ * ‖z‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 h3
    have hq : 0 ≤ (X3 * X4 * MD' + X4 * MΦ + Me) * (c ^ (-(2 / 3 : ℝ)) * ‖z‖) := by positivity
    have hq2 : 0 ≤ X2 * X3 * X4 * (Real.exp (1 / 12) / 3) * ‖z‖ ^ 2 := by positivity
    rw [hCA]; linarith [e1, hq, hq2]

/-- info: 'FormalResearch.SignUncertainty.fctHhatHalfDisc_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctHhatHalfDisc_ce

end FormalResearch.SignUncertainty
