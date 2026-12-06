/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWinDefsK
public import FormalResearch.SignUncertainty.UctSeedAdmiss
public import FormalResearch.SignUncertainty.FctWarpAdmissCEEdge
public import FormalResearch.SignUncertainty.FctKernelCEBand

/-!
# Admissibility of the CE `g_1` seed `ctWg1K .ce` (`fct:Wce-g1`, `uct:admiss`)

`ctWg1K .ce ε c ζ = g̃_1(c_s c^{1/3} ζ) · R(ζ)` with `R(ζ) = ζ² H_CE(ζ) e^{-h(ζ)} (λ + 1 - ζ)^{-1/2}` (`ceR`), extended by continuity at the corner `ζ = 0`
(`ctWg1Corner`).  The germ `ζ² H_CE(ζ) = (sin(πζ/2)/(πζ/2))^{-2}` (`ceGerm`) is holomorphic on `|ζ| < 2` (`sincC` is the entire function `sin z / z`),
`g̃_1 = T_0 - T_1` on `Re ≥ 0` (`ctTg1_eq_seedT_sub_re`) inherits Hölder-`1/2` at `0`, boundedness and the edge envelope from the seed `T_δ`
(`seedT_holder`, `seedT_bound`, `env2_seedTi`), and the left-edge trace of `ceR` is the `Env2` product `Z_{-1}(iτ) ρ(τ) e^{-h(iτ)} (1-iτ)^{-2} (λ+1-iτ)^{-1/2}` (`ctZK_ce_imag`).

* `ctWg1K_ce_eq`: `ctWg1K .ce ε c = g̃_1(c_s c^{1/3} ·) ceR c` everywhere (including the corner).
* `ctWg1K_ce_stripM1`, `ctWg1K_ce_holder0`, `ctWg1K_ce_holder1`, `ctWg1K_ce_edge0`, `ctWg1K_ce_edge1`, `ctWg1K_ce_admissible`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-! ### `g̃_1` on the closed right half-plane -/

lemma ctTg1_eq_seedT_sub_re {w : ℂ} (hw : 0 ≤ w.re) : ctTg1 w = seedT 0 w - seedT 1 w := by
  rw [seedT_eq_text 0 hw, seedT_eq_text 1 hw]
  unfold seedText ctTg1
  rw [uctG1Ext_eq hw]
  simp

lemma ctTg1_differentiableOn : DifferentiableOn ℂ ctTg1 {w : ℂ | 0 < w.re} :=
  ((seedT_differentiableOn 0).sub (seedT_differentiableOn 1)).congr fun _ hw => ctTg1_eq_seedT_sub_re hw.le

lemma ctTg1_continuousOn : ContinuousOn ctTg1 {w : ℂ | 0 ≤ w.re} :=
  ((seedT_continuousOn 0).sub (seedT_continuousOn 1)).congr fun _ hw => ctTg1_eq_seedT_sub_re hw

lemma ctTg1_conj {w : ℂ} (hw : 0 ≤ w.re) : ctTg1 (starRingEnd ℂ w) = starRingEnd ℂ (ctTg1 w) := by
  have h : 0 ≤ (starRingEnd ℂ w).re := by simpa using hw
  rw [ctTg1_eq_seedT_sub_re h, ctTg1_eq_seedT_sub_re hw, seedT_conj, seedT_conj, map_sub]

lemma ctTg1_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, 0 ≤ w.re → ‖ctTg1 w‖ ≤ B := by
  obtain ⟨B0, h0⟩ := seedT_bound 0
  obtain ⟨B1, h1⟩ := seedT_bound 1
  refine ⟨|B0| + |B1|, by positivity, fun w hw => ?_⟩
  rw [ctTg1_eq_seedT_sub_re hw]
  exact (norm_sub_le _ _).trans (add_le_add ((h0 w hw).trans (le_abs_self _)) ((h1 w hw).trans (le_abs_self _)))

lemma ctTg1_holder : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 0 ≤ w.re → ‖ctTg1 w - ctTg1 0‖ ≤ C * ‖w‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C0, hC0, h0⟩ := seedT_holder (δ := 0) le_rfl zero_le_one
  obtain ⟨C1, hC1, h1⟩ := seedT_holder (δ := 1) zero_le_one le_rfl
  refine ⟨C0 + C1, by positivity, fun w hw => ?_⟩
  rw [ctTg1_eq_seedT_sub_re hw, ctTg1_eq_seedT_sub_re (by simp : 0 ≤ (0 : ℂ).re)]
  have : seedT 0 w - seedT 1 w - (seedT 0 0 - seedT 1 0) = (seedT 0 w - seedT 0 0) - (seedT 1 w - seedT 1 0) := by ring
  rw [this]
  calc _ ≤ ‖seedT 0 w - seedT 0 0‖ + ‖seedT 1 w - seedT 1 0‖ := norm_sub_le _ _
    _ ≤ C0 * ‖w‖ ^ (1 / 2 : ℝ) + C1 * ‖w‖ ^ (1 / 2 : ℝ) := add_le_add (h0 w hw) (h1 w hw)
    _ = _ := by ring

/-! ### The germ `ζ² H_CE(ζ)` at `ζ = 0` -/

/-- The entire function `z ↦ sin z / z` (value `1` at `0`). -/
noncomputable def sincC (z : ℂ) : ℂ := dslope Complex.sin 0 z

lemma sincC_differentiable : Differentiable ℂ sincC := fun z =>
  (((Complex.differentiableOn_dslope (f := Complex.sin) (c := 0) (s := Set.univ) Filter.univ_mem).mpr
    Complex.differentiable_sin.differentiableOn) z (Set.mem_univ z)).differentiableAt Filter.univ_mem

lemma sincC_zero : sincC 0 = 1 := by
  simp [sincC, dslope_same]

lemma sin_eq_mul_sincC (z : ℂ) : Complex.sin z = z * sincC z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [sincC, dslope_of_ne _ hz, slope_def_field, sub_zero, Complex.sin_zero]
    field_simp

lemma sincC_ne_zero {z : ℂ} (hz : ‖z‖ < π) : sincC z ≠ 0 := by
  by_cases h0 : z = 0
  · rw [h0, sincC_zero]; exact one_ne_zero
  · intro h
    have hs : Complex.sin z = 0 := by rw [sin_eq_mul_sincC, h, mul_zero]
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp hs
    have hn0 : n ≠ 0 := fun h' => h0 (by rw [hn, h']; simp)
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have : π ≤ ‖z‖ := by
      rw [hn, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      nlinarith [Real.pi_pos]
    linarith

/-- `ζ² H_CE(ζ) = (sin(πζ/2)/(πζ/2))^{-2}` as a function with value `1` at `0`. -/
noncomputable def ceGerm (ζ : ℂ) : ℂ := (sincC ((π : ℂ) * ζ / 2) ^ 2)⁻¹

lemma ceGerm_zero : ceGerm 0 = 1 := by simp [ceGerm, sincC_zero]

lemma ceGerm_differentiableOn : DifferentiableOn ℂ ceGerm (ball (0 : ℂ) 1) := by
  intro ζ hζ
  have hn : ‖(π : ℂ) * ζ / 2‖ < π := by
    have h1 : ‖ζ‖ < 1 := by simpa using hζ
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]
    nlinarith [Real.pi_pos]
  have hs := sincC_ne_zero hn
  have hd : DifferentiableAt ℂ (fun ζ : ℂ => sincC ((π : ℂ) * ζ / 2) ^ 2) ζ :=
    ((sincC_differentiable.comp (by fun_prop : Differentiable ℂ fun ζ : ℂ => (π : ℂ) * ζ / 2)).pow 2).differentiableAt
  exact (hd.inv (pow_ne_zero 2 hs)).differentiableWithinAt

lemma sq_mul_uctHCE_eq {ζ : ℂ} (h0 : ζ ≠ 0) : ζ ^ 2 * uctHCE ζ = ceGerm ζ := by
  unfold uctHCE ceGerm
  rw [sin_eq_mul_sincC]
  by_cases hS : sincC ((π : ℂ) * ζ / 2) = 0
  · simp [hS]
  · have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring

lemma ceGerm_conj (ζ : ℂ) : ceGerm (starRingEnd ℂ ζ) = starRingEnd ℂ (ceGerm ζ) := by
  by_cases h0 : ζ = 0
  · subst h0; simp [ceGerm_zero]
  · have h0' : starRingEnd ℂ ζ ≠ 0 := by simpa using h0
    rw [← sq_mul_uctHCE_eq h0, ← sq_mul_uctHCE_eq h0', uctHCE_conj]
    simp

lemma ceGerm_continuousOn : ContinuousOn ceGerm closedStrip := by
  intro ζ hζ
  by_cases h0 : ζ = 0
  · subst h0
    exact (ceGerm_differentiableOn.continuousOn.continuousAt (ball_mem_nhds (0 : ℂ) one_pos)).continuousWithinAt
  · have hs := ce_sin_half_ne_zero_strip hζ h0
    have hsin : ContinuousAt (fun ζ : ℂ => Complex.sin ((π : ℂ) * ζ / 2)) ζ := by fun_prop
    have hc : ContinuousAt (fun ζ : ℂ => ζ ^ 2 * uctHCE ζ) ζ := by
      unfold uctHCE
      exact (continuousAt_id.pow 2).mul
        (continuousAt_const.div (continuousAt_const.mul (hsin.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)))
    exact (hc.congr (Filter.eventually_of_mem (isOpen_ne.mem_nhds h0) fun z hz => sq_mul_uctHCE_eq hz)).continuousWithinAt

/-! ### The factor `ceR` and the representation of `ctWg1K .ce` -/

/-- `R(ζ) = ζ² H_CE(ζ) e^{-h(ζ)} (λ + 1 - ζ)^{-1/2}` with the germ at `0`. -/
noncomputable def ceR (c : ℝ) (ζ : ℂ) : ℂ :=
  ceGerm ζ * Complex.exp (-outerHbar ζ) * (((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (-(1 / 2 : ℂ))

lemma ctWg1K_ce_eq (ε c : ℝ) (ζ : ℂ) :
    ctWg1K .ce ε c ζ = ctTg1 ((seedScale c : ℂ) * ζ) * ceR c ζ := by
  by_cases h0 : ζ = 0
  · subst h0
    simp only [ctWg1K, ctWg1Corner, ite_true, ceR, ceGerm_zero, mul_zero, Complex.exp_neg, Complex.cpow_neg, one_mul]
    ring
  · rw [ctWg1K_ce_of_ne_zero ε c h0, sq_mul_uctHCE_eq h0]
    unfold ceR
    rw [Complex.exp_neg, Complex.cpow_neg]
    ring

lemma ceR_base_re {c : ℝ} (_hc : 0 < c) {ζ : ℂ} (h1 : ζ.re ≤ 1) : 1 / c ≤ ((((1 / c : ℝ) : ℂ) + 1 - ζ)).re := by
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
  linarith

lemma ceR_base_slit {c : ℝ} (hc : 0 < c) {ζ : ℂ} (h1 : ζ.re ≤ 1) : (((1 / c : ℝ) : ℂ) + 1 - ζ) ∈ Complex.slitPlane :=
  Or.inl (lt_of_lt_of_le (by positivity) (ceR_base_re hc h1))

lemma ceR_differentiableOn {c : ℝ} (hc : 0 < c) : DifferentiableOn ℂ (ceR c) {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 1} := by
  have hG : DifferentiableOn ℂ ceGerm {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 1} := by
    have h1 : DifferentiableOn ℂ (fun ζ : ℂ => ζ ^ 2 * uctHCE ζ) {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 1} :=
      (differentiableOn_pow 2).mul differentiableOn_uctHCE
    exact h1.congr fun ζ hζ => (sq_mul_uctHCE_eq (fun h => by have := congrArg Complex.re h; simp at this; linarith [hζ.1])).symm
  have hH : DifferentiableOn ℂ outerHbar {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 1} :=
    differentiableOn_outerH.congr fun z hz => outerHbar_of_mem_strip hz
  have hP : DifferentiableOn ℂ (fun ζ : ℂ => (((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (-(1 / 2 : ℂ))) {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 1} :=
    DifferentiableOn.cpow ((differentiableOn_const _).sub differentiableOn_id) (differentiableOn_const _)
      fun ζ hζ => ceR_base_slit hc hζ.2.le
  unfold ceR
  exact (hG.mul hH.neg.cexp).mul hP

lemma ceR_continuousOn {c : ℝ} (hc : 0 < c) : ContinuousOn (ceR c) closedStrip := by
  have hP : ContinuousOn (fun ζ : ℂ => (((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (-(1 / 2 : ℂ))) closedStrip :=
    ContinuousOn.cpow (continuousOn_const.sub continuousOn_id) continuousOn_const
      fun ζ hζ => ceR_base_slit hc hζ.2
  unfold ceR
  exact (ceGerm_continuousOn.mul continuousOn_outerHbar.neg.cexp).mul hP

lemma ceR_conj {c : ℝ} (hc : 0 < c) {ζ : ℂ} (hζ : ζ ∈ closedStrip) : ceR c (starRingEnd ℂ ζ) = starRingEnd ℂ (ceR c ζ) := by
  have hre : 0 ≤ ((((1 / c : ℝ) : ℂ) + 1 - ζ)).re := (by positivity : (0 : ℝ) ≤ 1 / c).trans (ceR_base_re hc hζ.2)
  have e : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_neg, Complex.conj_ofReal]
  have h := Complex.conj_cpow ((((1 / c : ℝ) : ℂ) + 1 - ζ)) (-(1 / 2 : ℂ)) (arg_ne_pi_of_re_nonneg hre)
  rw [e] at h
  have eb : starRingEnd ℂ ((((1 / c : ℝ) : ℂ) + 1 - ζ)) = ((1 / c : ℝ) : ℂ) + 1 - starRingEnd ℂ ζ := by simp
  rw [eb] at h
  unfold ceR
  rw [ceGerm_conj, outerHbar_conj hζ, ← map_neg, Complex.exp_conj, h]
  simp only [map_mul]

/-- **Uniform bound for `ceR`**: `‖ceR c ζ‖ ≤ A ‖(1/c + 1 - ζ)^{-1/2}‖ (1 + |Im ζ|)^{-2}` on the closed strip, with `A`
independent of `c`. -/
lemma ceR_bound_gen :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {c : ℝ}, 0 < c → ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 →
      ‖ceR c ζ‖ ≤ A * ‖(((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (-(1 / 2 : ℂ))‖ * (1 + |ζ.im|) ^ (-(2 : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := KernelBandFacts.far (kind := .ce) (-1 : ℝ)
  obtain ⟨M12, hM120, hM12⟩ := poly_exp_le_n 12
  have hcontP : ContinuousOn (fun ζ : ℂ => ceGerm ζ * Complex.exp (-outerHbar ζ)) closedStrip :=
    ceGerm_continuousOn.mul (continuousOn_outerHbar.neg.cexp)
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc (-(1 / 2 : ℝ)) (1 / 2)) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C0, hC0⟩ := hcomp.exists_bound_of_continuousOn (hcontP.mono (fun ζ hζ => ⟨hζ.1.1, hζ.1.2⟩))
  have hC0' : ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → |ζ.im| ≤ 1 / 2 → ‖ceGerm ζ * Complex.exp (-outerHbar ζ)‖ ≤ C0 :=
    fun ζ h0 h1 h2 => hC0 ζ ⟨⟨h0, h1⟩, abs_le.mp h2⟩
  have hC00 : 0 ≤ C0 := le_trans (norm_nonneg _) (hC0' 0 (by simp) (by simp) (by simp))
  refine ⟨max (C0 * (9 / 4)) (K * M12), by positivity, fun {c} hc ζ h0 h1 => ?_⟩
  set B : ℝ := ‖(((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (-(1 / 2 : ℂ))‖ with hB
  have hB0 : 0 ≤ B := norm_nonneg _
  set x : ℝ := |ζ.im| with hx
  have hx0 : 0 ≤ x := abs_nonneg _
  have hp : 0 < (1 + x) ^ 2 := by positivity
  rw [rpow_neg_two_eq (by linarith)]
  rw [← div_eq_mul_one_div, le_div_iff₀ hp]
  rcases lt_or_ge x (1 / 2) with hlt | hge
  · have := hC0' ζ h0 h1 hlt.le
    have h2 : (1 + x) ^ 2 ≤ 9 / 4 := by nlinarith
    have hnorm : ‖ceR c ζ‖ = ‖ceGerm ζ * Complex.exp (-outerHbar ζ)‖ * B := by
      unfold ceR; rw [norm_mul]
    rw [hnorm]
    calc ‖ceGerm ζ * Complex.exp (-outerHbar ζ)‖ * B * (1 + x) ^ 2 ≤ C0 * B * (9 / 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right this hB0) h2 hp.le (by positivity)
      _ = (C0 * (9 / 4)) * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hB0
  · have hcl : ζ ∈ closedStrip := ⟨h0, h1⟩
    have hζ0 : ζ ≠ 0 := fun h => by
      have : ζ.im = 0 := by rw [h]; simp
      rw [hx, this] at hge; simp at hge; linarith
    have hζ1 : ζ ≠ 1 := fun h => by
      have : ζ.im = 0 := by rw [h]; simp
      rw [hx, this] at hge; simp at hge; linarith
    have h1' : (1 - ζ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
    have hH := hK ζ hcl hge
    have key : ceR c ζ = ctHGk .ce (-1) ζ * (ζ ^ (5 / 2 : ℂ) * (1 - ζ) ^ (1 / 2 : ℂ)) *
        (((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (-(1 / 2 : ℂ)) := by
      have e1 : (1 - ζ) ^ (5 / 2 : ℂ) = (1 - ζ) ^ 2 * (1 - ζ) ^ (1 / 2 : ℂ) := by
        rw [show (5 / 2 : ℂ) = 2 + 1 / 2 by norm_num, Complex.cpow_add _ _ h1']
        congr 1
        exact_mod_cast Complex.cpow_natCast (1 - ζ) 2
      have hz5 : ζ ^ (5 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hζ0)
      have hh : (1 - ζ) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h1')
      unfold ceR
      simp only [ctHGk, ctZK]
      rw [← sq_mul_uctHCE_eq hζ0, e1]
      field_simp
    have hnz : ‖ζ‖ ≤ 1 + x := by
      refine (Complex.norm_le_abs_re_add_abs_im ζ).trans ?_
      rw [abs_of_nonneg h0]; linarith
    have hn1z : ‖1 - ζ‖ ≤ 1 + x := by
      refine (Complex.norm_le_abs_re_add_abs_im (1 - ζ)).trans ?_
      have : |(1 - ζ).re| ≤ 1 := by
        rw [abs_of_nonneg (by simp [h1])]; simp [h0]
      have h2 : |(1 - ζ).im| = x := by simp [hx]
      linarith
    have hx1 : (1 : ℝ) ≤ 1 + x := by linarith
    have hn1 : ‖ζ ^ (5 / 2 : ℂ)‖ ≤ (1 + x) ^ 3 := by
      rw [norm_cpow_neg ζ hζ0 (5 / 2) (5 / 2 : ℂ) (by push_cast; ring)]
      calc ‖ζ‖ ^ (5 / 2 : ℝ) ≤ (1 + x) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hnz (by norm_num)
        _ ≤ (1 + x) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = (1 + x) ^ 3 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hn2 : ‖(1 - ζ) ^ (1 / 2 : ℂ)‖ ≤ 1 + x := by
      rw [norm_cpow_neg (1 - ζ) h1' (1 / 2) (1 / 2 : ℂ) (by push_cast; ring)]
      calc ‖1 - ζ‖ ^ (1 / 2 : ℝ) ≤ (1 + x) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hn1z (by norm_num)
        _ ≤ (1 + x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = 1 + x := Real.rpow_one _
    have h3 := hM12 x hx0
    rw [key, norm_mul, norm_mul, norm_mul]
    calc ‖ctHGk .ce (-1) ζ‖ * (‖ζ ^ (5 / 2 : ℂ)‖ * ‖(1 - ζ) ^ (1 / 2 : ℂ)‖) *
          ‖(((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (-(1 / 2 : ℂ))‖ * (1 + x) ^ 2
        ≤ (K * ((1 + x) ^ 6 * Real.exp (-(π * x)))) * ((1 + x) ^ 3 * (1 + x)) * B * (1 + x) ^ 2 := by
          gcongr
      _ = K * B * ((1 + x) ^ 12 * Real.exp (-(π * x))) := by ring
      _ ≤ K * B * M12 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (K * M12) * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hB0

lemma ceR_bound {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → ‖ceR c ζ‖ ≤ C * (1 + |ζ.im|) ^ (-(2 : ℝ)) := by
  obtain ⟨A, hA0, hA⟩ := ceR_bound_gen
  refine ⟨A * (1 / c) ^ (-(1 / 2 : ℝ)), fun ζ h0 h1 => ?_⟩
  have hb0 : (((1 / c : ℝ) : ℂ) + 1 - ζ) ≠ 0 := Complex.slitPlane_ne_zero (ceR_base_slit hc h1)
  have hbre := ceR_base_re hc h1
  have hn3 : ‖(((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (-(1 / 2 : ℂ))‖ ≤ (1 / c) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_cpow_neg _ hb0 (-(1 / 2)) (-(1 / 2 : ℂ)) (by push_cast; ring)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (hbre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) (by norm_num)
  calc ‖ceR c ζ‖ ≤ A * ‖(((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (-(1 / 2 : ℂ))‖ * (1 + |ζ.im|) ^ (-(2 : ℝ)) := hA hc ζ h0 h1
    _ ≤ A * (1 / c) ^ (-(1 / 2 : ℝ)) * (1 + |ζ.im|) ^ (-(2 : ℝ)) := by gcongr

/-- **Uniform bound for `ceR` near the left edge**: for `0 ≤ Re ζ ≤ 1/2` and every `c > 0`,
`‖ceR c ζ‖ ≤ C (1 + |Im ζ|)^{-2}` with `C` independent of `c`. -/
lemma ceR_bound_unif :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℝ}, 0 < c → ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 / 2 →
      ‖ceR c ζ‖ ≤ C * (1 + |ζ.im|) ^ (-(2 : ℝ)) := by
  obtain ⟨A, hA0, hA⟩ := ceR_bound_gen
  refine ⟨A * 2, by positivity, fun {c} hc ζ h0 h1 => ?_⟩
  have h1' : ζ.re ≤ 1 := by linarith
  have hb0 : (((1 / c : ℝ) : ℂ) + 1 - ζ) ≠ 0 := Complex.slitPlane_ne_zero (ceR_base_slit hc h1')
  have hbre : 1 / 2 ≤ ((((1 / c : ℝ) : ℂ) + 1 - ζ)).re := by
    have : (0 : ℝ) < 1 / c := by positivity
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]; linarith
  have hn3 : ‖(((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (-(1 / 2 : ℂ))‖ ≤ 2 := by
    rw [norm_cpow_neg _ hb0 (-(1 / 2)) (-(1 / 2 : ℂ)) (by push_cast; ring)]
    calc ‖(((1 / c : ℝ) : ℂ) + 1 - ζ)‖ ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num)
            (hbre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) (by norm_num)
      _ ≤ 2 := by
          rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
          calc (2 : ℝ) ^ (2⁻¹ : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one _
  calc ‖ceR c ζ‖ ≤ A * ‖(((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (-(1 / 2 : ℂ))‖ * (1 + |ζ.im|) ^ (-(2 : ℝ)) := hA hc ζ h0 h1'
    _ ≤ A * 2 * (1 + |ζ.im|) ^ (-(2 : ℝ)) := by gcongr

/-- **(M1)** for `ctWg1K .ce`. -/
theorem ctWg1K_ce_stripM1 (ε : ℝ) {c : ℝ} (hc : 0 < c) : StripM1 (ctWg1K .ce ε c) := by
  have ha := seedScale_pos hc
  obtain ⟨B, hB0, hB⟩ := ctTg1_bound
  obtain ⟨CR, hCR⟩ := ceR_bound hc
  have hfun : ctWg1K .ce ε c = fun ζ => ctTg1 ((seedScale c : ℂ) * ζ) * ceR c ζ := funext (ctWg1K_ce_eq ε c)
  rw [hfun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine DifferentiableOn.mul ?_ (ceR_differentiableOn hc)
    exact ctTg1_differentiableOn.comp (by fun_prop : Differentiable ℂ fun ζ : ℂ => (seedScale c : ℂ) * ζ).differentiableOn
      fun ζ hζ => by show 0 < ((seedScale c : ℂ) * ζ).re; rw [re_mul_real]; exact mul_pos ha hζ.1
  · refine ContinuousOn.mul ?_ (ceR_continuousOn hc)
    exact ctTg1_continuousOn.comp (by fun_prop : Continuous fun ζ : ℂ => (seedScale c : ℂ) * ζ).continuousOn
      fun ζ hζ => by show 0 ≤ ((seedScale c : ℂ) * ζ).re; rw [re_mul_real]; exact mul_nonneg ha.le hζ.1
  · intro ζ h0 h1
    have hre : 0 ≤ ((seedScale c : ℂ) * ζ).re := by rw [re_mul_real]; exact mul_nonneg ha.le h0
    show ctTg1 ((seedScale c : ℂ) * starRingEnd ℂ ζ) * ceR c (starRingEnd ℂ ζ) =
      starRingEnd ℂ (ctTg1 ((seedScale c : ℂ) * ζ) * ceR c ζ)
    rw [map_mul, ← ctTg1_conj hre, ← ceR_conj hc ⟨h0, h1⟩, map_mul, Complex.conj_ofReal]
  · refine ⟨B * max CR 0, fun ζ h0 h1 => ?_⟩
    have hre : 0 ≤ ((seedScale c : ℂ) * ζ).re := by rw [re_mul_real]; exact mul_nonneg ha.le h0
    have hp : 0 ≤ (1 + |ζ.im|) ^ (-(2 : ℝ)) := Real.rpow_nonneg (by linarith [abs_nonneg ζ.im]) _
    show ‖ctTg1 ((seedScale c : ℂ) * ζ) * ceR c ζ‖ ≤ _
    rw [norm_mul]
    calc ‖ctTg1 ((seedScale c : ℂ) * ζ)‖ * ‖ceR c ζ‖ ≤ B * (CR * (1 + |ζ.im|) ^ (-(2 : ℝ))) :=
          mul_le_mul (hB _ hre) (hCR ζ h0 h1) (norm_nonneg _) hB0
      _ ≤ B * (max CR 0 * (1 + |ζ.im|) ^ (-(2 : ℝ))) := by gcongr; exact le_max_left _ _
      _ = _ := by ring

lemma StripM1.bdd {W : ℂ → ℂ} (h : StripM1 W) : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → ‖W ζ‖ ≤ Cb := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨max C 0, le_max_right _ _, fun ζ h0 h1 => ?_⟩
  have := hC ζ h0 h1
  have hp : (1 + |ζ.im|) ^ (-(2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg ζ.im]) (by norm_num)
  have hp0 : 0 ≤ (1 + |ζ.im|) ^ (-(2 : ℝ)) := Real.rpow_nonneg (by linarith [abs_nonneg ζ.im]) _
  calc ‖W ζ‖ ≤ C * (1 + |ζ.im|) ^ (-(2 : ℝ)) := this
    _ ≤ max C 0 * (1 + |ζ.im|) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
    _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hp (le_max_right _ _)
    _ = _ := mul_one _

/-! ### Hölder continuity at the corners -/

/-- Hölder `1/2` at `0` of a product `T · Q` with `T` Hölder at `0`, `Q` holomorphic near `0`, and the product bounded on the domain `D`. -/
lemma holder_of_prod_near {G Tf Q : ℂ → ℂ} {D : Set ℂ} {r ρ Cb CT : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < r)
    (hQ : DifferentiableOn ℂ Q (ball (0 : ℂ) r)) (h0 : (0 : ℂ) ∈ D)
    (hT : ∀ z ∈ D, ‖Tf z - Tf 0‖ ≤ CT * ‖z‖ ^ (1 / 2 : ℝ)) (heq : ∀ z ∈ D, ‖z‖ ≤ ρ → G z = Tf z * Q z)
    (hb : ∀ z ∈ D, ‖G z‖ ≤ Cb) :
    ∃ CH : ℝ, ∀ z ∈ D, ‖z‖ ≤ 1 → ‖G z - G 0‖ ≤ CH * ‖z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨L, M, hL0, hM0, hLM⟩ := holo_lip_zero (f := Q) (r := r) (ρ := ρ) hρ0.le hρ hQ
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hb 0 h0)
  set T0 : ℝ := ‖Tf 0‖ with hT0
  refine ⟨max (M * CT + L * T0) (2 * Cb / ρ ^ (1 / 2 : ℝ)), fun z hz hz1 => ?_⟩
  have hs0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hp : 0 ≤ ‖z‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hs0 _
  by_cases hnear : ‖z‖ ≤ ρ
  · rw [heq z hz hnear, heq 0 h0 (by simp [hρ0.le])]
    obtain ⟨hlip, hbd⟩ := hLM z hnear
    have e : Tf z * Q z - Tf 0 * Q 0 = Q z * (Tf z - Tf 0) + (Q z - Q 0) * Tf 0 := by ring
    rw [e]
    have h4 := le_rpow_half_of_le_one hs0 hz1
    calc _ ≤ ‖Q z‖ * ‖Tf z - Tf 0‖ + ‖Q z - Q 0‖ * ‖Tf 0‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ M * (CT * ‖z‖ ^ (1 / 2 : ℝ)) + (L * ‖z‖) * T0 := by
          gcongr
          exact hT z hz
      _ ≤ M * (CT * ‖z‖ ^ (1 / 2 : ℝ)) + (L * ‖z‖ ^ (1 / 2 : ℝ)) * T0 := by gcongr
      _ = (M * CT + L * T0) * ‖z‖ ^ (1 / 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
  · have hfar : ρ < ‖z‖ := not_le.mp hnear
    have hρp : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ0 _
    have hle : ρ ^ (1 / 2 : ℝ) ≤ ‖z‖ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hρ0.le hfar.le (by norm_num)
    have h5 : ‖G z - G 0‖ ≤ 2 * Cb := (norm_sub_le _ _).trans (by linarith [hb z hz, hb 0 h0])
    calc ‖G z - G 0‖ ≤ 2 * Cb := h5
      _ = (2 * Cb / ρ ^ (1 / 2 : ℝ)) * ρ ^ (1 / 2 : ℝ) := by field_simp
      _ ≤ (2 * Cb / ρ ^ (1 / 2 : ℝ)) * ‖z‖ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp

/-- The factor `ceR` with `h` replaced by its holomorphic continuation `H₀` (holomorphic on `|ζ| < 1/2`). -/
noncomputable def ceR0 (c : ℝ) (ζ : ℂ) : ℂ :=
  ceGerm ζ * Complex.exp (-H0 ζ) * (((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (-(1 / 2 : ℂ))

lemma ceR0_differentiableOn {c : ℝ} (hc : 0 < c) : DifferentiableOn ℂ (ceR0 c) (ball (0 : ℂ) (1 / 2)) := by
  have hre : ∀ ζ ∈ ball (0 : ℂ) (1 / 2), |ζ.re| < 1 / 2 := fun ζ hζ =>
    lt_of_le_of_lt (Complex.abs_re_le_norm ζ) (by simpa using hζ)
  have hG : DifferentiableOn ℂ ceGerm (ball (0 : ℂ) (1 / 2)) :=
    ceGerm_differentiableOn.mono (ball_subset_ball (by norm_num))
  have hP : DifferentiableOn ℂ (fun ζ : ℂ => (((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (-(1 / 2 : ℂ))) (ball (0 : ℂ) (1 / 2)) :=
    DifferentiableOn.cpow ((differentiableOn_const _).sub differentiableOn_id) (differentiableOn_const _)
      fun ζ hζ => ceR_base_slit hc (by have := abs_lt.mp (hre ζ hζ); linarith [this.2])
  unfold ceR0
  exact (hG.mul differentiableOn_H0.neg.cexp).mul hP

lemma ceR_eq_ceR0 (c : ℝ) {ζ : ℂ} (hζ : ζ ∈ closedStrip) (hb : ζ ∈ ball (0 : ℂ) (1 / 2)) : ceR c ζ = ceR0 c ζ := by
  unfold ceR ceR0
  rw [outerHbar_eq_H0 hζ hb]

/-- **(M2) at `ζ = 0`** for `ctWg1K .ce`: the Hölder `1/2` of `g̃_1` at `0` times the holomorphic factor `ceR0`. -/
theorem ctWg1K_ce_holder0 (ε : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ CH : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → ‖ζ‖ ≤ 1 / 2 →
      ‖ctWg1K .ce ε c ζ - ctWg1K .ce ε c 0‖ ≤ CH * ‖ζ‖ ^ (1 / 2 : ℝ) := by
  have ha := seedScale_pos hc
  obtain ⟨Cb, hCb0, hCb⟩ := (ctWg1K_ce_stripM1 ε hc).bdd
  obtain ⟨CT, hCT0, hCT⟩ := ctTg1_holder
  obtain ⟨CH, hCH⟩ := holder_of_prod_near (G := ctWg1K .ce ε c) (Tf := fun z => ctTg1 ((seedScale c : ℂ) * z))
    (Q := ceR0 c) (D := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1}) (r := 1 / 2) (ρ := 1 / 3) (Cb := Cb) (CT := CT * (seedScale c) ^ (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (ceR0_differentiableOn hc) ⟨by simp, by simp⟩
    (fun z hz => by
      have h := hCT ((seedScale c : ℂ) * z) (by rw [re_mul_real]; exact mul_nonneg ha.le hz.1)
      have hn : ‖(seedScale c : ℂ) * z‖ ^ (1 / 2 : ℝ) = (seedScale c) ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 / 2 : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Real.mul_rpow ha.le (norm_nonneg _)]
      simp only [mul_zero]
      rw [hn] at h
      linarith)
    (fun z hz hzr => by
      rw [ctWg1K_ce_eq, ceR_eq_ceR0 c ⟨hz.1, hz.2⟩ (by simp; linarith)])
    (fun z hz => hCb z hz.1 hz.2)
  exact ⟨CH, fun ζ h0 h1 hζ => hCH ζ ⟨h0, h1⟩ (by linarith)⟩

lemma differentiableOn_uctHCE_one_sub : DifferentiableOn ℂ (fun w : ℂ => uctHCE (1 - w)) (ball (0 : ℂ) 1) := by
  unfold uctHCE
  refine (differentiableOn_const _).div ?_ fun w hw => ?_
  · exact (differentiableOn_const _).mul ((((differentiableOn_const _).sub differentiableOn_id).const_mul _ |>.div_const 2 |>
      fun h => Complex.differentiable_sin.comp_differentiableOn h).pow 2)
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (sin_one_sub_ne_zero (by simpa using hw)))

/-- `ctWg1K .ce` near the right edge point `ζ = 1`, in the variable `w = 1 - ζ`: all factors are holomorphic on `|w| < min(1/4, 1/(2c))`. -/
noncomputable def ceF1 (c : ℝ) (w : ℂ) : ℂ :=
  ctTg1 ((seedScale c : ℂ) * (1 - w)) * ((1 - w) ^ 2 * uctHCE (1 - w)) * Complex.exp (-H0 w) *
    (((1 / c : ℝ) : ℂ) + w) ^ (-(1 / 2 : ℂ))

lemma ceF1_differentiableOn {c : ℝ} (hc : 0 < c) :
    DifferentiableOn ℂ (ceF1 c) (ball (0 : ℂ) (min (1 / 4) (1 / (2 * c)))) := by
  have ha := seedScale_pos hc
  set r : ℝ := min (1 / 4) (1 / (2 * c)) with hr
  have hr4 : r ≤ 1 / 4 := min_le_left _ _
  have hrc : r ≤ 1 / (2 * c) := min_le_right _ _
  have hre : ∀ w ∈ ball (0 : ℂ) r, |w.re| < r := fun w hw =>
    lt_of_le_of_lt (Complex.abs_re_le_norm w) (by simpa using hw)
  have hT : DifferentiableOn ℂ (fun w : ℂ => ctTg1 ((seedScale c : ℂ) * (1 - w))) (ball (0 : ℂ) r) :=
    ctTg1_differentiableOn.comp (by fun_prop : Differentiable ℂ fun w : ℂ => (seedScale c : ℂ) * (1 - w)).differentiableOn
      fun w hw => by
        show 0 < ((seedScale c : ℂ) * (1 - w)).re
        rw [re_mul_real_one_sub]
        have := abs_lt.mp (hre w hw)
        exact mul_pos ha (by linarith [this.2])
  have hC : DifferentiableOn ℂ (fun w : ℂ => (1 - w) ^ 2 * uctHCE (1 - w)) (ball (0 : ℂ) r) :=
    (((differentiableOn_const _).sub differentiableOn_id).pow 2).mul
      (differentiableOn_uctHCE_one_sub.mono (ball_subset_ball (hr4.trans (by norm_num))))
  have hE : DifferentiableOn ℂ (fun w : ℂ => Complex.exp (-H0 w)) (ball (0 : ℂ) r) :=
    (differentiableOn_H0.mono (ball_subset_ball (hr4.trans (by norm_num)))).neg.cexp
  have hG : DifferentiableOn ℂ (fun w : ℂ => (((1 / c : ℝ) : ℂ) + w) ^ (-(1 / 2 : ℂ))) (ball (0 : ℂ) r) :=
    DifferentiableOn.cpow ((differentiableOn_const _).add differentiableOn_id) (differentiableOn_const _)
      (fun w hw => Or.inl (by
        have := abs_lt.mp (hre w hw)
        have hl : (1 / c : ℝ) = 2 * (1 / (2 * c)) := by field_simp
        simp only [Complex.add_re, Complex.ofReal_re]
        linarith [this.1]))
  unfold ceF1
  exact ((hT.mul hC).mul hE).mul hG

lemma ctWg1K_ce_one_sub (ε c : ℝ) {w : ℂ} (hw : w ∈ closedStrip) (hb : ‖w‖ < 1 / 2) :
    ctWg1K .ce ε c (1 - w) = ceF1 c w := by
  have hne : (1 - w) ≠ 0 := fun h => by
    have h1 : w = 1 := by linear_combination -h
    rw [h1] at hb; simp at hb; linarith
  rw [ctWg1K_ce_eq]
  unfold ceR ceF1
  have e1 : ((1 / c : ℝ) : ℂ) + 1 - (1 - w) = ((1 / c : ℝ) : ℂ) + w := by ring
  rw [← sq_mul_uctHCE_eq hne, outerHbar_oneSub hw, outerHbar_eq_H0 hw (by simpa using hb), e1]
  ring

/-- **(M2) at `ζ = 1`** for `ctWg1K .ce`: every factor is holomorphic near `ζ = 1` (`ceF1`). -/
theorem ctWg1K_ce_holder1 (ε : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ CH : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → ‖1 - ζ‖ ≤ 1 / 2 →
      ‖ctWg1K .ce ε c ζ - ctWg1K .ce ε c 1‖ ≤ CH * ‖1 - ζ‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨Cb, hCb0, hCb⟩ := (ctWg1K_ce_stripM1 ε hc).bdd
  set r : ℝ := min (1 / 4) (1 / (2 * c)) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr4 : r ≤ 1 / 4 := min_le_left _ _
  obtain ⟨CH, hCH⟩ := holder_of_prod_near (G := fun w => ctWg1K .ce ε c (1 - w)) (Tf := fun _ => (1 : ℂ)) (Q := ceF1 c)
    (D := closedStrip) (r := r) (ρ := r / 2) (Cb := Cb) (CT := 0) (by positivity) (by linarith)
    (ceF1_differentiableOn hc) ⟨by simp, by simp⟩ (fun z _ => by simp)
    (fun z hz hzr => by rw [one_mul]; exact ctWg1K_ce_one_sub ε c hz (by linarith))
    (fun z hz => hCb (1 - z) (by simp only [Complex.sub_re, Complex.one_re]; linarith [hz.2])
      (by simp only [Complex.sub_re, Complex.one_re]; linarith [hz.1]))
  refine ⟨CH, fun ζ h0 h1 hζ => ?_⟩
  have := hCH (1 - ζ) ⟨by simp [h1], by simp [h0]⟩ (by linarith)
  simpa [sub_sub_cancel] using this

/-! ### Edge traces -/

lemma StripEdge0.of_edge_eq {α : ℝ} {W1 W2 : ℂ → ℂ} (h : StripEdge0 α W1) (he : stripEdge0 W2 = stripEdge0 W1) :
    StripEdge0 α W2 := by
  obtain ⟨a, b, d⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [he]; exact a
  · rw [he]; exact b
  · rw [he]; exact d

lemma StripEdge0.sub {α : ℝ} {W1 W2 : ℂ → ℂ} (h1 : StripEdge0 α W1) (h2 : StripEdge0 α W2) :
    StripEdge0 α (fun ζ => W1 ζ - W2 ζ) := by
  have hS : IsOpen {τ : ℝ | τ ≠ 0} := isOpen_ne
  have hf : stripEdge0 (fun ζ => W1 ζ - W2 ζ) = fun τ => stripEdge0 W1 τ - stripEdge0 W2 τ := rfl
  have hdiff : ∀ {f : ℝ → ℂ}, ContDiffOn ℝ 2 f {τ : ℝ | τ ≠ 0} → ∀ t : ℝ, t ≠ 0 → DifferentiableAt ℝ f t := fun hf t ht =>
    (hf.differentiableOn (by norm_num) t ht).differentiableAt (hS.mem_nhds ht)
  have hdiff1 : ∀ {f : ℝ → ℂ}, ContDiffOn ℝ 2 f {τ : ℝ | τ ≠ 0} → ∀ t : ℝ, t ≠ 0 → DifferentiableAt ℝ (deriv f) t :=
    fun hf t ht => (((hf.deriv_of_isOpen hS (by norm_num) : ContDiffOn ℝ 1 (deriv _) _).differentiableOn (by norm_num)) t ht).differentiableAt
      (hS.mem_nhds ht)
  have hd1 : ∀ t : ℝ, t ≠ 0 → deriv (stripEdge0 (fun ζ => W1 ζ - W2 ζ)) t = deriv (stripEdge0 W1) t - deriv (stripEdge0 W2) t :=
    fun t ht => by rw [hf]; exact deriv_sub (hdiff h1.c2 t ht) (hdiff h2.c2 t ht)
  have hd2 : ∀ t : ℝ, t ≠ 0 → deriv (deriv (stripEdge0 (fun ζ => W1 ζ - W2 ζ))) t =
      deriv (deriv (stripEdge0 W1)) t - deriv (deriv (stripEdge0 W2)) t := fun t ht => by
    have hev : deriv (stripEdge0 (fun ζ => W1 ζ - W2 ζ)) =ᶠ[𝓝 t] fun s => deriv (stripEdge0 W1) s - deriv (stripEdge0 W2) s := by
      filter_upwards [hS.mem_nhds ht] with s hs using hd1 s hs
    rw [hev.deriv_eq]
    exact deriv_sub (hdiff1 h1.c2 t ht) (hdiff1 h2.c2 t ht)
  obtain ⟨C1, hC1⟩ := h1.near
  obtain ⟨C2, hC2⟩ := h2.near
  obtain ⟨D1, hD1⟩ := h1.far
  obtain ⟨D2, hD2⟩ := h2.far
  refine ⟨?_, ⟨C1 + C2, fun τ hτ hτ1 => ?_⟩, ⟨D1 + D2, fun τ hτ => ?_⟩⟩
  · rw [hf]; exact h1.c2.sub h2.c2
  · obtain ⟨a1, a2, a3⟩ := hC1 τ hτ hτ1
    obtain ⟨b1, b2, b3⟩ := hC2 τ hτ hτ1
    rw [hd2 τ hτ, hd1 τ hτ, hf]
    simp only
    refine ⟨?_, ?_, ?_⟩
    · have : stripEdge0 W1 τ - stripEdge0 W2 τ - (stripEdge0 W1 0 - stripEdge0 W2 0) =
          (stripEdge0 W1 τ - stripEdge0 W1 0) - (stripEdge0 W2 τ - stripEdge0 W2 0) := by ring
      rw [this]; exact (norm_sub_le _ _).trans (by linarith)
    · exact (norm_sub_le _ _).trans (by linarith)
    · exact (norm_sub_le _ _).trans (by linarith)
  · obtain ⟨a1, a2, a3⟩ := hD1 τ hτ
    obtain ⟨b1, b2, b3⟩ := hD2 τ hτ
    have hτ0 : τ ≠ 0 := by intro h; rw [h] at hτ; simp at hτ; linarith
    rw [hd2 τ hτ0, hd1 τ hτ0, hf]
    simp only
    refine ⟨?_, ?_, ?_⟩
    · exact (norm_sub_le _ _).trans (by linarith)
    · exact (norm_sub_le _ _).trans (by linarith)
    · exact (norm_sub_le _ _).trans (by linarith)

lemma env2_one_sub_imag : Env2 (fun τ : ℝ => (1 : ℂ) - (τ : ℂ) * Complex.I) (fun τ => 1 + |τ|) := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => (1 : ℂ) - (τ : ℂ) * Complex.I) (-Complex.I) τ := fun τ => by
    simpa using ((hasDerivAt_id τ).ofReal_comp.mul_const Complex.I).const_sub 1
  have hd1 : deriv (fun τ : ℝ => (1 : ℂ) - (τ : ℂ) * Complex.I) = fun _ => -Complex.I :=
    funext fun τ => (hd τ).deriv
  have hd2 : deriv (deriv (fun τ : ℝ => (1 : ℂ) - (τ : ℂ) * Complex.I)) = fun _ => 0 := by
    rw [hd1]; funext τ; simp
  refine ⟨contDiff_const.sub (Complex.ofRealCLM.contDiff.mul contDiff_const), fun τ => ⟨?_, ?_, ?_⟩⟩
  · calc ‖(1 : ℂ) - (τ : ℂ) * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖(τ : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = 1 + |τ| := by simp
  · rw [hd1]; simp
  · rw [hd2]; simp; positivity

lemma env2_exp_neg_outerHbar_edge : ∃ aE : ℝ, 0 ≤ aE ∧
    Env2 (fun τ : ℝ => Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) (fun τ => aE * (1 + |τ|) ^ 6) := by
  obtain ⟨aE, haE, hEE⟩ := env2_outerE
  refine ⟨aE, haE, ?_⟩
  have : (fun τ : ℝ => Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) =
      fun τ : ℝ => Complex.exp (-outerHbar (Complex.I * (τ : ℂ))) := funext fun τ => by rw [mul_comm]
  rw [this]; exact hEE

/-- Edge trace of `ceR c`: `ceR c (iτ) = Z_-(iτ) ρ_CE(τ) e^{-H̄(iτ)} (1-iτ)^{-2} (1/c+1-iτ)^{-1/2}`. -/
lemma ceR_edge_eq (c : ℝ) (τ : ℝ) :
    ceR c ((τ : ℂ) * Complex.I) =
      uctSeedZ (-1) (0 + Complex.I * (τ : ℂ)) * rhoCEc τ * Complex.exp (-outerHbar ((τ : ℂ) * Complex.I)) *
        (((1 : ℝ) : ℂ) + (-Complex.I) * (τ : ℂ)) ^ (((-2 : ℝ)) : ℂ) *
        (((1 / c + 1 : ℝ) : ℂ) + (-Complex.I) * (τ : ℂ)) ^ (((-(1 / 2) : ℝ)) : ℂ) := by
  by_cases hτ : τ = 0
  · subst hτ
    simp [ceR, ceGerm_zero, uctSeedZ_zero, rhoCEc, rhoCE]
  · have hz : (τ : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ) Complex.I_ne_zero
    have h1 : (1 : ℂ) - (τ : ℂ) * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this
    have hZ := ctZK_ce_imag τ hτ
    simp only [ctZK] at hZ
    have eb : ((1 : ℝ) : ℂ) + (-Complex.I) * (τ : ℂ) = 1 - (τ : ℂ) * Complex.I := by push_cast; ring
    have e2 : (1 - (τ : ℂ) * Complex.I) ^ (((-2 : ℝ)) : ℂ) = (((1 : ℂ) - (τ : ℂ) * Complex.I) ^ 2)⁻¹ := by
      rw [show (((-2 : ℝ)) : ℂ) = (((-2 : ℤ)) : ℂ) by push_cast; ring, Complex.cpow_intCast]
      simp
    have e3 : ((1 / c + 1 : ℝ) : ℂ) + (-Complex.I) * (τ : ℂ) = ((1 / c : ℝ) : ℂ) + 1 - (τ : ℂ) * Complex.I := by
      push_cast; ring
    have ee : (((-(1 / 2) : ℝ)) : ℂ) = -(1 / 2 : ℂ) := by push_cast; ring
    have e0 : (0 : ℂ) + Complex.I * (τ : ℂ) = (τ : ℂ) * Complex.I := by ring
    have key : ((τ : ℂ) * Complex.I) ^ 2 * uctHCE ((τ : ℂ) * Complex.I) =
        uctSeedZ (-1) ((τ : ℂ) * Complex.I) * rhoCEc τ * (((1 : ℂ) - (τ : ℂ) * Complex.I) ^ 2)⁻¹ := by
      have hq : ((1 : ℂ) - (τ : ℂ) * Complex.I) ^ 2 ≠ 0 := pow_ne_zero 2 h1
      unfold rhoCEc
      field_simp
      linear_combination hZ
    unfold ceR
    rw [← sq_mul_uctHCE_eq hz, key, eb, e2, e3, ee, e0]
    ring

lemma env2_ceRedge {c : ℝ} (hc : 0 < c) :
    ∃ CY : ℝ, Env2 (fun τ : ℝ => ceR c ((τ : ℂ) * Complex.I)) (fun τ => CY * ((1 + |τ|) ^ 10 * Real.exp (-(π * |τ|)))) := by
  obtain ⟨CZ, hCZ0, hZ⟩ := env2_seedZi (-1)
  obtain ⟨M0, hM0, hρ⟩ := rhoCEc_env2
  obtain ⟨aE, haE0, hEE⟩ := env2_exp_neg_outerHbar_edge
  obtain ⟨P2, hP20, hq2⟩ := cpow_neg_env2 (a := 1) one_pos (d := -Complex.I) (Or.inr rfl) (r := -2) (by norm_num)
    (s := (((-2 : ℝ)) : ℂ)) rfl
  obtain ⟨P3, hP30, hq3⟩ := cpow_neg_env2 (a := 1 / c + 1) (by positivity) (d := -Complex.I) (Or.inr rfl) (r := -(1 / 2))
    (by norm_num) (s := (((-(1 / 2) : ℝ)) : ℂ)) rfl
  have hprod := (((hZ.mul hρ).mul hEE).mul hq2).mul hq3
  have hY : (fun τ : ℝ => ceR c ((τ : ℂ) * Complex.I)) = fun τ : ℝ =>
      uctSeedZ (-1) (0 + Complex.I * (τ : ℂ)) * rhoCEc τ * Complex.exp (-outerHbar ((τ : ℂ) * Complex.I)) *
        (((1 : ℝ) : ℂ) + (-Complex.I) * (τ : ℂ)) ^ (((-2 : ℝ)) : ℂ) *
        (((1 / c + 1 : ℝ) : ℂ) + (-Complex.I) * (τ : ℂ)) ^ (((-(1 / 2) : ℝ)) : ℂ) := funext (ceR_edge_eq c)
  rw [hY]
  refine ⟨4 * (4 * (4 * (4 * CZ * M0) * aE) * P2) * P3, hprod.mono fun τ => le_of_eq ?_⟩
  ring

/-- The left-edge trace of `seedT δ (c_s ζ) · ceR c ζ` satisfies (M3). -/
lemma seedT_ceR_stripEdge0 {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    StripEdge0 (1 / 2 : ℝ) (fun ζ => seedT δ ((seedScale c : ℂ) * ζ) * ceR c ζ) := by
  have ha := seedScale_pos hc
  obtain ⟨CY, hY⟩ := env2_ceRedge hc
  have hfun : stripEdge0 (fun ζ => seedT δ ((seedScale c : ℂ) * ζ) * ceR c ζ) =
      fun t : ℝ => ceR c ((t : ℂ) * Complex.I) * seedV δ (seedScale c * t) := by
    funext τ
    unfold stripEdge0 seedV
    have e2 : (((seedScale c * τ : ℝ) : ℂ) * Complex.I) = (seedScale c : ℂ) * ((τ : ℂ) * Complex.I) := by
      push_cast; ring
    rw [e2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]; exact edge_prod_c2 hY ha
  · obtain ⟨C, hC⟩ := edge_prod_near hY hδ0 hδ1 ha
    exact ⟨C, by rw [hfun]; exact hC⟩
  · obtain ⟨C, hC⟩ := edge_prod_far (δ := δ) hY ha
    exact ⟨C, by rw [hfun]; exact hC⟩

/-- **(M3) at the left edge** for `ctWg1K .ce`. -/
theorem ctWg1K_ce_edge0 (ε : ℝ) {c : ℝ} (hc : 0 < c) : StripEdge0 (1 / 2 : ℝ) (ctWg1K .ce ε c) := by
  have ha := seedScale_pos hc
  refine (((seedT_ceR_stripEdge0 hc le_rfl zero_le_one).sub (seedT_ceR_stripEdge0 hc zero_le_one le_rfl))).of_edge_eq ?_
  funext τ
  unfold stripEdge0
  have hre : 0 ≤ ((seedScale c : ℂ) * ((τ : ℂ) * Complex.I)).re := by
    rw [re_mul_real]; simp
  rw [ctWg1K_ce_eq, ctTg1_eq_seedT_sub_re hre]
  ring

/-- The right-edge trace of `seedT δ (c_s ζ) · ceR c ζ` satisfies (M3) (the trace `ζ ↦ W(1-ζ)` at `iτ`). -/
lemma seedT_ceR_stripEdge1 {c : ℝ} (hc : 0 < c) (δ : ℝ) :
    StripEdge0 (1 / 2 : ℝ) (fun ζ => seedT δ ((seedScale c : ℂ) * (1 - ζ)) * ceR c (1 - ζ)) := by
  obtain ⟨BT, hBT0, hT⟩ := env2_seedTi δ c hc
  obtain ⟨MH, hHE⟩ := sech_EJ
  obtain ⟨aE, haE0, hEE⟩ := env2_exp_neg_outerHbar_edge
  obtain ⟨P3, hP30, hq3⟩ := cpow_neg_env2 (a := 1 / c) (by positivity) (d := Complex.I) (Or.inl rfl) (r := -(1 / 2))
    (by norm_num) (s := (((-(1 / 2) : ℝ)) : ℂ)) rfl
  have hpoly := env2_one_sub_imag.mul env2_one_sub_imag
  have hTe := EJ.of_env2 hT hBT0 0 (b := 0) (fun τ => by simp)
  have hpe := EJ.of_env2 hpoly (by norm_num : (0 : ℝ) ≤ 4) 2 (b := 0) (fun τ => le_of_eq (by simp; ring))
  have hEe := EJ.of_env2 hEE haE0 6 (b := 0) (fun τ => by simp)
  have hq3e := EJ.of_env2 hq3 hP30 0 (b := 0) (fun τ => by simp)
  have hprod := ((((hTe.mul hpe).mul hHE).mul hEe).mul hq3e)
  have hEJ := hprod.cast (a' := 0) (b' := 1) (by norm_num) (by norm_num)
  have hcd : ContDiff ℝ 2 (fun τ : ℝ => ((((seedT δ ((seedScale c : ℂ) * (1 - (0 + Complex.I * (τ : ℂ)))) *
      (((1 : ℂ) - (τ : ℂ) * Complex.I) * ((1 : ℂ) - (τ : ℂ) * Complex.I))) * ((sechF0 τ : ℝ) : ℂ)) *
      Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) * (((1 / c : ℝ) : ℂ) + Complex.I * (τ : ℂ)) ^ (((-(1 / 2) : ℝ)) : ℂ))) :=
    ((((hT.1.mul hpoly.1).mul (Complex.ofRealCLM.contDiff.comp sechF0_contDiff)).mul hEE.1).mul hq3.1)
  have hfun : stripEdge0 (fun ζ => seedT δ ((seedScale c : ℂ) * (1 - ζ)) * ceR c (1 - ζ)) =
      fun τ : ℝ => ((((seedT δ ((seedScale c : ℂ) * (1 - (0 + Complex.I * (τ : ℂ)))) *
      (((1 : ℂ) - (τ : ℂ) * Complex.I) * ((1 : ℂ) - (τ : ℂ) * Complex.I))) * ((sechF0 τ : ℝ) : ℂ)) *
      Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) * (((1 / c : ℝ) : ℂ) + Complex.I * (τ : ℂ)) ^ (((-(1 / 2) : ℝ)) : ℂ)) := by
    funext τ
    have h1 : (1 : ℂ) - (τ : ℂ) * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this
    have hcl : ((τ : ℂ) * Complex.I) ∈ closedStrip := ⟨by simp, by simp⟩
    have e0 : (0 : ℂ) + Complex.I * (τ : ℂ) = (τ : ℂ) * Complex.I := by ring
    have eb : ((1 / c : ℝ) : ℂ) + 1 - (1 - (τ : ℂ) * Complex.I) = ((1 / c : ℝ) : ℂ) + Complex.I * (τ : ℂ) := by ring
    have ee : (((-(1 / 2) : ℝ)) : ℂ) = -(1 / 2 : ℂ) := by push_cast; ring
    dsimp only [stripEdge0, ceR]
    rw [← sq_mul_uctHCE_eq h1, uctHCE_one_sub_imag, outerHbar_oneSub hcl, eb, ee, e0]
    ring
  exact edge0_of_contDiff_EJ (by rw [hfun]; exact hcd) (by rw [hfun]; exact hEJ)

/-- **(M3) at the right edge** for `ctWg1K .ce`. -/
theorem ctWg1K_ce_edge1 (ε : ℝ) {c : ℝ} (hc : 0 < c) : StripEdge1 (1 / 2 : ℝ) (ctWg1K .ce ε c) := by
  have ha := seedScale_pos hc
  unfold StripEdge1
  refine ((seedT_ceR_stripEdge1 hc 0).sub (seedT_ceR_stripEdge1 hc 1)).of_edge_eq ?_
  funext τ
  dsimp only [stripEdge0]
  have hre : 0 ≤ ((seedScale c : ℂ) * (1 - (τ : ℂ) * Complex.I)).re := by
    rw [re_mul_real]; simp; exact ha.le
  rw [ctWg1K_ce_eq, ctTg1_eq_seedT_sub_re hre]
  ring

/-- **`ctWg1K .ce` satisfies (M1)-(M3)** (`fct:Wce-g1`, `uct:admiss` with `α = 1/2`), for every `c > 0`. -/
theorem ctWg1K_ce_admissible (ε : ℝ) {c : ℝ} (hc : 0 < c) : StripAdmissFullData (1 / 2 : ℝ) (ctWg1K .ce ε c) where
  toStripM1 := ctWg1K_ce_stripM1 ε hc
  holder1 := ctWg1K_ce_holder1 ε hc
  edge0 := ctWg1K_ce_edge0 ε hc
  holder0 := ctWg1K_ce_holder0 ε hc
  edge1 := ctWg1K_ce_edge1 ε hc

/-- info: 'FormalResearch.SignUncertainty.ctWg1K_ce_stripM1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWg1K_ce_stripM1

/-- info: 'FormalResearch.SignUncertainty.ctWg1K_ce_holder0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWg1K_ce_holder0

/-- info: 'FormalResearch.SignUncertainty.ctWg1K_ce_holder1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWg1K_ce_holder1

/-- info: 'FormalResearch.SignUncertainty.ctWg1K_ce_edge0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWg1K_ce_edge0

/-- info: 'FormalResearch.SignUncertainty.ctWg1K_ce_edge1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWg1K_ce_edge1

/-- info: 'FormalResearch.SignUncertainty.ctWg1K_ce_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWg1K_ce_admissible

end FormalResearch.SignUncertainty
