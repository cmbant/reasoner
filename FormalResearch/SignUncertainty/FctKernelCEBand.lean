/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctKernelCEBounds
public import FormalResearch.SignUncertainty.FctKernelBandClass

/-!
# Band facts of the Cohn--Elkies kernel factor `ctHGk .ce ε` (splitting layer)

Paper I, `constant_terms_five.tex`, `fct:splitting` (1): the interior estimates are proved on the strip with the kernel factor
`H_0/G_ε`, and for `H_0 = H_CE` (`ε = -1`) on `Re ζ ∈ [1/8, 7/8]`, where `H_CE/G_-` is zero-free.  This module gives, for the CE factor
`ctHGk .ce ε`, the facts that the star splitting proofs use for `ctHG ε` (nonvanishing, holomorphy on the strip, conjugation symmetry,
the norm formula), from the closed form

  `ctZK .ce _ ζ = ζ² (1-ζ)² uctHCE ζ`,  `uctHCE ζ = π² / (4 sin²(πζ/2))`.

`ctZK .ce` does not depend on `ε`, so every statement holds for all `ε`.

Class: proved (exact algebra and the closed form; no numerical input).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `sin(πζ/2) ≠ 0` on `closedStrip ∖ {0, 1}`: its zeros are the even integers, and `0 ≤ Re ζ ≤ 1` allows only `ζ = 0`. -/
lemma ce_sin_half_ne_zero_strip {ζ : ℂ} (hζ : ζ ∈ closedStrip) (h0 : ζ ≠ 0) :
    Complex.sin (π * ζ / 2) ≠ 0 := by
  intro hs
  obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp hs
  have hζn : ζ = 2 * (n : ℂ) := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    apply mul_right_cancel₀ hπ
    linear_combination 2 * hn
  have hre : ζ.re = 2 * (n : ℝ) := by rw [hζn]; simp
  have hr0 : (0 : ℝ) ≤ ζ.re := hζ.1
  have hr1 : ζ.re ≤ 1 := hζ.2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hn1 : (n : ℝ) < 1 := by linarith
  have hn0' : (0 : ℤ) ≤ n := by exact_mod_cast hn0
  have hn1' : n < 1 := by exact_mod_cast hn1
  have hn : n = 0 := by omega
  apply h0
  rw [hζn, hn]
  simp

/-- `uctHCE ζ ≠ 0` on `closedStrip ∖ {0}`. -/
lemma uctHCE_ne_zero_strip {ζ : ℂ} (hζ : ζ ∈ closedStrip) (h0 : ζ ≠ 0) : uctHCE ζ ≠ 0 := by
  have hs := ce_sin_half_ne_zero_strip hζ h0
  have hpi : (π : ℂ) ^ 2 ≠ 0 := by exact_mod_cast pow_ne_zero 2 Real.pi_ne_zero
  unfold uctHCE
  exact div_ne_zero hpi (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))

/-- **Nonvanishing of the CE factor** on `closedStrip ∖ {0, 1}` (for every `ε`): the CE analogue of `ctHG_ne_zero_of_closed_band`,
here on the whole closed strip, since the closed form has no zero there. -/
lemma ctHGk_ce_ne_zero (ε : ℝ) {ζ : ℂ} (hζ : ζ ∈ closedStrip) (h0 : ζ ≠ 0) (h1 : ζ ≠ 1) :
    ctHGk .ce ε ζ ≠ 0 := by
  have hH := uctHCE_ne_zero_strip hζ h0
  have h1' : (1 - ζ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hz5 : (ζ : ℂ) ^ (5 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h0)
  have hz5' : (1 - ζ) ^ (5 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h1')
  have hnum : ctZK .ce ε ζ * Complex.exp (-outerHbar ζ) ≠ 0 := by
    show ζ ^ 2 * (1 - ζ) ^ 2 * uctHCE ζ * Complex.exp (-outerHbar ζ) ≠ 0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 h1')) hH) (Complex.exp_ne_zero _)
  unfold ctHGk
  exact div_ne_zero hnum (mul_ne_zero hz5 hz5')

/-- `uctHCE` is holomorphic on the open strip (no zero of `sin(πζ/2)` there). -/
lemma differentiableOn_uctHCE : DifferentiableOn ℂ uctHCE strip := by
  intro ζ hζ
  have hζc : ζ ∈ closedStrip := ⟨hζ.1.le, hζ.2.le⟩
  have h0 : ζ ≠ 0 := fun h => by rw [h] at hζ; simp [strip] at hζ
  have hs := ce_sin_half_ne_zero_strip hζc h0
  have hinner : DifferentiableAt ℂ (fun w : ℂ => π * w / 2) ζ := (differentiableAt_id.const_mul _).div_const _
  have hsin : DifferentiableAt ℂ (fun w : ℂ => Complex.sin (π * w / 2)) ζ := hinner.csin
  have hden : DifferentiableAt ℂ (fun w : ℂ => 4 * Complex.sin (π * w / 2) ^ 2) ζ := (hsin.pow 2).const_mul 4
  have hne : 4 * Complex.sin (π * ζ / 2) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)
  exact ((differentiableAt_const ((π : ℂ) ^ 2)).div hden hne).differentiableWithinAt

/-- `ctHGk .ce ε` is holomorphic on the open strip (for every `ε`). -/
lemma ctHGk_ce_differentiableOn (ε : ℝ) : DifferentiableOn ℂ (ctHGk .ce ε) strip := by
  have hZ : DifferentiableOn ℂ (fun ζ : ℂ => ζ ^ 2 * (1 - ζ) ^ 2 * uctHCE ζ) strip := by
    have hA : DifferentiableOn ℂ (fun ζ : ℂ => ζ ^ 2) strip := (differentiableOn_id.pow 2)
    have hB : DifferentiableOn ℂ (fun ζ : ℂ => (1 - ζ) ^ 2) strip :=
      ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).pow 2
    exact (hA.mul hB).mul (differentiableOn_uctHCE)
  have hH : DifferentiableOn ℂ outerHbar strip :=
    differentiableOn_outerH.congr fun z hz => outerHbar_of_mem_strip hz
  have hslit : ∀ ζ ∈ strip, ζ ∈ Complex.slitPlane := fun ζ hζ => Or.inl hζ.1
  have hslit1 : ∀ ζ ∈ strip, 1 - ζ ∈ Complex.slitPlane := fun ζ hζ => Or.inl (by simp; linarith [hζ.2])
  have hp : DifferentiableOn ℂ (fun ζ : ℂ => ζ ^ (5 / 2 : ℂ)) strip :=
    DifferentiableOn.cpow differentiableOn_id (differentiableOn_const _) hslit
  have hq : DifferentiableOn ℂ (fun ζ : ℂ => (1 - ζ) ^ (5 / 2 : ℂ)) strip :=
    DifferentiableOn.cpow (differentiableOn_const _ |>.sub differentiableOn_id) (differentiableOn_const _) hslit1
  unfold ctHGk
  change DifferentiableOn ℂ (fun ζ : ℂ => ζ ^ 2 * (1 - ζ) ^ 2 * uctHCE ζ * Complex.exp (-outerHbar ζ) /
    (ζ ^ (5 / 2 : ℂ) * (1 - ζ) ^ (5 / 2 : ℂ))) strip
  refine ((hZ.mul hH.neg.cexp)).div (hp.mul hq) fun ζ hζ => ?_
  have h1 : ζ ^ (5 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, -⟩
    have := hζ.1; rw [h] at this; simp at this
  have h2 : (1 - ζ) ^ (5 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, -⟩
    have := hζ.2; have h' : ζ = 1 := by linear_combination -h
    rw [h'] at this; simp at this
  exact mul_ne_zero h1 h2

/-- `uctHCE (conj ζ) = conj (uctHCE ζ)`. -/
lemma uctHCE_conj (ζ : ℂ) : uctHCE (starRingEnd ℂ ζ) = starRingEnd ℂ (uctHCE ζ) := by
  have hsin : Complex.sin (π * starRingEnd ℂ ζ / 2) = starRingEnd ℂ (Complex.sin (π * ζ / 2)) := by
    rw [← Complex.sin_conj]; congr 1; simp [map_div₀, map_mul, map_ofNat]
  unfold uctHCE
  rw [hsin]
  simp [map_div₀, map_mul, map_pow, map_ofNat]

/-- `ctZK .ce` commutes with conjugation (for every `ε`, as `ctZK .ce` ignores `ε`). -/
lemma ctZK_ce_conj (ε : ℝ) (ζ : ℂ) :
    ctZK .ce ε (starRingEnd ℂ ζ) = starRingEnd ℂ (ctZK .ce ε ζ) := by
  show (starRingEnd ℂ ζ) ^ 2 * (1 - starRingEnd ℂ ζ) ^ 2 * uctHCE (starRingEnd ℂ ζ) =
    starRingEnd ℂ (ζ ^ 2 * (1 - ζ) ^ 2 * uctHCE ζ)
  rw [uctHCE_conj]
  simp only [map_mul, map_pow, map_sub, map_one]

/-- **Conjugation symmetry of the CE factor** (`ctHG_conj` for `ctHGk .ce`). -/
lemma ctHGk_ce_conj (ε : ℝ) {ζ : ℂ} (hζ : ζ ∈ closedStrip) :
    ctHGk .ce ε (starRingEnd ℂ ζ) = starRingEnd ℂ (ctHGk .ce ε ζ) := by
  have h1 : (1 - ζ) ∈ closedStrip := ⟨by simp [hζ.2], by simp [hζ.1]⟩
  have e : starRingEnd ℂ (5 / 2 : ℂ) = 5 / 2 := by
    rw [map_div₀, map_ofNat (starRingEnd ℂ) 5, map_ofNat (starRingEnd ℂ) 2]
  have c1 : starRingEnd ℂ ζ ^ (5 / 2 : ℂ) = starRingEnd ℂ (ζ ^ (5 / 2 : ℂ)) := by
    have := Complex.conj_cpow ζ (5 / 2 : ℂ) (arg_ne_pi_of_re_nonneg hζ.1)
    rw [e] at this; exact this
  have c2 : (1 - starRingEnd ℂ ζ) ^ (5 / 2 : ℂ) = starRingEnd ℂ ((1 - ζ) ^ (5 / 2 : ℂ)) := by
    have := Complex.conj_cpow (1 - ζ) (5 / 2 : ℂ) (arg_ne_pi_of_re_nonneg h1.1)
    rw [e] at this; simpa using this
  unfold ctHGk
  rw [ctZK_ce_conj, outerHbar_conj hζ, ← map_neg, Complex.exp_conj, c1, c2]
  simp only [map_mul, map_div₀]

/-- **Norm formula of the CE factor** (`ctHG_norm_eq` for `ctHGk .ce`). -/
lemma ctHGk_ce_norm_eq (ε : ℝ) {ζ : ℂ} (h0 : ζ ≠ 0) (h1 : 1 - ζ ≠ 0) :
    ‖ctHGk .ce ε ζ‖ = ‖ctZK .ce ε ζ * Complex.exp (-outerHbar ζ)‖ / (‖ζ‖ ^ (5 / 2 : ℝ) * ‖1 - ζ‖ ^ (5 / 2 : ℝ)) := by
  unfold ctHGk
  rw [norm_div, norm_mul (ζ ^ (5 / 2 : ℂ)), ctHG_norm_cpow h0, ctHG_norm_cpow h1]


/-- `|sin(πt/2)|² = sin²(π Re t/2) + sinh²(π Im t/2)`. -/
lemma norm_sin_half_sq (t : ℂ) :
    ‖Complex.sin (π * t / 2)‖ ^ 2 = Real.sin (π * (t.re / 2)) ^ 2 + Real.sinh (π * (t.im / 2)) ^ 2 := by
  have h := norm_sin_arg_sq (t / 2) 0
  have e1 : (π : ℂ) * (t / 2 - Complex.I * ((0 : ℝ) : ℂ)) = π * t / 2 := by
    simp only [Complex.ofReal_zero, mul_zero, sub_zero]; ring
  rw [e1] at h
  rw [h]
  simp

/-- `sinh a ^ 2 ≤ e^{a}² / 4` for `a ≥ 0`. -/
lemma sinh_sq_le_exp_sq_div_four {a : ℝ} (ha : 0 ≤ a) : Real.sinh a ^ 2 ≤ Real.exp a ^ 2 / 4 := by
  have h1 : Real.sinh a ≤ Real.exp a / 2 := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-a)]
  have h0 : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.mpr ha
  nlinarith

/-- `a^(5/2) = a² a^(1/2)` for `a > 0`. -/
lemma rpow_five_halves {a : ℝ} (ha : 0 < a) : a ^ (5 / 2 : ℝ) = a ^ 2 * a ^ (1 / 2 : ℝ) := by
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_two]

/-- `(a^(1/2))² = a` for `a ≥ 0`. -/
lemma rpow_half_sq {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

/-- `exp(2 log X) = X²` for `X > 0`. -/
lemma exp_two_log {X : ℝ} (hX : 0 < X) : Real.exp (2 * Real.log X) = X ^ 2 := by
  rw [show 2 * Real.log X = Real.log (X ^ 2) by rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]

/-- `sinh x ^ 2 ≤ e^{|x|}² / 4` for every `x`. -/
lemma sinh_sq_le_exp_abs_sq_div_four (x : ℝ) : Real.sinh x ^ 2 ≤ Real.exp |x| ^ 2 / 4 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact sinh_sq_le_exp_sq_div_four h
  · rw [abs_of_nonpos h]
    have := sinh_sq_le_exp_sq_div_four (show 0 ≤ -x by linarith)
    rwa [Real.sinh_neg, neg_sq] at this

/-- `‖uctHCE ζ‖ = π² / (4 |sin(πζ/2)|²)`. -/
lemma norm_uctHCE (ζ : ℂ) : ‖uctHCE ζ‖ = π ^ 2 / (4 * ‖Complex.sin (π * ζ / 2)‖ ^ 2) := by
  unfold uctHCE
  rw [norm_div, norm_mul, norm_pow, norm_pow]
  simp [abs_of_pos Real.pi_pos]

/-- **Large-`|Im|` two-sided bound of the CE factor** (the far half of the band bound, `|Im ζ| ≥ 1`, all `ε`, `Re ζ ∈ [0,1]`):
`c (1+|Im ζ|) e^{-π|Im ζ|} ≤ ‖ctHGk .ce ε ζ‖ ≤ C (1+|Im ζ|) e^{-π|Im ζ|}`. -/
lemma ctHGk_ce_big_two_sided :
    ∃ cB CB : ℝ, 0 < cB ∧ 0 < CB ∧ ∀ ε : ℝ, ∀ t : ℂ, t ∈ closedStrip → 1 ≤ |t.im| →
      cB * (1 + |t.im|) * Real.exp (-(π * |t.im|)) ≤ ‖ctHGk .ce ε t‖ ∧
        ‖ctHGk .ce ε t‖ ≤ CB * (1 + |t.im|) * Real.exp (-(π * |t.im|)) := by
  obtain ⟨Cge, hCge⟩ := re_outerHbar_ge
  obtain ⟨Cbd, hCbd⟩ := re_outerHbar_bound
  refine ⟨π ^ 2 / 128 * Real.exp (-Cbd), 128 * π ^ 2 * Real.exp Cge, by positivity, by positivity,
    fun ε t ht hτ => ?_⟩
  have hτ0 : 1 ≤ |t.im| := hτ
  set τ : ℝ := |t.im| with hτdef
  set X : ℝ := 1 + τ with hXdef
  have hX : 0 < X := by linarith
  have hXτ : X ≤ 2 * τ := by linarith
  have hpi : 3 < π := Real.pi_gt_three
  have hAle : ‖t‖ ≤ X := by
    have := Complex.norm_le_abs_re_add_abs_im t
    have hre : |t.re| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    linarith
  have hBle : ‖1 - t‖ ≤ X := by
    have := Complex.norm_le_abs_re_add_abs_im (1 - t)
    have hre : |(1 - t).re| ≤ 1 := by
      simp only [Complex.sub_re, Complex.one_re]; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hi : |(1 - t).im| = τ := by simp [hτdef]
    linarith
  have hAge : τ ≤ ‖t‖ := by simpa [hτdef] using Complex.abs_im_le_norm t
  have hBge : τ ≤ ‖1 - t‖ := by simpa [hτdef] using Complex.abs_im_le_norm (1 - t)
  have hA0 : 0 < ‖t‖ := by linarith
  have hB0 : 0 < ‖1 - t‖ := by linarith
  have ht0 : t ≠ 0 := by
    intro h; have h' : τ = 0 := by rw [hτdef, h]; simp
    linarith
  have ht1 : 1 - t ≠ 0 := by
    intro h; have h' : t = 1 := by linear_combination -h
    have h'' : τ = 0 := by rw [hτdef, h']; simp
    linarith
  -- the sine factor `S = |sin(πt/2)|²`
  have hS : Real.exp (π * τ) / 16 ≤ ‖Complex.sin (π * t / 2)‖ ^ 2 :=
    exp_pi_div_sixteen_le_norm_sin_sq (ζ := t) (by linarith)
  have hSpos : 0 < ‖Complex.sin (π * t / 2)‖ ^ 2 := lt_of_lt_of_le (by positivity) hS
  have hSup : ‖Complex.sin (π * t / 2)‖ ^ 2 ≤ Real.exp (π * τ) := by
    rw [norm_sin_half_sq]
    have h1 : Real.sin (π * (t.re / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have h2 : Real.sinh (π * (t.im / 2)) ^ 2 ≤ Real.exp |π * (t.im / 2)| ^ 2 / 4 :=
      sinh_sq_le_exp_abs_sq_div_four _
    have habs : |π * (t.im / 2)| = π * (τ / 2) := by
      rw [hτdef, abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_two]
    rw [habs] at h2
    have h3 : Real.exp (π * (τ / 2)) ^ 2 = Real.exp (π * τ) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : 4 / 3 ≤ Real.exp (π * τ) := by
      have hπτ : 3 ≤ π * τ := le_trans (by linarith) (le_mul_of_one_le_right (by positivity) hτ0)
      have h5 : Real.exp 3 ≤ Real.exp (π * τ) := Real.exp_le_exp.mpr hπτ
      have h6 : (4 : ℝ) / 3 ≤ Real.exp 3 := by
        have := Real.add_one_le_exp 3; linarith
      linarith
    rw [h3] at h2
    linarith
  -- the outer factor
  have hu := hCge t ht
  have hv := hCbd t ht
  have hRe_hi : -(outerHbar t).re ≤ 2 * Real.log X + Cge := by
    have hl : Real.log (1 + |t.im|) = Real.log X := rfl
    rw [hl] at hu; linarith
  have hRe_lo : 2 * Real.log X - Cbd ≤ -(outerHbar t).re := by
    have hl : Real.log (1 + |t.im|) = Real.log X := rfl
    rw [hl] at hv; linarith
  have hEhi : Real.exp (-(outerHbar t).re) ≤ X ^ 2 * Real.exp Cge := by
    calc Real.exp (-(outerHbar t).re) ≤ Real.exp (2 * Real.log X + Cge) := Real.exp_le_exp.mpr hRe_hi
      _ = X ^ 2 * Real.exp Cge := by rw [Real.exp_add, exp_two_log hX]
  have hElo : X ^ 2 * Real.exp (-Cbd) ≤ Real.exp (-(outerHbar t).re) := by
    calc X ^ 2 * Real.exp (-Cbd) = Real.exp (2 * Real.log X - Cbd) := by
          rw [sub_eq_add_neg, Real.exp_add, exp_two_log hX]
      _ ≤ Real.exp (-(outerHbar t).re) := Real.exp_le_exp.mpr hRe_lo
  -- the norm, as `(π²/(4S)) E / √(AB)`
  have hnorm := ctHGk_ce_norm_eq ε ht0 ht1
  have hZn : ‖ctZK .ce ε t * Complex.exp (-outerHbar t)‖ =
      ‖t‖ ^ 2 * ‖1 - t‖ ^ 2 * (π ^ 2 / (4 * ‖Complex.sin (π * t / 2)‖ ^ 2)) * Real.exp (-(outerHbar t).re) := by
    show ‖t ^ 2 * (1 - t) ^ 2 * uctHCE t * Complex.exp (-outerHbar t)‖ = _
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_uctHCE, Complex.norm_exp, Complex.neg_re]
  have hu2 := rpow_half_sq hA0.le
  have hv2 := rpow_half_sq hB0.le
  set u : ℝ := ‖t‖ ^ (1 / 2 : ℝ) with hu_def
  set v : ℝ := ‖1 - t‖ ^ (1 / 2 : ℝ) with hv_def
  have hu0 : 0 < u := Real.rpow_pos_of_pos hA0 _
  have hv0 : 0 < v := Real.rpow_pos_of_pos hB0 _
  have hKey : ‖ctHGk .ce ε t‖ = (π ^ 2 / (4 * ‖Complex.sin (π * t / 2)‖ ^ 2)) * Real.exp (-(outerHbar t).re) / (u * v) := by
    rw [hnorm, hZn, rpow_five_halves hA0, rpow_five_halves hB0]
    field_simp
    ring
  -- `τ ≤ u v ≤ X`, from `(uv)² = ‖t‖ ‖1-t‖ ∈ [τ², X²]`
  have hprod : (u * v) ^ 2 = ‖t‖ * ‖1 - t‖ := by rw [mul_pow, hu2, hv2]
  have hUV_lo : τ ≤ u * v := by
    have h1 : τ ^ 2 ≤ (u * v) ^ 2 := by
      rw [hprod, pow_two]; exact mul_le_mul hAge hBge (by linarith) (norm_nonneg _)
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_pos hu0 hv0).le h1
  have hUV_hi : u * v ≤ X := by
    have h1 : (u * v) ^ 2 ≤ X ^ 2 := by
      rw [hprod, pow_two]; exact mul_le_mul hAle hBle (norm_nonneg _) hX.le
    exact le_of_pow_le_pow_left₀ two_ne_zero hX.le h1
  have hτpos : 0 < τ := by linarith
  have hd_lo : 1 / X ≤ 1 / (u * v) := one_div_le_one_div_of_le (mul_pos hu0 hv0) hUV_hi
  have hd_hi : 1 / (u * v) ≤ 1 / τ := one_div_le_one_div_of_le hτpos hUV_lo
  -- the sine factor
  have hexp_pos : 0 < Real.exp (π * τ) := Real.exp_pos _
  have hS_lo : Real.exp (-(π * τ)) ≤ 1 / ‖Complex.sin (π * t / 2)‖ ^ 2 := by
    rw [le_div_iff₀ hSpos]
    calc Real.exp (-(π * τ)) * ‖Complex.sin (π * t / 2)‖ ^ 2 ≤ Real.exp (-(π * τ)) * Real.exp (π * τ) :=
          mul_le_mul_of_nonneg_left hSup (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hS_hi : 1 / ‖Complex.sin (π * t / 2)‖ ^ 2 ≤ 16 * Real.exp (-(π * τ)) := by
    rw [div_le_iff₀ hSpos]
    have hprod1 : Real.exp (-(π * τ)) * Real.exp (π * τ) = 1 := by rw [← Real.exp_add]; simp
    calc (1 : ℝ) = 16 * Real.exp (-(π * τ)) * (Real.exp (π * τ) / 16) := by
          rw [show 16 * Real.exp (-(π * τ)) * (Real.exp (π * τ) / 16) =
            Real.exp (-(π * τ)) * Real.exp (π * τ) by ring]
          exact hprod1.symm
      _ ≤ 16 * Real.exp (-(π * τ)) * ‖Complex.sin (π * t / 2)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hS (by positivity)
  have hform : π ^ 2 / (4 * ‖Complex.sin (π * t / 2)‖ ^ 2) * Real.exp (-(outerHbar t).re) / (u * v) =
      (π ^ 2 / 4) * (1 / ‖Complex.sin (π * t / 2)‖ ^ 2) * Real.exp (-(outerHbar t).re) * (1 / (u * v)) := by
    field_simp
  rw [hKey, hform]
  have hpi4 : 0 < π ^ 2 / 4 := by positivity
  constructor
  · -- lower bound
    have hL : (π ^ 2 / 4) * Real.exp (-(π * τ)) * (X ^ 2 * Real.exp (-Cbd)) * (1 / X) ≤
        (π ^ 2 / 4) * (1 / ‖Complex.sin (π * t / 2)‖ ^ 2) * Real.exp (-(outerHbar t).re) * (1 / (u * v)) := by
      apply mul_le_mul _ hd_lo (by positivity) (by positivity)
      apply mul_le_mul _ hElo (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hS_lo hpi4.le
    have hEq : (π ^ 2 / 4) * Real.exp (-(π * τ)) * (X ^ 2 * Real.exp (-Cbd)) * (1 / X) =
        π ^ 2 / 128 * Real.exp (-Cbd) * X * Real.exp (-(π * τ)) * 32 := by
      field_simp; ring
    have hpos : 0 ≤ π ^ 2 / 128 * Real.exp (-Cbd) * X * Real.exp (-(π * τ)) := by positivity
    linarith [hL, hEq, hpos]
  · -- upper bound
    have hU : (π ^ 2 / 4) * (1 / ‖Complex.sin (π * t / 2)‖ ^ 2) * Real.exp (-(outerHbar t).re) * (1 / (u * v)) ≤
        (π ^ 2 / 4) * (16 * Real.exp (-(π * τ))) * (X ^ 2 * Real.exp Cge) * (1 / τ) := by
      apply mul_le_mul _ hd_hi (by positivity) (by positivity)
      apply mul_le_mul _ hEhi (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_left hS_hi hpi4.le
    have hX2 : X ^ 2 / τ ≤ 2 * X := by
      rw [div_le_iff₀ hτpos, pow_two]
      calc X * X ≤ X * (2 * τ) := mul_le_mul_of_nonneg_left hXτ hX.le
        _ = 2 * X * τ := by ring
    have hEq : (π ^ 2 / 4) * (16 * Real.exp (-(π * τ))) * (X ^ 2 * Real.exp Cge) * (1 / τ) =
        4 * π ^ 2 * Real.exp Cge * Real.exp (-(π * τ)) * (X ^ 2 / τ) := by
      field_simp; ring
    have hpos : 0 ≤ 4 * π ^ 2 * Real.exp Cge * Real.exp (-(π * τ)) := by positivity
    have hX : 0 ≤ X := hX.le
    have hfin : 4 * π ^ 2 * Real.exp Cge * Real.exp (-(π * τ)) * (X ^ 2 / τ) ≤
        4 * π ^ 2 * Real.exp Cge * Real.exp (-(π * τ)) * (2 * X) :=
      mul_le_mul_of_nonneg_left hX2 hpos
    have hgoal : 4 * π ^ 2 * Real.exp Cge * Real.exp (-(π * τ)) * (2 * X) ≤
        128 * π ^ 2 * Real.exp Cge * X * Real.exp (-(π * τ)) := by
      have hM : 0 ≤ π ^ 2 * Real.exp Cge * Real.exp (-(π * τ)) * X := by positivity
      linarith [hM]
    linarith [hU, hEq, hfin, hgoal]

/-- The compact box `{1/4 ≤ Re ≤ 15/32, |Im| ≤ 1}` of the band, as the image of a product of intervals. -/
noncomputable def ceBox : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) '' (Set.Icc (1 / 4 : ℝ) (15 / 32) ×ˢ Set.Icc (-1 : ℝ) 1)

lemma ceBox_compact : IsCompact ceBox :=
  (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

lemma ceBox_mem {t : ℂ} (h1 : 1 / 4 ≤ t.re) (h2 : t.re ≤ 15 / 32) (h3 : |t.im| ≤ 1) : t ∈ ceBox :=
  ⟨(t.re, t.im), ⟨⟨h1, h2⟩, ⟨(abs_le.mp h3).1, (abs_le.mp h3).2⟩⟩, Complex.re_add_im t⟩

lemma ceBox_re {x : ℂ} (hx : x ∈ ceBox) : 1 / 4 ≤ x.re ∧ x.re ≤ 15 / 32 := by
  obtain ⟨p, ⟨hp1, _⟩, rfl⟩ := hx
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor <;> linarith [hp1.1, hp1.2]

/-- **Compact part of the band bound.** On `{1/4 ≤ Re ≤ 15/32, |Im| ≤ 1}` the CE factor is bounded above and below by positive
constants (uniform in `ε`, since `ctZK .ce` does not depend on `ε`). -/
lemma ctHGk_ce_small_band :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ ε : ℝ, ∀ t : ℂ, t ∈ closedStrip → 1 / 4 ≤ t.re → t.re ≤ 15 / 32 → |t.im| ≤ 1 →
      m ≤ ‖ctHGk .ce ε t‖ ∧ ‖ctHGk .ce ε t‖ ≤ M := by
  have hKne : ceBox.Nonempty := ⟨((1 / 4 : ℝ) : ℂ), ceBox_mem (by simp) (by norm_num) (by simp)⟩
  have hKS : ∀ x ∈ ceBox, x ∈ closedStrip ∧ x ≠ 0 ∧ x ≠ 1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := ceBox_re hx
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · intro h0; rw [h0] at h1; simp at h1; norm_num at h1
    · intro h0; rw [h0] at h2; simp at h2; norm_num at h2
  have hcont : ContinuousOn (fun x => ‖ctHGk .ce (-1) x‖) ceBox := by
    have hc : ContinuousOn (ctHGk .ce (-1)) ceBox :=
      ctHGk_ce_continuousOn.mono fun x hx => hKS x hx
    exact hc.norm
  obtain ⟨t0, ht0, hmin⟩ := ceBox_compact.exists_isMinOn hKne hcont
  obtain ⟨t1, ht1, hmax⟩ := ceBox_compact.exists_isMaxOn hKne hcont
  have hpos0 : 0 < ‖ctHGk .ce (-1) t0‖ :=
    norm_pos_iff.mpr (ctHGk_ce_ne_zero (-1) (hKS t0 ht0).1 (hKS t0 ht0).2.1 (hKS t0 ht0).2.2)
  have hpos1 : 0 < ‖ctHGk .ce (-1) t1‖ :=
    norm_pos_iff.mpr (ctHGk_ce_ne_zero (-1) (hKS t1 ht1).1 (hKS t1 ht1).2.1 (hKS t1 ht1).2.2)
  refine ⟨‖ctHGk .ce (-1) t0‖, ‖ctHGk .ce (-1) t1‖, hpos0, hpos1, fun ε t ht h1 h2 h3 => ?_⟩
  have hmemt : t ∈ ceBox := ceBox_mem h1 h2 h3
  exact ⟨hmin hmemt, hmax hmemt⟩

/-- **The band two-sided bound of the CE factor** (the CE analogue of `ctHG_band_two_sided`): the same two clauses, for all `ε`. -/
lemma ctHGk_ce_band_two_sided :
    ∃ cHG CHG : ℝ, 0 < cHG ∧ 0 < CHG ∧
      (∀ ε : ℝ, ∀ t : ℂ, t ∈ closedStrip → 1 / 4 ≤ t.re → t.re ≤ 15 / 32 →
        cHG * (1 + |t.im|) * Real.exp (-(π * |t.im|)) ≤ ‖ctHGk .ce ε t‖ ∧
          ‖ctHGk .ce ε t‖ ≤ CHG * (1 + |t.im|) * Real.exp (-(π * |t.im|))) ∧
      (∀ ε : ℝ, ∀ t : ℂ, t ∈ closedStrip → t.re ≤ 15 / 32 → 1 ≤ |t.im| →
        cHG * (1 + |t.im|) * Real.exp (-(π * |t.im|)) ≤ ‖ctHGk .ce ε t‖ ∧
          ‖ctHGk .ce ε t‖ ≤ CHG * (1 + |t.im|) * Real.exp (-(π * |t.im|))) := by
  obtain ⟨cB, CB, hcB, hCB, hbig⟩ := ctHGk_ce_big_two_sided
  obtain ⟨m, M, hm, hM, hsmall⟩ := ctHGk_ce_small_band
  -- for `0 ≤ τ ≤ 1`: `e^{-π} ≤ (1+τ) e^{-πτ} ≤ 1`
  have hw : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      Real.exp (-π) ≤ (1 + τ) * Real.exp (-(π * τ)) ∧ (1 + τ) * Real.exp (-(π * τ)) ≤ 1 := by
    intro τ h0 h1
    have hpi1 : 1 ≤ π := by linarith [Real.pi_gt_three]
    constructor
    · have e1 : Real.exp (-π) ≤ Real.exp (-(π * τ)) := Real.exp_le_exp.mpr (by nlinarith)
      have e2 : Real.exp (-π) ≤ (1 + τ) * Real.exp (-π) := by
        have : 0 ≤ Real.exp (-π) := (Real.exp_pos _).le
        nlinarith
      exact e2.trans (mul_le_mul_of_nonneg_left e1 (by linarith))
    · have h2 : 1 + τ ≤ Real.exp (π * τ) := by
        have := Real.add_one_le_exp (π * τ)
        nlinarith
      have h3 : (1 + τ) * Real.exp (-(π * τ)) ≤ Real.exp (π * τ) * Real.exp (-(π * τ)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
      exact h3
  have hexpπ : Real.exp π * Real.exp (-π) = 1 := by rw [← Real.exp_add]; simp
  refine ⟨min cB m, max CB (M * Real.exp π), lt_min hcB hm, lt_max_of_lt_left hCB, ?_, ?_⟩
  · intro ε t ht h1 h2
    rcases le_or_gt 1 |t.im| with hτ | hτ
    · obtain ⟨hl, hu⟩ := hbig ε t ht hτ
      have hw0 : 0 ≤ (1 + |t.im|) * Real.exp (-(π * |t.im|)) := by positivity
      constructor
      · calc min cB m * (1 + |t.im|) * Real.exp (-(π * |t.im|))
            = min cB m * ((1 + |t.im|) * Real.exp (-(π * |t.im|))) := by ring
          _ ≤ cB * ((1 + |t.im|) * Real.exp (-(π * |t.im|))) :=
              mul_le_mul_of_nonneg_right (min_le_left cB m) hw0
          _ = cB * (1 + |t.im|) * Real.exp (-(π * |t.im|)) := by ring
          _ ≤ _ := hl
      · calc ‖ctHGk .ce ε t‖ ≤ CB * (1 + |t.im|) * Real.exp (-(π * |t.im|)) := hu
          _ = CB * ((1 + |t.im|) * Real.exp (-(π * |t.im|))) := by ring
          _ ≤ max CB (M * Real.exp π) * ((1 + |t.im|) * Real.exp (-(π * |t.im|))) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
          _ = max CB (M * Real.exp π) * (1 + |t.im|) * Real.exp (-(π * |t.im|)) := by ring
    · have hτ' : 0 ≤ |t.im| := abs_nonneg _
      obtain ⟨hs1, hs2⟩ := hsmall ε t ht h1 h2 hτ.le
      obtain ⟨hw1, hw2⟩ := hw |t.im| hτ' hτ.le
      have hw0 : 0 ≤ (1 + |t.im|) * Real.exp (-(π * |t.im|)) := by positivity
      constructor
      · calc min cB m * (1 + |t.im|) * Real.exp (-(π * |t.im|))
            = min cB m * ((1 + |t.im|) * Real.exp (-(π * |t.im|))) := by ring
          _ ≤ m * 1 := mul_le_mul (min_le_right cB m) hw2 hw0 hm.le
          _ = m := mul_one m
          _ ≤ _ := hs1
      · calc ‖ctHGk .ce ε t‖ ≤ M := hs2
          _ = (M * Real.exp π) * Real.exp (-π) := by rw [mul_assoc, hexpπ, mul_one]
          _ ≤ (M * Real.exp π) * ((1 + |t.im|) * Real.exp (-(π * |t.im|))) :=
              mul_le_mul_of_nonneg_left hw1 (by positivity)
          _ ≤ max CB (M * Real.exp π) * ((1 + |t.im|) * Real.exp (-(π * |t.im|))) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hw0
          _ = max CB (M * Real.exp π) * (1 + |t.im|) * Real.exp (-(π * |t.im|)) := by ring
  · intro ε t ht h1 h2
    obtain ⟨hl, hu⟩ := hbig ε t ht h2
    have hw0 : 0 ≤ (1 + |t.im|) * Real.exp (-(π * |t.im|)) := by positivity
    constructor
    · calc min cB m * (1 + |t.im|) * Real.exp (-(π * |t.im|))
          = min cB m * ((1 + |t.im|) * Real.exp (-(π * |t.im|))) := by ring
        _ ≤ cB * ((1 + |t.im|) * Real.exp (-(π * |t.im|))) :=
            mul_le_mul_of_nonneg_right (min_le_left cB m) hw0
        _ = cB * (1 + |t.im|) * Real.exp (-(π * |t.im|)) := by ring
        _ ≤ _ := hl
    · calc ‖ctHGk .ce ε t‖ ≤ CB * (1 + |t.im|) * Real.exp (-(π * |t.im|)) := hu
        _ = CB * ((1 + |t.im|) * Real.exp (-(π * |t.im|))) := by ring
        _ ≤ max CB (M * Real.exp π) * ((1 + |t.im|) * Real.exp (-(π * |t.im|))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
        _ = max CB (M * Real.exp π) * (1 + |t.im|) * Real.exp (-(π * |t.im|)) := by ring

/-- `sincInv` has a positive lower bound on the disk of radius `π/8` (it is holomorphic there and equals `1` at `0`). -/
lemma sincInv_norm_lower_small : ∃ c : ℝ, 0 < c ∧ ∀ w : ℂ, ‖w‖ ≤ π / 8 → c ≤ ‖sincInv w‖ := by
  have hpi3 : 3 < π := Real.pi_gt_three
  have hdiff : ∀ w ∈ Metric.closedBall (0 : ℂ) (π / 8), DifferentiableAt ℂ sincInv w := by
    intro w hw
    apply differentiableAt_sincInv
    intro n hn hwn
    have hw' : ‖w‖ ≤ π / 8 := by simpa using hw
    have hnorm : ‖w‖ = |(n : ℝ)| * π := by
      rw [hwn]; simp [abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      have : ((1 : ℤ) : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast this
      simpa [Int.cast_abs] using this
    nlinarith [Real.pi_pos]
  have hne : ∀ w ∈ Metric.closedBall (0 : ℂ) (π / 8), sincInv w ≠ 0 := by
    intro w hw
    have hw' : ‖w‖ ≤ π / 8 := by simpa using hw
    by_cases h0 : w = 0
    · rw [h0, sincInv_zero]; norm_num
    · rw [sincInv_of_ne h0]
      have hs : Complex.sin w ≠ 0 := by
        intro hs
        obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp hs
        have hn0 : n ≠ 0 := by
          rintro rfl; apply h0; rw [hn]; simp
        have : ‖w‖ = |(n : ℝ)| * π := by
          rw [hn]; simp [abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs]
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
          have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
          have : ((1 : ℤ) : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast this
          simpa [Int.cast_abs] using this
        nlinarith [Real.pi_pos]
      exact div_ne_zero h0 hs
  have hcont : ContinuousOn sincInv (Metric.closedBall (0 : ℂ) (π / 8)) :=
    fun w hw => (hdiff w hw).continuousAt.continuousWithinAt
  have hK : IsCompact (Metric.closedBall (0 : ℂ) (π / 8)) := isCompact_closedBall _ _
  obtain ⟨w0, hw0, hmin⟩ := hK.exists_isMinOn ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hcont.norm
  refine ⟨‖sincInv w0‖, norm_pos_iff.mpr (hne w0 hw0), fun w hw => ?_⟩
  exact hmin (show w ∈ Metric.closedBall (0 : ℂ) (π / 8) by simpa using hw)

/-- `|sin(πζ/2)|² ≤ C ‖ζ‖²` for `‖ζ‖ ≤ 1/4`. -/
lemma norm_sin_half_sq_le_small : ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 4 →
    ‖Complex.sin (π * ζ / 2)‖ ^ 2 ≤ C * ‖ζ‖ ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := sincInv_norm_lower_small
  refine ⟨(π ^ 2 / 4) / c ^ 2, by positivity, fun ζ hζ => ?_⟩
  set w : ℂ := π * ζ / 2 with hw
  have hw8 : ‖w‖ ≤ π / 8 := by
    rw [hw, norm_div, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
    nlinarith [Real.pi_pos]
  by_cases h0 : ζ = 0
  · subst h0; rw [hw]; simp
  have hwne : w ≠ 0 := by
    intro h
    have : π * ζ = 0 := by rw [hw] at h; linear_combination 2 * h
    rcases mul_eq_zero.mp this with h' | h'
    · exact Real.pi_ne_zero (by exact_mod_cast h')
    · exact h0 h'
  have hsi : sincInv w = w / Complex.sin w := sincInv_of_ne hwne
  have hlw := hlow w hw8
  rw [hsi, norm_div] at hlw
  -- `‖sin w‖ ≤ ‖w‖ / c`
  have hsin : ‖Complex.sin w‖ ≤ ‖w‖ / c := by
    have hpos : 0 < ‖Complex.sin w‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (Complex.sin w)) with h | h
      · exfalso; rw [← h, div_zero] at hlw; linarith
      · exact h
    rw [le_div_iff₀ hc]
    have : c * ‖Complex.sin w‖ ≤ ‖w‖ := by
      have := (le_div_iff₀ hpos).mp hlw
      linarith
    linarith
  have hsq : ‖Complex.sin w‖ ^ 2 ≤ (‖w‖ / c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsin 2
  have hwn : ‖w‖ = π / 2 * ‖ζ‖ := by
    rw [hw, norm_div, norm_mul]; simp [abs_of_pos Real.pi_pos]; ring
  have hsin_eq : ‖Complex.sin (π * ζ / 2)‖ = ‖Complex.sin w‖ := rfl
  rw [hsin_eq]
  calc ‖Complex.sin w‖ ^ 2 ≤ (‖w‖ / c) ^ 2 := hsq
    _ = (π ^ 2 / 4) / c ^ 2 * ‖ζ‖ ^ 2 := by rw [div_pow, hwn]; ring

/-- **Inverse near-zero bound of the CE factor** (the CE analogue of `ctHG_inv_near_zero`, for every `ε`). -/
lemma ctHGk_ce_inv_near (ε : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ ∈ closedStrip, ζ ≠ 0 → ‖ζ‖ ≤ 1 / 4 →
    ‖(ctHGk .ce ε ζ)⁻¹‖ ≤ M * ‖ζ‖ ^ (5 / 2 : ℝ) := by
  obtain ⟨C, hC, hsin⟩ := norm_sin_half_sq_le_small
  obtain ⟨Cbd, hCbd⟩ := re_outerHbar_bound
  refine ⟨8 * C * Real.exp Cbd / π ^ 2, by positivity, fun ζ hζ h0 hζn => ?_⟩
  have hA0 : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
  have h1 : 1 - ζ ≠ 0 := by
    intro h; have : ζ = 1 := by linear_combination -h
    rw [this] at hζn; norm_num at hζn
  have hB : ‖1 - ζ‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) ζ
    simp only [norm_one] at this
    linarith
  have hB0 : 0 < ‖1 - ζ‖ := norm_pos_iff.mpr h1
  have hnorm := ctHGk_ce_norm_eq ε h0 h1
  have hZn : ‖ctZK .ce ε ζ * Complex.exp (-outerHbar ζ)‖ =
      ‖ζ‖ ^ 2 * ‖1 - ζ‖ ^ 2 * (π ^ 2 / (4 * ‖Complex.sin (π * ζ / 2)‖ ^ 2)) * Real.exp (-(outerHbar ζ).re) := by
    show ‖ζ ^ 2 * (1 - ζ) ^ 2 * uctHCE ζ * Complex.exp (-outerHbar ζ)‖ = _
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_uctHCE, Complex.norm_exp, Complex.neg_re]
  -- `e^{Cbd} E ≥ 1` for `E = exp(-Re h)`
  have hQ : 1 ≤ Real.exp Cbd * Real.exp (-(outerHbar ζ).re) := by
    have hv := hCbd ζ hζ
    have hlog : 0 ≤ Real.log (1 + |ζ.im|) := Real.log_nonneg (by linarith [abs_nonneg ζ.im])
    rw [← Real.exp_add]
    apply Real.one_le_exp
    linarith
  have hEpos : 0 < Real.exp (-(outerHbar ζ).re) := Real.exp_pos _
  -- the main computation: `‖(ctHGk)⁻¹‖ = u v (4S) / (π² E)`, with `u = A^{1/2}`, `v = B^{1/2}`, `S = |sin(πζ/2)|²`
  rw [norm_inv, hnorm, hZn, inv_div, rpow_five_halves hA0, rpow_five_halves hB0]
  set u : ℝ := ‖ζ‖ ^ (1 / 2 : ℝ) with hu_def
  set v : ℝ := ‖1 - ζ‖ ^ (1 / 2 : ℝ) with hv_def
  set S : ℝ := ‖Complex.sin (π * ζ / 2)‖ ^ 2 with hS_def
  set E : ℝ := Real.exp (-(outerHbar ζ).re) with hE_def
  have hu0 : 0 ≤ u := Real.rpow_nonneg hA0.le _
  have hv0 : 0 ≤ v := Real.rpow_nonneg hB0.le _
  have hv2 : v ≤ 2 := by
    have hsq : v ^ 2 = ‖1 - ζ‖ := rpow_half_sq hB0.le
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by rw [hsq]; linarith)
  have hSle : S ≤ C * ‖ζ‖ ^ 2 := hsin ζ hζn
  have hpi2 : 0 < π ^ 2 := by positivity
  have hEpos' : 0 < E := hEpos
  have hL : ‖ζ‖ ^ 2 * u * (‖1 - ζ‖ ^ 2 * v) / (‖ζ‖ ^ 2 * ‖1 - ζ‖ ^ 2 * (π ^ 2 / (4 * S)) * E) =
      u * v * (4 * S) / (π ^ 2 * E) := by
    have hS0 : S ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (ce_sin_half_ne_zero_strip hζ h0))
    have hB2 : ‖1 - ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 hB0.ne'
    have hA2 : ‖ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 hA0.ne'
    field_simp
  rw [hL, div_le_iff₀ (by positivity : (0 : ℝ) < π ^ 2 * E)]
  have hM : (8 * C * Real.exp Cbd / π ^ 2) * (‖ζ‖ ^ 2 * u) * (π ^ 2 * E) = 8 * C * ‖ζ‖ ^ 2 * u * (Real.exp Cbd * E) := by
    field_simp
  have hQ' : 1 ≤ Real.exp Cbd * E := hQ
  calc u * v * (4 * S) ≤ u * 2 * (4 * S) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hv2 hu0
    _ = 8 * (u * S) := by ring
    _ ≤ 8 * (u * (C * ‖ζ‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hSle hu0
    _ = 8 * C * ‖ζ‖ ^ 2 * u := by ring
    _ ≤ 8 * C * ‖ζ‖ ^ 2 * u * (Real.exp Cbd * E) := by
        apply le_mul_of_one_le_right (by positivity) hQ'
    _ = (8 * C * Real.exp Cbd / π ^ 2) * (‖ζ‖ ^ 2 * u) * (π ^ 2 * E) := hM.symm

/-- **The CE kernel-factor facts** (`KernelBandFacts .ce`), for every `ε` (`ctZK .ce` does not depend on `ε`). -/
instance ceBandFacts : KernelBandFacts .ce :=
  { cont := fun _ => ctHGk_ce_continuousOn
    diff := fun ε => ctHGk_ce_differentiableOn ε
    conj := fun ε _ hζ => ctHGk_ce_conj ε hζ
    norm_eq := fun ε _ h0 h1 => ctHGk_ce_norm_eq ε h0 h1
    ne_band := fun ε _ h0 h1 => ctHGk_ce_ne_zero ε ⟨h0.le, by linarith⟩
      (fun h => by rw [h] at h0; simp at h0) (fun h => by rw [h] at h1; norm_num at h1)
    ne_closed := fun ε _ h0 h1 h2 => ctHGk_ce_ne_zero ε ⟨h0, by linarith⟩ h2
      (fun h => by rw [h] at h1; norm_num at h1)
    near := fun _ => ctHGk_ce_near
    far := fun _ => ctHGk_ce_far
    band := ctHGk_ce_band_two_sided
    inv_near := fun ε => ctHGk_ce_inv_near ε }

end FormalResearch.SignUncertainty
