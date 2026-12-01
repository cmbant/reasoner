/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatW
public import FormalResearch.SignUncertainty.FctQLam
public import FormalResearch.SignUncertainty.FctCEPairWarp
public import FormalResearch.SignUncertainty.FctEJCE
public import FormalResearch.SignUncertainty.FctWinDefsK
public import FormalResearch.SignUncertainty.FctWarpSplitErrors
public import FormalResearch.SignUncertainty.UctSeedWHolder

/-!
# Admissibility of the CE warp multiplier `ctWwarpK .ce` (`fct:Wce-warp`, `uct:admiss`)

The CE multiplier `W̃_{-h}^{warp}(ζ) = C Φ̂(ζ) D(ζ) (H_CE/G_-)(ζ) q_λ(1-ζ)` has no reflection symmetry (the right factor is `q_λ`, not `Φ̂`), and its literal
product is `0 · ∞` at the corner `ζ = 1` (`G_-^{-1} ~ (1-ζ)^{-1/2}`, `q_λ(1-ζ) ~ (1-ζ)^{1/2}`); `ctWwarpK .ce` therefore carries the continuous extension
`ctWceCorner` there.  Mirror image of the Fourier-side form `whatMul` (`FctHhatW`): `ctWwarpK_ce_eq_neg_whatMul` : `W(ζ) = -whatMul c Φ D (1-ζ)` on `S̄`.

* `ctWceCorner_eq`, `ctWwarpK_ce_eq_neg_whatMul`: the identification.
* `ctWwarpK_ce_stripM1`: `StripM1 (ctWwarpK .ce ...)` (from `whatMul_stripM1` by reflection).
* `ctWwarpK_ce_holder0`, `ctWwarpK_ce_holder1`: (M2) at `0` and at `1` (`whatMul_holder0`: holomorphic germ `whatGerm` at `0`, `D = 1 + O(ζ²)`).
* `qLam_right_EJ`, `ctWwarpK_ce_edge0`: (M3) at the left edge (the star argument with `q_λ(1-iτ)` for `Φ̂(1-iτ)`).
* `ctWwarpK_ce_admissible`: `StripAdmissFullData (1/2) (ctWwarpK .ce ...)`, given the left-edge condition (M3) of `whatMul` (the right edge of `W`,
  `W(1-iτ) = -whatMul(iτ)`: the factors `Φ̂(1-iτ)`, `D(iτ)`, `H_CE(1-iτ) = π²/(4cosh²(πτ/2))`, `e^{-h(iτ)}`, `(1-iτ)^{-1/2}(λ+iτ)^{-1/2}` are `C²` on `ℝ`
  with the graded envelopes; not yet formalised).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

lemma uctCAi_mul_cast (c : ℝ) :
    ((uctCAi * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) = -((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) := by
  rw [show uctCAi * c ^ (-(5 / 6 : ℝ)) = -(|uctCAi| * c ^ (-(5 / 6 : ℝ))) by rw [← neg_mul, ← uctCAi_eq_neg_abs]]
  push_cast; ring

lemma ctWceCorner_eq (c : ℝ) (Φ D : ℂ → ℂ) : ctWceCorner Φ D c = -whatMul c Φ D 0 := by
  unfold ctWceCorner whatMul
  rw [uctCAi_mul_cast]
  simp only [sub_zero]
  ring

/-- **The CE warp multiplier is the reflection of the regularised Fourier-side form**: `W(ζ) = -whatMul c Φ D (1-ζ)` on `S̄`. -/
lemma ctWwarpK_ce_eq_neg_whatMul {c : ℝ} (hc : 0 < c) {PhiHat D : ℝ → ℝ → ℂ → ℂ} (hD : CompData (D (-1) c))
    {ζ : ℂ} (hζ : ζ ∈ closedStrip) :
    ctWwarpK .ce PhiHat D (-1) c ζ = -whatMul c (PhiHat (-1) c) (D (-1) c) (1 - ζ) := by
  by_cases h1 : ζ = 1
  · subst h1
    simp only [ctWwarpK, ite_true, sub_self, ctWceCorner_eq]
  rw [ctWwarpK_of_ne_one _ _ _ _ _ h1]
  have h1cl : (1 - ζ) ∈ closedStrip := ⟨by simp [hζ.2], by simp [hζ.1]⟩
  by_cases h0 : ζ = 0
  · subst h0
    simp [whatMul, ctHGk]
  have hne1 : (1 - ζ) ≠ 1 := fun h => h0 (by linear_combination -h)
  have hne0 : (1 - ζ) ≠ 0 := fun h => h1 (by linear_combination -h)
  rw [whatMul_eq hc _ _ h1cl hne0 hne1, sub_sub_cancel, hD.sym ζ hζ]
  unfold ctRightK qLam qLamC
  rw [uctCAi_mul_cast]
  ring

/-- The data `HatSplitData` of the Fourier-side multiplier from `SplittingData`. -/
lemma SplittingData.toHat {Φ : ℂ → ℂ} (hΦ : SplittingData Φ) : HatSplitData Φ where
  hol := hΦ.hol
  cont := hΦ.cont
  conj := hΦ.conj
  cubic := by obtain ⟨M, hM, -, hc, -⟩ := hΦ.bounds; exact ⟨M, hM, hc⟩
  loglog := by obtain ⟨M, hM, hl, -⟩ := hΦ.bounds; exact ⟨M, hM, hl⟩

/-- **(M1) for the CE warp multiplier**: holomorphic, continuous on `S̄` (the corner `ζ = 1` through `ctWceCorner`), real-symmetric, `O((1+|τ|)^{-2})`. -/
theorem ctWwarpK_ce_stripM1 {c : ℝ} (hc : 0 < c) {PhiHat D : ℝ → ℝ → ℂ → ℂ} (hΦ : SplittingData (PhiHat (-1) c))
    (hD : CompData (D (-1) c)) : StripM1 (ctWwarpK .ce PhiHat D (-1) c) := by
  have h := ((whatMul_stripM1 hc hΦ.toHat hD).reflect.smul_real (-1))
  refine h.congr fun ζ h0 h1 => ?_
  rw [ctWwarpK_ce_eq_neg_whatMul hc hD ⟨h0, h1⟩]
  push_cast; ring

lemma ctWwarpK_ce_zero {PhiHat D : ℝ → ℝ → ℂ → ℂ} {c : ℝ} : ctWwarpK .ce PhiHat D (-1) c 0 = 0 := by
  rw [ctWwarpK_of_ne_one _ _ _ _ _ zero_ne_one]
  simp [ctHGk]

lemma norm_qLam_le {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : 0 ≤ w.re) (hne : w ≠ 0) : ‖qLam c w‖ ≤ 1 :=
  norm_qLamC_le hc hw hne

/-- **(M2) at `ζ = 0` for the CE warp multiplier**: `Φ̂ = O(ζ³)`, `H_CE/G_- = O(ζ^{-5/2})`, `|q_λ| ≤ 1`, `D` bounded. -/
theorem ctWwarpK_ce_holder0 {c : ℝ} (hc : 0 < c) {PhiHat D : ℝ → ℝ → ℂ → ℂ} (hΦ : SplittingData (PhiHat (-1) c))
    (hD : CompData (D (-1) c)) :
    ∃ CH : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → ‖ζ‖ ≤ 1 / 2 →
      ‖ctWwarpK .ce PhiHat D (-1) c ζ - ctWwarpK .ce PhiHat D (-1) c 0‖ ≤ CH * ‖ζ‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨M, hM, -, hcube, -, -⟩ := hΦ.bounds
  obtain ⟨BD, hBD⟩ := hD.bd
  obtain ⟨MH, hMH0, hMH⟩ := KernelBandFacts.near (kind := .ce) (-1 : ℝ)
  refine ⟨|uctCAi * c ^ (-(5 / 6 : ℝ))| * (M * |BD|) * MH, fun ζ h0 h1 hb => ?_⟩
  rw [ctWwarpK_ce_zero, sub_zero]
  have hcl : ζ ∈ closedStrip := ⟨h0, h1⟩
  by_cases hz : ζ = 0
  · subst hz; rw [ctWwarpK_ce_zero]; simp
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hz
  have hne1 : ζ ≠ 1 := fun h => by
    rw [h] at hb; simp at hb; linarith
  rw [ctWwarpK_of_ne_one _ _ _ _ _ hne1]
  have h1cl : (1 - ζ) ∈ closedStrip := ⟨by simp [h1], by simp [h0]⟩
  have hq : ‖qLam c (1 - ζ)‖ ≤ 1 := norm_qLam_le hc (by simpa using h1) (sub_ne_zero.mpr (Ne.symm hne1))
  have hA : ‖PhiHat (-1) c ζ‖ ≤ M * ‖ζ‖ ^ 3 := hcube ζ hcl (by linarith)
  have hC : ‖D (-1) c ζ‖ ≤ |BD| := (hBD ζ hcl).trans (le_abs_self _)
  have hH : ‖ctHGk .ce (-1) ζ‖ ≤ MH * ‖ζ‖ ^ (-(5 / 2 : ℝ)) := hMH ζ hcl hz hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_mul]
  unfold ctRightK
  have e : ‖ζ‖ ^ 3 * ‖ζ‖ ^ (-(5 / 2 : ℝ)) = ‖ζ‖ ^ (1 / 2 : ℝ) := by
    rw [show ‖ζ‖ ^ 3 = ‖ζ‖ ^ ((3 : ℕ) : ℝ) from (Real.rpow_natCast _ 3).symm, ← Real.rpow_add hn]; norm_num
  have hA' : ‖PhiHat (-1) c ζ‖ * ‖qLam c (1 - ζ)‖ * ‖D (-1) c ζ‖ ≤ M * ‖ζ‖ ^ 3 * 1 * |BD| :=
    mul_le_mul (mul_le_mul hA hq (norm_nonneg _) (by positivity)) hC (norm_nonneg _) (by positivity)
  calc |uctCAi * c ^ (-(5 / 6 : ℝ))| * (‖PhiHat (-1) c ζ‖ * ‖qLam c (1 - ζ)‖ * ‖D (-1) c ζ‖ * ‖ctHGk .ce (-1) ζ‖)
      ≤ |uctCAi * c ^ (-(5 / 6 : ℝ))| * ((M * ‖ζ‖ ^ 3 * 1 * |BD|) * (MH * ‖ζ‖ ^ (-(5 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA' hH (norm_nonneg _) (by positivity)) (abs_nonneg _)
    _ = |uctCAi * c ^ (-(5 / 6 : ℝ))| * (M * |BD|) * MH * (‖ζ‖ ^ 3 * ‖ζ‖ ^ (-(5 / 2 : ℝ))) := by ring
    _ = _ := by rw [e]

/-- `sin (π (1-w)/2) ≠ 0` for `‖w‖ < 1`. -/
lemma sin_one_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : Complex.sin (π * (1 - w) / 2) ≠ 0 := by
  intro h
  rw [Complex.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : (1 : ℂ) - w = 2 * k := by
    apply mul_left_cancel₀ hpi
    linear_combination 2 * hk
  have h3 : w = ((1 - 2 * k : ℤ) : ℂ) := by push_cast; linear_combination -h2
  rw [h3, Complex.norm_intCast] at hw
  have : (1 : ℝ) ≤ |((1 - 2 * k : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |1 - 2 * k| := by
      rcases le_or_gt k 0 with hk0 | hk0 <;> [rw [abs_of_pos (by omega)]; rw [abs_of_neg (by omega)]] <;> omega
    exact_mod_cast this
  linarith

/-- The holomorphic germ of `whatMul / D` at `0`. -/
noncomputable def whatGerm (c : ℝ) (Φ : ℂ → ℂ) (w : ℂ) : ℂ :=
  ((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) * Φ (1 - w) *
    (uctHCE (1 - w) * Complex.exp (-H0 w) * (1 - w) ^ (-(1 / 2 : ℂ)) * (((1 / c : ℝ) : ℂ) + w) ^ (-(1 / 2 : ℂ)))

lemma whatGerm_hol {c : ℝ} (hc : 0 < c) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ {ζ : ℂ | 0 < ζ.re}) :
    DifferentiableOn ℂ (whatGerm c Φ) (ball (0 : ℂ) (min (1 / 4) (1 / (2 * c)))) := by
  set r : ℝ := min (1 / 4) (1 / (2 * c)) with hr
  have hr4 : r ≤ 1 / 4 := min_le_left _ _
  have hrc : r ≤ 1 / (2 * c) := min_le_right _ _
  have hmem : ∀ w ∈ ball (0 : ℂ) r, ‖w‖ < r := fun w hw => by simpa using hw
  have hre : ∀ w ∈ ball (0 : ℂ) r, |w.re| < r := fun w hw =>
    lt_of_le_of_lt (Complex.abs_re_le_norm w) (hmem w hw)
  have h1 : ∀ w ∈ ball (0 : ℂ) r, 0 < (1 - w).re := fun w hw => by
    have := hre w hw; have := abs_lt.mp this; simp; linarith
  have h2 : ∀ w ∈ ball (0 : ℂ) r, 0 < (((1 / c : ℝ) : ℂ) + w).re := fun w hw => by
    have := abs_lt.mp (hre w hw)
    have hl : (1 / c : ℝ) = 2 * (1 / (2 * c)) := by field_simp
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [this.1]
  have hA : DifferentiableOn ℂ (fun w => Φ (1 - w)) (ball (0 : ℂ) r) :=
    hΦ.comp (differentiableOn_const _ |>.sub differentiableOn_id) h1
  have hC : DifferentiableOn ℂ (fun w => uctHCE (1 - w)) (ball (0 : ℂ) r) := by
    unfold uctHCE
    refine (differentiableOn_const _).div ?_ fun w hw => ?_
    · exact (differentiableOn_const _).mul ((((differentiableOn_const _).sub differentiableOn_id).const_mul _ |>.div_const 2 |> fun h => Complex.differentiable_sin.comp_differentiableOn h).pow 2)
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (sin_one_sub_ne_zero (lt_of_lt_of_le (hmem w hw) (hr4.trans (by norm_num)))))
  have hE : DifferentiableOn ℂ (fun w => Complex.exp (-H0 w)) (ball (0 : ℂ) r) :=
    (differentiableOn_H0.mono (ball_subset_ball (hr4.trans (by norm_num)))).neg.cexp
  have hF : DifferentiableOn ℂ (fun w : ℂ => (1 - w) ^ (-(1 / 2 : ℂ))) (ball (0 : ℂ) r) :=
    DifferentiableOn.cpow (differentiableOn_const _ |>.sub differentiableOn_id) (differentiableOn_const _)
      (fun w hw => Or.inl (h1 w hw))
  have hG : DifferentiableOn ℂ (fun w : ℂ => (((1 / c : ℝ) : ℂ) + w) ^ (-(1 / 2 : ℂ))) (ball (0 : ℂ) r) :=
    DifferentiableOn.cpow (differentiableOn_const _ |>.add differentiableOn_id) (differentiableOn_const _)
      (fun w hw => Or.inl (h2 w hw))
  unfold whatGerm
  exact (((differentiableOn_const _).mul hA).mul (((hC.mul hE).mul hF).mul hG))

lemma whatMul_eq_germ_mul {c : ℝ} (Φ D : ℂ → ℂ) {w : ℂ} (hw : w ∈ closedStrip) (hb : w ∈ ball (0 : ℂ) (1 / 2)) :
    whatMul c Φ D w = whatGerm c Φ w * D w := by
  unfold whatMul whatGerm
  rw [outerHbar_eq_H0 hw hb]
  ring

/-- Hölder `1/2` of the regularised Fourier-side multiplier at `ζ = 0`, from the holomorphic germ, `D = 1 + O(ζ²)` and boundedness. -/
theorem whatMul_holder0 {c : ℝ} (hc : 0 < c) {Φ D : ℂ → ℂ} (hΦ : SplittingData Φ) (hD : CompData D)
    (hDq : ∃ M : ℝ, ∀ ζ ∈ closedStrip, ‖D ζ - 1‖ ≤ M * ‖ζ‖ ^ 2) :
    ∃ CH : ℝ, ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → ‖w‖ ≤ 1 / 2 → ‖whatMul c Φ D w - whatMul c Φ D 0‖ ≤ CH * ‖w‖ ^ (1 / 2 : ℝ) := by
  set r : ℝ := min (1 / 4) (1 / (2 * c)) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr4 : r ≤ 1 / 4 := min_le_left _ _
  obtain ⟨L, MQ, hL0, hMQ0, hLM⟩ := holo_lip_zero (f := whatGerm c Φ) (r := r) (ρ := r / 2) (by positivity) (by linarith)
    (whatGerm_hol hc hΦ.hol)
  obtain ⟨MD0, hMD0⟩ := hDq
  set MD' : ℝ := max MD0 0 with hMD'
  have hMD'0 : 0 ≤ MD' := le_max_right _ _
  have hMD : ∀ ζ ∈ closedStrip, ‖D ζ - 1‖ ≤ MD' * ‖ζ‖ ^ 2 := fun ζ hζ =>
    (hMD0 ζ hζ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨BD, hBD⟩ := hD.bd
  have hW1 := (whatMul_stripM1 hc hΦ.toHat hD)
  obtain ⟨Cb, hCb⟩ := hW1.bound
  have hD0 : D 0 = 1 := by
    have := hMD 0 ⟨by simp, by simp⟩
    simp at this
    exact sub_eq_zero.mp this
  have hwb : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → ‖whatMul c Φ D w‖ ≤ |Cb| := fun w h0 h1 => by
    refine (hCb w h0 h1).trans ?_
    have hp : (1 + |w.im|) ^ (-(2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg w.im]) (by norm_num)
    have hp0 : 0 ≤ (1 + |w.im|) ^ (-(2 : ℝ)) := by positivity
    nlinarith [le_abs_self Cb, abs_nonneg Cb]
  have hb0 : ‖whatMul c Φ D 0‖ ≤ |Cb| := hwb 0 (by simp) (by simp)
  have hrho : (r / 2) ^ (1 / 2 : ℝ) > 0 := by positivity
  refine ⟨max (L * |BD| + MQ * MD') (2 * |Cb| / (r / 2) ^ (1 / 2 : ℝ)), fun w h0 h1 hb => ?_⟩
  have hn0 : 0 ≤ ‖w‖ := norm_nonneg _
  rcases le_or_gt ‖w‖ (r / 2) with hnear | hfar
  · have hcl : w ∈ closedStrip := ⟨h0, h1⟩
    have hb' : w ∈ ball (0 : ℂ) (1 / 2) := by simp; linarith
    have h0cl : (0 : ℂ) ∈ closedStrip := ⟨by simp, by simp⟩
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by simp
    rw [whatMul_eq_germ_mul Φ D hcl hb', whatMul_eq_germ_mul Φ D h0cl h0b, hD0]
    obtain ⟨hl, hm⟩ := hLM w hnear
    obtain ⟨-, hm0⟩ := hLM 0 (by simp; positivity)
    have hDw : ‖D w‖ ≤ |BD| := (hBD w hcl).trans (le_abs_self _)
    have hq := hMD w hcl
    have hsq : ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith
    have hle := le_rpow_half_of_le_one hn0 (by linarith : ‖w‖ ≤ 1)
    calc ‖whatGerm c Φ w * D w - whatGerm c Φ 0 * 1‖
        = ‖(whatGerm c Φ w - whatGerm c Φ 0) * D w + whatGerm c Φ 0 * (D w - 1)‖ := by ring_nf
      _ ≤ ‖whatGerm c Φ w - whatGerm c Φ 0‖ * ‖D w‖ + ‖whatGerm c Φ 0‖ * ‖D w - 1‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ (L * ‖w‖) * |BD| + MQ * (MD' * ‖w‖ ^ 2) := by
          gcongr
      _ ≤ (L * |BD| + MQ * MD') * ‖w‖ ^ (1 / 2 : ℝ) := by
          have a : L * |BD| * ‖w‖ ≤ L * |BD| * ‖w‖ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hle (by positivity)
          have b : MQ * MD' * ‖w‖ ^ 2 ≤ MQ * MD' * ‖w‖ ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (hsq.trans hle) (by positivity)
          nlinarith [a, b]
      _ ≤ _ := by
          gcongr
          exact le_max_left _ _
  · have hw : ‖whatMul c Φ D w - whatMul c Φ D 0‖ ≤ 2 * |Cb| :=
      (norm_sub_le _ _).trans (by linarith [hwb w h0 h1])
    have hpow : (r / 2) ^ (1 / 2 : ℝ) ≤ ‖w‖ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hfar.le (by norm_num)
    calc _ ≤ 2 * |Cb| := hw
      _ = (2 * |Cb| / (r / 2) ^ (1 / 2 : ℝ)) * (r / 2) ^ (1 / 2 : ℝ) := by field_simp
      _ ≤ (2 * |Cb| / (r / 2) ^ (1 / 2 : ℝ)) * ‖w‖ ^ (1 / 2 : ℝ) := by gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **(M2) at `ζ = 1` for the CE warp multiplier** (the cancellation of the square-root singularity of `G_-^{-1}` by `q_λ(1-ζ)`, through the holomorphic
germ of `whatMul` at `0`, `D = 1 + O(|1-ζ|²)`, `Φ̂` holomorphic near `1`). -/
theorem ctWwarpK_ce_holder1 {c : ℝ} (hc : 0 < c) {PhiHat D : ℝ → ℝ → ℂ → ℂ} (hΦ : SplittingData (PhiHat (-1) c))
    (hD : CompData (D (-1) c)) (hDq : ∃ M : ℝ, ∀ ζ ∈ closedStrip, ‖D (-1) c ζ - 1‖ ≤ M * ‖1 - ζ‖ ^ 2) :
    ∃ CH : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → ‖1 - ζ‖ ≤ 1 / 2 →
      ‖ctWwarpK .ce PhiHat D (-1) c ζ - ctWwarpK .ce PhiHat D (-1) c 1‖ ≤ CH * ‖1 - ζ‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨M, hM⟩ := hDq
  obtain ⟨CH, hCH⟩ := whatMul_holder0 hc hΦ hD ⟨M, fun ζ hζ => by
    have := hM (1 - ζ) ⟨by simp [hζ.2], by simp [hζ.1]⟩
    rwa [sub_sub_cancel, hD.sym ζ hζ] at this⟩
  refine ⟨CH, fun ζ h0 h1 hb => ?_⟩
  have h10 : (1 : ℂ) ∈ closedStrip := ⟨by simp, by simp⟩
  rw [ctWwarpK_ce_eq_neg_whatMul hc hD ⟨h0, h1⟩, ctWwarpK_ce_eq_neg_whatMul hc hD h10, sub_self,
    show -whatMul c (PhiHat (-1) c) (D (-1) c) (1 - ζ) - -whatMul c (PhiHat (-1) c) (D (-1) c) 0 =
      -(whatMul c (PhiHat (-1) c) (D (-1) c) (1 - ζ) - whatMul c (PhiHat (-1) c) (D (-1) c) 0) by ring, norm_neg]
  exact hCH (1 - ζ) (by simp [h1]) (by simp [h0]) hb

/-- The right factor `τ ↦ q_λ(1 - iτ)` has the graded envelope `EJ · 0 1 0` (`‖q‖ ≤ 2`, `‖q'‖ ≤ 2/c`, `‖q''‖ ≤ 18/c`; `fct:qtil-bnds`). -/
lemma qLam_right_EJ {c : ℝ} (hc : 1 ≤ c) : EJ (fun τ : ℝ => qLam c (1 - (τ : ℂ) * Complex.I)) 0 1 0 18 := by
  have hc0 : 0 < c := by linarith
  have hcinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  have hcinv0 : 0 ≤ c⁻¹ := by positivity
  have hf : (fun τ : ℝ => qLam c (1 - (τ : ℂ) * Complex.I)) = QLamAux.g c := rfl
  have hd1 : deriv (QLamAux.g c) = fun τ => QLamAux.M c τ * QLamAux.g c τ := QLamAux.deriv_g hc
  have hd2 : deriv (deriv (QLamAux.g c)) =
      fun τ => QLamAux.M1 c τ * QLamAux.g c τ + QLamAux.M c τ * (QLamAux.M c τ * QLamAux.g c τ) := by
    rw [hd1]; funext τ
    exact ((QLamAux.hasDerivAt_M hc τ).mul (QLamAux.hasDerivAt_g hc τ)).deriv
  rw [hf]
  refine ⟨by norm_num, (QLamAux.contDiff_g hc).contDiffOn, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have h1 := ejW_ge (b := 0) (N := 1) 0 hτ
    simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, pow_one] at h1
    nlinarith [QLamAux.norm_g_le hc τ, abs_nonneg τ]
  · have h1 := ejW_ge (b := 0) (N := 1) 1 hτ
    simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, pow_one] at h1
    have h2 : 1 ≤ ejW 0 1 0 1 τ := by linarith [abs_nonneg τ]
    rw [hd1, norm_mul]
    have := QLamAux.norm_M hc τ
    have := QLamAux.norm_g_le hc τ
    have hl : ‖QLamAux.M c τ‖ ≤ 1 := by rw [one_div] at *; linarith
    nlinarith [norm_nonneg (QLamAux.M c τ), norm_nonneg (QLamAux.g c τ)]
  · have h1 := ejW_ge (b := 0) (N := 1) 2 hτ
    simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, pow_one] at h1
    have h2 : 1 ≤ ejW 0 1 0 2 τ := by linarith [abs_nonneg τ]
    rw [hd2]
    have a := QLamAux.norm_M hc τ
    have b := QLamAux.norm_M1 hc τ
    have d := QLamAux.norm_g_le hc τ
    have hl : ‖QLamAux.M c τ‖ ≤ 1 := by rw [one_div] at *; linarith
    have hl1 : ‖QLamAux.M1 c τ‖ ≤ 8 := by
      rw [div_eq_mul_inv] at b; nlinarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul]
    nlinarith [norm_nonneg (QLamAux.M c τ), norm_nonneg (QLamAux.g c τ), norm_nonneg (QLamAux.M1 c τ),
      mul_nonneg (norm_nonneg (QLamAux.M c τ)) (norm_nonneg (QLamAux.g c τ))]

/-- **(M3) at the left edge for the CE warp multiplier**: the star argument (`warpMul_stripEdge0`) with the right factor `Φ̂(1-iτ)` replaced by
`q_λ(1-iτ)` (`qLam_right_EJ`) and the kernel `ctHGk .ce` (`ejZK`). -/
theorem ctWwarpK_ce_edge0 {c : ℝ} (hc : 1 ≤ c) {PhiHat D : ℝ → ℝ → ℂ → ℂ} (hΦ : SplittingData (PhiHat (-1) c))
    (hD : CompData (D (-1) c)) (hfar : WarpLeftFarK .ce (-1) (PhiHat (-1) c) (D (-1) c)) :
    StripEdge0 (1 / 2 : ℝ) (ctWwarpK .ce PhiHat D (-1) c) := by
  set Cc : ℝ := uctCAi * c ^ (-(5 / 6 : ℝ)) with hCc
  obtain ⟨MA, hA⟩ := splitting_left_EJOn hΦ
  have hB := qLam_right_EJ hc
  obtain ⟨P, hP0, hE⟩ := hD.env
  obtain ⟨MZ, hZE⟩ := ejZK .ce (-1)
  have hDe : EJ (fun τ : ℝ => D (-1) c ((τ : ℂ) * Complex.I)) 0 0 0 P :=
    EJ.of_env2 hE hP0 0 (fun τ => by simp)
  have hnear_base := ((((hA.mul hB.to_on).mul hDe.to_on).mul hZE.to_on).mul edgeR_EJ.to_on).const_mul (Cc : ℂ) |>.mul edgeS_EJ.to_on
  have hnear := hnear_base.cast (a' := 1 / 2) (b' := 1) (by norm_num) (by norm_num)
  obtain ⟨Nf, Mf, hMf0, hfb⟩ := hfar
  set gL : ℝ → ℂ := fun τ => PhiHat (-1) c ((τ : ℂ) * Complex.I) * D (-1) c ((τ : ℂ) * Complex.I) *
    ctHGk .ce (-1) ((τ : ℂ) * Complex.I)
  have hgL_c2 : ContDiffOn ℝ 2 gL {τ : ℝ | τ ≠ 0} := by
    have hg_raw : ContDiffOn ℝ 2
        (fun τ : ℝ => PhiHat (-1) c ((τ : ℂ) * Complex.I) * D (-1) c ((τ : ℂ) * Complex.I) *
          ((ctZK .ce (-1) ((τ : ℂ) * Complex.I) * Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) * edgeR τ * edgeS τ))
        {τ : ℝ | τ ≠ 0} :=
      (((hΦ.left_c2.mul hDe.c2).mul ((hZE.c2.mul edgeR_EJ.c2).mul edgeS_EJ.c2)))
    refine hg_raw.congr fun τ _ => ?_
    dsimp only [gL]
    rw [ctHGk_edge]
  have hfar_g : EJOn {τ : ℝ | 1 / 2 ≤ |τ|} gL 0 Nf 1 Mf :=
    EJOn.of_far_poly_exp hMf0 hgL_c2 hfb
  have hfar_all := (hB.const_mul (Cc : ℂ)).to_on (S := {τ : ℝ | 1 / 2 ≤ |τ|}) |>.mul hfar_g
  have hfar_cast := hfar_all.cast (a' := 0) (b' := 1) (by norm_num) (by norm_num)
  have hval : ∀ τ : ℝ, τ ≠ 0 → stripEdge0 (ctWwarpK .ce PhiHat D (-1) c) τ =
      (Cc : ℂ) * (PhiHat (-1) c ((τ : ℂ) * Complex.I) * qLam c (1 - (τ : ℂ) * Complex.I) * D (-1) c ((τ : ℂ) * Complex.I) *
        ctHGk .ce (-1) ((τ : ℂ) * Complex.I)) := fun τ _ => by
    show ctWwarpK .ce PhiHat D (-1) c ((τ : ℂ) * Complex.I) = _
    rw [ctWwarpK_of_ne_one _ _ _ _ _ (fun h1 => by simpa using congrArg Complex.re h1)]
    rfl
  have hc2 : ContDiffOn ℝ 2 (stripEdge0 (ctWwarpK .ce PhiHat D (-1) c)) {τ : ℝ | τ ≠ 0} := by
    refine hnear.c2.congr fun τ hτ => ?_
    rw [hval τ hτ, ctHGk_edge]
    ring
  refine edge0_of_EJOn_near_far hnear hfar_cast hc2 (fun τ hτ => ?_) (fun τ hτ => ?_) ctWwarpK_ce_zero
  · rw [hval τ hτ, ctHGk_edge]
    ring
  · rw [hval τ hτ]
    dsimp only [gL]
    ring

/-- **The CE warp multiplier is admissible** (`fct:Wce-warp`, `uct:admiss` with `α = 1/2`; no reflection clause, `W(1-ζ) ≠ ±W(ζ)` at `.ce`).
From `SplittingData Φ̂`, `CompData D`, the quadratic vanishing `D = 1 + O(|1-ζ|²)` (`fctDcomp_quadK`), the left-edge far bound `WarpLeftFarK .ce`
(`fctWarp_far_of_restK`), and the left-edge condition (M3) of the regularised Fourier-side multiplier `whatMul` (which is the right-edge condition of `W`,
`W(1-iτ) = -whatMul(iτ)`; the one remaining input). -/
theorem ctWwarpK_ce_admissible {c : ℝ} (hc : 1 ≤ c) {PhiHat D : ℝ → ℝ → ℂ → ℂ} (hΦ : SplittingData (PhiHat (-1) c))
    (hD : CompData (D (-1) c)) (hDq : ∃ M : ℝ, ∀ ζ ∈ closedStrip, ‖D (-1) c ζ - 1‖ ≤ M * ‖1 - ζ‖ ^ 2)
    (hfar : WarpLeftFarK .ce (-1) (PhiHat (-1) c) (D (-1) c))
    (hE1 : StripEdge0 (1 / 2 : ℝ) (whatMul c (PhiHat (-1) c) (D (-1) c))) :
    StripAdmissFullData (1 / 2 : ℝ) (ctWwarpK .ce PhiHat D (-1) c) := by
  have hc0 : 0 < c := by linarith
  refine
    { toStripM1 := ctWwarpK_ce_stripM1 hc0 hΦ hD
      holder1 := ctWwarpK_ce_holder1 hc0 hΦ hD hDq
      edge0 := ctWwarpK_ce_edge0 hc hΦ hD hfar
      holder0 := ctWwarpK_ce_holder0 hc0 hΦ hD
      edge1 := ?_ }
  unfold StripEdge1
  refine (hE1.smul (-1)).congr fun ζ h0 h1 => ?_
  have hcl : (1 - ζ) ∈ closedStrip := ⟨by simp [h1], by simp [h0]⟩
  rw [ctWwarpK_ce_eq_neg_whatMul hc0 hD hcl, sub_sub_cancel]
  ring

/-- info: 'FormalResearch.SignUncertainty.ctWwarpK_ce_eq_neg_whatMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWwarpK_ce_eq_neg_whatMul

/-- info: 'FormalResearch.SignUncertainty.ctWwarpK_ce_stripM1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWwarpK_ce_stripM1

/-- info: 'FormalResearch.SignUncertainty.ctWwarpK_ce_holder0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWwarpK_ce_holder0

/-- info: 'FormalResearch.SignUncertainty.whatMul_holder0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.whatMul_holder0

/-- info: 'FormalResearch.SignUncertainty.ctWwarpK_ce_holder1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWwarpK_ce_holder1

/-- info: 'FormalResearch.SignUncertainty.qLam_right_EJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.qLam_right_EJ

/-- info: 'FormalResearch.SignUncertainty.ctWwarpK_ce_edge0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWwarpK_ce_edge0

/-- info: 'FormalResearch.SignUncertainty.ctWwarpK_ce_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWwarpK_ce_admissible

end FormalResearch.SignUncertainty
