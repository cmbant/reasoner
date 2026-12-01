/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacSplit
public import FormalResearch.SignUncertainty.FctWarpMacCutProps

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the cutoffs

* `bump_scaled`: for `0 < w < κ ≤ 1` a bump `ρ` at the scale `s` (`ρ = 1` on `|τ - s| ≤ w s`, `ρ = 0` off `|τ - s| ≤ κ s`,
  `|ρ^{(j)}| ≤ Kρ_j s^{-j}`), with `Kρ` independent of `s`;
* `cutL_bounds_sharp`, `lamCut_sharp`: the sharp derivative bounds `|ρL^{(k)}| ≤ Kρ_k s^{-k}` for the left cutoff and the transition
  cutoff `Λ` (the `edgeW`-form of `cutL_bounds` carries an additive `1` that is too weak when multiplied by the large `R ≈ L`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped ContDiff Nat Real
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- The unit-scale bump. -/
lemma exists_bump {w κ : ℝ} (hw : 0 < w) (hwκ : w < κ) (hκ : κ ≤ 1) :
    ∃ ρ0 : ℝ → ℝ, ContDiff ℝ ∞ ρ0 ∧ (∀ y, 0 ≤ ρ0 y ∧ ρ0 y ≤ 1) ∧ (∀ y, |y - 1| ≤ w → ρ0 y = 1) ∧
      (∀ y, κ < |y - 1| → ρ0 y = 0) ∧ ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |iteratedDeriv j ρ0 y| ≤ B := by
  have hd : 0 < κ - w := by linarith
  set ρ0 : ℝ → ℝ := fun y => Real.smoothTransition ((y - (1 - κ)) / (κ - w)) *
    Real.smoothTransition (((1 + κ) - y) / (κ - w)) with hρ0
  have hcd : ContDiff ℝ ∞ ρ0 := by
    refine ContDiff.mul (Real.smoothTransition.contDiff.comp ?_) (Real.smoothTransition.contDiff.comp ?_)
    · exact (contDiff_id.sub contDiff_const).div_const _
    · exact (contDiff_const.sub contDiff_id).div_const _
  have h1 : ∀ y, |y - 1| ≤ w → ρ0 y = 1 := by
    intro y hy
    rw [abs_le] at hy
    have e1 : 1 ≤ (y - (1 - κ)) / (κ - w) := by rw [le_div_iff₀ hd]; linarith
    have e2 : 1 ≤ ((1 + κ) - y) / (κ - w) := by rw [le_div_iff₀ hd]; linarith
    simp only [hρ0, Real.smoothTransition.one_of_one_le e1, Real.smoothTransition.one_of_one_le e2, mul_one]
  have h0 : ∀ y, κ < |y - 1| → ρ0 y = 0 := by
    intro y hy
    rcases lt_abs.mp hy with h | h
    · have : ((1 + κ) - y) / (κ - w) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
      simp only [hρ0, Real.smoothTransition.zero_of_nonpos this, mul_zero]
    · have : (y - (1 - κ)) / (κ - w) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
      simp only [hρ0, Real.smoothTransition.zero_of_nonpos this, zero_mul]
  refine ⟨ρ0, hcd, fun y => ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    by nlinarith only [Real.smoothTransition.le_one ((y - (1 - κ)) / (κ - w)), Real.smoothTransition.le_one (((1 + κ) - y) / (κ - w)), Real.smoothTransition.nonneg ((y - (1 - κ)) / (κ - w)), Real.smoothTransition.nonneg (((1 + κ) - y) / (κ - w))]⟩,
    h1, h0, fun j => ?_⟩
  exact bdd_iteratedDeriv_of_compact hcd (a := 2) (fun y hy => h0 y (by
    rcases lt_abs.mp hy with h | h
    · rw [lt_abs]; left; linarith
    · rw [lt_abs]; right; linarith)) j

/-- The bump at scale `s`, with derivative constants independent of `s`. -/
lemma bump_scaled {w κ : ℝ} (hw : 0 < w) (hwκ : w < κ) (hκ : κ ≤ 1) :
    ∃ Kρ : ℕ → ℝ, (∀ j, 0 ≤ Kρ j) ∧ ∀ {s : ℝ}, 0 < s → ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧
      (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) ∧ (∀ τ, |τ - s| ≤ w * s → ρ τ = 1) ∧ (∀ τ, κ * s < |τ - s| → ρ τ = 0) ∧
      ∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹ := by
  obtain ⟨ρ0, hcd, h01, h1, h0, hB⟩ := exists_bump hw hwκ hκ
  choose B hB0 hBb using hB
  refine ⟨B, hB0, fun {s} hs => ⟨fun τ => ρ0 (s⁻¹ * τ + 0), ?_, fun τ => h01 _, ?_, ?_, ?_⟩⟩
  · exact hcd.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  · intro τ hτ
    apply h1
    have : s⁻¹ * τ + 0 - 1 = s⁻¹ * (τ - s) := by field_simp; ring
    rw [this, abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs]
    linarith only [hτ]
  · intro τ hτ
    apply h0
    have : s⁻¹ * τ + 0 - 1 = s⁻¹ * (τ - s) := by field_simp; ring
    rw [this, abs_mul, abs_of_pos (inv_pos.mpr hs), lt_inv_mul_iff₀ hs]
    linarith only [hτ]
  · intro j τ
    rw [iteratedDeriv_affine hcd s⁻¹ 0 j τ, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hs), inv_pow]
    calc (s ^ j)⁻¹ * |iteratedDeriv j ρ0 (s⁻¹ * τ + 0)| ≤ (s ^ j)⁻¹ * B j :=
          mul_le_mul_of_nonneg_left (hBb j _) (by positivity)
      _ = _ := mul_comm _ _

/-- Sharp bounds of the left cutoff: `|ρL^{(k)}| ≤ Kρ_k s^{-k}` (`k ≥ 1`). -/
lemma cutL_bounds_sharp {ρ : ℝ → ℝ} {s w : ℝ} {Kρ : ℕ → ℝ} (hs : 0 < s) (hw0 : 0 < w) (hK : ∀ j, 0 ≤ Kρ j)
    (h1 : ∀ τ, |τ - s| ≤ w * s → ρ τ = 1)
    (hρb : ∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    |iteratedDeriv k (cutL s ρ) t| ≤ Kρ k * (s ^ k)⁻¹ := by
  have hnn : 0 ≤ Kρ k * (s ^ k)⁻¹ := mul_nonneg (hK k) (inv_nonneg.mpr (by positivity))
  rcases lt_or_ge t s with h | h
  · have hev : cutL s ρ =ᶠ[𝓝 t] fun x => 1 - ρ x := by
      filter_upwards [isOpen_Iio.mem_nhds h] with x hx
      simp [cutL, mem_Iio.mp hx]
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const_sub (by omega), iteratedDeriv_neg, abs_neg]
    exact hρb k t
  · have hev : cutL s ρ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      have hws : 0 < w * s := mul_pos hw0 hs
      filter_upwards [Ioi_mem_nhds (show s - w * s < t by linarith)] with x hx
      by_cases hxs : x < s
      · have : ρ x = 1 := h1 x (by rw [abs_le]; constructor <;> linarith [mem_Ioi.mp hx])
        simp [cutL, hxs, this]
      · simp [cutL, hxs]
    rw [hev.iteratedDeriv_eq, show iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) t = 0 from iteratedDeriv_const_zero, abs_zero]
    exact hnn

/-- Sharp bounds of the transition cutoff `Λ` of `lamCut_props` (`j ≥ 1`). -/
lemma lamCut_sharp {ρ : ℝ → ℝ} {s w : ℝ} {Kρ : ℕ → ℝ} (hs : 0 < s) (hw0 : 0 < w) (hK : ∀ j, 0 ≤ Kρ j)
    (hρcd : ContDiff ℝ ∞ ρ) (h1 : ∀ τ, |τ - s| ≤ w * s → ρ τ = 1)
    (hρb : ∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    |iteratedDeriv j (fun t => 1 - cutL s (fun τ => ρ (s + (τ - s) / (4 * w))) t) t| ≤
      ((1 / (4 * w)) ^ j * Kρ j) * (s ^ j)⁻¹ := by
  set ρt : ℝ → ℝ := fun τ => ρ (s + (τ - s) / (4 * w)) with hρt
  have hρt' : ρt = fun τ => ρ ((1 / (4 * w)) * τ + (s - s / (4 * w))) := by
    funext τ; simp only [hρt]; congr 1; field_simp; ring
  have hw2 : 0 < 4 * w ^ 2 := by positivity
  have h1t : ∀ τ, |τ - s| ≤ 4 * w ^ 2 * s → ρt τ = 1 := by
    intro τ hτ
    apply h1
    simp only [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * w)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hτ]
  have hρtb : ∀ j τ, |iteratedDeriv j ρt τ| ≤ ((1 / (4 * w)) ^ j * Kρ j) * (s ^ j)⁻¹ := by
    intro j τ
    rw [hρt', iteratedDeriv_affine hρcd, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) j)]
    have := hρb j ((1 / (4 * w)) * τ + (s - s / (4 * w)))
    calc (1 / (4 * w)) ^ j * |iteratedDeriv j ρ ((1 / (4 * w)) * τ + (s - s / (4 * w)))| ≤
        (1 / (4 * w)) ^ j * (Kρ j * (s ^ j)⁻¹) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hKt : ∀ j, 0 ≤ (1 / (4 * w)) ^ j * Kρ j := fun j => mul_nonneg (by positivity) (hK j)
  rw [iteratedDeriv_const_sub hj, iteratedDeriv_neg, abs_neg]
  exact cutL_bounds_sharp hs hw2 hKt h1t hρtb hj t

/-- info: 'FormalResearch.SignUncertainty.bump_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bump_scaled

/-- info: 'FormalResearch.SignUncertainty.lamCut_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lamCut_sharp

end FormalResearch.SignUncertainty
