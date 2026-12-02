/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctBhatProfile
public import FormalResearch.SignUncertainty.FctHhatStmt

/-!
# Fourier-side (`ĥ`) inversion of `c⁻¹ B_ĥ` across all bands (`fct:bump-5`, `fct:ce-band`)

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, Lemma FCT.7 (`fct:bump-5`) items
(1)--(3), Lemma FCT.7b (`fct:bump-sym-check`) (c) fourth bullet, and Proposition FCT.8
(`fct:ce-band`), paragraph "Band and Airy-window positivity of `ĥ_c`" (lines 1856--1916).

On the `ĥ` side, `W̃_{ĥ_c}(ζ) = -W̃_{-h_c}(1 - ζ)` contains the main-side bump `+ bumpDW c (B_ĥ c) ζ`,
whose normalised density is `normDensity (bumpDW c (B_ĥ c)) c ξ = (bumpHmain c (B_ĥ c) ξ).re`.
Using the four-piece decomposition `ceHhatBump_decomp` (`FctBhatProfile`), this module proves the
inversion of `bumpHmain c (ceHhatBump χ h K1 K3 c) ξ` on all four bands of `fct:ce-band`:

* **Window & middle band** (`L ≤ 3/4 δ_L`, `ceHhatBump_pretrans_bound`):
  `‖bumpHmain c (ceHhatBump χ h K1 K3 c) ξ‖ ≤ (C₀ + C₁ |K₁| c⁻¹ + C₃ |K₃| c⁻¹) exp(-κ c^{1/4})`.
* **Transition & macroscopic band** (`3/4 δ_L ≤ L ≤ 1/4 log c`, `ceHhatBump_mid_inv_precise`):
  piece-by-piece `bump_weighted_local` with local symbol weight `M_loc(L) = pw M_i α_i β_i L` gives
  `‖bumpHmain c B_ĥ ξ - c⁻¹ B_ĥ(L)‖ ≤ C₀ (min(L^{1/2}, L^{-3/2})(c⁻² L⁻¹ + c⁻³ L⁻³) + c^{-5/2})
    + C₁ |K₁| c⁻¹ c⁻² I_fl(L) + C₃ |K₃| c^{-1/2} c⁻² I_fl(L)`
  with `C₀, C₁, C₃, c₀` independent of `K₁, K₃, c`.
  Corollaries:
  - `ceHhatBump_trans_inv` (`3/4 δ_L ≤ L ≤ 3 δ_L`):
    `‖bumpHmain c B_ĥ ξ - c⁻¹ B_ĥ(L)‖ ≤ (C₀ + C₁ |K₁| c^{-1/2} + C₃ |K₃|) c^{-7/4}`;
  - `ceHhatBump_mac_inv` (`3/4 δ_L ≤ L ≤ 1/4 log c`, and explicit `χ = 1` form on `3 δ_L ≤ L ≤ 1/4 log c`):
    `‖bumpHmain c B_ĥ ξ - c⁻¹ B_ĥ(L)‖ ≤ (C₀ + C₁ |K₁| c⁻¹ + C₃ |K₃| c^{-1/2}) c⁻² I_fl(L)`.
* **Far band** (`L ≥ 1/4 log c`, `ceHhatBump_far_inv`):
  `‖bumpHmain c B_ĥ ξ - c⁻¹ B_ĥ(L)‖ ≤ (C₀ + C₁ |K₁| c⁻¹ + C₃ |K₃| c⁻¹) c⁻² L⁻²`.
* **Assembly-ready combinations with `FctHhatMacStmt` / `FctHhatFarStmt`**:
  - `ceHhatBump_mac_sum_eq`: exact convex-combination identity (paper lines 1908--1909);
  - `ceHhatBump_mac_warp_lower`: combined warp + bump lower bound on `[3/4 δ_L, 1/4 log c]`;
  - `ceHhatBump_far_warp_lower`: combined warp + bump lower bound on `[1/4 log c, ∞)`.

Class: proved, no open hypotheses.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctSym.SymW FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-! ### 1. Local inversion helpers -/

private lemma bhat_rpow_neg_two {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma bhat_rpow_neg_three {x : ℝ} (hx : 0 < x) : x ^ (-3 : ℝ) = (x ^ 3)⁻¹ := by
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma norm_add4_le (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_add_le (a + b + c) d
  have h2 := norm_add_le (a + b) c
  have h3 := norm_add_le a b
  linarith

/-- On `1 ≤ c`, `0 < L ≤ 1/4 * log c`, we have `L^{3/2} ≤ c^{1/2}` (from `log(c^{1/3}) ≤ c^{1/3}`). -/
private lemma rpow_three_halves_le_sqrt_of_le_quarter_log {c L : ℝ} (hc1 : 1 ≤ c) (hL0 : 0 < L)
    (hLhi : L ≤ 1 / 4 * Real.log c) :
    L ^ (3 / 2 : ℝ) ≤ c ^ (1 / 2 : ℝ) := by
  have hc0 : 0 < c := by linarith
  have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hlog_le : Real.log (c ^ (1 / 3 : ℝ)) ≤ c ^ (1 / 3 : ℝ) :=
    (Real.log_le_sub_one_of_pos hc13_pos).trans (by linarith)
  have hlogc : Real.log c = 3 * Real.log (c ^ (1 / 3 : ℝ)) := by
    rw [Real.log_rpow hc0]; ring
  have hL_le : L ≤ c ^ (1 / 3 : ℝ) := by
    have h1 : 1 / 4 * Real.log c = 3 / 4 * Real.log (c ^ (1 / 3 : ℝ)) := by rw [hlogc]; ring
    have hlog_nn : 0 ≤ Real.log (c ^ (1 / 3 : ℝ)) :=
      Real.log_nonneg (Real.one_le_rpow hc1 (by norm_num))
    linarith
  calc L ^ (3 / 2 : ℝ) ≤ (c ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hL0.le hL_le (by norm_num)
    _ = c ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hc0.le]; norm_num

/-- Applying `bump_weighted_local` to a `SymW (Ici (3/2 * δ)) (pw M α β) K B` profile vanishing
below `3/2 * δ`, with local amplitude `M_loc(L) = pw M α β L`. -/
private lemma symW_bump_weighted_local_pw {α β a₀ : ℝ} (hβ : 3 / 2 ≤ β) (K : ℕ → ℝ) (ha0 : 0 < a₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℝ → ℝ) (δ M c ξ : ℝ),
      0 < δ → δ ≤ 1 → 3 / 2 * δ ≤ 1 → 0 ≤ M → 2 ≤ c → a₀ ≤ Real.sqrt c * δ → 0 < ξ →
      3 / 4 * δ ≤ Real.log (π ^ 2 * ξ) →
      (∀ x, x < 3 / 2 * δ → B x = 0) →
      SymW (Ici (3 / 2 * δ)) (pw M α β) K B →
      ‖bumpHmain c B ξ - ((c⁻¹ * B (Real.log (π ^ 2 * ξ)) : ℝ) : ℂ)‖ ≤
        C * pw M α β (Real.log (π ^ 2 * ξ)) *
          ((c ^ 2)⁻¹ * (Real.log (π ^ 2 * ξ))⁻¹ + (c ^ 3)⁻¹ * ((Real.log (π ^ 2 * ξ)) ^ 3)⁻¹) +
        C * M * bumpLambda α δ * ((c ^ 2)⁻¹ * δ) := by
  obtain ⟨C, hC, hloc⟩ := bump_weighted_local (b := 3 / 2) (α := α) (β := β) (by norm_num) hβ K K ha0
  refine ⟨C, hC, fun B δ M c ξ hδ0 hδ1 hδ32 hM hc2 hsc hξ hLlo hsup hsym => ?_⟩
  set L := Real.log (π ^ 2 * ξ)
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hLlo
  have hMloc : 0 ≤ pw M α β L := pw_nonneg hM hLpos
  have hprof := hsym.toBumpProfile hM hsup
  refine hloc B δ M (pw M α β L) c ξ hδ0 hδ1 hδ32 hM hMloc hc2 hsc hξ (by linarith) (fun k _ _ => ?_) hprof
  rcases lt_or_ge L (3 / 2 * δ) with hlt | hge
  · rw [iteratedDeriv_zero_of_support hsup k hlt, abs_zero]
    exact div_nonneg (mul_nonneg (hsym.K_nonneg k) hMloc) (pow_nonneg hLpos.le k)
  · refine (hsym.bound k L hge).trans (le_of_eq ?_)
    rw [div_eq_mul_inv]

/-- `bumpHmain` splits linearly over `p1 + p2 + p3 + p4` (wrapper around `bumpHmain_lin4` with `n = 1`). -/
private lemma bumpHmain_sum4 {δ c ξ : ℝ} {B1 B2 B3 B4 : ℝ → ℝ}
    {M1 M2 M3 M4 α1 α2 α3 α4 β1 β2 β3 β4 : ℝ} {K1 K2 K3 K4 : ℕ → ℝ}
    (hc : 1 ≤ c) (hδ0 : 0 < δ) (hδ1 : 3 / 2 * δ ≤ 1)
    (hβ1 : 3 / 2 ≤ β1) (hβ2 : 3 / 2 ≤ β2) (hβ3 : 3 / 2 ≤ β3) (hβ4 : 3 / 2 ≤ β4)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3) (hM4 : 0 ≤ M4) (hξ : 0 < ξ)
    (hb1 : BumpProfile (3 / 2) δ M1 α1 β1 K1 B1) (hb2 : BumpProfile (3 / 2) δ M2 α2 β2 K2 B2)
    (hb3 : BumpProfile (3 / 2) δ M3 α3 β3 K3 B3) (hb4 : BumpProfile (3 / 2) δ M4 α4 β4 K4 B4) :
    bumpHmain c (fun x => B1 x + B2 x + B3 x + B4 x) ξ =
      bumpHmain c B1 ξ + bumpHmain c B2 ξ + bumpHmain c B3 ξ + bumpHmain c B4 ξ := by
  have h := bumpHmain_lin4 (n := 1) hc hδ0 hδ1 hβ1 hβ2 hβ3 hβ4 hM1 hM2 hM3 hM4 hξ hb1 hb2 hb3 hb4
  simpa using h

/-! ### 1b. Per-piece mid-band error bounds -/

private lemma bhat_piece1_mid {Cloc1 M1 a₁ δ c L : ℝ}
    (hCloc1 : 0 ≤ Cloc1) (hM1 : 0 ≤ M1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc0 : 0 < c) (hL0 : 0 < L)
    (hδ_hi : δ ≤ a₁ * c ^ (-(1 / 2 : ℝ))) :
    Cloc1 * pw M1 (-(1 / 2)) (3 / 2) L * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) +
      Cloc1 * M1 * bumpLambda (-(1 / 2)) δ * ((c ^ 2)⁻¹ * δ) ≤
    max (Cloc1 * M1) (Cloc1 * M1 * 2 * a₁) *
      (min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) +
        c ^ (-(5 / 2 : ℝ))) := by
  set C0 := max (Cloc1 * M1) (Cloc1 * M1 * 2 * a₁)
  have hpw1 : pw M1 (-(1 / 2)) (3 / 2) L = M1 * min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) := by
    rw [pw_eq_min hL0 (by norm_num), neg_neg]
  have hlam1 : bumpLambda (-(1 / 2)) δ ≤ 2 := by
    unfold bumpLambda
    simp only [show (-(1 / 2 : ℝ)) ≠ 1 by norm_num, ↓reduceIte]
    have : δ ^ (1 - -(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one hδ0.le hδ1 (by norm_num)
    linarith
  have hc2δ : (c ^ 2)⁻¹ * δ ≤ a₁ * c ^ (-(5 / 2 : ℝ)) := by
    have hc212 : (c ^ 2)⁻¹ * c ^ (-(1 / 2 : ℝ)) = c ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
    calc (c ^ 2)⁻¹ * δ ≤ (c ^ 2)⁻¹ * (a₁ * c ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hδ_hi (by positivity)
      _ = a₁ * c ^ (-(5 / 2 : ℝ)) := by linear_combination a₁ * hc212
  have hmin0 : 0 ≤ min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) :=
    le_min (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _)
  have hA : Cloc1 * pw M1 (-(1 / 2)) (3 / 2) L * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) ≤
      C0 * (min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)) := by
    rw [hpw1]
    have hC01 : Cloc1 * M1 ≤ C0 := le_max_left _ _
    calc Cloc1 * (M1 * min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ)))) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)
        = (Cloc1 * M1) * (min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)) := by ring
      _ ≤ C0 * (min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)) :=
          mul_le_mul_of_nonneg_right hC01 (by positivity)
  have hB : Cloc1 * M1 * bumpLambda (-(1 / 2)) δ * ((c ^ 2)⁻¹ * δ) ≤ C0 * c ^ (-(5 / 2 : ℝ)) := by
    have hC02 : Cloc1 * M1 * 2 * a₁ ≤ C0 := le_max_right _ _
    have hlam0 : 0 ≤ bumpLambda (-(1 / 2)) δ := by linarith [one_le_bumpLambda (α := -(1 / 2)) hδ0 hδ1]
    calc Cloc1 * M1 * bumpLambda (-(1 / 2)) δ * ((c ^ 2)⁻¹ * δ)
        ≤ Cloc1 * M1 * 2 * (a₁ * c ^ (-(5 / 2 : ℝ))) := by gcongr
      _ = (Cloc1 * M1 * 2 * a₁) * c ^ (-(5 / 2 : ℝ)) := by ring
      _ ≤ C0 * c ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hC02 (by positivity)
  linarith

private lemma bhat_piece2_mid {Cloc2 M2_0 a₀ a₁ K1 δ c L : ℝ}
    (hCloc2 : 0 ≤ Cloc2) (hM2 : 0 ≤ M2_0) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc1 : 1 ≤ c) (hL0 : 0 < L)
    (hδ_lo : a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ) (hδ_hi : δ ≤ a₁ * c ^ (-(1 / 2 : ℝ)))
    (hL_lo : 3 / 4 * δ ≤ L) (hL_hi : L ≤ 1 / 4 * Real.log c) :
    Cloc2 * pw (M2_0 * |K1| * c⁻¹ ^ 2) (5 / 2) (7 / 2) L * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) +
      Cloc2 * (M2_0 * |K1| * c⁻¹ ^ 2) * bumpLambda (5 / 2) δ * ((c ^ 2)⁻¹ * δ) ≤
    Cloc2 * M2_0 * (((3 / 4 * a₀) ^ (-2 : ℝ) + (3 / 4 * a₀) ^ (-4 : ℝ) + 2) +
        (1 + a₀ ^ (-(3 / 2 : ℝ))) * a₁) * uctAlphaFl⁻¹ *
      |K1| * c⁻¹ * (c ^ 2)⁻¹ * uctIfl L := by
  have hc0 : 0 < c := by linarith
  have hαfl : 0 < uctAlphaFl := uctAlphaFl_pos
  set M2 := M2_0 * |K1| * c⁻¹ ^ 2
  set K2_loc := (3 / 4 * a₀) ^ (-2 : ℝ) + (3 / 4 * a₀) ^ (-4 : ℝ) + 2
  set K2_tail := (1 + a₀ ^ (-(3 / 2 : ℝ))) * a₁
  have hLa : 3 / 4 * a₀ * c ^ (-(1 / 2 : ℝ)) ≤ L := by
    have := mul_le_mul_of_nonneg_left hδ_lo (by norm_num : (0 : ℝ) ≤ 3 / 4); linarith
  have hc_half_le_L : c ^ (-(1 / 2 : ℝ)) ≤ L ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hc0.le, Real.rpow_neg hL0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) (rpow_three_halves_le_sqrt_of_le_quarter_log hc1 hL0 hL_hi)
  have hloc2_le : pw M2 (5 / 2) (7 / 2) L * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) ≤
      M2_0 * |K1| * K2_loc * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
    by_cases hL1 : L ≤ 1
    · have hpw : pw M2 (5 / 2) (7 / 2) L = M2 * L ^ (-(5 / 2 : ℝ)) := by simp [pw, hL1]
      rw [hpw]
      have hL_neg2 : L ^ (-2 : ℝ) ≤ (3 / 4 * a₀) ^ (-2 : ℝ) * c := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hLa (by norm_num : (-2 : ℝ) ≤ 0)
        refine h1.trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc0.le]; norm_num
      have hL_neg4 : L ^ (-4 : ℝ) ≤ (3 / 4 * a₀) ^ (-4 : ℝ) * c ^ 2 := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hLa (by norm_num : (-4 : ℝ) ≤ 0)
        refine h1.trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc0.le]; norm_num
      have h1 : L ^ (-(5 / 2 : ℝ)) * L⁻¹ = L ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; norm_num
      have h2' : L ^ (-(5 / 2 : ℝ)) * (L ^ 3)⁻¹ = L ^ (-4 : ℝ) * L ^ (-(3 / 2 : ℝ)) := by
        rw [← bhat_rpow_neg_three hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; norm_num
      have hterm1 : c⁻¹ ^ 2 * (c ^ 2)⁻¹ * (L ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ))) ≤
          (3 / 4 * a₀) ^ (-2 : ℝ) * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
        have hc_eq : c⁻¹ ^ 2 * (c ^ 2)⁻¹ * c = c⁻¹ * (c ^ 2)⁻¹ := by field_simp [hc0.ne']
        calc c⁻¹ ^ 2 * (c ^ 2)⁻¹ * (L ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)))
            ≤ c⁻¹ ^ 2 * (c ^ 2)⁻¹ * (((3 / 4 * a₀) ^ (-2 : ℝ) * c) * L ^ (-(3 / 2 : ℝ))) := by gcongr
          _ = (3 / 4 * a₀) ^ (-2 : ℝ) * (c⁻¹ ^ 2 * (c ^ 2)⁻¹ * c) * L ^ (-(3 / 2 : ℝ)) := by ring
          _ = (3 / 4 * a₀) ^ (-2 : ℝ) * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by rw [hc_eq]; ring
      have hterm2 : c⁻¹ ^ 2 * (c ^ 3)⁻¹ * (L ^ (-4 : ℝ) * L ^ (-(3 / 2 : ℝ))) ≤
          (3 / 4 * a₀) ^ (-4 : ℝ) * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
        have hc_eq : c⁻¹ ^ 2 * (c ^ 3)⁻¹ * c ^ 2 = c⁻¹ * (c ^ 2)⁻¹ := by field_simp [hc0.ne']
        calc c⁻¹ ^ 2 * (c ^ 3)⁻¹ * (L ^ (-4 : ℝ) * L ^ (-(3 / 2 : ℝ)))
            ≤ c⁻¹ ^ 2 * (c ^ 3)⁻¹ * (((3 / 4 * a₀) ^ (-4 : ℝ) * c ^ 2) * L ^ (-(3 / 2 : ℝ))) := by gcongr
          _ = (3 / 4 * a₀) ^ (-4 : ℝ) * (c⁻¹ ^ 2 * (c ^ 3)⁻¹ * c ^ 2) * L ^ (-(3 / 2 : ℝ)) := by ring
          _ = (3 / 4 * a₀) ^ (-4 : ℝ) * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by rw [hc_eq]; ring
      have hsum : c⁻¹ ^ 2 * (L ^ (-(5 / 2 : ℝ)) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)) ≤
          K2_loc * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
        have heq : c⁻¹ ^ 2 * (L ^ (-(5 / 2 : ℝ)) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)) =
            c⁻¹ ^ 2 * (c ^ 2)⁻¹ * (L ^ (-(5 / 2 : ℝ)) * L⁻¹) +
            c⁻¹ ^ 2 * (c ^ 3)⁻¹ * (L ^ (-(5 / 2 : ℝ)) * (L ^ 3)⁻¹) := by ring
        rw [heq, h1, h2']
        have hposL : 0 ≤ c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by positivity
        dsimp only [K2_loc]; linarith
      calc M2 * L ^ (-(5 / 2 : ℝ)) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)
          = (M2_0 * |K1|) * (c⁻¹ ^ 2 * (L ^ (-(5 / 2 : ℝ)) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹))) := by
            dsimp only [M2]; ring
        _ ≤ (M2_0 * |K1|) * (K2_loc * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = M2_0 * |K1| * K2_loc * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by ring
    · have hLgt : 1 ≤ L := (not_le.mp hL1).le
      have hpw : pw M2 (5 / 2) (7 / 2) L = M2 * L ^ (-(7 / 2 : ℝ)) := by simp [pw, hL1]
      rw [hpw]
      have hL72 : L ^ (-(7 / 2 : ℝ)) ≤ L ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hLgt (by norm_num)
      have hLinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLgt
      have hL3inv : (L ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hLgt)
      have hc3_le : (c ^ 3)⁻¹ ≤ (c ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
      have hbr : (c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹ ≤ 2 * (c ^ 2)⁻¹ := by
        have h1 : (c ^ 2)⁻¹ * L⁻¹ ≤ (c ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hLinv (by positivity)
        have h2' : (c ^ 3)⁻¹ * (L ^ 3)⁻¹ ≤ (c ^ 2)⁻¹ * 1 :=
          (mul_le_mul_of_nonneg_left hL3inv (by positivity)).trans (by linarith)
        linarith
      have hci : c⁻¹ ^ 2 ≤ c⁻¹ := by
        have : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
        nlinarith [inv_nonneg.mpr hc0.le]
      have h2le : (2 : ℝ) ≤ K2_loc := by
        dsimp only [K2_loc]
        have : 0 ≤ (3 / 4 * a₀) ^ (-2 : ℝ) := by positivity
        have : 0 ≤ (3 / 4 * a₀) ^ (-4 : ℝ) := by positivity
        linarith
      calc M2 * L ^ (-(7 / 2 : ℝ)) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)
          ≤ (M2_0 * |K1| * c⁻¹) * L ^ (-(3 / 2 : ℝ)) * (2 * (c ^ 2)⁻¹) := by
            have hM2le : M2 ≤ M2_0 * |K1| * c⁻¹ := by
              dsimp only [M2]; exact mul_le_mul_of_nonneg_left hci (by positivity)
            exact mul_le_mul (mul_le_mul hM2le hL72 (by positivity) (by positivity)) hbr (by positivity) (by positivity)
        _ = 2 * (M2_0 * |K1| * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ))) := by ring
        _ ≤ K2_loc * (M2_0 * |K1| * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = M2_0 * |K1| * K2_loc * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by ring
  have htail2_le : M2 * bumpLambda (5 / 2) δ * ((c ^ 2)⁻¹ * δ) ≤
      M2_0 * |K1| * K2_tail * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
    have hlam2 : bumpLambda (5 / 2) δ ≤ (1 + a₀ ^ (-(3 / 2 : ℝ))) * c ^ (3 / 4 : ℝ) := by
      unfold bumpLambda
      simp only [show (5 / 2 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      have hδ32' : δ ^ (1 - (5 / 2 : ℝ)) ≤ a₀ ^ (-(3 / 2 : ℝ)) * c ^ (3 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hδ_lo (by norm_num : (-(3 / 2 : ℝ)) ≤ 0)
        rw [show (1 : ℝ) - 5 / 2 = -(3 / 2) by norm_num]
        refine h1.trans_eq ?_
        rw [Real.mul_rpow ha₀.le (by positivity), ← Real.rpow_mul hc0.le]; norm_num
      have hc34 : 1 ≤ c ^ (3 / 4 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
      linarith
    have hc2δ : (c ^ 2)⁻¹ * δ ≤ a₁ * c ^ (-(5 / 2 : ℝ)) := by
      have hc212 : (c ^ 2)⁻¹ * c ^ (-(1 / 2 : ℝ)) = c ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast c 2, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
      calc (c ^ 2)⁻¹ * δ ≤ (c ^ 2)⁻¹ * (a₁ * c ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hδ_hi (by positivity)
        _ = a₁ * c ^ (-(5 / 2 : ℝ)) := by linear_combination a₁ * hc212
    have hpow : c⁻¹ ^ 2 * c ^ (3 / 4 : ℝ) * c ^ (-(5 / 2 : ℝ)) ≤ c⁻¹ * (c ^ 2)⁻¹ * c ^ (-(1 / 2 : ℝ)) := by
      have hL' : c⁻¹ ^ 2 * c ^ (3 / 4 : ℝ) * c ^ (-(5 / 2 : ℝ)) = c ^ (-(15 / 4 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hc0.le,
          ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
      have hR' : c⁻¹ * (c ^ 2)⁻¹ * c ^ (-(1 / 2 : ℝ)) = c ^ (-(7 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_natCast c 2, ← Real.rpow_neg hc0.le,
          ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
      rw [hL', hR']
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hlam0 : 0 ≤ bumpLambda (5 / 2) δ := by linarith [one_le_bumpLambda (α := 5 / 2) hδ0 hδ1]
    calc M2 * bumpLambda (5 / 2) δ * ((c ^ 2)⁻¹ * δ)
        ≤ M2 * ((1 + a₀ ^ (-(3 / 2 : ℝ))) * c ^ (3 / 4 : ℝ)) * (a₁ * c ^ (-(5 / 2 : ℝ))) := by gcongr
      _ = M2_0 * |K1| * K2_tail * (c⁻¹ ^ 2 * c ^ (3 / 4 : ℝ) * c ^ (-(5 / 2 : ℝ))) := by
          dsimp only [M2, K2_tail]; ring
      _ ≤ M2_0 * |K1| * K2_tail * (c⁻¹ * (c ^ 2)⁻¹ * c ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ M2_0 * |K1| * K2_tail * (c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = M2_0 * |K1| * K2_tail * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by ring
  have hIfl_eq : L ^ (-(3 / 2 : ℝ)) = uctAlphaFl⁻¹ * uctIfl L := by
    unfold uctIfl; field_simp [hαfl.ne']
  rw [hIfl_eq] at hloc2_le htail2_le
  have h1 := mul_le_mul_of_nonneg_left hloc2_le hCloc2
  have h2 := mul_le_mul_of_nonneg_left htail2_le hCloc2
  dsimp only [K2_loc, K2_tail] at h1 h2
  linarith

private lemma bhat_piece3_mid {Cloc3 M3_0 a₀ a₁ K1 δ c L : ℝ}
    (hCloc3 : 0 ≤ Cloc3) (hM3 : 0 ≤ M3_0) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc1 : 1 ≤ c) (hL0 : 0 < L)
    (hδ_lo : a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ) (hδ_hi : δ ≤ a₁ * c ^ (-(1 / 2 : ℝ)))
    (hL_lo : 3 / 4 * δ ≤ L) (hL_hi : L ≤ 1 / 4 * Real.log c) :
    Cloc3 * pw (M3_0 * |K1| * c⁻¹) (1 / 2) (3 / 2) L * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) +
      Cloc3 * (M3_0 * |K1| * c⁻¹) * bumpLambda (1 / 2) δ * ((c ^ 2)⁻¹ * δ) ≤
    Cloc3 * M3_0 * ((1 + (3 / 4 * a₀) ^ (-2 : ℝ) + 2) + 2 * a₁) * uctAlphaFl⁻¹ *
      |K1| * c⁻¹ * (c ^ 2)⁻¹ * uctIfl L := by
  have hc0 : 0 < c := by linarith
  have hαfl : 0 < uctAlphaFl := uctAlphaFl_pos
  set M3 := M3_0 * |K1| * c⁻¹
  set K3_loc := 1 + (3 / 4 * a₀) ^ (-2 : ℝ) + 2
  set K3_tail := 2 * a₁
  have hLa : 3 / 4 * a₀ * c ^ (-(1 / 2 : ℝ)) ≤ L := by
    have := mul_le_mul_of_nonneg_left hδ_lo (by norm_num : (0 : ℝ) ≤ 3 / 4); linarith
  have hc_half_le_L : c ^ (-(1 / 2 : ℝ)) ≤ L ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hc0.le, Real.rpow_neg hL0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) (rpow_three_halves_le_sqrt_of_le_quarter_log hc1 hL0 hL_hi)
  have hloc3_le : pw M3 (1 / 2) (3 / 2) L * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) ≤
      M3_0 * |K1| * K3_loc * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
    by_cases hL1 : L ≤ 1
    · have hpw : pw M3 (1 / 2) (3 / 2) L = M3 * L ^ (-(1 / 2 : ℝ)) := by simp [pw, hL1]
      rw [hpw]
      have hL_neg2 : L ^ (-2 : ℝ) ≤ (3 / 4 * a₀) ^ (-2 : ℝ) * c := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hLa (by norm_num : (-2 : ℝ) ≤ 0)
        refine h1.trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc0.le]; norm_num
      have h1 : L ^ (-(1 / 2 : ℝ)) * L⁻¹ = L ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hL0]; norm_num
      have h2' : L ^ (-(1 / 2 : ℝ)) * (L ^ 3)⁻¹ = L ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)) := by
        rw [← bhat_rpow_neg_three hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; norm_num
      have hterm2 : (c ^ 3)⁻¹ * (L ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ))) ≤
          (3 / 4 * a₀) ^ (-2 : ℝ) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
        have hc_eq : (c ^ 3)⁻¹ * c = (c ^ 2)⁻¹ := by field_simp [hc0.ne']
        calc (c ^ 3)⁻¹ * (L ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)))
            ≤ (c ^ 3)⁻¹ * (((3 / 4 * a₀) ^ (-2 : ℝ) * c) * L ^ (-(3 / 2 : ℝ))) := by gcongr
          _ = (3 / 4 * a₀) ^ (-2 : ℝ) * ((c ^ 3)⁻¹ * c) * L ^ (-(3 / 2 : ℝ)) := by ring
          _ = (3 / 4 * a₀) ^ (-2 : ℝ) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by rw [hc_eq]
      have hsum : L ^ (-(1 / 2 : ℝ)) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) ≤
          K3_loc * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
        have heq : L ^ (-(1 / 2 : ℝ)) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) =
            (c ^ 2)⁻¹ * (L ^ (-(1 / 2 : ℝ)) * L⁻¹) + (c ^ 3)⁻¹ * (L ^ (-(1 / 2 : ℝ)) * (L ^ 3)⁻¹) := by ring
        rw [heq, h1, h2']
        have hposL : 0 ≤ (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by positivity
        dsimp only [K3_loc]; linarith
      calc M3 * L ^ (-(1 / 2 : ℝ)) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)
          = M3 * (L ^ (-(1 / 2 : ℝ)) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)) := by ring
        _ ≤ M3 * (K3_loc * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = M3_0 * |K1| * K3_loc * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by dsimp only [M3]; ring
    · have hLgt : 1 ≤ L := (not_le.mp hL1).le
      have hpw : pw M3 (1 / 2) (3 / 2) L = M3 * L ^ (-(3 / 2 : ℝ)) := by simp [pw, hL1]
      rw [hpw]
      have hLinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLgt
      have hL3inv : (L ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hLgt)
      have hc3_le : (c ^ 3)⁻¹ ≤ (c ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
      have hbr : (c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹ ≤ 2 * (c ^ 2)⁻¹ := by
        have h1 : (c ^ 2)⁻¹ * L⁻¹ ≤ (c ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hLinv (by positivity)
        have h2' : (c ^ 3)⁻¹ * (L ^ 3)⁻¹ ≤ (c ^ 2)⁻¹ * 1 :=
          (mul_le_mul_of_nonneg_left hL3inv (by positivity)).trans (by linarith)
        linarith
      have h2le : (2 : ℝ) ≤ K3_loc := by
        dsimp only [K3_loc]
        have : 0 ≤ (3 / 4 * a₀) ^ (-2 : ℝ) := by positivity
        linarith
      calc M3 * L ^ (-(3 / 2 : ℝ)) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)
          ≤ M3 * L ^ (-(3 / 2 : ℝ)) * (2 * (c ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = 2 * (M3_0 * |K1| * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ))) := by dsimp only [M3]; ring
        _ ≤ K3_loc * (M3_0 * |K1| * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = M3_0 * |K1| * K3_loc * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by ring
  have htail3_le : M3 * bumpLambda (1 / 2) δ * ((c ^ 2)⁻¹ * δ) ≤
      M3_0 * |K1| * K3_tail * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
    have hlam3 : bumpLambda (1 / 2) δ ≤ 2 := by
      unfold bumpLambda
      simp only [show (1 / 2 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      have : δ ^ (1 - (1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one hδ0.le hδ1 (by norm_num)
      linarith
    have hc2δ : (c ^ 2)⁻¹ * δ ≤ a₁ * c ^ (-(5 / 2 : ℝ)) := by
      have hc212 : (c ^ 2)⁻¹ * c ^ (-(1 / 2 : ℝ)) = c ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast c 2, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
      calc (c ^ 2)⁻¹ * δ ≤ (c ^ 2)⁻¹ * (a₁ * c ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hδ_hi (by positivity)
        _ = a₁ * c ^ (-(5 / 2 : ℝ)) := by linear_combination a₁ * hc212
    have hc52 : c ^ (-(5 / 2 : ℝ)) = (c ^ 2)⁻¹ * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
    have hlam0 : 0 ≤ bumpLambda (1 / 2) δ := by linarith [one_le_bumpLambda (α := 1 / 2) hδ0 hδ1]
    calc M3 * bumpLambda (1 / 2) δ * ((c ^ 2)⁻¹ * δ)
        ≤ M3 * 2 * (a₁ * c ^ (-(5 / 2 : ℝ))) := by gcongr
      _ = M3_0 * |K1| * K3_tail * c⁻¹ * ((c ^ 2)⁻¹ * c ^ (-(1 / 2 : ℝ))) := by
          rw [hc52]; dsimp only [M3, K3_tail]; ring
      _ ≤ M3_0 * |K1| * K3_tail * c⁻¹ * ((c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = M3_0 * |K1| * K3_tail * c⁻¹ * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by ring
  have hIfl_eq : L ^ (-(3 / 2 : ℝ)) = uctAlphaFl⁻¹ * uctIfl L := by
    unfold uctIfl; field_simp [hαfl.ne']
  rw [hIfl_eq] at hloc3_le htail3_le
  have h1 := mul_le_mul_of_nonneg_left hloc3_le hCloc3
  have h2 := mul_le_mul_of_nonneg_left htail3_le hCloc3
  dsimp only [K3_loc, K3_tail] at h1 h2
  linarith

private lemma bhat_piece4_mid {Cloc4 M4_0 a₀ a₁ K3 δ c L : ℝ}
    (hCloc4 : 0 ≤ Cloc4) (hM4 : 0 ≤ M4_0) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc1 : 1 ≤ c) (hL0 : 0 < L)
    (hδ_lo : a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ) (hδ_hi : δ ≤ a₁ * c ^ (-(1 / 2 : ℝ)))
    (hL_lo : 3 / 4 * δ ≤ L) (hL_hi : L ≤ 1 / 4 * Real.log c) :
    Cloc4 * pw (M4_0 * |K3| * c⁻¹) (3 / 2) (3 / 2) L * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) +
      Cloc4 * (M4_0 * |K3| * c⁻¹) * bumpLambda (3 / 2) δ * ((c ^ 2)⁻¹ * δ) ≤
    Cloc4 * M4_0 * (((3 / 4 * a₀)⁻¹ + (3 / 4 * a₀) ^ (-3 : ℝ)) +
        (1 + a₀ ^ (-(1 / 2 : ℝ))) * a₁) * uctAlphaFl⁻¹ *
      |K3| * c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by
  have hc0 : 0 < c := by linarith
  have hαfl : 0 < uctAlphaFl := uctAlphaFl_pos
  set M4 := M4_0 * |K3| * c⁻¹
  set K4_loc := (3 / 4 * a₀)⁻¹ + (3 / 4 * a₀) ^ (-3 : ℝ)
  set K4_tail := (1 + a₀ ^ (-(1 / 2 : ℝ))) * a₁
  have hLa : 3 / 4 * a₀ * c ^ (-(1 / 2 : ℝ)) ≤ L := by
    have := mul_le_mul_of_nonneg_left hδ_lo (by norm_num : (0 : ℝ) ≤ 3 / 4); linarith
  have hc_half_le_L : c ^ (-(1 / 2 : ℝ)) ≤ L ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hc0.le, Real.rpow_neg hL0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) (rpow_three_halves_le_sqrt_of_le_quarter_log hc1 hL0 hL_hi)
  have hloc4_le : pw M4 (3 / 2) (3 / 2) L * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) ≤
      M4_0 * |K3| * K4_loc * c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
    rw [pw_self]
    have hL_inv : L⁻¹ ≤ (3 / 4 * a₀)⁻¹ * c ^ (1 / 2 : ℝ) := by
      have h1 := inv_anti₀ (by positivity : 0 < 3 / 4 * a₀ * c ^ (-(1 / 2 : ℝ))) hLa
      rw [mul_inv, ← Real.rpow_neg hc0.le, neg_neg] at h1; exact h1
    have hL_neg3 : (L ^ 3)⁻¹ ≤ (3 / 4 * a₀) ^ (-3 : ℝ) * c ^ (3 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hLa (by norm_num : (-3 : ℝ) ≤ 0)
      rw [← bhat_rpow_neg_three hL0]
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc0.le]; norm_num
    have hc_eq1 : c⁻¹ * (c ^ 2)⁻¹ * c ^ (1 / 2 : ℝ) = c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ := by
      have : c⁻¹ * c ^ (1 / 2 : ℝ) = c ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
      linear_combination (c ^ 2)⁻¹ * this
    have hc_eq2 : c⁻¹ * (c ^ 3)⁻¹ * c ^ (3 / 2 : ℝ) = c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ := by
      have h1 : c⁻¹ * (c ^ 3)⁻¹ * c ^ (3 / 2 : ℝ) = c ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_natCast c 3, ← Real.rpow_neg hc0.le,
          ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
      have h2 : c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ = c ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast c 2, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
      rw [h1, h2]
    have hbr : c⁻¹ * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) ≤
        K4_loc * c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ := by
      calc c⁻¹ * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)
          ≤ c⁻¹ * ((c ^ 2)⁻¹ * ((3 / 4 * a₀)⁻¹ * c ^ (1 / 2 : ℝ)) +
              (c ^ 3)⁻¹ * ((3 / 4 * a₀) ^ (-3 : ℝ) * c ^ (3 / 2 : ℝ))) := by gcongr
        _ = (3 / 4 * a₀)⁻¹ * (c⁻¹ * (c ^ 2)⁻¹ * c ^ (1 / 2 : ℝ)) +
            (3 / 4 * a₀) ^ (-3 : ℝ) * (c⁻¹ * (c ^ 3)⁻¹ * c ^ (3 / 2 : ℝ)) := by ring
        _ = K4_loc * c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ := by
            rw [hc_eq1, hc_eq2]; dsimp only [K4_loc]; ring
    calc M4 * L ^ (-(3 / 2 : ℝ)) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)
        = M4_0 * |K3| * L ^ (-(3 / 2 : ℝ)) * (c⁻¹ * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)) := by
          dsimp only [M4]; ring
      _ ≤ M4_0 * |K3| * L ^ (-(3 / 2 : ℝ)) * (K4_loc * c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = M4_0 * |K3| * K4_loc * c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by ring
  have htail4_le : M4 * bumpLambda (3 / 2) δ * ((c ^ 2)⁻¹ * δ) ≤
      M4_0 * |K3| * K4_tail * c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
    have hlam4 : bumpLambda (3 / 2) δ ≤ (1 + a₀ ^ (-(1 / 2 : ℝ))) * c ^ (1 / 4 : ℝ) := by
      unfold bumpLambda
      simp only [show (3 / 2 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      have hδ12' : δ ^ (1 - (3 / 2 : ℝ)) ≤ a₀ ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hδ_lo (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
        rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) by norm_num]
        refine h1.trans_eq ?_
        rw [Real.mul_rpow ha₀.le (by positivity), ← Real.rpow_mul hc0.le]; norm_num
      have hc14 : 1 ≤ c ^ (1 / 4 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
      linarith
    have hc2δ : (c ^ 2)⁻¹ * δ ≤ a₁ * c ^ (-(5 / 2 : ℝ)) := by
      have hc212 : (c ^ 2)⁻¹ * c ^ (-(1 / 2 : ℝ)) = c ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast c 2, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
      calc (c ^ 2)⁻¹ * δ ≤ (c ^ 2)⁻¹ * (a₁ * c ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hδ_hi (by positivity)
        _ = a₁ * c ^ (-(5 / 2 : ℝ)) := by linear_combination a₁ * hc212
    have hpow : c⁻¹ * c ^ (1 / 4 : ℝ) * c ^ (-(5 / 2 : ℝ)) ≤
        c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * c ^ (-(1 / 2 : ℝ)) := by
      have hL' : c⁻¹ * c ^ (1 / 4 : ℝ) * c ^ (-(5 / 2 : ℝ)) = c ^ (-(13 / 4 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
      have hR' : c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * c ^ (-(1 / 2 : ℝ)) = c ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast c 2, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0,
          ← Real.rpow_add hc0]; norm_num
      rw [hL', hR']
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hlam0 : 0 ≤ bumpLambda (3 / 2) δ := by linarith [one_le_bumpLambda (α := 3 / 2) hδ0 hδ1]
    calc M4 * bumpLambda (3 / 2) δ * ((c ^ 2)⁻¹ * δ)
        ≤ M4 * ((1 + a₀ ^ (-(1 / 2 : ℝ))) * c ^ (1 / 4 : ℝ)) * (a₁ * c ^ (-(5 / 2 : ℝ))) := by gcongr
      _ = M4_0 * |K3| * K4_tail * (c⁻¹ * c ^ (1 / 4 : ℝ) * c ^ (-(5 / 2 : ℝ))) := by
          dsimp only [M4, K4_tail]; ring
      _ ≤ M4_0 * |K3| * K4_tail * (c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * c ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ M4_0 * |K3| * K4_tail * (c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = M4_0 * |K3| * K4_tail * c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by ring
  have hIfl_eq : L ^ (-(3 / 2 : ℝ)) = uctAlphaFl⁻¹ * uctIfl L := by
    unfold uctIfl; field_simp [hαfl.ne']
  rw [hIfl_eq] at hloc4_le htail4_le
  have h1 := mul_le_mul_of_nonneg_left hloc4_le hCloc4
  have h2 := mul_le_mul_of_nonneg_left htail4_le hCloc4
  dsimp only [K4_loc, K4_tail] at h1 h2
  linarith

/-! ### 2. Window & middle band (`L ≤ 3/4 δ_L`): exponential decay -/

/-- **Window and middle-band bound for `B_ĥ`** (`fct:bump-5` (1), `fct:ce-band` lines 1857--1858):
for `L = log(π² ξ) ≤ 3/4 δ_L`, `bumpHmain c (ceHhatBump χ h K1 K3 c) ξ` is `O(exp(-κ c^{1/4}))`,
with constants `C₀, C₁, C₃, κ` and threshold `c₀` independent of `K₁, K₃, c`. -/
theorem ceHhatBump_pretrans_bound {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) :
    ∃ C0 C1 C3 κ c₀ : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C3 ∧ 0 < κ ∧ 2 ≤ c₀ ∧
      ∀ (K1 K3 c ξ : ℝ), c₀ ≤ c → 0 < ξ → Real.log (π ^ 2 * ξ) ≤ 3 / 4 * physDelta c →
        ‖bumpHmain c (ceHhatBump χ h K1 K3 c) ξ‖ ≤
          (C0 + C1 * |K1| * c⁻¹ + C3 * |K3| * c⁻¹) * Real.exp (-(κ * Real.sqrt (Real.sqrt c))) := by
  obtain ⟨c_d, a₀, _, M1, M2_0, M3_0, M4_0, _, _, _, _, K_B,
    hcd2, ha₀, _, hM1, hM2, hM3, hM4, _, hdec⟩ := ceHhatBump_decomp hχ hK4 h
  obtain ⟨C, κ, hC0, hκ0, hsmall⟩ := fct_bump5_main_small (α := 5 / 2) (β := 3 / 2) le_rfl K_B ha₀
  refine ⟨C * M1, C * (M2_0 + M3_0), C * M4_0, κ, c_d,
    by positivity, by positivity, by positivity, hκ0, hcd2, fun K1 K3 c ξ hc hξ hL => ?_⟩
  obtain ⟨⟨_, _, hsqrt_δ, hδ0, hδ1, hδ32, _, _, _⟩, _, _, _, _, _, _, _, _, _, _, hprof⟩ :=
    hdec K1 K3 c hc
  have hc1 : 1 ≤ c := by linarith
  have hci : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hci0 : 0 ≤ c⁻¹ := inv_nonneg.mpr (by linarith)
  have hM0 : 0 ≤ M1 + M2_0 * |K1| * c⁻¹ ^ 2 + M3_0 * |K1| * c⁻¹ + M4_0 * |K3| * c⁻¹ := by positivity
  have hbd := hsmall (ceHhatBump χ h K1 K3 c) (physDelta c)
    (M1 + M2_0 * |K1| * c⁻¹ ^ 2 + M3_0 * |K1| * c⁻¹ + M4_0 * |K3| * c⁻¹) c ξ
    hδ0 hδ1 hδ32 hM0 hc1 hsqrt_δ hξ (by linarith) hprof
  refine hbd.trans ?_
  have hc2_le : c⁻¹ ^ 2 ≤ c⁻¹ := by nlinarith
  have hM_le : C * (M1 + M2_0 * |K1| * c⁻¹ ^ 2 + M3_0 * |K1| * c⁻¹ + M4_0 * |K3| * c⁻¹) ≤
      C * M1 + C * (M2_0 + M3_0) * |K1| * c⁻¹ + C * M4_0 * |K3| * c⁻¹ := by
    have h1 : M2_0 * |K1| * c⁻¹ ^ 2 ≤ M2_0 * |K1| * c⁻¹ :=
      mul_le_mul_of_nonneg_left hc2_le (mul_nonneg hM2 (abs_nonneg K1))
    nlinarith
  exact mul_le_mul_of_nonneg_right hM_le (Real.exp_pos _).le

/-! ### 3. Transition & macroscopic band (`3/4 δ_L ≤ L ≤ 1/4 log c`): precision inversion -/

/-- **Precision Fourier inversion of `c⁻¹ B_ĥ` on `3/4 δ_L ≤ L ≤ 1/4 log c`**
(`fct:bump-5` (2) with local symbol weight `pw M_i α_i β_i L` applied to the four pieces of
`fct:bump-sym-check` (c)):
```
‖bumpHmain c (ceHhatBump χ h K1 K3 c) ξ - c⁻¹ ceHhatBump χ h K1 K3 c L‖ ≤
  C₀ (min(L^{1/2}, L^{-3/2}) (c⁻² L⁻¹ + c⁻³ L⁻³) + c^{-5/2})
    + C₁ |K₁| c⁻¹ c⁻² I_fl(L)
    + C₃ |K₃| c^{-1/2} c⁻² I_fl(L)
```
with constants `C₀, C₁, C₃` and threshold `c₀` independent of `K₁, K₃, c`. -/
theorem ceHhatBump_mid_inv_precise {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) :
    ∃ C0 C1 C3 c₀ : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C3 ∧ 2 ≤ c₀ ∧
      ∀ (K1 K3 c ξ : ℝ), c₀ ≤ c → 0 < ξ →
        3 / 4 * physDelta c ≤ Real.log (π ^ 2 * ξ) →
        Real.log (π ^ 2 * ξ) ≤ 1 / 4 * Real.log c →
        let L := Real.log (π ^ 2 * ξ)
        ‖bumpHmain c (ceHhatBump χ h K1 K3 c) ξ - ((c⁻¹ * ceHhatBump χ h K1 K3 c L : ℝ) : ℂ)‖ ≤
          C0 * (min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) +
              c ^ (-(5 / 2 : ℝ))) +
          C1 * |K1| * c⁻¹ * (c ^ 2)⁻¹ * uctIfl L +
          C3 * |K3| * c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by
  obtain ⟨c_d, a₀, a₁, M1, M2_0, M3_0, M4_0, K1_k, K2_k, K3_k, K4_k, _,
    hcd2, ha₀, ha₁, hM1, hM2, hM3, hM4, _, hdec⟩ := ceHhatBump_decomp hχ hK4 h
  obtain ⟨Cloc1, hCloc1, hloc1⟩ := symW_bump_weighted_local_pw (α := -(1 / 2)) (β := 3 / 2) le_rfl K1_k ha₀
  obtain ⟨Cloc2, hCloc2, hloc2⟩ := symW_bump_weighted_local_pw (α := 5 / 2) (β := 7 / 2) (by norm_num) K2_k ha₀
  obtain ⟨Cloc3, hCloc3, hloc3⟩ := symW_bump_weighted_local_pw (α := 1 / 2) (β := 3 / 2) le_rfl K3_k ha₀
  obtain ⟨Cloc4, hCloc4, hloc4⟩ := symW_bump_weighted_local_pw (α := 3 / 2) (β := 3 / 2) le_rfl K4_k ha₀
  have hαfl : 0 < uctAlphaFl := uctAlphaFl_pos
  set C0 : ℝ := max (Cloc1 * M1) (Cloc1 * M1 * 2 * a₁)
  set C2_part : ℝ := Cloc2 * M2_0 * (((3 / 4 * a₀) ^ (-2 : ℝ) + (3 / 4 * a₀) ^ (-4 : ℝ) + 2) +
    (1 + a₀ ^ (-(3 / 2 : ℝ))) * a₁) * uctAlphaFl⁻¹
  set C3_part : ℝ := Cloc3 * M3_0 * ((1 + (3 / 4 * a₀) ^ (-2 : ℝ) + 2) + 2 * a₁) * uctAlphaFl⁻¹
  set C1 : ℝ := C2_part + C3_part
  set C3 : ℝ := Cloc4 * M4_0 * (((3 / 4 * a₀)⁻¹ + (3 / 4 * a₀) ^ (-3 : ℝ)) +
    (1 + a₀ ^ (-(1 / 2 : ℝ))) * a₁) * uctAlphaFl⁻¹
  refine ⟨C0, C1, C3, c_d, by positivity, by positivity, by positivity, hcd2,
    fun K1 K3 c ξ hc hξ hL_lo hL_hi => ?_⟩
  have hc2 : 2 ≤ c := le_trans hcd2 hc
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  set δ := physDelta c
  set s := physShift (-1) c
  set F : ℝ → ℝ := fun x => uctIflHhat (x - s)
  set O : ℝ → ℝ := fun x => hhatIoscD h c (x - s)
  set R : ℝ → ℝ := fun x => O x / F x
  set p1 : ℝ → ℝ := fun x => χ (x / (3 * δ)) * physGamma c s x * (F x * R x - F x)
  set p2 : ℝ → ℝ := fun x => χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ ^ 2 * x ^ (-2 : ℝ) * (F x * R x + F x))
  set p3 : ℝ → ℝ := fun x => χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ * (F x * R x + F x))
  set p4 : ℝ → ℝ := fun x => χ (x / (3 * δ)) * (K3 * c⁻¹ * uctIfl x)
  obtain ⟨⟨hδ_lo, hδ_hi, hsqrt_δ, hδ0, hδ1, hδ32, _, _, _⟩, hBeq, hsup,
    hp1, hp2, hp3, hp4, hbs1, hbs2, hbs3, hbs4, _⟩ := hdec K1 K3 c hc
  set L := Real.log (π ^ 2 * ξ)
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  have hlin : bumpHmain c (ceHhatBump χ h K1 K3 c) ξ =
      bumpHmain c p1 ξ + bumpHmain c p2 ξ + bumpHmain c p3 ξ + bumpHmain c p4 ξ := by
    rw [hBeq]
    exact bumpHmain_sum4 hc1 hδ0 hδ32 le_rfl (by norm_num) le_rfl le_rfl
      hM1 (by positivity) (by positivity) (by positivity) hξ
      (hbs1.profile hM1) (hbs2.profile (by positivity)) (hbs3.profile (by positivity))
      (hbs4.profile (by positivity))
  have hBval : ceHhatBump χ h K1 K3 c L = p1 L + p2 L + p3 L + p4 L := congrFun hBeq L
  have htri : ‖bumpHmain c (ceHhatBump χ h K1 K3 c) ξ - ((c⁻¹ * ceHhatBump χ h K1 K3 c L : ℝ) : ℂ)‖ ≤
      ‖bumpHmain c p1 ξ - ((c⁻¹ * p1 L : ℝ) : ℂ)‖ +
      ‖bumpHmain c p2 ξ - ((c⁻¹ * p2 L : ℝ) : ℂ)‖ +
      ‖bumpHmain c p3 ξ - ((c⁻¹ * p3 L : ℝ) : ℂ)‖ +
      ‖bumpHmain c p4 ξ - ((c⁻¹ * p4 L : ℝ) : ℂ)‖ := by
    have heq : bumpHmain c (ceHhatBump χ h K1 K3 c) ξ - ((c⁻¹ * ceHhatBump χ h K1 K3 c L : ℝ) : ℂ) =
        (bumpHmain c p1 ξ - ((c⁻¹ * p1 L : ℝ) : ℂ)) +
        (bumpHmain c p2 ξ - ((c⁻¹ * p2 L : ℝ) : ℂ)) +
        (bumpHmain c p3 ξ - ((c⁻¹ * p3 L : ℝ) : ℂ)) +
        (bumpHmain c p4 ξ - ((c⁻¹ * p4 L : ℝ) : ℂ)) := by
      rw [hlin, hBval]; push_cast; ring
    rw [heq]; exact norm_add4_le _ _ _ _
  have hb1 := (hloc1 p1 δ M1 c ξ hδ0 hδ1 hδ32 hM1 hc2 hsqrt_δ hξ hL_lo (fun x hx => (hsup x hx).1) hp1).trans
    (bhat_piece1_mid hCloc1 hM1 hδ0 hδ1 hc0 hL0 hδ_hi)
  have hb2 := (hloc2 p2 δ (M2_0 * |K1| * c⁻¹ ^ 2) c ξ hδ0 hδ1 hδ32 (by positivity) hc2 hsqrt_δ hξ hL_lo
      (fun x hx => (hsup x hx).2.1) hp2).trans
    (bhat_piece2_mid hCloc2 hM2 ha₀ ha₁ hδ0 hδ1 hc1 hL0 hδ_lo hδ_hi hL_lo hL_hi)
  have hb3 := (hloc3 p3 δ (M3_0 * |K1| * c⁻¹) c ξ hδ0 hδ1 hδ32 (by positivity) hc2 hsqrt_δ hξ hL_lo
      (fun x hx => (hsup x hx).2.2.1) hp3).trans
    (bhat_piece3_mid hCloc3 hM3 ha₀ ha₁ hδ0 hδ1 hc1 hL0 hδ_lo hδ_hi hL_lo hL_hi)
  have hb4 := (hloc4 p4 δ (M4_0 * |K3| * c⁻¹) c ξ hδ0 hδ1 hδ32 (by positivity) hc2 hsqrt_δ hξ hL_lo
      (fun x hx => (hsup x hx).2.2.2) hp4).trans
    (bhat_piece4_mid hCloc4 hM4 ha₀ ha₁ hδ0 hδ1 hc1 hL0 hδ_lo hδ_hi hL_lo hL_hi)
  dsimp only [C0, C1, C2_part, C3_part, C3] at *
  linarith

/-- **Transition-zone inversion bound** (`3/4 δ_L ≤ L ≤ 3 δ_L`, `fct:ce-band` line 1912):
the bump inversion error is `O_{K₄, K₁, K₃}(c^{-7/4})` (beaten by the `≳ c^{-5/4}` positive convex
combination by a factor `c^{1/2}`), with `C₀, C₁, C₃, c₀` independent of `K₁, K₃, c`. -/
theorem ceHhatBump_trans_inv {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) :
    ∃ C0 C1 C3 c₀ : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C3 ∧ 2 ≤ c₀ ∧
      ∀ (K1 K3 c ξ : ℝ), c₀ ≤ c → 0 < ξ →
        3 / 4 * physDelta c ≤ Real.log (π ^ 2 * ξ) →
        Real.log (π ^ 2 * ξ) ≤ 3 * physDelta c →
        let L := Real.log (π ^ 2 * ξ)
        ‖bumpHmain c (ceHhatBump χ h K1 K3 c) ξ - ((c⁻¹ * ceHhatBump χ h K1 K3 c L : ℝ) : ℂ)‖ ≤
          (C0 + C1 * |K1| * c ^ (-(1 / 2 : ℝ)) + C3 * |K3|) * c ^ (-(7 / 4 : ℝ)) := by
  obtain ⟨C0p, C1p, C3p, c_p, hC0p, hC1p, hC3p, hcp2, hprec⟩ := ceHhatBump_mid_inv_precise hχ hK4 h
  obtain ⟨c_d, a₀, a₁, _, _, _, _, _, _, _, _, _, hcd2, ha₀, ha₁, _, _, _, _, _, hdec⟩ :=
    ceHhatBump_decomp hχ hK4 h
  set c₀ : ℝ := max (max c_p c_d) (Real.exp 2)
  set K_L : ℝ := (3 / 4 * a₀)⁻¹ + (3 / 4 * a₀) ^ (-3 : ℝ)
  set K_fl : ℝ := uctAlphaFl * (3 / 4 * a₀) ^ (-(3 / 2 : ℝ))
  have hαfl := uctAlphaFl_pos
  set C0 : ℝ := C0p * ((3 * a₁) ^ (1 / 2 : ℝ) * K_L + 1)
  set C1 : ℝ := C1p * K_fl
  set C3 : ℝ := C3p * K_fl
  refine ⟨C0, C1, C3, c₀, by positivity, by positivity, by positivity,
    le_trans hcp2 ((le_max_left _ _).trans (le_max_left _ _)),
    fun K1 K3 c ξ hc hξ hL_lo hL_hi => ?_⟩
  have hcp' : c_p ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcd' : c_d ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hexp2 : Real.exp 2 ≤ c := (le_max_right _ _).trans hc
  have hc2 : 2 ≤ c := le_trans hcp2 hcp'
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨⟨hδ_lo, hδ_hi, _, hδ0, _, _, h6δ, _, _⟩, _⟩ := hdec K1 K3 c hcd'
  set L := Real.log (π ^ 2 * ξ)
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  have hL_quarter : L ≤ 1 / 4 * Real.log c := by
    have hlog2 : 2 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr hexp2
    linarith
  have hbd := hprec K1 K3 c ξ hcp' hξ hL_lo hL_quarter
  have hLa : 3 / 4 * a₀ * c ^ (-(1 / 2 : ℝ)) ≤ L := by
    have := mul_le_mul_of_nonneg_left hδ_lo (by norm_num : (0 : ℝ) ≤ 3 / 4); linarith
  have hL_ub : L ≤ 3 * a₁ * c ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hδ_hi (by norm_num : (0 : ℝ) ≤ 3); linarith
  have hL12 : L ^ (1 / 2 : ℝ) ≤ (3 * a₁) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ)) := by
    calc L ^ (1 / 2 : ℝ) ≤ (3 * a₁ * c ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hL0.le hL_ub (by norm_num)
      _ = (3 * a₁) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc0.le]; norm_num
  have hbr : (c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹ ≤ K_L * c ^ (-(3 / 2 : ℝ)) := by
    have hL1_bd : L⁻¹ ≤ (3 / 4 * a₀)⁻¹ * c ^ (1 / 2 : ℝ) := by
      have h1 := inv_anti₀ (by positivity : 0 < 3 / 4 * a₀ * c ^ (-(1 / 2 : ℝ))) hLa
      rw [mul_inv, ← Real.rpow_neg hc0.le, neg_neg] at h1; exact h1
    have hL3_bd : (L ^ 3)⁻¹ ≤ (3 / 4 * a₀) ^ (-3 : ℝ) * c ^ (3 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hLa (by norm_num : (-3 : ℝ) ≤ 0)
      rw [← bhat_rpow_neg_three hL0]
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc0.le]; norm_num
    have hc2_eq : (c ^ 2)⁻¹ * c ^ (1 / 2 : ℝ) = c ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
    have hc3_eq : (c ^ 3)⁻¹ * c ^ (3 / 2 : ℝ) = c ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast c 3, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
    calc (c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹
        ≤ (c ^ 2)⁻¹ * ((3 / 4 * a₀)⁻¹ * c ^ (1 / 2 : ℝ)) +
            (c ^ 3)⁻¹ * ((3 / 4 * a₀) ^ (-3 : ℝ) * c ^ (3 / 2 : ℝ)) := by gcongr
      _ = (3 / 4 * a₀)⁻¹ * ((c ^ 2)⁻¹ * c ^ (1 / 2 : ℝ)) +
          (3 / 4 * a₀) ^ (-3 : ℝ) * ((c ^ 3)⁻¹ * c ^ (3 / 2 : ℝ)) := by ring
      _ = K_L * c ^ (-(3 / 2 : ℝ)) := by rw [hc2_eq, hc3_eq]; dsimp only [K_L]; ring
  have hIfl_bd : uctIfl L ≤ K_fl * c ^ (3 / 4 : ℝ) := by
    unfold uctIfl
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hLa (by norm_num : (-(3 / 2 : ℝ)) ≤ 0)
    have h2 : (3 / 4 * a₀ * c ^ (-(1 / 2 : ℝ))) ^ (-(3 / 2 : ℝ)) =
        (3 / 4 * a₀) ^ (-(3 / 2 : ℝ)) * c ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc0.le]; norm_num
    rw [h2] at h1
    calc uctAlphaFl * L ^ (-(3 / 2 : ℝ))
        ≤ uctAlphaFl * ((3 / 4 * a₀) ^ (-(3 / 2 : ℝ)) * c ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hαfl.le
      _ = K_fl * c ^ (3 / 4 : ℝ) := by dsimp only [K_fl]; ring
  have ht0 : min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) +
      c ^ (-(5 / 2 : ℝ)) ≤ ((3 * a₁) ^ (1 / 2 : ℝ) * K_L + 1) * c ^ (-(7 / 4 : ℝ)) := by
    have hmin : min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) ≤ (3 * a₁) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ)) :=
      (min_le_left _ _).trans hL12
    have hmin0 : 0 ≤ min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) :=
      le_min (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _)
    have hp : c ^ (-(1 / 4 : ℝ)) * c ^ (-(3 / 2 : ℝ)) = c ^ (-(7 / 4 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have h52 : c ^ (-(5 / 2 : ℝ)) ≤ c ^ (-(7 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hm := mul_le_mul hmin hbr (by positivity) (by positivity)
    calc min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) +
          c ^ (-(5 / 2 : ℝ))
        ≤ ((3 * a₁) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ))) * (K_L * c ^ (-(3 / 2 : ℝ))) +
          c ^ (-(7 / 4 : ℝ)) := by linarith
      _ = ((3 * a₁) ^ (1 / 2 : ℝ) * K_L) * (c ^ (-(1 / 4 : ℝ)) * c ^ (-(3 / 2 : ℝ))) +
          c ^ (-(7 / 4 : ℝ)) := by ring
      _ = ((3 * a₁) ^ (1 / 2 : ℝ) * K_L + 1) * c ^ (-(7 / 4 : ℝ)) := by rw [hp]; ring
  have ht1 : C1p * |K1| * c⁻¹ * (c ^ 2)⁻¹ * uctIfl L ≤
      C1 * |K1| * c ^ (-(1 / 2 : ℝ)) * c ^ (-(7 / 4 : ℝ)) := by
    have hp : c⁻¹ * (c ^ 2)⁻¹ * c ^ (3 / 4 : ℝ) = c ^ (-(1 / 2 : ℝ)) * c ^ (-(7 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast c 2, ← Real.rpow_neg hc0.le,
        ← Real.rpow_add hc0, ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
    calc C1p * |K1| * c⁻¹ * (c ^ 2)⁻¹ * uctIfl L
        ≤ C1p * |K1| * c⁻¹ * (c ^ 2)⁻¹ * (K_fl * c ^ (3 / 4 : ℝ)) := by gcongr
      _ = C1 * |K1| * (c⁻¹ * (c ^ 2)⁻¹ * c ^ (3 / 4 : ℝ)) := by dsimp only [C1]; ring
      _ = C1 * |K1| * c ^ (-(1 / 2 : ℝ)) * c ^ (-(7 / 4 : ℝ)) := by rw [hp]; ring
  have ht3 : C3p * |K3| * c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L ≤
      C3 * |K3| * c ^ (-(7 / 4 : ℝ)) := by
    have hp : c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * c ^ (3 / 4 : ℝ) = c ^ (-(7 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_neg hc0.le,
        ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
    calc C3p * |K3| * c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L
        ≤ C3p * |K3| * c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * (K_fl * c ^ (3 / 4 : ℝ)) := by gcongr
      _ = C3 * |K3| * (c ^ (-(1 / 2 : ℝ)) * (c ^ 2)⁻¹ * c ^ (3 / 4 : ℝ)) := by dsimp only [C3]; ring
      _ = C3 * |K3| * c ^ (-(7 / 4 : ℝ)) := by rw [hp]
  refine hbd.trans ?_
  have h0' := mul_le_mul_of_nonneg_left ht0 hC0p
  dsimp only [C0]
  linarith

/-- **Macroscopic-band inversion bound** (`3/4 δ_L ≤ L ≤ 1/4 log c`, `fct:ce-band` lines 1904, 1913):
every piece of the inversion error is bounded by a multiple of `c⁻² I_fl(L)`:
```
‖bumpHmain c (ceHhatBump χ h K1 K3 c) ξ - c⁻¹ ceHhatBump χ h K1 K3 c L‖ ≤
  (C₀ + C₁ |K₁| c⁻¹ + C₃ |K₃| c^{-1/2}) c⁻² I_fl(L)
```
with `C₀, C₁, C₃, c₀` independent of `K₁, K₃, c`.
In the `ĥ_c` assembly, `K₃` is chosen large after `K₄` to dominate `C₀` (and the warp error), and
then `c₀(K₄, K₁, K₃)` makes `C₁ |K₁| c⁻¹ + C₃ |K₃| c^{-1/2}` arbitrarily small. -/
theorem ceHhatBump_mac_inv {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) :
    ∃ C0 C1 C3 c₀ : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C3 ∧ 2 ≤ c₀ ∧
      ∀ (K1 K3 c ξ : ℝ), c₀ ≤ c → 0 < ξ →
        3 / 4 * physDelta c ≤ Real.log (π ^ 2 * ξ) →
        Real.log (π ^ 2 * ξ) ≤ 1 / 4 * Real.log c →
        let L := Real.log (π ^ 2 * ξ)
        ‖bumpHmain c (ceHhatBump χ h K1 K3 c) ξ - ((c⁻¹ * ceHhatBump χ h K1 K3 c L : ℝ) : ℂ)‖ ≤
          (C0 + C1 * |K1| * c⁻¹ + C3 * |K3| * c ^ (-(1 / 2 : ℝ))) * (c ^ 2)⁻¹ * uctIfl L := by
  obtain ⟨C0p, C1p, C3p, c_p, hC0p, hC1p, hC3p, hcp2, hprec⟩ := ceHhatBump_mid_inv_precise hχ hK4 h
  obtain ⟨c_d, a₀, _, _, _, _, _, _, _, _, _, _, hcd2, ha₀, _, _, _, _, _, _, hdec⟩ :=
    ceHhatBump_decomp hχ hK4 h
  have hαfl := uctAlphaFl_pos
  set K0_fac : ℝ := (2 + (3 / 4 * a₀)⁻¹ + 1) * uctAlphaFl⁻¹
  set C0 : ℝ := C0p * K0_fac
  refine ⟨C0, C1p, C3p, max c_p c_d, by positivity, hC1p, hC3p, le_trans hcp2 (le_max_left _ _),
    fun K1 K3 c ξ hc hξ hL_lo hL_hi => ?_⟩
  have hcp' : c_p ≤ c := (le_max_left _ _).trans hc
  have hcd' : c_d ≤ c := (le_max_right _ _).trans hc
  have hc2 : 2 ≤ c := le_trans hcp2 hcp'
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨⟨hδ_lo, _, _, hδ0, _, _, _, _, _⟩, _⟩ := hdec K1 K3 c hcd'
  set L := Real.log (π ^ 2 * ξ)
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  have hbd := hprec K1 K3 c ξ hcp' hξ hL_lo hL_hi
  have hLa : 3 / 4 * a₀ * c ^ (-(1 / 2 : ℝ)) ≤ L := by
    have := mul_le_mul_of_nonneg_left hδ_lo (by norm_num : (0 : ℝ) ≤ 3 / 4); linarith
  have hL32_le : L ^ (3 / 2 : ℝ) ≤ c ^ (1 / 2 : ℝ) :=
    rpow_three_halves_le_sqrt_of_le_quarter_log hc1 hL0 hL_hi
  have hIfl_eq : L ^ (-(3 / 2 : ℝ)) = uctAlphaFl⁻¹ * uctIfl L := by
    unfold uctIfl; field_simp [hαfl.ne']
  have hpiece1 : min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) +
      c ^ (-(5 / 2 : ℝ)) ≤ K0_fac * (c ^ 2)⁻¹ * uctIfl L := by
    have htail : c ^ (-(5 / 2 : ℝ)) ≤ (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
      have hc52 : c ^ (-(5 / 2 : ℝ)) = (c ^ 2)⁻¹ * c ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast c 2, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
      have hcL : c ^ (-(1 / 2 : ℝ)) ≤ L ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg hc0.le, Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hL32_le
      rw [hc52]; exact mul_le_mul_of_nonneg_left hcL (by positivity)
    have hloc : min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) ≤
        (2 + (3 / 4 * a₀)⁻¹) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
      by_cases hL1 : L ≤ 1
      · have hmin : min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) ≤ L ^ (1 / 2 : ℝ) := min_le_left _ _
        have h1 : L ^ (1 / 2 : ℝ) * L⁻¹ = L ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hL0]; norm_num
        have h1' : L ^ (-(1 / 2 : ℝ)) ≤ L ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hL0 hL1 (by norm_num)
        have h2 : L ^ (1 / 2 : ℝ) * (L ^ 3)⁻¹ = L⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
          rw [← bhat_rpow_neg_three hL0, ← Real.rpow_neg_one, ← Real.rpow_add hL0,
            ← Real.rpow_add hL0]; norm_num
        have hcL : (c ^ 3)⁻¹ * L⁻¹ ≤ (3 / 4 * a₀)⁻¹ * (c ^ 2)⁻¹ := by
          have hLinv : L⁻¹ ≤ (3 / 4 * a₀)⁻¹ * c ^ (1 / 2 : ℝ) := by
            have h1'' := inv_anti₀ (by positivity : 0 < 3 / 4 * a₀ * c ^ (-(1 / 2 : ℝ))) hLa
            rw [mul_inv, ← Real.rpow_neg hc0.le, neg_neg] at h1''; exact h1''
          have hc_le : (c ^ 3)⁻¹ * c ^ (1 / 2 : ℝ) ≤ (c ^ 2)⁻¹ := by
            have h1'' : (c ^ 3)⁻¹ * c ^ (1 / 2 : ℝ) = c ^ (-(5 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast c 3, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
            have h2'' : (c ^ 2)⁻¹ = c ^ (-2 : ℝ) := (bhat_rpow_neg_two hc0).symm
            rw [h1'', h2'']; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
          calc (c ^ 3)⁻¹ * L⁻¹ ≤ (c ^ 3)⁻¹ * ((3 / 4 * a₀)⁻¹ * c ^ (1 / 2 : ℝ)) := by gcongr
            _ = (3 / 4 * a₀)⁻¹ * ((c ^ 3)⁻¹ * c ^ (1 / 2 : ℝ)) := by ring
            _ ≤ (3 / 4 * a₀)⁻¹ * (c ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hc_le (by positivity)
        calc min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)
            ≤ L ^ (1 / 2 : ℝ) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) :=
              mul_le_mul_of_nonneg_right hmin (by positivity)
          _ = (c ^ 2)⁻¹ * (L ^ (1 / 2 : ℝ) * L⁻¹) + (c ^ 3)⁻¹ * (L ^ (1 / 2 : ℝ) * (L ^ 3)⁻¹) := by ring
          _ = (c ^ 2)⁻¹ * L ^ (-(1 / 2 : ℝ)) + ((c ^ 3)⁻¹ * L⁻¹) * L ^ (-(3 / 2 : ℝ)) := by rw [h1, h2]; ring
          _ ≤ (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) + ((3 / 4 * a₀)⁻¹ * (c ^ 2)⁻¹) * L ^ (-(3 / 2 : ℝ)) := by gcongr
          _ ≤ (2 + (3 / 4 * a₀)⁻¹) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
              have : 0 ≤ (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by positivity
              linarith
      · have hLgt : 1 ≤ L := (not_le.mp hL1).le
        have hmin : min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) ≤ L ^ (-(3 / 2 : ℝ)) := min_le_right _ _
        have hLinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLgt
        have hL3inv : (L ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hLgt)
        have hc3_le : (c ^ 3)⁻¹ ≤ (c ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
        have hbr : (c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹ ≤ 2 * (c ^ 2)⁻¹ := by
          have h1 : (c ^ 2)⁻¹ * L⁻¹ ≤ (c ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hLinv (by positivity)
          have h2' : (c ^ 3)⁻¹ * (L ^ 3)⁻¹ ≤ (c ^ 2)⁻¹ * 1 :=
            (mul_le_mul_of_nonneg_left hL3inv (by positivity)).trans (by linarith)
          linarith
        calc min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹)
            ≤ L ^ (-(3 / 2 : ℝ)) * (2 * (c ^ 2)⁻¹) :=
              mul_le_mul hmin hbr (by positivity) (by positivity)
          _ ≤ (2 + (3 / 4 * a₀)⁻¹) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
              have : 0 ≤ (3 / 4 * a₀)⁻¹ * ((c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ))) := by positivity
              linarith
    have hsum : min (L ^ (1 / 2 : ℝ)) (L ^ (-(3 / 2 : ℝ))) * ((c ^ 2)⁻¹ * L⁻¹ + (c ^ 3)⁻¹ * (L ^ 3)⁻¹) +
        c ^ (-(5 / 2 : ℝ)) ≤ (2 + (3 / 4 * a₀)⁻¹ + 1) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by linarith
    refine hsum.trans_eq ?_
    rw [hIfl_eq]; dsimp only [K0_fac]; ring
  refine hbd.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hpiece1 hC0p
  dsimp only [C0]
  linarith

/-! ### 4. Far band (`L ≥ 1/4 log c`): `fct:bump-5` (3) -/

/-- **Far-band Fourier inversion of `c⁻¹ B_ĥ`** (`L ≥ 1/4 log c`, `fct:bump-5` (3),
`fct:ce-band` line 1915):
```
‖bumpHmain c (ceHhatBump χ h K1 K3 c) ξ - c⁻¹ ceHhatBump χ h K1 K3 c L‖ ≤
  (C₀ + C₁ |K₁| c⁻¹ + C₃ |K₃| c⁻¹) c⁻² L⁻²
```
with constants `C₀, C₁, C₃` and threshold `c₀ ≥ exp 8` independent of `K₁, K₃, c`. -/
theorem ceHhatBump_far_inv {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) :
    ∃ C0 C1 C3 c₀ : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C3 ∧ Real.exp 8 ≤ c₀ ∧
      ∀ (K1 K3 c ξ : ℝ), c₀ ≤ c → 0 < ξ →
        1 / 4 * Real.log c ≤ Real.log (π ^ 2 * ξ) →
        let L := Real.log (π ^ 2 * ξ)
        ‖bumpHmain c (ceHhatBump χ h K1 K3 c) ξ - ((c⁻¹ * ceHhatBump χ h K1 K3 c L : ℝ) : ℂ)‖ ≤
          (C0 + C1 * |K1| * c⁻¹ + C3 * |K3| * c⁻¹) * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ := by
  obtain ⟨c_d, a₀, _, M1, M2_0, M3_0, M4_0, K1_k, K2_k, K3_k, K4_k, _,
    hcd2, ha₀, _, hM1, hM2, hM3, hM4, _, hdec⟩ := ceHhatBump_decomp hχ hK4 h
  obtain ⟨Cf1, hCf1, hfar1⟩ := fct_bump5_far (α := -(1 / 2)) (β := 3 / 2) (by norm_num) le_rfl K1_k ha₀
  obtain ⟨Cf2, hCf2, hfar2⟩ := fct_bump5_far (α := 5 / 2) (β := 7 / 2) (by norm_num) (by norm_num) K2_k ha₀
  obtain ⟨Cf3, hCf3, hfar3⟩ := fct_bump5_far (α := 1 / 2) (β := 3 / 2) (by norm_num) le_rfl K3_k ha₀
  obtain ⟨Cf4, hCf4, hfar4⟩ := fct_bump5_far (α := 3 / 2) (β := 3 / 2) (by norm_num) le_rfl K4_k ha₀
  refine ⟨Cf1 * M1, Cf2 * M2_0 + Cf3 * M3_0, Cf4 * M4_0, max c_d (Real.exp 8),
    by positivity, by positivity, by positivity, le_max_right _ _,
    fun K1 K3 c ξ hc hξ hL => ?_⟩
  have hcd' : c_d ≤ c := (le_max_left _ _).trans hc
  have hexp8 : Real.exp 8 ≤ c := (le_max_right _ _).trans hc
  have hc2 : 2 ≤ c := le_trans hcd2 hcd'
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hLdiv : Real.log c / 4 ≤ Real.log (π ^ 2 * ξ) := by linarith
  set δ := physDelta c
  set s := physShift (-1) c
  set F : ℝ → ℝ := fun x => uctIflHhat (x - s)
  set O : ℝ → ℝ := fun x => hhatIoscD h c (x - s)
  set R : ℝ → ℝ := fun x => O x / F x
  set p1 : ℝ → ℝ := fun x => χ (x / (3 * δ)) * physGamma c s x * (F x * R x - F x)
  set p2 : ℝ → ℝ := fun x => χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ ^ 2 * x ^ (-2 : ℝ) * (F x * R x + F x))
  set p3 : ℝ → ℝ := fun x => χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ * (F x * R x + F x))
  set p4 : ℝ → ℝ := fun x => χ (x / (3 * δ)) * (K3 * c⁻¹ * uctIfl x)
  obtain ⟨⟨_, _, hsqrt_δ, hδ0, hδ1, hδ32, _, _, _⟩, hBeq, _,
    _, _, _, _, hbs1, hbs2, hbs3, hbs4, _⟩ := hdec K1 K3 c hcd'
  set L := Real.log (π ^ 2 * ξ)
  have hlin : bumpHmain c (ceHhatBump χ h K1 K3 c) ξ =
      bumpHmain c p1 ξ + bumpHmain c p2 ξ + bumpHmain c p3 ξ + bumpHmain c p4 ξ := by
    rw [hBeq]
    exact bumpHmain_sum4 hc1 hδ0 hδ32 le_rfl (by norm_num) le_rfl le_rfl
      hM1 (by positivity) (by positivity) (by positivity) hξ
      (hbs1.profile hM1) (hbs2.profile (by positivity)) (hbs3.profile (by positivity))
      (hbs4.profile (by positivity))
  have hBval : ceHhatBump χ h K1 K3 c L = p1 L + p2 L + p3 L + p4 L := congrFun hBeq L
  have htri : ‖bumpHmain c (ceHhatBump χ h K1 K3 c) ξ - ((c⁻¹ * ceHhatBump χ h K1 K3 c L : ℝ) : ℂ)‖ ≤
      ‖bumpHmain c p1 ξ - ((c⁻¹ * p1 L : ℝ) : ℂ)‖ +
      ‖bumpHmain c p2 ξ - ((c⁻¹ * p2 L : ℝ) : ℂ)‖ +
      ‖bumpHmain c p3 ξ - ((c⁻¹ * p3 L : ℝ) : ℂ)‖ +
      ‖bumpHmain c p4 ξ - ((c⁻¹ * p4 L : ℝ) : ℂ)‖ := by
    have heq : bumpHmain c (ceHhatBump χ h K1 K3 c) ξ - ((c⁻¹ * ceHhatBump χ h K1 K3 c L : ℝ) : ℂ) =
        (bumpHmain c p1 ξ - ((c⁻¹ * p1 L : ℝ) : ℂ)) +
        (bumpHmain c p2 ξ - ((c⁻¹ * p2 L : ℝ) : ℂ)) +
        (bumpHmain c p3 ξ - ((c⁻¹ * p3 L : ℝ) : ℂ)) +
        (bumpHmain c p4 ξ - ((c⁻¹ * p4 L : ℝ) : ℂ)) := by
      rw [hlin, hBval]; push_cast; ring
    rw [heq]; exact norm_add4_le _ _ _ _
  have hb1 := hfar1 p1 δ M1 c ξ hδ0 hδ1 hδ32 hM1 hexp8 hsqrt_δ hξ hLdiv hbs1
  have hb2 := hfar2 p2 δ (M2_0 * |K1| * c⁻¹ ^ 2) c ξ hδ0 hδ1 hδ32 (by positivity) hexp8 hsqrt_δ hξ hLdiv hbs2
  have hb3 := hfar3 p3 δ (M3_0 * |K1| * c⁻¹) c ξ hδ0 hδ1 hδ32 (by positivity) hexp8 hsqrt_δ hξ hLdiv hbs3
  have hb4 := hfar4 p4 δ (M4_0 * |K3| * c⁻¹) c ξ hδ0 hδ1 hδ32 (by positivity) hexp8 hsqrt_δ hξ hLdiv hbs4
  have hci : c⁻¹ ^ 2 ≤ c⁻¹ := by
    have : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    nlinarith [inv_nonneg.mpr hc0.le]
  have hb2' : Cf2 * (M2_0 * |K1| * c⁻¹ ^ 2) * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ ≤
      Cf2 * M2_0 * |K1| * c⁻¹ * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ := by
    have : M2_0 * |K1| * c⁻¹ ^ 2 ≤ M2_0 * |K1| * c⁻¹ :=
      mul_le_mul_of_nonneg_left hci (by positivity)
    have h1 := mul_le_mul_of_nonneg_left this hCf2
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (c ^ 2)⁻¹ * (L ^ 2)⁻¹)
    linarith
  linarith

/-! ### 5. Ready-to-consume algebraic & warp+bump assembly theorems for `ĥ_c` band positivity -/

/-- Exact convex-combination identity of `fct:ce-band` (display lines 1908--1909):
adding `c⁻¹ B_ĥ(L)` to the matched warp main term `c⁻¹ γ(L̃) (I_fl^{ĥ}(L̃) - I_osc^{ĥ,D}(L̃))`
yields `(1 - χ) c⁻¹ γ (I_fl^{ĥ} - I_osc^{ĥ,D}) + χ [c⁻¹ γ η (I_osc^{ĥ,D} + I_fl^{ĥ}) + K₃ c⁻² I_fl]`. -/
lemma ceHhatBump_mac_sum_eq (χ : ℝ → ℝ) {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (K1 K3 c L : ℝ) :
    let s := physShift (-1) c
    let γ := physGamma c s L
    let χv := χ (L / (3 * physDelta c))
    c⁻¹ * γ * (uctIflHhat (L - s) - hhatIoscD h c (L - s)) + c⁻¹ * ceHhatBump χ h K1 K3 c L =
      (1 - χv) * (c⁻¹ * γ * (uctIflHhat (L - s) - hhatIoscD h c (L - s))) +
      χv * (c⁻¹ * γ * physEta c K1 L * (hhatIoscD h c (L - s) + uctIflHhat (L - s)) +
        K3 * (c ^ 2)⁻¹ * uctIfl L) := by
  simp only [ceHhatBump, hhatBump]
  ring

/-- When `3 δ_L ≤ L`, `χ(L / (3 δ_L)) = 1`, so `ceHhatBump` reduces to the uncutoff expression
`γ(L̃) ((1 + η(L)) I_osc^{ĥ,D}(L̃) - (1 - η(L)) I_fl^{ĥ}(L̃)) + K₃ c⁻¹ I_fl(L)`. -/
lemma ceHhatBump_eq_of_three_delta_le {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ}
    (h : FctWarpSolveStmtK .ce K4) (K1 K3 : ℝ) {c L : ℝ} (hδ : 0 < physDelta c) (hL : 3 * physDelta c ≤ L) :
    let s := physShift (-1) c
    ceHhatBump χ h K1 K3 c L =
      physGamma c s L * ((1 + physEta c K1 L) * hhatIoscD h c (L - s) -
          (1 - physEta c K1 L) * uctIflHhat (L - s)) +
        K3 * c⁻¹ * uctIfl L := by
  have h1 : 1 ≤ L / (3 * physDelta c) := by rw [le_div_iff₀ (by positivity)]; linarith
  simp only [ceHhatBump, hhatBump, hχ.one _ h1, one_mul]

/-- **Combined warp + `B_ĥ` lower bound on the transition and macroscopic band**
(`3/4 δ_L ≤ L ≤ 1/4 log c`, `ξ = e^L / π²`): consumes `FctHhatMacStmt h` (proved unconditionally
as `fctHhatMac_ce`) and `ceHhatBump_mac_inv`, yielding the exact convex combination of
`fct:ce-band` lines 1908--1913 minus the warp error and the `B_ĥ` inversion error. -/
theorem ceHhatBump_mac_warp_lower {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) (hmac : FctHhatMacStmt h) :
    ∃ Cw C0 C1 C3 c₀ : ℝ, 0 ≤ Cw ∧ 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C3 ∧ 60 ≤ c₀ ∧
      ∀ (K1 K3 c L : ℝ), c₀ ≤ c → 3 / 4 * physDelta c ≤ L → L ≤ 1 / 4 * Real.log c →
        let s := physShift (-1) c
        let γ := physGamma c s L
        let χv := χ (L / (3 * physDelta c))
        (1 - χv) * (c⁻¹ * γ * (uctIflHhat (L - s) - hhatIoscD h c (L - s))) +
          χv * (c⁻¹ * γ * physEta c K1 L * (hhatIoscD h c (L - s) + uctIflHhat (L - s)) +
            K3 * (c ^ 2)⁻¹ * uctIfl L) -
          Cw * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) +
            c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - s) +
            c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then 1 else 0) +
            c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L) -
          (C0 + C1 * |K1| * c⁻¹ + C3 * |K3| * c ^ (-(1 / 2 : ℝ))) * (c ^ 2)⁻¹ * uctIfl L ≤
        (hhatWarpC h c L).re +
          normDensity (bumpDW c (ceHhatBump χ h K1 K3 c)) c (Real.exp L / π ^ 2) := by
  obtain ⟨Cw, c_w, hCw0, hcw60, hw⟩ := hmac
  obtain ⟨C0, C1, C3, c_b, hC0, hC1, hC3, _, hb⟩ := ceHhatBump_mac_inv hχ hK4 h
  refine ⟨Cw, C0, C1, C3, max c_w c_b, hCw0, hC0, hC1, hC3, le_trans hcw60 (le_max_left _ _),
    fun K1 K3 c L hc hLlo hLhi => ?_⟩
  have hcw' : c_w ≤ c := (le_max_left _ _).trans hc
  have hcb' : c_b ≤ c := (le_max_right _ _).trans hc
  have hξ : 0 < Real.exp L / π ^ 2 := by positivity
  have hlog : Real.log (π ^ 2 * (Real.exp L / π ^ 2)) = L := by
    have hpi : π ^ 2 ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hpi, Real.log_exp]
  have hw_c := hw hcw' hLlo hLhi
  have hb_c := hb K1 K3 c (Real.exp L / π ^ 2) hcb' hξ (by rwa [hlog]) (by rwa [hlog])
  rw [hlog] at hb_c
  have hre : c⁻¹ * ceHhatBump χ h K1 K3 c L -
      (C0 + C1 * |K1| * c⁻¹ + C3 * |K3| * c ^ (-(1 / 2 : ℝ))) * (c ^ 2)⁻¹ * uctIfl L ≤
      normDensity (bumpDW c (ceHhatBump χ h K1 K3 c)) c (Real.exp L / π ^ 2) := by
    rw [normDensity_bumpDW]
    have h1 := (Complex.abs_re_le_norm _).trans hb_c
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith [(abs_le.mp h1).1]
  have hsum := ceHhatBump_mac_sum_eq χ h K1 K3 c L
  linarith

/-- **Combined warp + `B_ĥ` lower bound on the far band**
(`L ≥ 1/4 log c`, `ξ = e^L / π²`, `0 ≤ K₁, K₃`, `fct:ce-band` line 1915):
consumes `FctHhatFarStmt h` (proved unconditionally as `fctHhatFar_ce`) and `ceHhatBump_far_inv`,
yielding
```
K₃ c⁻² I_fl(L) - (C_tot + C₁ K₁ c⁻¹ + C₃ K₃ c⁻¹) c⁻² L⁻² ≤
  (hhatWarpC h c L).re + normDensity (bumpDW c (ceHhatBump χ h K1 K3 c)) c (e^L / π²)
```
with `C_tot, C₁, C₃, c₀` independent of `K₁, K₃, c`. -/
theorem ceHhatBump_far_warp_lower {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) (hfar : FctHhatFarStmt h) :
    ∃ Ctot C1 C3 c₀ : ℝ, 0 ≤ Ctot ∧ 0 ≤ C1 ∧ 0 ≤ C3 ∧ Real.exp 8 ≤ c₀ ∧
      ∀ {K1 K3 c L : ℝ}, 0 ≤ K1 → 0 ≤ K3 → c₀ ≤ c → 1 / 4 * Real.log c ≤ L →
        K3 * (c ^ 2)⁻¹ * uctIfl L -
          (Ctot + C1 * K1 * c⁻¹ + C3 * K3 * c⁻¹) * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ ≤
        (hhatWarpC h c L).re +
          normDensity (bumpDW c (ceHhatBump χ h K1 K3 c)) c (Real.exp L / π ^ 2) := by
  obtain ⟨Cw, c_w, hCw0, _, hw⟩ := hfar
  obtain ⟨C0, C1, C3, c_b, hC0, hC1, hC3, hcb_exp, hb⟩ := ceHhatBump_far_inv hχ hK4 h
  obtain ⟨c_d, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdec⟩ :=
    ceHhatBump_decomp hχ hK4 h
  refine ⟨Cw + C0, C1, C3, max (max c_w c_b) c_d, by positivity, hC1, hC3,
    le_trans hcb_exp ((le_max_right _ _).trans (le_max_left _ _)),
    fun {K1 K3 c L} hK1 hK3 hc hL => ?_⟩
  have hcw' : c_w ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcb' : c_b ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcd' : c_d ≤ c := (le_max_right _ _).trans hc
  have hexp8 : Real.exp 8 ≤ c := le_trans hcb_exp hcb'
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos _) hexp8
  have hlog8 : 8 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr hexp8
  have hL2 : 2 ≤ L := by linarith
  obtain ⟨⟨_, _, _, hδ0, _, _, h6δ, hs_le, hsmall⟩, _⟩ := hdec K1 K3 c hcd'
  have hL3δ : 3 * physDelta c ≤ L := by linarith
  have hξ : 0 < Real.exp L / π ^ 2 := by positivity
  have hlog : Real.log (π ^ 2 * (Real.exp L / π ^ 2)) = L := by
    have hpi : π ^ 2 ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hpi, Real.log_exp]
  have hw_c := hw hcw' hL
  have hb_c := hb K1 K3 c (Real.exp L / π ^ 2) hcb' hξ (by rwa [hlog])
  rw [hlog, abs_of_nonneg hK1, abs_of_nonneg hK3] at hb_c
  have hre : c⁻¹ * ceHhatBump χ h K1 K3 c L -
      (C0 + C1 * K1 * c⁻¹ + C3 * K3 * c⁻¹) * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ ≤
      normDensity (bumpDW c (ceHhatBump χ h K1 K3 c)) c (Real.exp L / π ^ 2) := by
    rw [normDensity_bumpDW]
    have h1 := (Complex.abs_re_le_norm _).trans hb_c
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith [(abs_le.mp h1).1]
  set s := physShift (-1) c
  have hLs : 3 / 2 * physDelta c ≤ L - s := by
    have := (abs_le.mp hs_le).2
    linarith
  have hLs0 : 0 < L - s := lt_of_lt_of_le (by positivity) hLs
  have hγ_le1 : physGamma c s L ≤ 1 := by
    unfold physGamma
    have : 0 ≤ (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * (L - s) ^ (-3 : ℝ) := by positivity
    linarith
  have hγ_nn : 0 ≤ physGamma c s L := by
    unfold physGamma
    have h1 : (L - s) ^ (-3 : ℝ) ≤ (3 / 2 * physDelta c) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hLs (by norm_num)
    have h2 : (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * (L - s) ^ (-3 : ℝ) ≤
        (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * (3 / 2 * physDelta c) ^ (-3 : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hη_nn : 0 ≤ physEta c K1 L := by
    unfold physEta
    have : 0 ≤ L ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity
  have hIflH_nn : 0 ≤ uctIflHhat (L - s) := (uctIflHhat_pos hLs0).le
  have hIosc_nn : 0 ≤ hhatIoscD h c (L - s) := by
    unfold hhatIoscD uctIoscH
    have hmd := uctMderiv_pos (tau0_pos hLs0)
    have hre_ch : (uctHCE (1 + (tau0 (L - s) : ℂ) * Complex.I)).re =
        π ^ 2 / (4 * Real.cosh (π * tau0 (L - s) / 2) ^ 2) := uctHCE_one_add_imag_re _
    rw [hre_ch]
    have := uctAlphaOsc_pos
    have := Real.cosh_pos (π * tau0 (L - s) / 2)
    positivity
  have hBval := ceHhatBump_eq_of_three_delta_le hχ h K1 K3 hδ0 hL3δ
  have hmain_ge : K3 * (c ^ 2)⁻¹ * uctIfl L ≤
      c⁻¹ * uctIflHhat (L - s) + c⁻¹ * ceHhatBump χ h K1 K3 c L := by
    rw [hBval]
    have halg : c⁻¹ * uctIflHhat (L - s) +
        c⁻¹ * (physGamma c s L * ((1 + physEta c K1 L) * hhatIoscD h c (L - s) -
          (1 - physEta c K1 L) * uctIflHhat (L - s)) + K3 * c⁻¹ * uctIfl L) =
        c⁻¹ * (1 - physGamma c s L) * uctIflHhat (L - s) +
        c⁻¹ * physGamma c s L * physEta c K1 L * uctIflHhat (L - s) +
        c⁻¹ * physGamma c s L * (1 + physEta c K1 L) * hhatIoscD h c (L - s) +
        K3 * (c ^ 2)⁻¹ * uctIfl L := by ring
    rw [halg]
    have ht1 : 0 ≤ c⁻¹ * (1 - physGamma c s L) * uctIflHhat (L - s) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hIflH_nn
    have ht2 : 0 ≤ c⁻¹ * physGamma c s L * physEta c K1 L * uctIflHhat (L - s) := by positivity
    have ht3 : 0 ≤ c⁻¹ * physGamma c s L * (1 + physEta c K1 L) * hhatIoscD h c (L - s) := by positivity
    linarith
  linarith

/-- info: 'FormalResearch.SignUncertainty.ceHhatBump_pretrans_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ceHhatBump_pretrans_bound

/-- info: 'FormalResearch.SignUncertainty.ceHhatBump_mid_inv_precise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ceHhatBump_mid_inv_precise

/-- info: 'FormalResearch.SignUncertainty.ceHhatBump_trans_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ceHhatBump_trans_inv

/-- info: 'FormalResearch.SignUncertainty.ceHhatBump_mac_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ceHhatBump_mac_inv

/-- info: 'FormalResearch.SignUncertainty.ceHhatBump_far_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ceHhatBump_far_inv

/-- info: 'FormalResearch.SignUncertainty.ceHhatBump_mac_warp_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ceHhatBump_mac_warp_lower

/-- info: 'FormalResearch.SignUncertainty.ceHhatBump_far_warp_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ceHhatBump_far_warp_lower

end FormalResearch.SignUncertainty
