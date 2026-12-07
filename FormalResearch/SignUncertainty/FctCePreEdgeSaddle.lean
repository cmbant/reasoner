/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCePreEdgeBump
public import FormalResearch.SignUncertainty.FctCePreEdgeT1A
public import FormalResearch.SignUncertainty.FctCePreEdgePsi
public import FormalResearch.SignUncertainty.UctGenPreedge
public import FormalResearch.SignUncertainty.UctCePreedgeAux

/-!
# Pre-edge saddle positivity for `ĥ_c` (`fct:ce-preedge`, Step 1)

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, proof of Proposition FCT.9 (`fct:ce-preedge`),
Step 1 (`Δ ∈ [Δ₁, (c / π²) exp(-π² U c^{-2/3})]`).

Combines the six-summand decomposition `ceWhat_eq_sum` (`W = T₁ + T₂ + (T₃⁻ - T₃⁺) + (T₄⁺ - T₄⁻) + T₅`) with:
* `cePreEdge_T1_rangeA` (`σ ∈ (0, 5/8]`) and `cePreEdge_T1_rangeB` (`σ ∈ [5/8, 1)`);
* `cePreEdge_T2_bounds` (`B_ĥ`), `cePreEdge_T3_bounds` (`T₃⁻, T₃⁺`), `cePreEdge_T5_bounds` (`-d W̃_ĥ^{g_1}`);
* `uct_ce_preedge_T4_pos` (`T₄⁺`) and `uct_ce_preedge_T4_neg` (`T₄⁻`);
* `existsUnique_saddlePoint`, `saddle_endpoint_scales`, `saddleEpsL_bounds`, and `uct_gen_preedge_pos_of_M1`.

Main theorem (unconditional, strictly absolute `U, Δ₁ ≥ 1`):
* `fct_ce_preedge_saddle_pos`: there exist strictly absolute constants `U ≥ 1` and `Δ₁ ≥ 1` (independent of
  `χ, K₄, h, K_fl, K₀, K₁, K₂, K₃, K_d`) such that for all admissible parameters and all sufficiently large `c`,
  `0 < admissF c (ceWhat ...) Δ` (and hence `ĥ_c(Δ) ≥ 0`) for every
  `Δ ∈ [Δ₁, (c / π²) exp(-π² U c^{-2/3})]`.

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-! ### 1. Elementary decay helpers -/

/-- `c ^ p * exp(-κ c ^ q) ≤ η` for sufficiently large `c`, whenever `κ > 0, q > 0, η > 0`. -/
private lemma exists_rpow_mul_exp_neg_rpow_le {p q κ η : ℝ} (hq : 0 < q) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c → c ^ p * Real.exp (-(κ * c ^ q)) ≤ η := by
  let N : ℕ := Nat.ceil (max p 0 / q) + 1
  have hNq : p < (N : ℝ) * q := by
    have h1 : max p 0 / q ≤ (Nat.ceil (max p 0 / q) : ℝ) := Nat.le_ceil _
    have h2 : max p 0 ≤ (Nat.ceil (max p 0 / q) : ℝ) * q := (div_le_iff₀ hq).mp h1
    have h3 : (N : ℝ) * q = (Nat.ceil (max p 0 / q) : ℝ) * q + q := by
      dsimp only [N]; push_cast; ring
    linarith only [le_max_left p 0, h2, h3, hq]
  have hdiff : 0 < (N : ℝ) * q - p := sub_pos.mpr hNq
  set C_f : ℝ := (Nat.factorial N : ℝ) / κ ^ N with hCf_def
  have hCf_pos : 0 < C_f := by rw [hCf_def]; positivity
  obtain ⟨c₁, hc1_ge, hc1⟩ := FctSym.exists_rpow_neg_le (p := (N : ℝ) * q - p) (η := η / C_f)
    hdiff (div_pos hη hCf_pos)
  refine ⟨max c₁ 1, le_max_right _ _, fun {c} hc => ?_⟩
  have hc1' : c₁ ≤ c := (le_max_left _ _).trans hc
  have hc_ge1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc_ge1]
  have hfac := Real.pow_div_factorial_le_exp (κ * c ^ q) (by positivity) N
  have hexp_le : Real.exp (-(κ * c ^ q)) ≤ C_f * c ^ (-((N : ℝ) * q)) := by
    have h1 := mul_le_mul_of_nonneg_right hfac (Real.exp_pos (-(κ * c ^ q))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    rw [mul_pow, ← Real.rpow_natCast (c ^ q) N, ← Real.rpow_mul hc0.le, mul_comm q (N : ℝ)] at h1
    have hpos_den : 0 < (Nat.factorial N : ℝ) := by positivity
    have h2 : κ ^ N * c ^ ((N : ℝ) * q) * Real.exp (-(κ * c ^ q)) ≤ (Nat.factorial N : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_one hpos_den] at h1; exact h1
    have hdiv : C_f * c ^ (-((N : ℝ) * q)) = (Nat.factorial N : ℝ) / (κ ^ N * c ^ ((N : ℝ) * q)) := by
      rw [hCf_def, Real.rpow_neg hc0.le]; field_simp
    rw [hdiv, le_div_iff₀ (by positivity)]
    linarith only [h2]
  have hpow : c ^ p * c ^ (-((N : ℝ) * q)) = c ^ (-((N : ℝ) * q - p)) := by
    rw [← Real.rpow_add hc0]; congr 1; ring
  calc c ^ p * Real.exp (-(κ * c ^ q))
      ≤ c ^ p * (C_f * c ^ (-((N : ℝ) * q))) := mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hc0.le _)
    _ = C_f * (c ^ p * c ^ (-((N : ℝ) * q))) := by ring
    _ = C_f * c ^ (-((N : ℝ) * q - p)) := by rw [hpow]
    _ ≤ C_f * (η / C_f) := mul_le_mul_of_nonneg_left (hc1 c hc1') hCf_pos.le
    _ = η := mul_div_cancel₀ _ hCf_pos.ne'

/-- Combined `T₄⁺` bounds allowing `K₂ = 0` as well as `0 < K₂`. -/
private lemma cePreEdge_T4_pos_anyK2 {Cpos : ℝ} (hCpos : 0 < Cpos)
    (hT4p : ∀ {δ₀ c η_hhat σ : ℝ}, 0 < δ₀ → 0 < c → 0 < η_hhat → 0 < σ →
      0 < (uctT4Pos δ₀ c η_hhat (σ : ℂ)).re ∧
      (uctT4Pos δ₀ c η_hhat (σ : ℂ)).im = 0 ∧
      (∀ ζ : ℂ, σ / 2 ≤ ζ.re →
        ‖uctT4Pos δ₀ c η_hhat ζ‖ ≤ Cpos * (uctT4Pos δ₀ c η_hhat (σ : ℂ)).re) ∧
      (∀ τ : ℝ, |τ| ≤ σ / 4 →
        ‖uctT4Pos δ₀ c η_hhat ((σ : ℂ) + (τ : ℂ) * Complex.I) - uctT4Pos δ₀ c η_hhat (σ : ℂ)‖ ≤
          4 * Cpos * (|τ| / σ) * (uctT4Pos δ₀ c η_hhat (σ : ℂ)).re))
    {Kfl K2 c σ : ℝ} (hKfl : 0 < Kfl) (hK2 : 0 ≤ K2) (hc : 0 < c) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    let T4p : ℂ → ℂ := fun ζ => ((K2 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c ζ
    0 ≤ (T4p (σ : ℂ)).re ∧ (T4p (σ : ℂ)).im = 0 ∧
    (∀ τ : ℝ, ‖T4p ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ Cpos * (T4p (σ : ℂ)).re) ∧
    (∀ τ : ℝ, |τ| ≤ min σ (1 - σ) / 4 →
      ‖T4p ((σ : ℂ) + (τ : ℂ) * Complex.I) - T4p (σ : ℂ)‖ ≤
        4 * Cpos * (|τ| / min σ (1 - σ)) * (T4p (σ : ℂ)).re) := by
  dsimp only
  rcases eq_or_lt_of_le hK2 with rfl | hK2_pos
  · refine ⟨by simp, by simp, fun τ => by simp, fun τ _ => by simp⟩
  · have hδ₀ : 0 < ceBeta1 * Kfl * liftEps c / 2 := by
      have h1 := ceBeta1_pos; unfold liftEps; positivity
    have hη : 0 < K2 * c ^ (-(4 / 3 : ℝ)) := mul_pos hK2_pos (Real.rpow_pos_of_pos hc _)
    obtain ⟨hre, him, hbd, hvar⟩ := hT4p hδ₀ hc hη hσ0
    have heq : ∀ ζ : ℂ, ((K2 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c ζ =
        uctT4Pos (ceBeta1 * Kfl * liftEps c / 2) c (K2 * c ^ (-(4 / 3 : ℝ))) ζ := fun _ => rfl
    simp_rw [heq]
    refine ⟨hre.le, him, fun τ => hbd _ (by simp; linarith only [hσ0]), fun τ hτ => ?_⟩
    have hmin_pos : 0 < min σ (1 - σ) := lt_min hσ0 (sub_pos.mpr hσ1)
    have hτ_σ : |τ| ≤ σ / 4 := hτ.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h1 := hvar τ hτ_σ
    have hdiv : |τ| / σ ≤ |τ| / min σ (1 - σ) := div_le_div_of_nonneg_left (abs_nonneg τ) hmin_pos (min_le_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by linarith only [hCpos])) hre.le)

/-! ### 2. Unified `T₁` comparison across `(0, 1)` and error domination for `T₂, T₃⁺, T₄⁻, T₅` -/

/-- Unified lower/upper/variation/vertical bounds for `T₁` across the entire saddle range `σ ∈ [c^{-1/3}, 1)`
with `π Δ₁ < c (1 - σ)`, merging `cePreEdge_T1_rangeA` and `cePreEdge_T1_rangeB`. -/
private lemma cePreEdge_T1_unified :
    ∃ c₁a c₁b M₁ Λ₁ Λadd₁ : ℝ,
      0 < c₁a ∧ 0 < c₁b ∧ 1 ≤ M₁ ∧ 1 ≤ Λ₁ ∧ 0 < Λadd₁ ∧
      ∀ {Δ₁ K4 : ℝ}, 1 ≤ Δ₁ → 1 ≤ K4 → ∀ h : FctWarpSolveStmtK .ce K4,
        ∃ c₀ : ℝ, 1000 ≤ c₀ ∧ ∀ {c σ : ℝ}, c₀ ≤ c → c ^ (-(1 / 3 : ℝ)) ≤ σ → σ < 1 →
          π * Δ₁ < c * (1 - σ) →
          let s := 1 - σ
          let x := c ^ (1 / 3 : ℝ) * s
          (ceT1 h c (σ : ℂ)).im = 0 ∧ 0 < (ceT1 h c (σ : ℂ)).re ∧
          (min c₁a c₁b) * c ^ (-(5 / 6 : ℝ)) ≤ (ceT1 h c (σ : ℂ)).re ∧
          (σ ≤ 5 / 8 → c₁a * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) ≤ (ceT1 h c (σ : ℂ)).re) ∧
          (x ≤ 2 → 5 / 8 ≤ σ ∧ c₁b * x ^ (1 / 2 : ℝ) ≤ (ceT1 h c (σ : ℂ)).re ∧
            c₁b * Real.sqrt (π * Δ₁) * c ^ (-(1 / 3 : ℝ)) ≤ (ceT1 h c (σ : ℂ)).re) ∧
          (1 ≤ x → min (c₁a * (3 / 8 : ℝ) ^ (5 / 2 : ℝ)) c₁b * x ^ (-(5 / 2 : ℝ)) ≤ (ceT1 h c (σ : ℂ)).re) ∧
          (∀ τ : ℝ, |τ| ≤ min σ s / 4 →
            ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I) - ceT1 h c (σ : ℂ)‖ ≤
              M₁ * (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re) ∧
          (∀ τ : ℝ,
            ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
              Λ₁ * (ceT1 h c (σ : ℂ)).re +
                if 2 < x then 0
                else if s / 2 < |τ| then Λadd₁ * min (c ^ (1 / 6 : ℝ) * |τ| ^ (1 / 2 : ℝ)) 1 else 0) := by
  obtain ⟨c₁ₐ, C₁ₐ, M₁ₐ, Λ₁ₐ, hc1a, hC1a, hM1a, hΛ1a, hA⟩ := cePreEdge_T1_rangeA
  obtain ⟨c₁b, C₁b, M₁b, Λ₁b, Λadd₁b, hc1b, hC1b, hM1b, hΛ1b, hΛadd1b, hB⟩ := cePreEdge_T1_rangeB
  set M₁ : ℝ := max M₁ₐ (4 * M₁b) with hM1_def
  set Λ₁ : ℝ := max Λ₁ₐ Λ₁b with hΛ1_def
  have hM1_ge : 1 ≤ M₁ := le_trans (by linarith only [hM1b]) (le_max_right _ _)
  have hΛ1_ge : 1 ≤ Λ₁ := le_trans hΛ1b (le_max_right _ _)
  refine ⟨c₁ₐ, c₁b, M₁, Λ₁, Λadd₁b, hc1a, hc1b, hM1_ge, hΛ1_ge, hΛadd1b, fun {Δ₁ K4} hΔ₁ hK4 h => ?_⟩
  obtain ⟨cA, hcA64, hAc⟩ := hA hK4 h
  obtain ⟨cB, hcB60, hBc⟩ := hB hΔ₁ hK4 h
  refine ⟨max (max cA cB) 1000, le_max_right _ _, fun {c σ} hc hσ_lo hσ1 hπΔ => ?_⟩
  have hcA' : cA ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcB' : cB ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc1000 : 1000 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc1000]
  have hc1 : 1 ≤ c := by linarith only [hc1000]
  have hc13_ge10 : (10 : ℝ) ≤ c ^ (1 / 3 : ℝ) := by
    have h1 : (10 : ℝ) = (1000 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h1]; exact Real.rpow_le_rpow (by norm_num) hc1000 (by norm_num)
  have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := by linarith only [hc13_ge10]
  have hσ0 : 0 < σ := lt_of_lt_of_le (Real.rpow_pos_of_pos hc0 _) hσ_lo
  set s : ℝ := 1 - σ with hs_def
  have hs0 : 0 < s := by linarith only [hσ1]
  have hs1 : s < 1 := by linarith only [hσ0]
  set x : ℝ := c ^ (1 / 3 : ℝ) * s with hx_def
  have hx0 : 0 < x := mul_pos hc13_pos hs0
  have hx_le_c13 : x ≤ c ^ (1 / 3 : ℝ) := mul_le_of_le_one_right hc13_pos.le hs1.le
  have hx_gt_πΔ : π * Δ₁ * c ^ (-(2 / 3 : ℝ)) < x := by
    have hmul := mul_lt_mul_of_pos_right hπΔ (Real.rpow_pos_of_pos hc0 (-(2 / 3 : ℝ)))
    have hpow : c * s * c ^ (-(2 / 3 : ℝ)) = x := by
      rw [hx_def, mul_comm c s, mul_assoc, ← Real.rpow_one_add' hc0.le (by norm_num),
        show (1 : ℝ) + -(2 / 3) = 1 / 3 by norm_num, mul_comm]
    linarith only [hmul, hpow]
  have hx_sqrt_lo : Real.sqrt (π * Δ₁) * c ^ (-(1 / 3 : ℝ)) ≤ x ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hx_gt_πΔ.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hc0.le _), ← Real.sqrt_eq_rpow,
      ← Real.rpow_mul hc0.le, show -(2 / 3 : ℝ) * (1 / 2) = -(1 / 3 : ℝ) by norm_num] at h1
    exact h1
  have hx_gt2_if_le58 : σ ≤ 5 / 8 → 2 < x := fun h58 => by
    have hs38 : 3 / 8 ≤ s := by linarith only [h58]
    have h1 : 10 * (3 / 8 : ℝ) ≤ x := mul_le_mul hc13_ge10 hs38 (by norm_num) hc13_pos.le
    linarith only [h1]
  rcases le_or_gt σ (5 / 8) with h58 | h58
  · obtain ⟨him, hlb, _, hvar, hvert⟩ := hAc hcA' hσ_lo h58
    have hT1_pos : 0 < (ceT1 h c (σ : ℂ)).re := lt_of_lt_of_le (by positivity) hlb
    have hx_gt2 : 2 < x := hx_gt2_if_le58 h58
    have hσm12 : (1 : ℝ) ≤ σ ^ (-(1 / 2 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ0 hσ1.le (by norm_num)
    have huniv : min c₁ₐ c₁b * c ^ (-(5 / 6 : ℝ)) ≤ (ceT1 h c (σ : ℂ)).re := by
      calc min c₁ₐ c₁b * c ^ (-(5 / 6 : ℝ))
          ≤ c₁ₐ * c ^ (-(5 / 6 : ℝ)) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hc0.le _)
        _ ≤ c₁ₐ * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hσm12 (by positivity)
        _ ≤ (ceT1 h c (σ : ℂ)).re := hlb
    have hx_ge1_bd : min (c₁ₐ * (3 / 8 : ℝ) ^ (5 / 2 : ℝ)) c₁b * x ^ (-(5 / 2 : ℝ)) ≤ (ceT1 h c (σ : ℂ)).re := by
      have hs38 : 3 / 8 ≤ s := by linarith only [h58]
      have hx_lo : (3 / 8 : ℝ) * c ^ (1 / 3 : ℝ) ≤ x := by
        rw [hx_def, mul_comm (c ^ (1 / 3 : ℝ)) s]; exact mul_le_mul_of_nonneg_right hs38 hc13_pos.le
      have hx52 : x ^ (-(5 / 2 : ℝ)) ≤ (3 / 8 : ℝ) ^ (-(5 / 2 : ℝ)) * c ^ (-(5 / 6 : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hx_lo (by norm_num : -(5 / 2 : ℝ) ≤ 0)
        rw [Real.mul_rpow (by norm_num) hc13_pos.le, ← Real.rpow_mul hc0.le,
          show (1 / 3 : ℝ) * -(5 / 2) = -(5 / 6 : ℝ) by norm_num] at h1
        exact h1
      have h38_inv : (3 / 8 : ℝ) ^ (5 / 2 : ℝ) * (3 / 8 : ℝ) ^ (-(5 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; simp
      calc min (c₁ₐ * (3 / 8 : ℝ) ^ (5 / 2 : ℝ)) c₁b * x ^ (-(5 / 2 : ℝ))
          ≤ (c₁ₐ * (3 / 8 : ℝ) ^ (5 / 2 : ℝ)) * ((3 / 8 : ℝ) ^ (-(5 / 2 : ℝ)) * c ^ (-(5 / 6 : ℝ))) :=
            mul_le_mul (min_le_left _ _) hx52 (Real.rpow_nonneg hx0.le _) (by positivity)
        _ = c₁ₐ * ((3 / 8 : ℝ) ^ (5 / 2 : ℝ) * (3 / 8 : ℝ) ^ (-(5 / 2 : ℝ))) * c ^ (-(5 / 6 : ℝ)) := by ring
        _ = c₁ₐ * c ^ (-(5 / 6 : ℝ)) * 1 := by rw [h38_inv, mul_one, mul_one]
        _ ≤ c₁ₐ * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hσm12 (by positivity)
        _ ≤ (ceT1 h c (σ : ℂ)).re := hlb
    refine ⟨him, hT1_pos, huniv, fun _ => hlb, fun hx2 => absurd hx_gt2 (not_lt.mpr hx2),
      fun _ => hx_ge1_bd, fun τ hτ => ?_, fun τ => ?_⟩
    · exact (hvar τ hτ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (abs_nonneg τ) (le_min hσ0.le hs0.le))) hT1_pos.le)
    · rw [ite_eq_left hx_gt2, add_zero]
      exact (hvert τ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT1_pos.le)
  · obtain ⟨him, hT1_pos, hle2, hge2, hvar, hvert⟩ := hBc hcB' h58.le hσ1 hπΔ
    have hmin_eq : min σ s = s := min_eq_right (by linarith only [h58])
    have huniv : min c₁ₐ c₁b * c ^ (-(5 / 6 : ℝ)) ≤ (ceT1 h c (σ : ℂ)).re := by
      rcases le_or_gt x 2 with hx2 | hx2
      · have h1 := (hle2 hx2).1
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (π * Δ₁) := by
          rw [Real.one_le_sqrt]; nlinarith only [Real.pi_gt_three, hΔ₁]
        have hcm : c ^ (-(5 / 6 : ℝ)) ≤ c ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
        calc min c₁ₐ c₁b * c ^ (-(5 / 6 : ℝ))
            ≤ c₁b * (1 * c ^ (-(1 / 3 : ℝ))) := by
              rw [one_mul]; exact mul_le_mul (min_le_right _ _) hcm (Real.rpow_nonneg hc0.le _) hc1b.le
          _ ≤ c₁b * (Real.sqrt (π * Δ₁) * c ^ (-(1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt1 (Real.rpow_nonneg hc0.le _)) hc1b.le
          _ ≤ c₁b * x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hx_sqrt_lo hc1b.le
          _ ≤ (ceT1 h c (σ : ℂ)).re := h1
      · have h1 := (hge2 hx2.le).1
        have hx52 : c ^ (-(5 / 6 : ℝ)) ≤ x ^ (-(5 / 2 : ℝ)) := by
          have h' := Real.rpow_le_rpow_of_nonpos hx0 hx_le_c13 (by norm_num : -(5 / 2 : ℝ) ≤ 0)
          rwa [← Real.rpow_mul hc0.le, show (1 / 3 : ℝ) * -(5 / 2) = -(5 / 6 : ℝ) by norm_num] at h'
        calc min c₁ₐ c₁b * c ^ (-(5 / 6 : ℝ))
            ≤ c₁b * x ^ (-(5 / 2 : ℝ)) := mul_le_mul (min_le_right _ _) hx52 (Real.rpow_nonneg hc0.le _) hc1b.le
          _ ≤ (ceT1 h c (σ : ℂ)).re := h1
    refine ⟨him, hT1_pos, huniv, fun h => absurd h (not_le.mpr h58), fun hx2 => ?_, fun hx1 => ?_,
      fun τ hτ => ?_, fun τ => ?_⟩
    · have h1 := (hle2 hx2).1
      exact ⟨h58.le, h1, (mul_le_mul_of_nonneg_left hx_sqrt_lo hc1b.le).trans_eq' (by ring) |>.trans h1⟩
    · rcases le_or_gt x 2 with hx2 | hx2
      · have h1 := (hle2 hx2).1
        have hpow : x ^ (-(5 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        exact (mul_le_mul (min_le_right _ _) hpow (Real.rpow_nonneg hx0.le _) hc1b.le).trans h1
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx0.le _)).trans (hge2 hx2.le).1
    · rw [hmin_eq] at hτ ⊢
      exact (hvar τ hτ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (abs_nonneg τ) hs0.le)) hT1_pos.le)
    · exact (hvert τ).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hT1_pos.le) le_rfl)

/-- Combined error domination for `T₂, T₃⁺, T₄⁻, T₅` and strictly absolute variation for `T₃⁻`
across the entire saddle range `σ ∈ [c^{-1/3}, 1)` with `π Δ₁ < c (1 - σ)`. -/
private lemma cePreEdge_saddle_errors_dom {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) {Kfl K0 K1 K3 Kd Δ₁ c₁a c₁b : ℝ}
    (hKfl : 0 < Kfl) (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hK3 : 0 ≤ K3) (hKd : 0 ≤ Kd)
    (hΔ₁ : 1 ≤ Δ₁) (hc1a : 0 < c₁a) (hc1b : 0 < c₁b) :
    ∃ c₀ : ℝ, 1000 ≤ c₀ ∧ ∀ {c σ d : ℝ}, c₀ ≤ c → c ^ (-(1 / 3 : ℝ)) ≤ σ → σ < 1 →
      0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) → π * Δ₁ < c * (1 - σ) →
      let s := 1 - σ
      let x := c ^ (1 / 3 : ℝ) * s
      let B := cePhysBump χ h c K1
      let T1r := (ceT1 h c (σ : ℂ)).re
      let T2 : ℂ → ℂ := fun ζ => bumpDW c (ceHhatBump χ h K1 K3 c) ζ
      let T3m : ℂ → ℂ := fun ζ => bumpDW c (preEdgeNegPart B) (1 - ζ)
      let T3p : ℂ → ℂ := fun ζ => bumpDW c (preEdgePosPart B) (1 - ζ)
      let T4m : ℂ → ℂ := fun ζ => ((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflRefl Kfl c ζ
      let T5 : ℂ → ℂ := fun ζ => ((-d : ℝ) : ℂ) * ceWg1Hat (-1) c ζ
      0 < T1r →
      (min c₁a c₁b) * c ^ (-(5 / 6 : ℝ)) ≤ T1r →
      (σ ≤ 5 / 8 → c₁a * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) ≤ T1r) →
      (x ≤ 2 → 5 / 8 ≤ σ ∧ c₁b * x ^ (1 / 2 : ℝ) ≤ T1r ∧ c₁b * Real.sqrt (π * Δ₁) * c ^ (-(1 / 3 : ℝ)) ≤ T1r) →
      (1 ≤ x → min (c₁a * (3 / 8 : ℝ) ^ (5 / 2 : ℝ)) c₁b * x ^ (-(5 / 2 : ℝ)) ≤ T1r) →
      (∀ ζ : ℂ, ζ.re ≤ 1 → -bumpDW c B (1 - ζ) = T3m ζ - T3p ζ) ∧
      0 ≤ (T3m (σ : ℂ)).re ∧ (T3m (σ : ℂ)).im = 0 ∧
      (∀ τ : ℝ, ‖T3m ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ (T3m (σ : ℂ)).re) ∧
      (∀ τ : ℝ, ‖T3m ((σ : ℂ) + (τ : ℂ) * Complex.I) - T3m (σ : ℂ)‖ ≤
        max 1 (12 * Real.sqrt 2 * uctAlphaFl / c₁b) * (|τ| / min σ s) * T1r) ∧
      (∀ τ : ℝ,
        ‖T2 ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ (1 / 10 : ℝ) * T1r ∧
        ‖T3p ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ (1 / 10 : ℝ) * T1r ∧
        ‖T4m ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ (1 / 10 : ℝ) * T1r ∧
        ‖T5 ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ (1 / 10 : ℝ) * T1r) ∧
      (∀ τ : ℝ, |τ| ≤ min σ s / 4 →
        ‖T2 ((σ : ℂ) + (τ : ℂ) * Complex.I) - T2 (σ : ℂ)‖ ≤ (|τ| / min σ s) * T1r ∧
        ‖T3p ((σ : ℂ) + (τ : ℂ) * Complex.I) - T3p (σ : ℂ)‖ ≤ (|τ| / min σ s) * T1r ∧
        ‖T4m ((σ : ℂ) + (τ : ℂ) * Complex.I) - T4m (σ : ℂ)‖ ≤ (|τ| / min σ s) * T1r ∧
        ‖T5 ((σ : ℂ) + (τ : ℂ) * Complex.I) - T5 (σ : ℂ)‖ ≤ (|τ| / min σ s) * T1r) := by
  obtain ⟨C₂, κ₂, cT2, hC2, hκ2, _, hT2⟩ := cePreEdge_T2_bounds hχ hK4 h hK1 hK3
  obtain ⟨C₃, C₃', _, a₀, cT3, hC3, hC3', _, ha₀, _, hT3⟩ := cePreEdge_T3_bounds hχ hK4 h hK1
  obtain ⟨C₅, hC5, hT5⟩ := cePreEdge_T5_bounds
  set c_min : ℝ := min c₁a c₁b with hcmin_def
  have hcmin : 0 < c_min := lt_min hc1a hc1b
  set c2_t4 : ℝ := min (c₁a * (3 / 8 : ℝ) ^ (5 / 2 : ℝ)) c₁b with hc2t4_def
  have hc2t4 : 0 < c2_t4 := lt_min (by positivity) hc1b
  obtain ⟨cT4, _, hT4⟩ := uct_ce_preedge_T4_neg hK0 (by linarith only [hΔ₁]) hc1a hc2t4 hc1b
  -- Decay thresholds
  obtain ⟨c_e2, _, hce2⟩ := exists_rpow_mul_exp_neg_rpow_le (p := 5 / 4) (q := 1 / 6) (κ := κ₂)
    (η := c_min / (20 * (C₂ + 1))) (by norm_num) hκ2 (by positivity)
  have hκ3_pos : 0 < (3 / 2 : ℝ) * a₀ := by linarith only [ha₀]
  obtain ⟨c_3m, _, hc3m⟩ := exists_rpow_mul_exp_neg_rpow_le (p := 1) (q := 1 / 6) (κ := (3 / 2 : ℝ) * a₀)
    (η := c_min / (12 * Real.sqrt 2 * uctAlphaFl + 1)) (by norm_num) hκ3_pos
    (div_pos hcmin (by have := uctAlphaFl_pos; positivity))
  obtain ⟨c_3p1, _, hc3p1⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4)
    (η := c₁b / (10 * (C₃ + 1))) (by norm_num) (by positivity)
  obtain ⟨c_3p2, _, hc3p2⟩ := exists_rpow_mul_exp_neg_rpow_le (p := 1 / 4) (q := 1 / 6) (κ := 3 * a₀)
    (η := c_min / (10 * (C₃ + 1))) (by norm_num) (by linarith only [ha₀]) (by positivity)
  obtain ⟨c_3p3, _, hc3p3⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2)
    (η := c₁b / (C₃' + 1)) (by norm_num) (by positivity)
  obtain ⟨c_3p4, _, hc3p4⟩ := exists_rpow_mul_exp_neg_rpow_le (p := 1 / 2) (q := 1 / 6) (κ := (3 / 2 : ℝ) * a₀)
    (η := c_min / (C₃' + 1)) (by norm_num) hκ3_pos (by positivity)
  obtain ⟨c_5, _, hc5⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4)
    (η := c_min / (80 * (Kd * C₅ + 1))) (by norm_num) (by positivity)
  set c₀ : ℝ := max (max (max cT2 cT3) (max cT4 c_e2))
    (max (max (max c_3m c_3p1) (max c_3p2 c_3p3)) (max (max c_3p4 c_5) 1000))
  refine ⟨c₀, le_max_of_le_right (le_max_of_le_right (le_max_right _ _)),
    fun {c σ d} hc hσ_lo hσ1 hd0 hd_hi hπΔ hT1_pos hT1_univ hT1_a hT1_sm hT1_ge1 => ?_⟩
  have hcT2' : cT2 ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcT3' : cT3 ≤ c := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcT4' : cT4 ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hce2' : c_e2 ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hc3m' : c_3m ≤ c := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hc3p1' : c_3p1 ≤ c := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hc3p2' : c_3p2 ≤ c := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hc3p3' : c_3p3 ≤ c := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hc3p4' : c_3p4 ≤ c := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hc5' : c_5 ≤ c := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hc1000 : 1000 ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := by linarith only [hc1000]
  have hc1 : 1 ≤ c := by linarith only [hc1000]
  have hc2 : 2 ≤ c := by linarith only [hc1000]
  have hσ0 : 0 < σ := lt_of_lt_of_le (Real.rpow_pos_of_pos hc0 _) hσ_lo
  set s : ℝ := 1 - σ with hs_def
  have hs0 : 0 < s := by linarith only [hσ1]
  have hs1 : s < 1 := by linarith only [hσ0]
  have hmin_pos : 0 < min σ s := lt_min hσ0 hs0
  set x : ℝ := c ^ (1 / 3 : ℝ) * s with hx_def
  have hx0 : 0 < x := mul_pos (Real.rpow_pos_of_pos hc0 _) hs0
  have hx_le_c13 : x ≤ c ^ (1 / 3 : ℝ) := mul_le_of_le_one_right (Real.rpow_pos_of_pos hc0 _).le hs1.le
  obtain ⟨hT2_bd, hT2_var, _, _⟩ := hT2 hcT2'
  obtain ⟨hδ_lo, hδ0, hT3_eq, hT3m, hT3p_bd, hT3p_var, _, _⟩ := hT3 hcT3'
  obtain ⟨hT3m_re, hT3m_im, hT3m_vert, hT3m_var⟩ := hT3m hσ1
  obtain ⟨hT5_bd, hT5_var, _, _⟩ := hT5 hc2
  -- Key exponent helper when `2 < x`: `c * s * δ ≥ 2 * a₀ * c^{1/6}`
  have hcsδ_ge : 2 < x → 2 * a₀ * c ^ (1 / 6 : ℝ) ≤ c * s * physDelta c := fun hx2 => by
    have hpow : c * s * c ^ (-(1 / 2 : ℝ)) = x * c ^ (1 / 6 : ℝ) := by
      rw [hx_def, mul_comm c s, mul_assoc, ← Real.rpow_one_add' hc0.le (by norm_num)]
      have e : c ^ (1 / 3 : ℝ) * s * c ^ (1 / 6 : ℝ) = s * (c ^ (1 / 3 : ℝ) * c ^ (1 / 6 : ℝ)) := by ring
      rw [e, ← Real.rpow_add hc0]; congr 2; norm_num
    have h1 : x * a₀ * c ^ (1 / 6 : ℝ) ≤ c * s * physDelta c := by
      calc x * a₀ * c ^ (1 / 6 : ℝ) = a₀ * (x * c ^ (1 / 6 : ℝ)) := by ring
        _ = c * s * (a₀ * c ^ (-(1 / 2 : ℝ))) := by rw [← hpow]; ring
        _ ≤ c * s * physDelta c := mul_le_mul_of_nonneg_left hδ_lo (mul_nonneg hc0.le hs0.le)
    have h2 : 2 * a₀ * c ^ (1 / 6 : ℝ) ≤ x * a₀ * c ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx2.le ha₀.le) (Real.rpow_nonneg hc0.le _)
    exact h2.trans h1
  -- `T₂` bound: `C₂ * c^{5/12} * exp(-κ₂ c^{1/6}) ≤ (1/20) * T1r`
  have hT2_small : C₂ * c ^ (5 / 12 : ℝ) * Real.exp (-(κ₂ * c ^ (1 / 6 : ℝ))) ≤ (1 / 20 : ℝ) * (ceT1 h c (σ : ℂ)).re := by
    have hpow : c ^ (5 / 12 : ℝ) = c ^ (5 / 4 : ℝ) * c ^ (-(5 / 6 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have h1 := hce2 hce2'
    have h2 : C₂ * (c_min / (20 * (C₂ + 1))) ≤ (1 / 20 : ℝ) * c_min := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith only [hC2])]; nlinarith only [hC2, hcmin]
    calc C₂ * c ^ (5 / 12 : ℝ) * Real.exp (-(κ₂ * c ^ (1 / 6 : ℝ)))
        = C₂ * (c ^ (5 / 4 : ℝ) * Real.exp (-(κ₂ * c ^ (1 / 6 : ℝ)))) * c ^ (-(5 / 6 : ℝ)) := by rw [hpow]; ring
      _ ≤ C₂ * (c_min / (20 * (C₂ + 1))) * c ^ (-(5 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC2) (Real.rpow_nonneg hc0.le _)
      _ ≤ ((1 / 20 : ℝ) * c_min) * c ^ (-(5 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hc0.le _)
      _ = (1 / 20 : ℝ) * (c_min * c ^ (-(5 / 6 : ℝ))) := by ring
      _ ≤ (1 / 20 : ℝ) * (ceT1 h c (σ : ℂ)).re := mul_le_mul_of_nonneg_left hT1_univ (by norm_num)
  -- `T₄⁻` via `uct_ce_preedge_T4_neg`
  have hT4m_both : (∀ τ : ℝ, ‖((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflRefl Kfl c ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        (1 / 10 : ℝ) * (ceT1 h c (σ : ℂ)).re) ∧
      (∀ τ : ℝ, |τ| ≤ min σ s / 4 →
        ‖((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflRefl Kfl c ((σ : ℂ) + (τ : ℂ) * Complex.I) -
          ((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflRefl Kfl c (σ : ℂ)‖ ≤
          (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re) := by
    have hδ₀ : 0 < ceBeta1 * Kfl * liftEps c / 2 := by have := ceBeta1_pos; unfold liftEps; positivity
    have hη_le : K0 * c ^ (-(4 / 3 : ℝ)) ≤ K0 * c ^ (-(2 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)) hK0
    have hx_gt : π * Δ₁ * c ^ (-(2 / 3 : ℝ)) < x := by
      have hmul := mul_lt_mul_of_pos_right hπΔ (Real.rpow_pos_of_pos hc0 (-(2 / 3 : ℝ)))
      have hpow : c * s * c ^ (-(2 / 3 : ℝ)) = x := by
        rw [hx_def, mul_comm c s, mul_assoc, ← Real.rpow_one_add' hc0.le (by norm_num),
          show (1 : ℝ) + -(2 / 3) = 1 / 3 by norm_num, mul_comm]
      linarith only [hmul, hpow]
    obtain ⟨h4bd, h4var⟩ := hT4 hcT4' hδ₀ (mul_nonneg hK0 (Real.rpow_nonneg hc0.le _)) hη_le hσ0 hσ1 hx_gt
      hT1_pos (fun h12 => hT1_a (by linarith only [h12])) hT1_ge1 (fun hx1 => (hT1_sm (by linarith only [hx1])).2.1)
    refine ⟨fun τ => h4bd _ (Or.inr (by simp)), fun τ hτ => ?_⟩
    have hτs : |τ| ≤ s / 4 := hτ.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    have h1 := h4var τ hτs
    have hdiv : |τ| / s ≤ |τ| / min σ s := div_le_div_of_nonneg_left (abs_nonneg τ) hmin_pos (min_le_right _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hdiv hT1_pos.le)
  -- `T₅` shared smallness: `Kd * C₅ * c^{-13/12} * (1 + x)^{-9/2} * σ^{-1/2} ≤ (1/40) * T1r`
  have hT5_small : Kd * C₅ * c ^ (-(13 / 12 : ℝ)) * (1 + x) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) ≤
      (1 / 40 : ℝ) * (ceT1 h c (σ : ℂ)).re := by
    have h5c : Kd * C₅ * c ^ (-(1 / 4 : ℝ)) ≤ (1 / 80 : ℝ) * c_min := by
      calc Kd * C₅ * c ^ (-(1 / 4 : ℝ))
          ≤ Kd * C₅ * (c_min / (80 * (Kd * C₅ + 1))) := mul_le_mul_of_nonneg_left (hc5 c hc5') (mul_nonneg hKd hC5.le)
        _ ≤ (1 / 80 : ℝ) * c_min := by
            rw [mul_div_assoc', div_le_iff₀ (by have := mul_nonneg hKd hC5.le; linarith only [this])]
            nlinarith only [mul_nonneg hKd hC5.le, hcmin]
    have h1x_le1 : (1 + x) ^ (-(9 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx0]) (by norm_num)
    rcases le_or_gt σ (5 / 8) with h58 | h58
    · have hpow : c ^ (-(13 / 12 : ℝ)) = c ^ (-(1 / 4 : ℝ)) * c ^ (-(5 / 6 : ℝ)) := by
        rw [← Real.rpow_add hc0]; congr 1; norm_num
      calc Kd * C₅ * c ^ (-(13 / 12 : ℝ)) * (1 + x) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ))
          = (Kd * C₅ * c ^ (-(1 / 4 : ℝ)) * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) * (1 + x) ^ (-(9 / 2 : ℝ)) := by
            rw [hpow]; ring
        _ ≤ (Kd * C₅ * c ^ (-(1 / 4 : ℝ)) * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left h1x_le1 (by positivity)
        _ = (Kd * C₅ * c ^ (-(1 / 4 : ℝ))) * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ ((1 / 80 : ℝ) * c_min) * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5c (Real.rpow_nonneg hc0.le _)) (Real.rpow_nonneg hσ0.le _)
        _ ≤ (1 / 40 : ℝ) * (c₁a * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) := by
            have h1 : (1 / 80 : ℝ) * c_min ≤ (1 / 40 : ℝ) * c₁a := by linarith only [min_le_left c₁a c₁b, hc1a]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc0.le _))
              (Real.rpow_nonneg hσ0.le _)).trans_eq (by ring)
        _ ≤ (1 / 40 : ℝ) * (ceT1 h c (σ : ℂ)).re := mul_le_mul_of_nonneg_left (hT1_a h58) (by norm_num)
    · have hσm : σ ^ (-(1 / 2 : ℝ)) ≤ 2 := by
        have h1 : σ ^ (-(1 / 2 : ℝ)) ≤ (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith only [h58]) (by norm_num)
        have h2 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
          rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
        linarith only [h1, h2]
      have hpow : c ^ (-(13 / 12 : ℝ)) = c ^ (-(1 / 4 : ℝ)) * c ^ (-(5 / 6 : ℝ)) := by
        rw [← Real.rpow_add hc0]; congr 1; norm_num
      calc Kd * C₅ * c ^ (-(13 / 12 : ℝ)) * (1 + x) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ))
          = (Kd * C₅ * c ^ (-(1 / 4 : ℝ)) * c ^ (-(5 / 6 : ℝ))) * ((1 + x) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) := by
            rw [hpow]; ring
        _ ≤ (Kd * C₅ * c ^ (-(1 / 4 : ℝ)) * c ^ (-(5 / 6 : ℝ))) * (1 * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1x_le1 hσm (Real.rpow_nonneg hσ0.le _) zero_le_one) (by positivity)
        _ = (Kd * C₅ * c ^ (-(1 / 4 : ℝ))) * c ^ (-(5 / 6 : ℝ)) * 2 := by ring
        _ ≤ ((1 / 80 : ℝ) * c_min) * c ^ (-(5 / 6 : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5c (Real.rpow_nonneg hc0.le _)) (by norm_num)
        _ = (1 / 40 : ℝ) * (c_min * c ^ (-(5 / 6 : ℝ))) := by ring
        _ ≤ (1 / 40 : ℝ) * (ceT1 h c (σ : ℂ)).re := mul_le_mul_of_nonneg_left hT1_univ (by norm_num)
  refine ⟨hT3_eq, hT3m_re, hT3m_im, hT3m_vert, ?_, ?_, ?_⟩
  -- `T₃⁻` strictly absolute variation
  · intro τ
    have h1 := hT3m_var τ
    have hdiv : |τ| / s ≤ |τ| / min σ s := div_le_div_of_nonneg_left (abs_nonneg τ) hmin_pos (min_le_right _ _)
    have hA_pos : 0 < 12 * Real.sqrt 2 * uctAlphaFl := by have := uctAlphaFl_pos; positivity
    have hprod_le : (12 * Real.sqrt 2 * uctAlphaFl) * x ^ (1 / 2 : ℝ) * Real.exp (-(3 / 4 * c * s * physDelta c)) ≤
        max 1 (12 * Real.sqrt 2 * uctAlphaFl / c₁b) * (ceT1 h c (σ : ℂ)).re := by
      rcases le_or_gt x 2 with hx2 | hx2
      · have hexp1 : Real.exp (-(3 / 4 * c * s * physDelta c)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := mul_nonneg (mul_nonneg hc0.le hs0.le) hδ0.le; linarith only [this])
        calc (12 * Real.sqrt 2 * uctAlphaFl) * x ^ (1 / 2 : ℝ) * Real.exp (-(3 / 4 * c * s * physDelta c))
            ≤ (12 * Real.sqrt 2 * uctAlphaFl) * x ^ (1 / 2 : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hA_pos.le (Real.rpow_nonneg hx0.le _))
          _ = (12 * Real.sqrt 2 * uctAlphaFl / c₁b) * (c₁b * x ^ (1 / 2 : ℝ)) := by field_simp [hc1b.ne']
          _ ≤ max 1 (12 * Real.sqrt 2 * uctAlphaFl / c₁b) * (ceT1 h c (σ : ℂ)).re :=
              mul_le_mul (le_max_right _ _) (hT1_sm hx2).2.1 (by positivity) (le_trans zero_le_one (le_max_left _ _))
      · have hexp : Real.exp (-(3 / 4 * c * s * physDelta c)) ≤ Real.exp (-((3 / 2 : ℝ) * a₀ * c ^ (1 / 6 : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith only [hcsδ_ge hx2])
        have hx12 : x ^ (1 / 2 : ℝ) ≤ c ^ (1 / 6 : ℝ) := by
          have h' := Real.rpow_le_rpow hx0.le hx_le_c13 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rwa [← Real.rpow_mul hc0.le, show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num] at h'
        have hpow : c ^ (1 / 6 : ℝ) = c ^ (1 : ℝ) * c ^ (-(5 / 6 : ℝ)) := by
          rw [← Real.rpow_add hc0]; congr 1; norm_num
        have hdec := hc3m hc3m'
        have hcoef : (12 * Real.sqrt 2 * uctAlphaFl) * (c_min / (12 * Real.sqrt 2 * uctAlphaFl + 1)) ≤ c_min := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith only [hA_pos])]; nlinarith only [hA_pos, hcmin]
        calc (12 * Real.sqrt 2 * uctAlphaFl) * x ^ (1 / 2 : ℝ) * Real.exp (-(3 / 4 * c * s * physDelta c))
            ≤ (12 * Real.sqrt 2 * uctAlphaFl) * c ^ (1 / 6 : ℝ) * Real.exp (-((3 / 2 : ℝ) * a₀ * c ^ (1 / 6 : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx12 hA_pos.le) hexp (Real.exp_pos _).le (by positivity)
          _ = (12 * Real.sqrt 2 * uctAlphaFl) * (c ^ (1 : ℝ) * Real.exp (-((3 / 2 : ℝ) * a₀ * c ^ (1 / 6 : ℝ)))) *
                c ^ (-(5 / 6 : ℝ)) := by rw [hpow]; ring
          _ ≤ (12 * Real.sqrt 2 * uctAlphaFl) * (c_min / (12 * Real.sqrt 2 * uctAlphaFl + 1)) * c ^ (-(5 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec hA_pos.le) (Real.rpow_nonneg hc0.le _)
          _ ≤ c_min * c ^ (-(5 / 6 : ℝ)) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hc0.le _)
          _ ≤ 1 * (ceT1 h c (σ : ℂ)).re := by rw [one_mul]; exact hT1_univ
          _ ≤ max 1 (12 * Real.sqrt 2 * uctAlphaFl / c₁b) * (ceT1 h c (σ : ℂ)).re :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hT1_pos.le
    calc ‖bumpDW c (preEdgeNegPart (cePhysBump χ h c K1)) (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I)) -
            bumpDW c (preEdgeNegPart (cePhysBump χ h c K1)) (1 - (σ : ℂ))‖
        ≤ ((12 * Real.sqrt 2 * uctAlphaFl) * x ^ (1 / 2 : ℝ) * Real.exp (-(3 / 4 * c * s * physDelta c))) * (|τ| / s) := by
          linarith only [h1, show (12 * Real.sqrt 2 * uctAlphaFl) * (x ^ (1 / 2 : ℝ) / s) *
            Real.exp (-(3 / 4 * c * s * physDelta c)) * |τ| =
            ((12 * Real.sqrt 2 * uctAlphaFl) * x ^ (1 / 2 : ℝ) * Real.exp (-(3 / 4 * c * s * physDelta c))) * (|τ| / s) by ring]
      _ ≤ (max 1 (12 * Real.sqrt 2 * uctAlphaFl / c₁b) * (ceT1 h c (σ : ℂ)).re) * (|τ| / min σ s) :=
          mul_le_mul hprod_le hdiv (div_nonneg (abs_nonneg τ) hs0.le)
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hT1_pos.le)
      _ = max 1 (12 * Real.sqrt 2 * uctAlphaFl / c₁b) * (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re := by ring
  -- Vertical bounds `≤ (1/10) * T1r` for `T₂, T₃⁺, T₄⁻, T₅`
  · intro τ
    refine ⟨?_, ?_, hT4m_both.1 τ, ?_⟩
    · exact (hT2_bd hσ_lo (by simp; linarith only [hσ0])).trans (by linarith only [hT2_small, hT1_pos])
    · have h3p := hT3p_bd (r := s) (ζ := (σ : ℂ) + (τ : ℂ) * Complex.I) hs0.le (by simp [hs_def])
      rcases le_or_gt x 2 with hx2 | hx2
      · have hexp1 : Real.exp (-(3 / 2 * c * s * physDelta c)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := mul_nonneg (mul_nonneg hc0.le hs0.le) hδ0.le; linarith only [this])
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (π * Δ₁) := by rw [Real.one_le_sqrt]; nlinarith only [Real.pi_gt_three, hΔ₁]
        have hpow : c ^ (-(7 / 12 : ℝ)) = c ^ (-(1 / 4 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_add hc0]; congr 1; norm_num
        have hcoef : C₃ * (c₁b / (10 * (C₃ + 1))) ≤ (1 / 10 : ℝ) * c₁b := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith only [hC3])]; nlinarith only [hC3, hc1b]
        calc ‖bumpDW c (preEdgePosPart (cePhysBump χ h c K1)) (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I))‖
            ≤ C₃ * c ^ (-(7 / 12 : ℝ)) * 1 := h3p.trans (mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hC3 (Real.rpow_nonneg hc0.le _)))
          _ = (C₃ * c ^ (-(1 / 4 : ℝ))) * c ^ (-(1 / 3 : ℝ)) := by rw [hpow]; ring
          _ ≤ (C₃ * (c₁b / (10 * (C₃ + 1)))) * c ^ (-(1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc3p1 c hc3p1') hC3) (Real.rpow_nonneg hc0.le _)
          _ ≤ ((1 / 10 : ℝ) * c₁b) * c ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hc0.le _)
          _ ≤ (1 / 10 : ℝ) * (c₁b * Real.sqrt (π * Δ₁) * c ^ (-(1 / 3 : ℝ))) := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt1 hc1b.le) (Real.rpow_nonneg hc0.le (-(1 / 3 : ℝ)))
              linarith only [this]
          _ ≤ (1 / 10 : ℝ) * (ceT1 h c (σ : ℂ)).re := mul_le_mul_of_nonneg_left (hT1_sm hx2).2.2 (by norm_num)
      · have hexp : Real.exp (-(3 / 2 * c * s * physDelta c)) ≤ Real.exp (-(3 * a₀ * c ^ (1 / 6 : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith only [hcsδ_ge hx2])
        have hpow : c ^ (-(7 / 12 : ℝ)) = c ^ (1 / 4 : ℝ) * c ^ (-(5 / 6 : ℝ)) := by
          rw [← Real.rpow_add hc0]; congr 1; norm_num
        have hcoef : C₃ * (c_min / (10 * (C₃ + 1))) ≤ (1 / 10 : ℝ) * c_min := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith only [hC3])]; nlinarith only [hC3, hcmin]
        calc ‖bumpDW c (preEdgePosPart (cePhysBump χ h c K1)) (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I))‖
            ≤ C₃ * c ^ (-(7 / 12 : ℝ)) * Real.exp (-(3 * a₀ * c ^ (1 / 6 : ℝ))) :=
              h3p.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg hC3 (Real.rpow_nonneg hc0.le _)))
          _ = C₃ * (c ^ (1 / 4 : ℝ) * Real.exp (-(3 * a₀ * c ^ (1 / 6 : ℝ)))) * c ^ (-(5 / 6 : ℝ)) := by rw [hpow]; ring
          _ ≤ C₃ * (c_min / (10 * (C₃ + 1))) * c ^ (-(5 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc3p2 hc3p2') hC3) (Real.rpow_nonneg hc0.le _)
          _ ≤ ((1 / 10 : ℝ) * c_min) * c ^ (-(5 / 6 : ℝ)) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hc0.le _)
          _ = (1 / 10 : ℝ) * (c_min * c ^ (-(5 / 6 : ℝ))) := by ring
          _ ≤ (1 / 10 : ℝ) * (ceT1 h c (σ : ℂ)).re := mul_le_mul_of_nonneg_left hT1_univ (by norm_num)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hd0]
      have h5 := hT5_bd (ζ := (σ : ℂ) + (τ : ℂ) * Complex.I) hσ0 hσ1 (by simp; linarith only [hσ0]) (by simp; linarith only [hσ1])
      calc d * ‖ceWg1Hat (-1) c ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          ≤ (Kd * c ^ (-(13 / 12 : ℝ))) * (C₅ * (1 + x) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hd_hi h5 (norm_nonneg _) (mul_nonneg hKd (Real.rpow_nonneg hc0.le _))
        _ = Kd * C₅ * c ^ (-(13 / 12 : ℝ)) * (1 + x) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ (1 / 10 : ℝ) * (ceT1 h c (σ : ℂ)).re := by linarith only [hT5_small, hT1_pos]
  -- Variation bounds `≤ (|τ| / min σ s) * T1r` for `T₂, T₃⁺, T₄⁻, T₅`
  · intro τ hτ
    refine ⟨?_, ?_, hT4m_both.2 τ hτ, ?_⟩
    · have h1 := hT2_var hσ_lo hσ1 (τ := τ)
      calc ‖bumpDW c (ceHhatBump χ h K1 K3 c) ((σ : ℂ) + (τ : ℂ) * Complex.I) -
              bumpDW c (ceHhatBump χ h K1 K3 c) (σ : ℂ)‖
          ≤ 2 * (C₂ * c ^ (5 / 12 : ℝ) * Real.exp (-(κ₂ * c ^ (1 / 6 : ℝ)))) * (|τ| / min σ s) := by
            linarith only [h1, show (2 * C₂ / min σ s) * |τ| * c ^ (5 / 12 : ℝ) * Real.exp (-(κ₂ * c ^ (1 / 6 : ℝ))) =
              2 * (C₂ * c ^ (5 / 12 : ℝ) * Real.exp (-(κ₂ * c ^ (1 / 6 : ℝ)))) * (|τ| / min σ s) by ring]
        _ ≤ (ceT1 h c (σ : ℂ)).re * (|τ| / min σ s) :=
            mul_le_mul_of_nonneg_right (by linarith only [hT2_small, hT1_pos]) (div_nonneg (abs_nonneg τ) hmin_pos.le)
        _ = (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re := mul_comm _ _
    · have h1 := hT3p_var (σ := σ) (τ := τ) hσ1
      have hdiv : |τ| / s ≤ |τ| / min σ s := div_le_div_of_nonneg_left (abs_nonneg τ) hmin_pos (min_le_right _ _)
      have hprod_le : C₃' * c ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) * Real.exp (-(3 / 4 * c * s * physDelta c)) ≤
          (ceT1 h c (σ : ℂ)).re := by
        rcases le_or_gt x 2 with hx2 | hx2
        · have hexp1 : Real.exp (-(3 / 4 * c * s * physDelta c)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by have := mul_nonneg (mul_nonneg hc0.le hs0.le) hδ0.le; linarith only [this])
          have hcoef : C₃' * (c₁b / (C₃' + 1)) ≤ c₁b := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith only [hC3'])]; nlinarith only [hC3', hc1b]
          calc C₃' * c ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) * Real.exp (-(3 / 4 * c * s * physDelta c))
              ≤ (C₃' * c ^ (-(1 / 2 : ℝ))) * x ^ (1 / 2 : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (mul_nonneg hC3' (Real.rpow_nonneg hc0.le _)) (Real.rpow_nonneg hx0.le _))
            _ ≤ (C₃' * (c₁b / (C₃' + 1))) * x ^ (1 / 2 : ℝ) := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc3p3 c hc3p3') hC3') (Real.rpow_nonneg hx0.le _)
            _ ≤ c₁b * x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hx0.le _)
            _ ≤ (ceT1 h c (σ : ℂ)).re := (hT1_sm hx2).2.1
        · have hexp : Real.exp (-(3 / 4 * c * s * physDelta c)) ≤ Real.exp (-((3 / 2 : ℝ) * a₀ * c ^ (1 / 6 : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith only [hcsδ_ge hx2])
          have hx12 : x ^ (1 / 2 : ℝ) ≤ c ^ (1 / 6 : ℝ) := by
            have h' := Real.rpow_le_rpow hx0.le hx_le_c13 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rwa [← Real.rpow_mul hc0.le, show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num] at h'
          have hpow : c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 6 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (-(5 / 6 : ℝ)) := by
            rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; norm_num
          have hcoef : C₃' * (c_min / (C₃' + 1)) ≤ c_min := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith only [hC3'])]; nlinarith only [hC3', hcmin]
          calc C₃' * c ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) * Real.exp (-(3 / 4 * c * s * physDelta c))
              ≤ C₃' * c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 6 : ℝ) * Real.exp (-((3 / 2 : ℝ) * a₀ * c ^ (1 / 6 : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hx12 (mul_nonneg hC3' (Real.rpow_nonneg hc0.le _)))
                  hexp (Real.exp_pos _).le (mul_nonneg (mul_nonneg hC3' (Real.rpow_nonneg hc0.le _)) (Real.rpow_nonneg hc0.le _))
            _ = C₃' * (c ^ (1 / 2 : ℝ) * Real.exp (-((3 / 2 : ℝ) * a₀ * c ^ (1 / 6 : ℝ)))) * c ^ (-(5 / 6 : ℝ)) := by
                rw [mul_assoc C₃', hpow]; ring
            _ ≤ C₃' * (c_min / (C₃' + 1)) * c ^ (-(5 / 6 : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc3p4 hc3p4') hC3') (Real.rpow_nonneg hc0.le _)
            _ ≤ c_min * c ^ (-(5 / 6 : ℝ)) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hc0.le _)
            _ ≤ (ceT1 h c (σ : ℂ)).re := hT1_univ
      calc ‖bumpDW c (preEdgePosPart (cePhysBump χ h c K1)) (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I)) -
              bumpDW c (preEdgePosPart (cePhysBump χ h c K1)) (1 - (σ : ℂ))‖
          ≤ (C₃' * c ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) * Real.exp (-(3 / 4 * c * s * physDelta c))) * (|τ| / s) := by
            linarith only [h1, show C₃' * c ^ (-(1 / 2 : ℝ)) * (x ^ (1 / 2 : ℝ) / s) *
              Real.exp (-(3 / 4 * c * s * physDelta c)) * |τ| =
              (C₃' * c ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) * Real.exp (-(3 / 4 * c * s * physDelta c))) * (|τ| / s) by ring]
        _ ≤ (ceT1 h c (σ : ℂ)).re * (|τ| / min σ s) :=
            mul_le_mul hprod_le hdiv (div_nonneg (abs_nonneg τ) hs0.le) hT1_pos.le
        _ = (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re := mul_comm _ _
    · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hd0]
      have h5 := hT5_var hσ0 hσ1 hτ
      calc d * ‖ceWg1Hat (-1) c ((σ : ℂ) + (τ : ℂ) * Complex.I) - ceWg1Hat (-1) c (σ : ℂ)‖
          ≤ (Kd * c ^ (-(13 / 12 : ℝ))) *
              ((4 * C₅ / min σ s) * |τ| * (1 + x) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hd_hi h5 (norm_nonneg _) (mul_nonneg hKd (Real.rpow_nonneg hc0.le _))
        _ = 4 * (Kd * C₅ * c ^ (-(13 / 12 : ℝ)) * (1 + x) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) * (|τ| / min σ s) := by ring
        _ ≤ (ceT1 h c (σ : ℂ)).re * (|τ| / min σ s) :=
            mul_le_mul_of_nonneg_right (by linarith only [hT5_small, hT1_pos]) (div_nonneg (abs_nonneg τ) hmin_pos.le)
        _ = (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re := mul_comm _ _

/-! ### 3. Step 1 Saddle Positivity (`fct:ce-preedge`, Step 1) -/

/-- **Step 1 of Proposition FCT.9 (`fct:ce-preedge`, saddle interval)**:
there exist **strictly absolute** constants `U ≥ 1` and `Δ₁ ≥ 1` (independent of
`χ, K₄, h, K_fl, K₀, K₁, K₂, K₃, K_d`) such that for any cutoff `χ`, `1 ≤ K₄`,
`h : FctWarpSolveStmtK .ce K4`, `0 < K_fl`, `0 ≤ K₀, K₁, K₂, K₃, K_d`, there is `c₀ ≥ 64` so that
for all `c ≥ c₀`, `d ∈ [0, K_d c^{-13/12}]`, and `Δ ∈ [Δ₁, (c / π²) exp(-π² U c^{-2/3})]`:
* `0 < admissF c (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ`, and
* `admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0`. -/
theorem fct_ce_preedge_saddle_pos :
    ∃ U Δ₁ : ℝ, 1 ≤ U ∧ 1 ≤ Δ₁ ∧
      ∀ {χ : ℝ → ℝ}, IsCutoff χ → ∀ {K4 : ℝ}, 1 ≤ K4 → ∀ h : FctWarpSolveStmtK .ce K4,
      ∀ {Kfl K0 K1 K2 K3 Kd : ℝ}, 0 < Kfl → 0 ≤ K0 → 0 ≤ K1 → 0 ≤ K2 → 0 ≤ K3 → 0 ≤ Kd →
      ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
        Δ₁ ≤ Δ → Δ ≤ (c / π ^ 2) * Real.exp (-(π ^ 2 * U * c ^ (-(2 / 3 : ℝ)))) →
        0 < admissF c (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ ∧
        admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0 := by
  obtain ⟨c₁a, c₁b, M₁, Λ₁, Λadd₁, hc1a, hc1b, hM1, hΛ1, hΛadd1, hT1_unif⟩ := cePreEdge_T1_unified
  obtain ⟨Cpos, hCpos, hT4p⟩ := uct_ce_preedge_T4_pos
  -- Strictly absolute constants `(M, Λ)` for `uct_gen_preedge_pos_of_M1`
  set M_3m : ℝ := max 1 (12 * Real.sqrt 2 * uctAlphaFl / c₁b) with hM3m_def
  set M : ℝ := max 1 ((M₁ + M_3m + 4 + 4 * Cpos) / 2) with hM_def
  set Λ : ℝ := max 1 (2 * (Λ₁ + 1) + 1 + Cpos) with hΛ_def
  have hM : 1 ≤ M := le_max_left _ _
  have hΛ : 1 ≤ Λ := le_max_left _ _
  have hM3m : 1 ≤ M_3m := le_max_left _ _
  -- Choose strictly absolute `U ≥ 1` and `Δ₁ ≥ 1`
  set C_L2 : ℝ := 8 * M + 54 * Λ + 109 with hCL2_def
  have hCL2_pos : 0 < C_L2 := by linarith only [hM, hΛ]
  set η_tgt : ℝ := min (min (3 / 1000 : ℝ) ((4 * M) ^ (-(4 / 3 : ℝ)))) (1 / (2 * C_L2)) with hη_def
  have hη_pos : 0 < η_tgt := by rw [hη_def]; positivity
  set U : ℝ := max 1 (((27 / 100 : ℝ) / η_tgt) ^ (4 / 3 : ℝ)) with hU_def
  set Δ₁_a : ℝ := (1 / η_tgt) ^ (2 : ℝ) with hΔ1a_def
  set Δ₁_b : ℝ := (1200 * Λadd₁ / c₁b) ^ 2 / π + 1 with hΔ1b_def
  set Δ₁ : ℝ := max 1 (max Δ₁_a Δ₁_b) with hΔ1_def
  have hU1 : 1 ≤ U := le_max_left _ _
  have hΔ₁1 : 1 ≤ Δ₁ := le_max_left _ _
  have hU_bd : (27 / 100 : ℝ) * U ^ (-(3 / 4 : ℝ)) ≤ η_tgt := by
    have h1 : ((27 / 100 : ℝ) / η_tgt) ^ (4 / 3 : ℝ) ≤ U := le_max_right _ _
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num : -(3 / 4 : ℝ) ≤ 0)
    rw [← Real.rpow_mul (by positivity), show (4 / 3 : ℝ) * -(3 / 4) = -1 by norm_num, Real.rpow_neg_one,
      inv_div] at h2
    calc (27 / 100 : ℝ) * U ^ (-(3 / 4 : ℝ))
        ≤ (27 / 100 : ℝ) * (η_tgt / (27 / 100)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = η_tgt := by ring
  have hΔ₁_bd : Δ₁ ^ (-(1 / 2 : ℝ)) ≤ η_tgt := by
    have h1 : Δ₁_a ≤ Δ₁ := (le_max_left _ _).trans (le_max_right _ _)
    have h2 := Real.rpow_le_rpow_of_nonpos (by rw [hΔ1a_def]; positivity) h1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [hΔ1a_def, ← Real.rpow_mul (by positivity), show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one] at h2
    have hinv : (1 / η_tgt)⁻¹ = η_tgt := by field_simp [hη_pos.ne']
    rwa [hinv] at h2
  have h_eps_le : max ((27 / 100 : ℝ) * U ^ (-(3 / 4 : ℝ))) (Δ₁ ^ (-(1 / 2 : ℝ))) ≤ η_tgt :=
    max_le hU_bd hΔ₁_bd
  have h_eps0 : max ((27 / 100 : ℝ) * U ^ (-(3 / 4 : ℝ))) (Δ₁ ^ (-(1 / 2 : ℝ))) ≤
      min (3 / 1000 : ℝ) ((4 * M) ^ (-(4 / 3 : ℝ))) := h_eps_le.trans (min_le_left _ _)
  have h_add_le : 150 * Λadd₁ / ((c₁b / 2) * Real.sqrt (π * Δ₁)) ≤ 1 / 4 := by
    have hΔ1b_le : Δ₁_b ≤ Δ₁ := (le_max_right _ _).trans (le_max_right _ _)
    have hsq : (1200 * Λadd₁ / c₁b) ^ 2 ≤ π * Δ₁ := by
      have h1 : (1200 * Λadd₁ / c₁b) ^ 2 / π ≤ Δ₁ := by linarith only [hΔ1b_le, hΔ1b_def]
      exact (div_le_iff₀ Real.pi_pos).mp h1 |>.trans_eq (mul_comm _ _)
    have hsqrt : 1200 * Λadd₁ / c₁b ≤ Real.sqrt (π * Δ₁) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1200 * Λadd₁ / c₁b)]
      exact Real.sqrt_le_sqrt hsq
    have hden : 600 * Λadd₁ ≤ (c₁b / 2) * Real.sqrt (π * Δ₁) := by
      calc 600 * Λadd₁ = (c₁b / 2) * (1200 * Λadd₁ / c₁b) := by field_simp [hc1b.ne']; ring
        _ ≤ (c₁b / 2) * Real.sqrt (π * Δ₁) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith only [hden]
  refine ⟨U, Δ₁, hU1, hΔ₁1, fun {χ} hχ {K4} hK4 h {Kfl K0 K1 K2 K3 Kd} hKfl hK0 hK1 hK2 hK3 hKd => ?_⟩
  obtain ⟨cT1, hcT1, hT1c⟩ := hT1_unif hΔ₁1 hK4 h
  obtain ⟨cErr, hcErr, hErrc⟩ := cePreEdge_saddle_errors_dom hχ hK4 h hKfl hK0 hK1 hK3 hKd hΔ₁1 hc1a hc1b
  obtain ⟨cAdm, _, hAdmc⟩ := ceWhat_admiss_and_split hχ hK4 h K1 K3
  set c_sad : ℝ := max (20 * Δ₁) (60 * U ^ (3 / 2 : ℝ))
  refine ⟨max (max (max cT1 cErr) (max cAdm c_sad)) 1000,
    by linarith only [le_max_right (max (max cT1 cErr) (max cAdm c_sad)) (1000 : ℝ)],
    fun {c Δ d} hc hd0 hd_hi hΔ_lo hΔ_hi => ?_⟩
  have hcT1' : cT1 ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcErr' : cErr ≤ c := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcAdm' : cAdm ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcsad' : c_sad ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hc1000 : 1000 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc1000]
  have hc2 : 2 ≤ c := by linarith only [hc1000]
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by linarith only [hΔ₁1]) hΔ_lo
  set ξ : ℝ := Δ / c with hξ_def
  -- Existence of saddle point `σ_* ∈ (0, 1)`
  obtain ⟨σ, ⟨⟨hσ0, hσ1⟩, hσ_eq⟩, _⟩ :=
    existsUnique_saddlePoint (by linarith only [hΔ₁1]) (by linarith only [hU1]) hc0 hΔ_lo hΔ_hi hξ_def
  obtain ⟨hx_le12, hx_gt12, hπΔ⟩ :=
    saddle_endpoint_scales hΔ₁1 hU1 hcsad' hΔ_lo hΔ_hi hξ_def hσ0 hσ1 hσ_eq
  have hσ_lo : c ^ (-(1 / 3 : ℝ)) ≤ σ := by
    have hc13_ge10 : (10 : ℝ) ≤ c ^ (1 / 3 : ℝ) := by
      have h1 : (10 : ℝ) = (1000 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h1]; exact Real.rpow_le_rpow (by norm_num) hc1000 (by norm_num)
    have h1 : (1 : ℝ) ≤ c ^ (1 / 3 : ℝ) * σ := by
      rcases le_or_gt σ (1 / 2) with h12 | h12
      · have h2 := (hx_le12 h12).2
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt U := Real.one_le_sqrt.mpr hU1
        linarith only [h2, hsqrt1]
      · have h2 := hx_gt12 h12
        linarith only [h2, hc13_ge10]
    rw [Real.rpow_neg hc0.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hc0 _), mul_comm]
    exact h1
  set s : ℝ := 1 - σ with hs_def
  have hs0 : 0 < s := by linarith only [hσ1]
  have hmin_pos : 0 < min σ s := lt_min hσ0 hs0
  set x : ℝ := c ^ (1 / 3 : ℝ) * s with hx_def
  -- Admissibility of `W`
  obtain ⟨hadm, _⟩ := hAdmc K0 K2 d hKfl hK1 hcAdm'
  set W : ℂ → ℂ := ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d with hW_def
  -- Pull all summand bounds at `σ`
  obtain ⟨hT1_im, hT1_pos, hT1_univ, hT1_a, hT1_sm, hT1_ge1, hT1_var, hT1_vert⟩ :=
    hT1c hcT1' hσ_lo hσ1 hπΔ
  obtain ⟨hT3_eq, hT3m_re, hT3m_im, hT3m_vert, hT3m_var, hErr_vert, hErr_var⟩ :=
    hErrc hcErr' hσ_lo hσ1 hd0 hd_hi hπΔ hT1_pos hT1_univ hT1_a hT1_sm hT1_ge1
  obtain ⟨hT4p_re, hT4p_im, hT4p_vert, hT4p_var⟩ := cePreEdge_T4_pos_anyK2 hCpos hT4p hKfl hK2 hc0 hσ0 hσ1
  -- Decompose `W ζ` into `T₁ + T₃⁻ + T₄⁺ + T₂ - T₃⁺ - T₄⁻ + T₅` for `ζ.re ≤ 1`
  have hW_split : ∀ ζ : ℂ, ζ.re ≤ 1 →
      W ζ = ceT1 h c ζ +
        bumpDW c (preEdgeNegPart (cePhysBump χ h c K1)) (1 - ζ) +
        ((K2 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c ζ +
        bumpDW c (ceHhatBump χ h K1 K3 c) ζ -
        bumpDW c (preEdgePosPart (cePhysBump χ h c K1)) (1 - ζ) -
        ((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflRefl Kfl c ζ +
        ((-d : ℝ) : ℂ) * ceWg1Hat (-1) c ζ := fun ζ hζ => by
    rw [hW_def, ceWhat_eq_sum]
    have h3 := hT3_eq ζ hζ
    have h1eq : -ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c (1 - ζ) = ceT1 h c ζ := rfl
    have hneg1 : ((-1 : ℝ) : ℂ) * bumpDW c (cePhysBump χ h c K1) (1 - ζ) = -bumpDW c (cePhysBump χ h c K1) (1 - ζ) := by
      push_cast; ring
    rw [h1eq, hneg1, h3]
    push_cast; ring
  -- Lower bound `(A0')`: `W₀ := (W σ).re ≥ (1/2) T₁(σ) + T₃⁻(σ) + T₄⁺(σ) > 0`
  have hW0_ge : (1 / 2 : ℝ) * (ceT1 h c (σ : ℂ)).re +
      (bumpDW c (preEdgeNegPart (cePhysBump χ h c K1)) (1 - (σ : ℂ))).re +
      (((K2 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c (σ : ℂ)).re ≤ (W (σ : ℂ)).re := by
    have hEq := hW_split (σ : ℂ) (by simp [hσ1.le])
    obtain ⟨h2, h3p, h4m, h5⟩ := hErr_vert 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2 h3p h4m h5
    have hr2 : -(1 / 10 : ℝ) * (ceT1 h c (σ : ℂ)).re ≤ (bumpDW c (ceHhatBump χ h K1 K3 c) (σ : ℂ)).re := by
      linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans h2)).1]
    have hr3p : (bumpDW c (preEdgePosPart (cePhysBump χ h c K1)) (1 - (σ : ℂ))).re ≤ (1 / 10 : ℝ) * (ceT1 h c (σ : ℂ)).re :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h3p)
    have hr4m : (((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflRefl Kfl c (σ : ℂ)).re ≤ (1 / 10 : ℝ) * (ceT1 h c (σ : ℂ)).re :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h4m)
    have hr5 : -(1 / 10 : ℝ) * (ceT1 h c (σ : ℂ)).re ≤ (((-d : ℝ) : ℂ) * ceWg1Hat (-1) c (σ : ℂ)).re := by
      linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans h5)).1]
    rw [hEq]
    simp only [Complex.add_re, Complex.sub_re]
    linarith only [hr2, hr3p, hr4m, hr5, hT1_pos]
  have hW0_pos : 0 < (W (σ : ℂ)).re := by linarith only [hW0_ge, hT1_pos, hT3m_re, hT4p_re]
  have hT1_le_2W : (ceT1 h c (σ : ℂ)).re ≤ 2 * (W (σ : ℂ)).re := by linarith only [hW0_ge, hT3m_re, hT4p_re]
  have hT3m_le_W : (bumpDW c (preEdgeNegPart (cePhysBump χ h c K1)) (1 - (σ : ℂ))).re ≤ (W (σ : ℂ)).re := by
    linarith only [hW0_ge, hT1_pos, hT4p_re]
  have hT4p_le_W : (((K2 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c (σ : ℂ)).re ≤ (W (σ : ℂ)).re := by
    linarith only [hW0_ge, hT1_pos, hT3m_re]
  -- `(A1')` local variation on `|τ| ≤ min σ s / 4`
  have hA1 : ∀ τ : ℝ, |τ| ≤ min σ s / 4 →
      ‖W ((σ : ℂ) + (τ : ℂ) * Complex.I) - W (σ : ℂ)‖ ≤
        4 * M * (|τ| / min σ s) * (W (σ : ℂ)).re := fun τ hτ => by
    have hz_re : ((σ : ℂ) + (τ : ℂ) * Complex.I).re ≤ 1 := by simp [hσ1.le]
    conv_lhs => rw [hW_split _ hz_re, hW_split (σ : ℂ) (by simp [hσ1.le])]
    have hdiff : ∀ a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 : ℂ,
        (a1 + a2 + a3 + a4 - a5 - a6 + a7) - (b1 + b2 + b3 + b4 - b5 - b6 + b7) =
        (a1 - b1) + (a2 - b2) + (a3 - b3) + (a4 - b4) - (a5 - b5) - (a6 - b6) + (a7 - b7) := by
      intros; ring
    rw [hdiff]
    have htri7 : ∀ z1 z2 z3 z4 z5 z6 z7 : ℂ,
        ‖z1 + z2 + z3 + z4 - z5 - z6 + z7‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ + ‖z5‖ + ‖z6‖ + ‖z7‖ := by
      intro z1 z2 z3 z4 z5 z6 z7
      have h1 := norm_add_le (z1 + z2 + z3 + z4 - z5 - z6) z7
      have h2 := norm_sub_le (z1 + z2 + z3 + z4 - z5) z6
      have h3 := norm_sub_le (z1 + z2 + z3 + z4) z5
      have h4 := norm_add_le (z1 + z2 + z3) z4
      have h5 := norm_add_le (z1 + z2) z3
      have h6 := norm_add_le z1 z2
      linarith only [h1, h2, h3, h4, h5, h6]
    obtain ⟨hv2, hv3p, hv4m, hv5⟩ := hErr_var τ hτ
    have hv1 := hT1_var τ hτ
    have hv3m := hT3m_var τ
    have hv4p := hT4p_var τ hτ
    rw [← hs_def] at hv1 hv3m hv4p hv2 hv3p hv4m hv5
    rw [← hM3m_def] at hv3m
    have hdiv_nn : 0 ≤ |τ| / min σ s := div_nonneg (abs_nonneg τ) hmin_pos.le
    have hM_le : 2 * (M₁ + M_3m + 4) + 4 * Cpos ≤ 4 * M := by
      have h1 : (M₁ + M_3m + 4 + 4 * Cpos) / 2 ≤ M := le_max_right _ _
      linarith only [h1, hCpos]
    refine (htri7 _ _ _ _ _ _ _).trans ?_
    have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hv1 hv3m) hv4p) hv2) hv3p) hv4m) hv5
    refine hsum.trans ?_
    dsimp only
    have h1 : (M₁ + M_3m + 4) * (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re ≤
        (M₁ + M_3m + 4) * (|τ| / min σ s) * (2 * (W (σ : ℂ)).re) :=
      mul_le_mul_of_nonneg_left hT1_le_2W (mul_nonneg (by linarith only [hM1, hM3m]) hdiv_nn)
    have h2 : 4 * Cpos * (|τ| / min σ s) * (((K2 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c (σ : ℂ)).re ≤
        4 * Cpos * (|τ| / min σ s) * (W (σ : ℂ)).re :=
      mul_le_mul_of_nonneg_left hT4p_le_W (mul_nonneg (by linarith only [hCpos]) hdiv_nn)
    have h3 : (2 * (M₁ + M_3m + 4) + 4 * Cpos) * ((|τ| / min σ s) * (W (σ : ℂ)).re) ≤
        (4 * M) * ((|τ| / min σ s) * (W (σ : ℂ)).re) :=
      mul_le_mul_of_nonneg_right hM_le (mul_nonneg hdiv_nn hW0_pos.le)
    have hsum_eq : M₁ * (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re +
        M_3m * (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re +
        4 * Cpos * (|τ| / min σ s) * (((K2 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c (σ : ℂ)).re +
        (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re + (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re +
        (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re + (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re =
        (M₁ + M_3m + 4) * (|τ| / min σ s) * (ceT1 h c (σ : ℂ)).re +
        4 * Cpos * (|τ| / min σ s) * (((K2 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c (σ : ℂ)).re := by ring
    have hlin : (M₁ + M_3m + 4) * (|τ| / min σ s) * (2 * (W (σ : ℂ)).re) +
        4 * Cpos * (|τ| / min σ s) * (W (σ : ℂ)).re =
        (2 * (M₁ + M_3m + 4) + 4 * Cpos) * ((|τ| / min σ s) * (W (σ : ℂ)).re) := by ring
    have hrhs : (4 * M) * ((|τ| / min σ s) * (W (σ : ℂ)).re) = 4 * M * (|τ| / min σ s) * (W (σ : ℂ)).re := by ring
    linarith only [hsum_eq, h1, h2, h3, hlin, hrhs]
  -- `(A2')` vertical line bound
  set Λ_add : ℝ := if 2 < x then 0 else Λadd₁ with hΛadd_def
  have hΛadd_nn : 0 ≤ Λ_add := by rw [hΛadd_def]; split_ifs <;> linarith only [hΛadd1]
  have hA2 : ∀ τ : ℝ, ‖W ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
      Λ * (W (σ : ℂ)).re +
        if s / 2 < |τ| then Λ_add * min (c ^ (1 / 6 : ℝ) * |τ| ^ (1 / 2 : ℝ)) 1 else 0 := fun τ => by
    rw [hW_split _ (by simp [hσ1.le])]
    have htri7 : ∀ z1 z2 z3 z4 z5 z6 z7 : ℂ,
        ‖z1 + z2 + z3 + z4 - z5 - z6 + z7‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ + ‖z5‖ + ‖z6‖ + ‖z7‖ := by
      intro z1 z2 z3 z4 z5 z6 z7
      have h1 := norm_add_le (z1 + z2 + z3 + z4 - z5 - z6) z7
      have h2 := norm_sub_le (z1 + z2 + z3 + z4 - z5) z6
      have h3 := norm_sub_le (z1 + z2 + z3 + z4) z5
      have h4 := norm_add_le (z1 + z2 + z3) z4
      have h5 := norm_add_le (z1 + z2) z3
      have h6 := norm_add_le z1 z2
      linarith only [h1, h2, h3, h4, h5, h6]
    obtain ⟨hb2, hb3p, hb4m, hb5⟩ := hErr_vert τ
    have hb1 := hT1_vert τ
    have hb3m := hT3m_vert τ
    have hb4p := hT4p_vert τ
    have hadd_eq : (if 2 < x then 0 else if s / 2 < |τ| then Λadd₁ * min (c ^ (1 / 6 : ℝ) * |τ| ^ (1 / 2 : ℝ)) 1 else 0) =
        (if s / 2 < |τ| then Λ_add * min (c ^ (1 / 6 : ℝ) * |τ| ^ (1 / 2 : ℝ)) 1 else 0) := by
      rw [hΛadd_def]; by_cases h2 : 2 < x <;> simp [h2]
    rw [hadd_eq] at hb1
    have hΛ_ge : 2 * (Λ₁ + 4 / 10) + 1 + Cpos ≤ Λ := by
      have h1 : 2 * (Λ₁ + 1) + 1 + Cpos ≤ Λ := le_max_right _ _
      linarith only [h1]
    refine (htri7 _ _ _ _ _ _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hT1_le_2W (by linarith only [hΛ1] : 0 ≤ Λ₁ + 4 / 10)
    have h2 := mul_le_mul_of_nonneg_left hT4p_le_W hCpos.le
    nlinarith only [hb1, hb3m, hb4p, hb2, hb3p, hb4m, hb5, h1, hT3m_le_W, h2, hΛ_ge, hW0_pos]
  -- `hΛ_add_half : 0 < Λ_add → 1 / 2 < σ`
  have hΛ_half : 0 < Λ_add → 1 / 2 < σ := fun hpos => by
    have hx2 : x ≤ 2 := by
      by_contra hgt; push Not at hgt; rw [hΛadd_def, ite_eq_left hgt] at hpos; exact lt_irrefl 0 hpos
    linarith only [(hT1_sm hx2).1]
  -- Total error `< 1`
  have h_err_lt_one : (8 * M + 54 * Λ + 109) * saddleEpsL c σ +
      150 * Λ_add * (c ^ (-(1 / 3 : ℝ)) / (W (σ : ℂ)).re) * Real.exp (-(3 / 320 : ℝ) * (c * (1 - σ))) < 1 := by
    have h1 : (8 * M + 54 * Λ + 109) * saddleEpsL c σ < 1 / 2 := by
      have hsb := (saddleEpsL_bounds hΔ₁1 hU1 hcsad' hΔ_lo hΔ_hi hξ_def hσ0 hσ1 hσ_eq).2.2
      have hle : saddleEpsL c σ < 1 / (2 * C_L2) := hsb.trans_le (h_eps_le.trans (min_le_right _ _))
      have hmul := mul_lt_mul_of_pos_left hle hCL2_pos
      rw [hCL2_def] at hmul
      have e : (8 * M + 54 * Λ + 109) * (1 / (2 * (8 * M + 54 * Λ + 109))) = 1 / 2 := by
        field_simp [hCL2_pos.ne']
      linarith only [hmul, e]
    have h2 : 150 * Λ_add * (c ^ (-(1 / 3 : ℝ)) / (W (σ : ℂ)).re) * Real.exp (-(3 / 320 : ℝ) * (c * (1 - σ))) ≤ 1 / 4 := by
      by_cases h2x : 2 < x
      · rw [hΛadd_def, ite_eq_left h2x]; norm_num
      · push Not at h2x
        rw [hΛadd_def, ite_eq_right (not_lt.mpr h2x)]
        have hW_lb : (c₁b / 2) * Real.sqrt (π * Δ₁) * c ^ (-(1 / 3 : ℝ)) ≤ (W (σ : ℂ)).re := by
          have h1' := (hT1_sm h2x).2.2
          linarith only [hW0_ge, hT3m_re, hT4p_re, h1']
        have hrat : c ^ (-(1 / 3 : ℝ)) / (W (σ : ℂ)).re ≤ 1 / ((c₁b / 2) * Real.sqrt (π * Δ₁)) := by
          rw [div_le_div_iff₀ hW0_pos (by positivity), one_mul]
          linarith only [hW_lb]
        have hexp1 : Real.exp (-(3 / 320 : ℝ) * (c * (1 - σ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := mul_pos hc0 hs0; linarith only [this])
        calc 150 * Λadd₁ * (c ^ (-(1 / 3 : ℝ)) / (W (σ : ℂ)).re) * Real.exp (-(3 / 320 : ℝ) * (c * (1 - σ)))
            ≤ 150 * Λadd₁ * (1 / ((c₁b / 2) * Real.sqrt (π * Δ₁))) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrat (by positivity)) hexp1 (Real.exp_pos _).le (by positivity)
          _ = 150 * Λadd₁ / ((c₁b / 2) * Real.sqrt (π * Δ₁)) := by ring
          _ ≤ 1 / 4 := h_add_le
    linarith only [h1, h2]
  -- Apply `uct_gen_preedge_pos_of_M1`!
  have hpos : 0 < admissF c W Δ :=
    uct_gen_preedge_pos_of_M1 hadm.toStripM1 hM hΛ hΛadd_nn hΔ₁1 hU1 hcsad' h_eps0 hΔ_lo hΔ_hi hξ_def
      hσ0 hσ1 hσ_eq hW0_pos hA1 hA2 hΛ_half h_err_lt_one
  refine ⟨hpos, ?_⟩
  have hξ_pos : 0 < Δ / c := div_pos hΔ_pos hc0
  have hr_pos : 0 < hankelRho0 c Δ := by
    unfold hankelRho0
    have := Real.Gamma_pos_of_pos hc0
    have := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * π) c
    have := Real.rpow_pos_of_pos hΔ_pos (c - 1)
    positivity
  have hpref : 0 < c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ := by
    have := Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ); positivity
  have heq1 := normDensity_eq_admissF hc2 hξ_pos hadm.toStripAdmissData
  rw [mul_div_cancel₀ Δ hc0.ne', ← mul_assoc] at heq1
  have hnd_pos : 0 < normDensity W c (Δ / c) := by
    rw [heq1]; exact mul_pos hpref hpos
  have hfun : (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) =
      fun ζ => ((-1 : ℝ) : ℂ) * W ζ := by
    funext ζ; rw [hW_def]; unfold ceWhat; push_cast; ring
  have hadm_refl : StripAdmissFullData (1 / 2 : ℝ)
      (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) := by
    rw [hfun]; exact hadm.smul_real (-1)
  have heq2 := normDensity_eq_admissF hc2 hξ_pos hadm_refl.toStripAdmissData
  rw [mul_div_cancel₀ Δ hc0.ne', ← mul_assoc] at heq2
  have hnd_neg : normDensity (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) c (Δ / c) < 0 := by
    rw [hfun, normDensity_smul_real]; linarith only [hnd_pos]
  by_contra hgt; push Not at hgt
  have : 0 ≤ (c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ) *
      admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ :=
    mul_nonneg hpref.le hgt.le
  linarith only [hnd_neg, heq2, this]

/-- info: 'FormalResearch.SignUncertainty.fct_ce_preedge_saddle_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_preedge_saddle_pos

end FormalResearch.SignUncertainty
