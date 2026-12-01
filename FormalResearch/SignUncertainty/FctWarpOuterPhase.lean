/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpOuterPhaseK

public import FormalResearch.SignUncertainty.FctWarpOuterBase
public import FormalResearch.SignUncertainty.FctInnerPhase
public import FormalResearch.Asymptotics.BinetRemainder

/-!
# Outer phase and compensator/Binet `edgeW` bounds (`fct:warp-asymp` (1))

Leaf helper module for `FctWarpOuterIbp.lean`:
* `binetImag_edge_bounds`: uniform bounds for `t ↦ binetDiff c (i t)` on `{t ≠ 0}`.
* `vTotal_thetaD_edge_bounds`: uniform `edgeW`-weighted derivative bounds for
  `vTotal`, `fctThetaD (vTotal)`, `vAlpha 1 τ₁`, and `fctThetaD (vAlpha 1 τ₁)` on `τ > 1.85 τ₁`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym


namespace FormalResearch.SignUncertainty


/-! ### 1. Binet remainder `edgeW` bounds on `{τ ≠ 0}` -/

private lemma vAlpha1_all_helpers {K4 c τ₁ : ℝ} {Cva Ctha C_tail : ℕ → ℝ} {CLa : ℝ}
    (hK4 : 1 ≤ K4) (hc0 : 0 < c) (hτ₁ : 0 < τ₁) (hτD : τ₁ ≤ (fct_comp_D_part1 StripKernelChoice.star).choose)
    (hcτ : τ₁ ^ 4 * c = 1) (hCtha0 : ∀ r, 0 ≤ Ctha r)
    (h_d : ∀ r t, |iteratedDeriv r (vAlpha (τ₁ ^ 2) τ₁) t| ≤ Cva r * |τ₁ ^ 2| * τ₁ ^ ((2 : ℤ) - r))
    (h_in : ∀ r t, |t| ≤ 12 * τ₁ →
      |iteratedDeriv r (fctThetaD (vAlpha (τ₁ ^ 2) τ₁)) t| ≤ Ctha r * |τ₁ ^ 2| * τ₁ ^ ((2 : ℤ) - r) * min 1 ((|t| / τ₁) ^ (11 - r)))
    (h_tail : ∀ r t, 12 * τ₁ ≤ |t| →
      |iteratedDeriv r (fctThetaD (vAlpha (τ₁ ^ 2) τ₁)) t| ≤ C_tail r * CLa * |τ₁ ^ 2| * τ₁ ^ 3 * |t| ^ (-(1 + (r : ℤ))) * Real.exp (-(π / 2) * |t|))
    (h_supp : Function.support (vAlpha (τ₁ ^ 2) τ₁) ⊆ Ioo (-10 * τ₁) (10 * τ₁)) :
    (∀ r t, |iteratedDeriv r (vAlpha 1 τ₁) t| ≤ Cva r * τ₁ ^ ((2 : ℤ) - r)) ∧
    (∀ r t, |t| ≤ 12 * τ₁ → |iteratedDeriv r (fctThetaD (vAlpha 1 τ₁)) t| ≤ Ctha r * τ₁ ^ ((2 : ℤ) - r)) ∧
    (∀ r t, 12 * τ₁ ≤ |t| → |iteratedDeriv r (fctThetaD (vAlpha 1 τ₁)) t| ≤
      C_tail r * CLa * τ₁ ^ 3 * |t| ^ (-(1 + (r : ℤ))) * Real.exp (-(π / 2) * |t|)) ∧
    (∀ t, 10 * τ₁ ≤ |t| → vAlpha 1 τ₁ t = 0) :=
  vAlpha1_all_helpersK .star hK4 hc0 hτ₁ hτD hcτ hCtha0 h_d h_in h_tail h_supp

private lemma vTotal_deriv_all_helper {K4 c α τ₁ : ℝ} {Cv0b Cv0m Cva Cv1b Cv1m : ℕ → ℝ}
    (hK4_nn : 0 ≤ K4) (hτ₁ : 0 < τ₁) (hτ₁_le1 : τ₁ ≤ 1) (hcτ : τ₁ ^ 4 * c = 1) (hK4τ : K4 * τ₁ ^ 2 ≤ 1)
    (hα : |α| ≤ 2 * τ₁ ^ 2)
    (hCv0 : ∀ r, 0 ≤ Cv0b r ∧ 0 ≤ Cv0m r ∧ 0 ≤ Cva r ∧ 0 ≤ Cv1b r ∧ 0 ≤ Cv1m r)
    (hcd_b0 : ContDiff ℝ ∞ (v0Base StripKernelChoice.star τ₁))
    (hcd_m0 : ContDiff ℝ ∞ (v0Marg τ₁))
    (hcd_b1 : ContDiff ℝ ∞ (v1Base StripKernelChoice.star c τ₁))
    (hcd_m1 : ContDiff ℝ ∞ (v1Marg c τ₁))
    (hcd_v0 : ContDiff ℝ ∞ (vTotal StripKernelChoice.star K4 c 0 τ₁))
    (hcd_a1 : ContDiff ℝ ∞ (vAlpha 1 τ₁))
    (h_d0 : ∀ r t,
      |iteratedDeriv r (v0Base StripKernelChoice.star τ₁) t| ≤ Cv0b r * τ₁ ^ ((2 : ℤ) - r) ∧
      |iteratedDeriv r (v0Marg τ₁) t| ≤ Cv0m r * τ₁ ^ ((4 : ℤ) - r) ∧
      |iteratedDeriv r (v1Base StripKernelChoice.star c τ₁) t| ≤ Cv1b r * c⁻¹ * τ₁ ^ ((-1 : ℤ) - r) ∧
      |iteratedDeriv r (v1Marg c τ₁) t| ≤ Cv1m r * c⁻¹ * τ₁ ^ ((1 : ℤ) - r))
    (h_a1 : ∀ r t, |iteratedDeriv r (vAlpha 1 τ₁) t| ≤ Cva r * τ₁ ^ ((2 : ℤ) - r)) :
    ∀ r t, |iteratedDeriv r (vTotal StripKernelChoice.star K4 c α τ₁) t| ≤
      (Cv0b r + Cv0m r + Cv1b r + Cv1m r + 2 * Cva r) * τ₁ ^ (-(r : ℤ)) :=
  vTotal_deriv_all_helperK .star hK4_nn hτ₁ hτ₁_le1 hcτ hK4τ hα hCv0 hcd_b0 hcd_m0 hcd_b1 hcd_m1 hcd_v0 hcd_a1 h_d0 h_a1

private lemma fctThetaD_zero_split {K4 c : ℝ} (hK4 : 1 ≤ K4) (hc0 : 0 < c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose)
    (hcd_v0 : ContDiff ℝ ∞ (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ)))))
    (hcs_v0 : HasCompactSupport (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ)))))
    (hcd_v1 : ContDiff ℝ ∞ (v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ)))))
    (hcs_v1 : HasCompactSupport (v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ)))))
    (hcd_va0 : ContDiff ℝ ∞ (vAlpha 0 (c ^ (-(1 / 4 : ℝ)))))
    (hcs_va0 : HasCompactSupport (vAlpha 0 (c ^ (-(1 / 4 : ℝ))))) :
    ∀ s, fctThetaD (vTotal StripKernelChoice.star K4 c 0 (c ^ (-(1 / 4 : ℝ)))) s =
      fctThetaD (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ)))) s +
        fctThetaD (v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ)))) s :=
  fctThetaD_zero_splitK .star hK4 hc0 hτD hcd_v0 hcs_v0 hcd_v1 hcs_v1 hcd_va0 hcs_va0

private lemma fctThetaD_tail_all_helper {K4 c α : ℝ} {C_tail : ℕ → ℝ} {CL0b CL0m CLa CL1b CL1m : ℝ}
    (hK4 : 1 ≤ K4) (hc0 : 0 < c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose)
    (hτ₁_le1 : c ^ (-(1 / 4 : ℝ)) ≤ 1)
    (hK4τ : K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1) (hα : |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2)
    (hCL : 0 ≤ CL0b ∧ 0 ≤ CL0m ∧ 0 ≤ CLa ∧ 0 ≤ CL1b ∧ 0 ≤ CL1m) (hCt : ∀ r, 0 ≤ C_tail r)
    (hcd_v0 : ContDiff ℝ ∞ (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ)))))
    (hcs_v0 : HasCompactSupport (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ)))))
    (hcd_v1 : ContDiff ℝ ∞ (v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ)))))
    (hcs_v1 : HasCompactSupport (v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ)))))
    (hcd_va0 : ContDiff ℝ ∞ (vAlpha 0 (c ^ (-(1 / 4 : ℝ)))))
    (hcs_va0 : HasCompactSupport (vAlpha 0 (c ^ (-(1 / 4 : ℝ)))))
    (hcd_a1 : ContDiff ℝ ∞ (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))))
    (hcs_a1 : HasCompactSupport (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))))
    (ht01 : ∀ r t, 12 * c ^ (-(1 / 4 : ℝ)) ≤ |t| →
      |iteratedDeriv r (fctThetaD (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ))))) t| ≤
        C_tail r * (CL0b + K4 * CL0m) * (c ^ (-(1 / 4 : ℝ))) ^ 3 * |t| ^ (-(1 + (r : ℤ))) * Real.exp (-(π / 2) * |t|) ∧
      |iteratedDeriv r (fctThetaD (v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ))))) t| ≤
        C_tail r * (CL1b + K4 * CL1m) * c⁻¹ * |t| ^ (-(1 + (r : ℤ))) * Real.exp (-(π / 2) * |t|))
    (hta1 : ∀ r t, 12 * c ^ (-(1 / 4 : ℝ)) ≤ |t| →
      |iteratedDeriv r (fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ))))) t| ≤
        C_tail r * CLa * (c ^ (-(1 / 4 : ℝ))) ^ 3 * |t| ^ (-(1 + (r : ℤ))) * Real.exp (-(π / 2) * |t|)) :
    ∀ r t, 12 * c ^ (-(1 / 4 : ℝ)) ≤ |t| →
      |iteratedDeriv r (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) t| ≤
        (C_tail r * (CL0b + CL0m + CL1b + CL1m + 2 * CLa)) * c ^ (-(1 / 4 : ℝ)) * |t| ^ (-(1 + (r : ℤ))) :=
  fctThetaD_tail_all_helperK .star hK4 hc0 hτD hτ₁_le1 hK4τ hα hCL hCt hcd_v0 hcs_v0 hcd_v1 hcs_v1 hcd_va0 hcs_va0 hcd_a1 hcs_a1 ht01 hta1

private lemma fctThetaD_all_helper {K4 c α : ℝ} {Cth0b Cth0m Ctha Cth1b Cth1m C_tail : ℕ → ℝ}
    {CL0b CL0m CLa CL1b CL1m : ℝ}
    (hK4 : 1 ≤ K4) (hc0 : 0 < c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose)
    (hτ₁_le1 : c ^ (-(1 / 4 : ℝ)) ≤ 1)
    (hK4τ : K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1) (hα : |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2)
    (hCth : ∀ r, 0 ≤ Cth0b r ∧ 0 ≤ Cth0m r ∧ 0 ≤ Ctha r ∧ 0 ≤ Cth1b r ∧ 0 ≤ Cth1m r)
    (hCL : 0 ≤ CL0b ∧ 0 ≤ CL0m ∧ 0 ≤ CLa ∧ 0 ≤ CL1b ∧ 0 ≤ CL1m) (hCt : ∀ r, 0 ≤ C_tail r)
    (hcd_b0 : ContDiff ℝ ∞ (v0Base StripKernelChoice.star (c ^ (-(1 / 4 : ℝ)))))
    (hcs_b0 : HasCompactSupport (v0Base StripKernelChoice.star (c ^ (-(1 / 4 : ℝ)))))
    (hcd_m0 : ContDiff ℝ ∞ (v0Marg (c ^ (-(1 / 4 : ℝ)))))
    (hcs_m0 : HasCompactSupport (v0Marg (c ^ (-(1 / 4 : ℝ)))))
    (hcd_b1 : ContDiff ℝ ∞ (v1Base StripKernelChoice.star c (c ^ (-(1 / 4 : ℝ)))))
    (hcs_b1 : HasCompactSupport (v1Base StripKernelChoice.star c (c ^ (-(1 / 4 : ℝ)))))
    (hcd_m1 : ContDiff ℝ ∞ (v1Marg c (c ^ (-(1 / 4 : ℝ)))))
    (hcs_m1 : HasCompactSupport (v1Marg c (c ^ (-(1 / 4 : ℝ)))))
    (hcd_v0 : ContDiff ℝ ∞ (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ)))))
    (hcs_v0 : HasCompactSupport (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ)))))
    (hcd_v1 : ContDiff ℝ ∞ (v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ)))))
    (hcs_v1 : HasCompactSupport (v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ)))))
    (hcd_va0 : ContDiff ℝ ∞ (vAlpha 0 (c ^ (-(1 / 4 : ℝ)))))
    (hcs_va0 : HasCompactSupport (vAlpha 0 (c ^ (-(1 / 4 : ℝ)))))
    (hcd_a1 : ContDiff ℝ ∞ (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))))
    (hcs_a1 : HasCompactSupport (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))))
    (hcd_tv0 : ContDiff ℝ ∞ (fctThetaD (vTotal StripKernelChoice.star K4 c 0 (c ^ (-(1 / 4 : ℝ))))))
    (hth_in0 : ∀ r t, |t| ≤ 12 * c ^ (-(1 / 4 : ℝ)) →
      |iteratedDeriv r (fctThetaD (v0Base StripKernelChoice.star (c ^ (-(1 / 4 : ℝ))))) t| ≤
          Cth0b r * (c ^ (-(1 / 4 : ℝ))) ^ ((2 : ℤ) - r) * min 1 ((|t| / c ^ (-(1 / 4 : ℝ))) ^ (11 - r)) ∧
      |iteratedDeriv r (fctThetaD (v0Marg (c ^ (-(1 / 4 : ℝ))))) t| ≤
          Cth0m r * (c ^ (-(1 / 4 : ℝ))) ^ ((4 : ℤ) - r) * min 1 ((|t| / c ^ (-(1 / 4 : ℝ))) ^ (11 - r)) ∧
      |iteratedDeriv r (fctThetaD (v1Base StripKernelChoice.star c (c ^ (-(1 / 4 : ℝ))))) t| ≤
          Cth1b r * c⁻¹ * (c ^ (-(1 / 4 : ℝ))) ^ ((-1 : ℤ) - r) * min 1 ((|t| / c ^ (-(1 / 4 : ℝ))) ^ (11 - r)) ∧
      |iteratedDeriv r (fctThetaD (v1Marg c (c ^ (-(1 / 4 : ℝ))))) t| ≤
          Cth1m r * c⁻¹ * (c ^ (-(1 / 4 : ℝ))) ^ ((1 : ℤ) - r) * min 1 ((|t| / c ^ (-(1 / 4 : ℝ))) ^ (11 - r)))
    (hth_a1_in : ∀ r t, |t| ≤ 12 * c ^ (-(1 / 4 : ℝ)) →
      |iteratedDeriv r (fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ))))) t| ≤ Ctha r * (c ^ (-(1 / 4 : ℝ))) ^ ((2 : ℤ) - r))
    (hth_tail : ∀ r t, 12 * c ^ (-(1 / 4 : ℝ)) ≤ |t| →
      |iteratedDeriv r (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) t| ≤
        (C_tail r * (CL0b + CL0m + CL1b + CL1m + 2 * CLa)) * c ^ (-(1 / 4 : ℝ)) * |t| ^ (-(1 + (r : ℤ)))) :
    ∀ r t, |iteratedDeriv r (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) t| ≤
      max (Cth0b r + Cth0m r + Cth1b r + Cth1m r + 2 * Ctha r)
        (C_tail r * (CL0b + CL0m + CL1b + CL1m + 2 * CLa) * (12 : ℝ) ^ (-(1 + (r : ℤ)))) *
        (c ^ (-(1 / 4 : ℝ))) ^ (-(r : ℤ)) :=
  fctThetaD_all_helperK .star hK4 hc0 hτD hτ₁_le1 hK4τ hα hCth hCL hCt hcd_b0 hcs_b0 hcd_m0 hcs_m0 hcd_b1 hcs_b1 hcd_m1 hcs_m1 hcd_v0 hcs_v0 hcd_v1 hcs_v1 hcd_va0 hcs_va0 hcd_a1 hcs_a1 hcd_tv0 hth_in0 hth_a1_in hth_tail

private lemma fctThetaD_cinv_edge_helper {K4 c α τ₁ τ : ℝ} {Mth_k Mth_tail : ℝ}
    (hc0 : 0 < c) (hτ₁ : 0 < τ₁) (hτ_pos : 0 < τ) (hcτ : τ₁ ^ 4 * c = 1)
    (hτ₁2 : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ))) (hMk : 0 ≤ Mth_k) (hMt : 0 ≤ Mth_tail)
    {k : ℕ} (_hk1 : 1 ≤ k)
    (hth_bd : |iteratedDeriv k (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) τ| ≤ Mth_k * τ₁ ^ (-(k : ℤ)))
    (hth_tl : 12 * τ₁ ≤ |τ| →
      |iteratedDeriv k (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) τ| ≤ Mth_tail * τ₁ * |τ| ^ (-(1 + (k : ℤ)))) :
    c⁻¹ * |iteratedDeriv k (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) τ| ≤
      max (Mth_k * (12 : ℝ) ^ (k - 1)) (Mth_tail / 144) * τ₁ * c ^ (-(1 / 2 : ℝ)) * edgeW τ ^ (-((k - 1 : ℕ) : ℤ)) :=
  fctThetaD_cinv_edge_helperK .star hc0 hτ₁ hτ_pos hcτ hτ₁2 hMk hMt _hk1 hth_bd hth_tl

private lemma vTotal_k_edge_helper {K4 c α τ₁ τ Mv_k : ℝ} (hτ₁ : 0 < τ₁) (hτ_pos : 0 < τ) (hM : 0 ≤ Mv_k) (k : ℕ)
    (hv_bd : |iteratedDeriv k (vTotal StripKernelChoice.star K4 c α τ₁) τ| ≤ Mv_k * τ₁ ^ (-(k : ℤ)))
    (hsb0 : Function.support (v0Base StripKernelChoice.star τ₁) ⊆ Ioo (-10 * τ₁) (10 * τ₁))
    (hsm0 : Function.support (v0Marg τ₁) ⊆ Ioo (-10 * τ₁) (10 * τ₁))
    (hsb1 : Function.support (v1Base StripKernelChoice.star c τ₁) ⊆ Ioo (-10 * τ₁) (10 * τ₁))
    (hsm1 : Function.support (v1Marg c τ₁) ⊆ Ioo (-10 * τ₁) (10 * τ₁))
    (hva_sp : ∀ t, 10 * τ₁ ≤ |t| → vAlpha 1 τ₁ t = 0) :
    |iteratedDeriv k (vTotal StripKernelChoice.star K4 c α τ₁) τ| ≤ Mv_k * 12 ^ k * edgeW τ ^ (-(k : ℤ)) :=
  vTotal_k_edge_helperK .star hτ₁ hτ_pos hM k hv_bd hsb0 hsm0 hsb1 hsm1 hva_sp

private lemma fctThetaD_k_edge_helper {K4 c α τ₁ τ Mth_k Mth_tail : ℝ}
    (hτ₁ : 0 < τ₁) (hτ_pos : 0 < τ) (hMk : 0 ≤ Mth_k) (hMt : 0 ≤ Mth_tail) (k : ℕ)
    (hth_bd : |iteratedDeriv k (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) τ| ≤ Mth_k * τ₁ ^ (-(k : ℤ)))
    (hth_tl : 12 * τ₁ ≤ |τ| →
      |iteratedDeriv k (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) τ| ≤ Mth_tail * τ₁ * |τ| ^ (-(1 + (k : ℤ)))) :
    |iteratedDeriv k (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) τ| ≤
      max (Mth_k * 12 ^ k) (Mth_tail / 12) * edgeW τ ^ (-(k : ℤ)) :=
  fctThetaD_k_edge_helperK .star hτ₁ hτ_pos hMk hMt k hth_bd hth_tl

private lemma vTotal_pointwise_sub {n : ℕ} {K4 c α : ℝ} {Mv_k Mth_k Mth_tail Cva Ctha C_tail : ℕ → ℝ} {CLa : ℝ}
    (hc0 : 0 < c) (hτ₁ : 0 < c ^ (-(1 / 4 : ℝ))) (hτ₁_le1 : c ^ (-(1 / 4 : ℝ)) ≤ 1)
    (hcτ : (c ^ (-(1 / 4 : ℝ))) ^ 4 * c = 1) (hτ₁2 : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)))
    (hMv_nn : ∀ r, 0 ≤ Mv_k r) (hMth_nn : ∀ r, 0 ≤ Mth_k r) (hMtail_nn : ∀ r, 0 ≤ Mth_tail r)
    (hCva_nn : ∀ r, 0 ≤ Cva r) (hCtha_nn : ∀ r, 0 ≤ Ctha r) (hCt_nn : ∀ r, 0 ≤ C_tail r) (hCLa : 0 ≤ CLa)
    (hv_bd : ∀ r t, |iteratedDeriv r (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ)))) t| ≤ Mv_k r * (c ^ (-(1 / 4 : ℝ))) ^ (-(r : ℤ)))
    (hth_bd : ∀ r t, |iteratedDeriv r (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) t| ≤ Mth_k r * (c ^ (-(1 / 4 : ℝ))) ^ (-(r : ℤ)))
    (hth_tl : ∀ r t, 12 * c ^ (-(1 / 4 : ℝ)) ≤ |t| →
      |iteratedDeriv r (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) t| ≤
        Mth_tail r * c ^ (-(1 / 4 : ℝ)) * |t| ^ (-(1 + (r : ℤ))))
    (hva_d : ∀ r t, |iteratedDeriv r (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))) t| ≤ Cva r * (c ^ (-(1 / 4 : ℝ))) ^ ((2 : ℤ) - r))
    (htha_in : ∀ r t, |t| ≤ 12 * c ^ (-(1 / 4 : ℝ)) →
      |iteratedDeriv r (fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ))))) t| ≤ Ctha r * (c ^ (-(1 / 4 : ℝ))) ^ ((2 : ℤ) - r))
    (htha_tl : ∀ r t, 12 * c ^ (-(1 / 4 : ℝ)) ≤ |t| →
      |iteratedDeriv r (fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ))))) t| ≤
        C_tail r * CLa * (c ^ (-(1 / 4 : ℝ))) ^ 3 * |t| ^ (-(1 + (r : ℤ))) * Real.exp (-(π / 2) * |t|))
    (hva_sp : ∀ t, 10 * c ^ (-(1 / 4 : ℝ)) ≤ |t| → vAlpha 1 (c ^ (-(1 / 4 : ℝ))) t = 0)
    (hsb0 : Function.support (v0Base StripKernelChoice.star (c ^ (-(1 / 4 : ℝ)))) ⊆ Ioo (-10 * c ^ (-(1 / 4 : ℝ))) (10 * c ^ (-(1 / 4 : ℝ))))
    (hsm0 : Function.support (v0Marg (c ^ (-(1 / 4 : ℝ)))) ⊆ Ioo (-10 * c ^ (-(1 / 4 : ℝ))) (10 * c ^ (-(1 / 4 : ℝ))))
    (hsb1 : Function.support (v1Base StripKernelChoice.star c (c ^ (-(1 / 4 : ℝ)))) ⊆ Ioo (-10 * c ^ (-(1 / 4 : ℝ))) (10 * c ^ (-(1 / 4 : ℝ))))
    (hsm1 : Function.support (v1Marg c (c ^ (-(1 / 4 : ℝ)))) ⊆ Ioo (-10 * c ^ (-(1 / 4 : ℝ))) (10 * c ^ (-(1 / 4 : ℝ)))) :
    ∀ τ : ℝ, 0 < τ →
      |vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) τ| +
          |fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ)))) τ| ≤ Mv_k 0 + Mth_k 0 ∧
      |vAlpha 1 (c ^ (-(1 / 4 : ℝ))) τ| + |fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))) τ| ≤
        (Cva 0 + Ctha 0) + (Cva 0 + C_tail 0 * CLa * (12 : ℝ) ^ (-1 : ℤ)) ∧
      (∀ k ≤ n,
        |iteratedDeriv k (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ)))) τ| ≤ Mv_k k * 12 ^ k * edgeW τ ^ (-(k : ℤ)) ∧
        |iteratedDeriv k (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) τ| ≤
          max (Mth_k k * 12 ^ k) (Mth_tail k / 12) * edgeW τ ^ (-(k : ℤ)) ∧
        |iteratedDeriv k (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))) τ| + |iteratedDeriv k (fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ))))) τ| ≤
          max ((Cva k + Ctha k) * 12 ^ k) (Cva k + C_tail k * CLa * (12 : ℝ) ^ (-1 : ℤ)) * edgeW τ ^ (-(k : ℤ))) ∧
      (∀ k, 1 ≤ k → k ≤ n + 1 →
        c⁻¹ * |iteratedDeriv k (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) τ| ≤
          max (Mth_k k * (12 : ℝ) ^ (k - 1)) (Mth_tail k / 144) * c ^ (-(1 / 4 : ℝ)) * c ^ (-(1 / 2 : ℝ)) *
            edgeW τ ^ (-((k - 1 : ℕ) : ℤ))) :=
  vTotal_pointwise_subK .star hc0 hτ₁ hτ₁_le1 hcτ hτ₁2 hMv_nn hMth_nn hMtail_nn hCva_nn hCtha_nn hCt_nn hCLa hv_bd hth_bd hth_tl hva_d htha_in htha_tl hva_sp hsb0 hsm0 hsb1 hsm1

/-- All-`τ > 0` version of `vTotal_thetaD_edge_bounds` (the pointwise bounds hold for every `τ > 0`). -/
lemma vTotal_thetaD_edge_bounds_pos (n : ℕ) :
    ∃ (B_v B_α : ℝ) (C_v C_th C_th_c C_α : ℕ → ℝ),
      0 ≤ B_v ∧ 0 ≤ B_α ∧ (∀ k, 0 ≤ C_v k) ∧ (∀ k, 0 ≤ C_th k) ∧ (∀ k, 0 ≤ C_th_c k) ∧ (∀ k, 0 ≤ C_α k) ∧
      ∀ {K4 c α : ℝ}, 1 ≤ K4 → 1 ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        let τ₁ := c ^ (-(1 / 4 : ℝ))
        let v := vTotal StripKernelChoice.star K4 c α τ₁
        ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ (fctThetaD v) ∧
        ContDiff ℝ ∞ (vAlpha 1 τ₁) ∧ ContDiff ℝ ∞ (fctThetaD (vAlpha 1 τ₁)) ∧
        (∀ τ : ℝ, 0 < τ →
          |v τ| + |fctThetaD v τ| ≤ B_v ∧
          |vAlpha 1 τ₁ τ| + |fctThetaD (vAlpha 1 τ₁) τ| ≤ B_α ∧
          (∀ k ≤ n,
            |iteratedDeriv k v τ| ≤ C_v k * edgeW τ ^ (-(k : ℤ)) ∧
            |iteratedDeriv k (fctThetaD v) τ| ≤ C_th k * edgeW τ ^ (-(k : ℤ)) ∧
            |iteratedDeriv k (vAlpha 1 τ₁) τ| + |iteratedDeriv k (fctThetaD (vAlpha 1 τ₁)) τ| ≤
              C_α k * edgeW τ ^ (-(k : ℤ))) ∧
          (∀ k, 1 ≤ k → k ≤ n + 1 →
            c⁻¹ * |iteratedDeriv k (fctThetaD v) τ| ≤
              C_th_c k * τ₁ * c ^ (-(1 / 2 : ℝ)) * edgeW τ ^ (-((k - 1 : ℕ) : ℤ)))) :=
  vTotal_thetaD_edge_bounds_posK .star n

lemma vTotal_thetaD_edge_bounds (n : ℕ) :
    ∃ (B_v B_α : ℝ) (C_v C_th C_th_c C_α : ℕ → ℝ),
      0 ≤ B_v ∧ 0 ≤ B_α ∧ (∀ k, 0 ≤ C_v k) ∧ (∀ k, 0 ≤ C_th k) ∧ (∀ k, 0 ≤ C_th_c k) ∧ (∀ k, 0 ≤ C_α k) ∧
      ∀ {K4 c α : ℝ}, 1 ≤ K4 → 1 ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        let τ₁ := c ^ (-(1 / 4 : ℝ))
        let v := vTotal StripKernelChoice.star K4 c α τ₁
        ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ (fctThetaD v) ∧
        ContDiff ℝ ∞ (vAlpha 1 τ₁) ∧ ContDiff ℝ ∞ (fctThetaD (vAlpha 1 τ₁)) ∧
        (∀ τ : ℝ, 1.85 * τ₁ < τ →
          |v τ| + |fctThetaD v τ| ≤ B_v ∧
          |vAlpha 1 τ₁ τ| + |fctThetaD (vAlpha 1 τ₁) τ| ≤ B_α ∧
          (∀ k ≤ n,
            |iteratedDeriv k v τ| ≤ C_v k * edgeW τ ^ (-(k : ℤ)) ∧
            |iteratedDeriv k (fctThetaD v) τ| ≤ C_th k * edgeW τ ^ (-(k : ℤ)) ∧
            |iteratedDeriv k (vAlpha 1 τ₁) τ| + |iteratedDeriv k (fctThetaD (vAlpha 1 τ₁)) τ| ≤
              C_α k * edgeW τ ^ (-(k : ℤ))) ∧
          (∀ k, 1 ≤ k → k ≤ n + 1 →
            c⁻¹ * |iteratedDeriv k (fctThetaD v) τ| ≤
              C_th_c k * τ₁ * c ^ (-(1 / 2 : ℝ)) * edgeW τ ^ (-((k - 1 : ℕ) : ℤ)))) :=
  vTotal_thetaD_edge_boundsK .star n


/-- info: 'FormalResearch.SignUncertainty.binetImag_edge_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binetImag_edge_bounds
/-- info: 'FormalResearch.SignUncertainty.vTotal_thetaD_edge_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vTotal_thetaD_edge_bounds

end FormalResearch.SignUncertainty

