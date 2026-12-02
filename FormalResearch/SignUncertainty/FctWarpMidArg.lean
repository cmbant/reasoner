/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpAsympWinAux
public import FormalResearch.SignUncertainty.FctWarpMidSaddle

/-!
# Middle band: comparison of the unwarped `g₁` argument with `û_L` (`fct:physical-positive` (ii))

`mid_arg_g1_sub_uhat`: on the middle band `S_w c^{-2/3} ≤ L ≤ 3δ_L` the unwarped argument of `(fct:hg1-mid)`
differs from `û_L = winUhat` by `O(c^{1/6} L)`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- Kind-indexed middle-band comparison of the unwarped `g₁` argument with `û_L = winUhatK`. -/
theorem mid_arg_g1_sub_uhatK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK kind K4) (Sw : ℝ) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ},
      kindEps kind ε → c₀ ≤ c → MidBandGeomK kind h ε c L Sw → 1 ≤ Sw →
      |-(ceBeta1 * hbS c (fctXi1 L)) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c -
        winUhatK kind K4 ε c (fctWarpAlphaK kind h ε c) L| ≤ C * c ^ (1 / 6 : ℝ) * L := by
  obtain ⟨K_L, C_lin, c_lin, hKL0, hClin0, _, hlin⟩ := win_arg_linK kind h
  obtain ⟨C_u, c_u, hCu0, _, hu_err⟩ := win_zero_a1_errK kind hK4 h
  let C_s : ℝ := pbcVK kind * pbC0K kind * (2 : ℝ) ^ (-(2 / 3 : ℝ))
  have hCs0 : 0 ≤ C_s := by have := pbcV_nonnegK kind; have := pbC0_nonnegK kind; positivity
  refine ⟨C_lin + C_u + C_s, max 15000 (max c_lin c_u), by positivity, le_max_left _ _,
    fun {ε c L} hε hc hgeom hSw => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc15, hclin, hcu⟩ := hc
  have hc0 : 0 < c := hgeom.hc0
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hL1_lt := hgeom.hL1_lt
  set L1 := fctWarpL1K kind h ε c with hL1def
  set α := fctWarpAlphaK kind h ε c with hαdef
  have hL10 : 0 < L - L1 := sub_pos.mpr hL1_lt
  have hvalid : concreteBoxValidK kind K4 ε c := ⟨hK4, hε, hc0, hgeom.hτD_lim, hgeom.hK4τ⟩
  obtain ⟨Vξ, hξ_b, _, hslope0⟩ := uhat_slope_coreK kind hvalid hL1_lt hgeom.hdom_all
  have hL1p : 0 < L1 := hgeom.hL1_pos
  have hslope : (winUhatK kind K4 ε c α L1 - winUhatK kind K4 ε c α L) / (L - L1) = fctKappa c * Vξ := hslope0
  obtain ⟨_, _, harg_lin⟩ := hlin hε hclin (L := L)
  have hu1 := (hu_err hε hcu).1
  -- slope difference
  have hdiff : |(winUhatK kind K4 ε c α L1 - winUhatK kind K4 ε c α L) - (c ^ (2 / 3 : ℝ) / ceCs) * (L - L1)| ≤
      C_s * c ^ (1 / 6 : ℝ) * (L - L1) := by
    rw [show winUhatK kind K4 ε c α L1 - winUhatK kind K4 ε c α L =
        ((winUhatK kind K4 ε c α L1 - winUhatK kind K4 ε c α L) / (L - L1)) * (L - L1) by field_simp [hL10.ne'],
      hslope, ← fctKappa_mul_warpTauStar hc0, ← sub_mul, ← mul_sub, abs_mul, abs_mul,
      abs_of_pos (by unfold fctKappa; positivity), abs_of_pos hL10]
    have hc23_12 : c ^ (2 / 3 : ℝ) * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    unfold fctKappa
    calc (2 ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * |Vξ - warpTauStar| * (L - L1)
        ≤ (2 ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * (pbcVK kind * pbC0K kind * c ^ (-(1 / 2 : ℝ))) * (L - L1) := by
          have := pbcV_nonnegK kind; have := pbC0_nonnegK kind; gcongr
      _ = C_s * (c ^ (2 / 3 : ℝ) * c ^ (-(1 / 2 : ℝ))) * (L - L1) := by dsimp [C_s]; ring
      _ = C_s * c ^ (1 / 6 : ℝ) * (L - L1) := by rw [hc23_12]
  -- comparison of the pieces with `c^{1/6} L`
  have hLpos : 0 < L := lt_of_lt_of_le hgeom.hL1_pos hgeom.hL1_le
  have hLge : c ^ (-(2 / 3 : ℝ)) ≤ L := by
    have h1 : 1 * c ^ (-(2 / 3 : ℝ)) ≤ Sw * c ^ (-(2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right hSw (Real.rpow_pos_of_pos hc0 _).le
    linarith only [h1, hgeom.hL_Sw]
  have hc12 : c ^ (-(1 / 2 : ℝ)) ≤ c ^ (1 / 6 : ℝ) * L := by
    have e : c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 6 : ℝ) * c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    rw [e]; exact mul_le_mul_of_nonneg_left hLge (Real.rpow_pos_of_pos hc0 _).le
  have hc43 : c ^ (-(4 / 3 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hL1L : L - L1 ≤ L := by linarith only [hL1p]
  have hc16_nn : 0 ≤ c ^ (1 / 6 : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
  have heq : -(ceBeta1 * hbS c (fctXi1 L)) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c -
      winUhatK kind K4 ε c α L =
      (-(ceBeta1 * hbS c (fctXi1 L)) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c -
        (airyZero 1 - (c ^ (2 / 3 : ℝ) / ceCs) * (L - L1))) +
      ((airyZero 1 - winUhatK kind K4 ε c α L1) +
        ((winUhatK kind K4 ε c α L1 - winUhatK kind K4 ε c α L) - (c ^ (2 / 3 : ℝ) / ceCs) * (L - L1))) := by ring
  rw [heq]
  have hu1' : |airyZero 1 - winUhatK kind K4 ε c α L1| ≤ C_u * c ^ (-(4 / 3 : ℝ)) := by
    rw [abs_sub_comm]; exact hu1
  calc _ ≤ |-(ceBeta1 * hbS c (fctXi1 L)) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c -
        (airyZero 1 - (c ^ (2 / 3 : ℝ) / ceCs) * (L - L1))| +
      (|airyZero 1 - winUhatK kind K4 ε c α L1| +
        |(winUhatK kind K4 ε c α L1 - winUhatK kind K4 ε c α L) - (c ^ (2 / 3 : ℝ) / ceCs) * (L - L1)|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ C_lin * c ^ (-(1 / 2 : ℝ)) + (C_u * c ^ (-(4 / 3 : ℝ)) + C_s * c ^ (1 / 6 : ℝ) * (L - L1)) :=
        add_le_add harg_lin (add_le_add hu1' hdiff)
    _ ≤ C_lin * (c ^ (1 / 6 : ℝ) * L) + (C_u * (c ^ (1 / 6 : ℝ) * L) + C_s * c ^ (1 / 6 : ℝ) * L) := by
        gcongr
        · exact hc43.trans hc12
    _ = (C_lin + C_u + C_s) * c ^ (1 / 6 : ℝ) * L := by ring

theorem mid_arg_g1_sub_uhat {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) (Sw : ℝ) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c → MidBandGeom h ε c L Sw → 1 ≤ Sw →
      |-(ceBeta1 * hbS c (fctXi1 L)) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c -
        winUhat K4 ε c (fctWarpAlpha h ε c) L| ≤ C * c ^ (1 / 6 : ℝ) * L :=
  mid_arg_g1_sub_uhatK .star hK4 h Sw

/-- info: 'FormalResearch.SignUncertainty.mid_arg_g1_sub_uhatK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_arg_g1_sub_uhatK

/-- info: 'FormalResearch.SignUncertainty.mid_arg_g1_sub_uhat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_arg_g1_sub_uhat

end FormalResearch.SignUncertainty
