/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidLower
public import FormalResearch.SignUncertainty.FctWarpAsympWin
public import FormalResearch.SignUncertainty.FctWarpRightTailLarge

/-!
# Middle-band lower bound for `ctWwarp` (`fct:warp-mid`, `fct:warp-asymp` (2))

`fct_warp_mid_bound`: on `S_w c^{-2/3} ≤ L ≤ 3δ_L` and for `K₄ ≥ K₄^{(0)}`,
`h_warp(L) ≥ (1/3)(k/c_s) winAiryQuot(û_L) + c^{-1} I_fl(L)(c_m K₄ L² - C_mid (c^{-1}L^{1/2} + c^{-2/3}L + c^{-2}L^{-1}))`.
Inputs: the exact zero-pair IBP, the middle-band splitting of `warpSqDensity`, the lower bound `mid_S_total_lower`
of the cut-off amplitude transform, and the right and left tail bounds.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSymA
open FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- `Re 𝒮_û[1] = 2π^{3/2} Ai(û)²`. -/
lemma fctS_one_re (û : ℝ) : (fctS û (fun _ => (1 : ℂ))).re = 2 * π ^ (3 / 2 : ℝ) * airyAi û ^ 2 := by
  rw [fctS_one_eq]; unfold fctG0; simp; left; norm_cast


/-- **Kind-indexed middle-band lower bound for `ctWwarpK`** (`fct:warp-mid`, `fct:warp-asymp` (2)):
on `S_w c^{-2/3} ≤ L ≤ 3 δ_L` and for `K₄ ≥ K₄^{(0)}`,
`h_warp(L) ≥ (1/3)(k/c_s) winAiryQuot(û_L) + c⁻¹ I_fl(L)(c_m K₄ L² - C_mid (c⁻¹ L^{1/2} + c^{-2/3} L + c⁻² L⁻¹))`
for any kernel `kind` with `[KernelBandFacts kind]`. -/
theorem fct_warp_mid_boundK (kind : StripKernelChoice) [KernelBandFacts kind] :
    ∃ K4z : ℝ, 1 ≤ K4z ∧ ∀ {K4 : ℝ}, K4z ≤ K4 → ∀ (h : FctWarpSolveStmtK kind K4),
      ∃ Sw cm Cmid c₀ : ℝ, 900 ≤ Sw ∧ 0 < cm ∧ 0 ≤ Cmid ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ},
        kindEps kind ε → c₀ ≤ c → Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * physDelta c →
        MidBandGeomK kind h ε c L Sw ∧
        (1 / 3 : ℝ) * (ceK / ceCs) * winAiryQuot (winUhatK kind K4 ε c (fctWarpAlphaK kind h ε c) L) +
          c⁻¹ * uctIfl L * (cm * K4 * L ^ 2 - Cmid * (c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ) +
            c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹)) ≤
          normDensity (ctWwarpK kind (fctPhiHatK kind h) (fctDcompK kind K4 (fctWarpAlphaK kind h)) ε c) c (fctXi1 L) := by
  obtain ⟨K4z, cg, hK4z1, hcg0, hSL⟩ := mid_S_total_lowerK kind
  refine ⟨K4z, hK4z1, fun {K4} hK4z h => ?_⟩
  have hK41 : 1 ≤ K4 := hK4z1.trans hK4z
  obtain ⟨C_rt, Sw_rt, c_rt, hCrt0, hSwrt1, _, hrt⟩ := warpRightTailDensity_large_boundK kind hK41 h
  obtain ⟨C_lt, c_lt, hClt0, _, hlt⟩ := warpLeftTailDensity_mid_boundK kind hK41 h
  obtain ⟨c_ns, _, hns⟩ := normDensity_ctWwarp_splitK kind hK41 h
  obtain ⟨c_ibp, _, hibp⟩ := warpMainNoRightDensity_exact_ibpK kind hK41 h
  obtain ⟨c_Nc, _, hNc⟩ := fctNcK_facts kind hK41 h
  set Sw : ℝ := max 900 Sw_rt with hSwdef
  have hSw900 : 900 ≤ Sw := le_max_left _ _
  have hSwrt : Sw_rt ≤ Sw := le_max_right _ _
  obtain ⟨c_fl_lo, c_fl_hi, C_out, c_sp, hflo0, hflle, hCout0, _, hsplit⟩ :=
    mid_warpSqDensity_splitK kind hK41 h hSw900
  obtain ⟨Cm, c_S, hCm0, _, hS⟩ := (hSL hK4z h hSw900 : _)
  have hαfl := uctAlphaFl_pos
  set Kerr : ℝ := 4 * |uctCAi| * C_out + C_rt + 2.468 * C_lt with hKerr
  have hKerr0 : 0 ≤ Kerr := by positivity
  set Cmid : ℝ := c_fl_hi * Cm + Kerr / uctAlphaFl with hCmid
  have hCmid0 : 0 ≤ Cmid := by
    have : 0 ≤ c_fl_hi := hflo0.le.trans hflle
    positivity
  refine ⟨Sw, c_fl_lo * cg, Cmid, max 15000 (max c_rt (max c_lt (max c_ns (max c_ibp (max c_Nc
    (max c_sp c_S)))))), hSw900, by positivity, hCmid0, le_max_left _ _, ?_⟩
  intro ε c L hε hc hL_lo hL_hi
  simp only [max_le_iff] at hc
  obtain ⟨hc15, hcrt, hclt, hcns, hcibp, hcNc, hcsp, hcS⟩ := hc
  obtain ⟨hgeom, hsq_eq, hout, hk_lo, hk_hi, hfl_lo, hfl_hi, hpref⟩ := hsplit hε hcsp hL_lo hL_hi
  refine ⟨hgeom, ?_⟩
  obtain ⟨_, hSlow⟩ := hS hε hcS hL_lo hL_hi
  have hc0 : 0 < c := hgeom.hc0
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hL_pos : 0 < L := lt_of_lt_of_le hgeom.hL1_pos hgeom.hL1_le
  have hL_ξ : Real.log (π ^ 2 * fctXi1 L) = L := by
    unfold fctXi1
    rw [show π ^ 2 * (Real.exp L / π ^ 2) = Real.exp L by field_simp [Real.pi_pos.ne'], Real.log_exp]
  have hξ_pos : 0 < fctXi1 L := by unfold fctXi1; positivity
  have h_ns := hns ε c (fctXi1 L) hε hcns hξ_pos
  have h_ibp := (hibp ε c (fctXi1 L) hε hcibp hξ_pos (by rw [hL_ξ]; exact hgeom.hL1_lt.ne')).2
  have hNc_b := hNc ε c hε hcNc
  have hL1_lt := hgeom.hL1_lt
  set L1 := fctWarpL1K kind h ε c with hL1def
  set α := fctWarpAlphaK kind h ε c with hαdef
  have hL10 : 0 < L - L1 := sub_pos.mpr hL1_lt
  set û := winUhatK kind K4 ε c α L with hûdef
  set v : ℝ := -û with hvdef
  have hv100 : 100 ≤ v := hgeom.hv_lo
  have hv_pos : 0 < v := by linarith only [hv100]
  have ha1 := airyZero_one
  have ha1_abs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith only [ha1.2])
  have hva : 0 < v - |airyZero 1| := by rw [ha1_abs]; linarith only [hv100, ha1.1, ha1.2]
  -- bounds on Pfac
  set Pf : ℝ := fctNinvK kind h ε c * (|uctCAi| * c ^ (-(5 / 6 : ℝ)) / (L - L1)) with hPf
  have hNc_pos : 0 < fctNcK kind h ε c := by linarith only [hNc_b.2.1]
  have hrc_pos : 0 < fctRightConstK kind c := by
    have hrc := (fctRightConstK_facts kind hc1).1
    linarith only [hrc]
  have hNinv_pos : 0 < fctNinvK kind h ε c := div_pos hrc_pos hNc_pos
  have hPf0 : 0 ≤ Pf := by positivity
  set P0 := winP0K kind K4 ε c L α with hP0def
  set κ : ℝ := fctNinvK kind h ε c * |uctCAi| * c ^ (-(5 / 6 : ℝ)) * P0 / (L - L1) with hκdef
  have hκPf : κ = Pf * P0 := by simp only [κ, Pf]; ring
  have hκ_pos : 0 < κ := by
    have hv' : (0 : ℝ) < (2 / 3 : ℝ) * (ceK / ceCs) / (v - |airyZero 1|) := by
      have := ceK_pos; have := ceCs_pos; positivity
    linarith only [hk_lo, hv']
  have hP0_pos : 0 < P0 := by
    by_contra hneg
    have : Pf * P0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hPf0 (not_lt.mp hneg)
    linarith only [hκPf, hκ_pos, this]
  -- `warpSqDensityK = pref0 * Re S + out`
  set pref0 : ℝ := (c ^ (1 / 3 : ℝ) / π) / warpN0 c * warpNuK kind K4 ε c L α with hpref0
  have hP0_eq : P0 = pref0 * (2 * π ^ (3 / 2 : ℝ)) := by simp only [P0, pref0, winP0K]
  have hpref0_pos : 0 < pref0 := by
    have h2 : 0 < 2 * π ^ (3 / 2 : ℝ) := by positivity
    by_contra hneg
    have : pref0 * (2 * π ^ (3 / 2 : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) h2.le
    linarith only [hP0_eq, hP0_pos, this]
  set Sχ := fctS û (extUc c (fun u =>
    ((fctInnerChi outerChiIn c (concreteInnerVK kind K4 ε c L α) u : ℝ) : ℂ) * winMuMixK kind K4 ε c L1 L α u)) with hSχ
  have hsq_form : warpSqDensityK kind K4 ε c L1 α (fctXi1 L) = pref0 * Sχ.re + warpSqOutK kind K4 ε c L1 α L := by
    rw [hsq_eq, show -v = û from neg_neg û]
    have hone := fctS_one_re û
    have hRS : winRSqInK kind K4 ε c L1 α L = pref0 * (Sχ.re - 2 * π ^ (3 / 2 : ℝ) * airyAi û ^ 2) := by
      have hdef : winRSqInK kind K4 ε c L1 α L = pref0 * (Sχ - fctS û (fun _ => (1 : ℂ))).re := rfl
      rw [hdef, Complex.sub_re, hone]
    rw [hRS, hP0_eq]
    ring
  -- lower bound for `Re S`
  set X : ℝ := cg * K4 * L ^ 2 - Cm * (c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ) +
    c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹) with hX
  have hSlow' : 2 * π ^ (3 / 2 : ℝ) * (1 / 2 * airyAi û ^ 2 + v ^ (-(1 / 2 : ℝ)) * X) ≤ Sχ.re := hSlow
  have hmain : warpMainNoRightDensityK kind h ε c (fctXi1 L) =
      Pf * (pref0 * Sχ.re + warpSqOutK kind K4 ε c L1 α L) := by
    rw [h_ibp, hL_ξ, hsq_form]
  have hκ_eq2 : Pf * pref0 * (2 * π ^ (3 / 2 : ℝ)) = κ := by rw [hκPf, hP0_eq]; ring
  have hlow1 : κ * (1 / 2 * airyAi û ^ 2 + v ^ (-(1 / 2 : ℝ)) * X) ≤ Pf * (pref0 * Sχ.re) := by
    have h1 := mul_le_mul_of_nonneg_left hSlow' (mul_nonneg hPf0 hpref0_pos.le)
    calc κ * (1 / 2 * airyAi û ^ 2 + v ^ (-(1 / 2 : ℝ)) * X)
        = Pf * pref0 * (2 * π ^ (3 / 2 : ℝ) * (1 / 2 * airyAi û ^ 2 + v ^ (-(1 / 2 : ℝ)) * X)) := by
          rw [← hκ_eq2]; ring
      _ ≤ Pf * pref0 * Sχ.re := h1
      _ = Pf * (pref0 * Sχ.re) := by ring
  -- (a) the Airy part
  have hq : winAiryQuot û = airyAi û ^ 2 / (v - |airyZero 1|) := by
    have hne : û ≠ airyZero 1 := by
      intro he; linarith only [hvdef, hv100, ha1.1, he]
    rw [winAiryQuot_eq_div hne, ha1_abs]
    congr 1; linarith only [hvdef]
  have ha_part : (1 / 3 : ℝ) * (ceK / ceCs) * winAiryQuot û ≤ κ * (1 / 2 * airyAi û ^ 2) := by
    rw [hq]
    have h1 : (2 / 3 : ℝ) * (ceK / ceCs) / (v - |airyZero 1|) * (1 / 2 * airyAi û ^ 2) ≤
        κ * (1 / 2 * airyAi û ^ 2) := mul_le_mul_of_nonneg_right hk_lo (by positivity)
    calc (1 / 3 : ℝ) * (ceK / ceCs) * (airyAi û ^ 2 / (v - |airyZero 1|))
        = (2 / 3 : ℝ) * (ceK / ceCs) / (v - |airyZero 1|) * (1 / 2 * airyAi û ^ 2) := by
          field_simp
      _ ≤ _ := h1
  -- (b) the correction part
  set Ifl : ℝ := uctIfl L with hIfl
  have hIfl_pos : 0 < Ifl := by simp only [Ifl, uctIfl]; positivity
  set T : ℝ := c⁻¹ * Ifl with hT
  have hT_pos : 0 < T := by positivity
  set E : ℝ := c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ) + c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹ with hE
  have hE1 : 0 ≤ c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ) := by positivity
  have hE2 : 0 ≤ c ^ (-(2 / 3 : ℝ)) * L := by positivity
  have hE3 : 0 ≤ c ^ (-2 : ℝ) * L⁻¹ := by positivity
  have hE0 : 0 ≤ E := by linarith only [hE1, hE2, hE3]
  have hcinv : c ^ (-1 : ℝ) = c⁻¹ := Real.rpow_neg_one c
  have hfl_lo' : c_fl_lo * T ≤ κ * v ^ (-(1 / 2 : ℝ)) := by simpa [T, Ifl] using hfl_lo
  have hfl_hi' : κ * v ^ (-(1 / 2 : ℝ)) ≤ c_fl_hi * T := by simpa [T, Ifl] using hfl_hi
  have hcor : T * (c_fl_lo * cg * K4 * L ^ 2 - c_fl_hi * Cm * E) ≤ κ * v ^ (-(1 / 2 : ℝ)) * X := by
    have hK4n : 0 ≤ K4 := by linarith only [hK41]
    have hA : c_fl_lo * T * (cg * K4 * L ^ 2) ≤ κ * v ^ (-(1 / 2 : ℝ)) * (cg * K4 * L ^ 2) :=
      mul_le_mul_of_nonneg_right hfl_lo' (by positivity)
    have hB : κ * v ^ (-(1 / 2 : ℝ)) * (Cm * E) ≤ c_fl_hi * T * (Cm * E) :=
      mul_le_mul_of_nonneg_right hfl_hi' (by positivity)
    have hXeq : κ * v ^ (-(1 / 2 : ℝ)) * X =
        κ * v ^ (-(1 / 2 : ℝ)) * (cg * K4 * L ^ 2) - κ * v ^ (-(1 / 2 : ℝ)) * (Cm * E) := by
      simp only [X, E]; ring
    rw [hXeq]
    nlinarith only [hA, hB]
  -- (c) errors
  have hc2 : c ^ (-(85 / 24 : ℝ)) * c ^ (-(5 / 6 : ℝ)) ≤ c ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hc0]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hPf_le : Pf ≤ 4 * |uctCAi| * c ^ (-(5 / 6 : ℝ)) * L⁻¹ := by
    have : fctNinvK kind h ε c * |uctCAi| * c ^ (-(5 / 6 : ℝ)) / (L - L1) = Pf := by
      simp only [Pf]; ring
    rw [← this]; exact hpref
  have hout_term : |Pf * warpSqOutK kind K4 ε c L1 α L| ≤ 4 * |uctCAi| * C_out * (c ^ (-2 : ℝ) * L⁻¹) := by
    rw [abs_mul, abs_of_nonneg hPf0]
    calc Pf * |warpSqOutK kind K4 ε c L1 α L| ≤ (4 * |uctCAi| * c ^ (-(5 / 6 : ℝ)) * L⁻¹) *
          (C_out * c ^ (-(85 / 24 : ℝ))) := mul_le_mul hPf_le hout (abs_nonneg _) (by positivity)
      _ = 4 * |uctCAi| * C_out * ((c ^ (-(85 / 24 : ℝ)) * c ^ (-(5 / 6 : ℝ))) * L⁻¹) := by ring
      _ ≤ 4 * |uctCAi| * C_out * (c ^ (-2 : ℝ) * L⁻¹) := by gcongr
  have hL_ub : L ≤ 2.468 * c ^ (-(1 / 2 : ℝ)) := hgeom.hL_ub
  have hL_le1 : L ≤ 1 := by
    have h3 : (3 : ℝ) ≤ c ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; apply Real.le_sqrt_of_sq_le; nlinarith only [hc15]
    have h4 : c ^ (-(1 / 2 : ℝ)) ≤ 1 / 3 := by
      rw [Real.rpow_neg hc0.le]
      calc (c ^ (1 / 2 : ℝ))⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h3
        _ = 1 / 3 := by norm_num
    linarith only [hL_ub, h4]
  have hrt_L := (hrt hε hcrt hξ_pos (by rw [hL_ξ]; exact hL_lo.trans' (by gcongr))).1 (by rw [hL_ξ]; exact hL_le1)
  rw [hL_ξ] at hrt_L
  have hlt_L := hlt ε c (fctXi1 L) hε hclt hξ_pos (by rw [hL_ξ]; exact hL_hi)
  have hlt_L' : |warpLeftTailDensityK kind h ε c (fctXi1 L)| ≤ 2.468 * C_lt * (c ^ (-2 : ℝ) * L⁻¹) := by
    refine hlt_L.trans ?_
    have h1 : c ^ (-(15 / 8 : ℝ)) = c ^ (-2 : ℝ) * c ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have h2 : c ^ (1 / 8 : ℝ) ≤ c ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have h3 : c ^ (1 / 2 : ℝ) ≤ 2.468 * L⁻¹ := by
      have hcc : c ^ (1 / 2 : ℝ) * c ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hc0]; simp
      have : c ^ (1 / 2 : ℝ) * L ≤ c ^ (1 / 2 : ℝ) * (2.468 * c ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hL_ub (by positivity)
      have h4 : c ^ (1 / 2 : ℝ) * L ≤ 2.468 := by
        calc c ^ (1 / 2 : ℝ) * L ≤ c ^ (1 / 2 : ℝ) * (2.468 * c ^ (-(1 / 2 : ℝ))) := this
          _ = 2.468 * (c ^ (1 / 2 : ℝ) * c ^ (-(1 / 2 : ℝ))) := by ring
          _ = 2.468 := by rw [hcc]; ring
      calc c ^ (1 / 2 : ℝ) = (c ^ (1 / 2 : ℝ) * L) * L⁻¹ := by field_simp
        _ ≤ 2.468 * L⁻¹ := by gcongr
    calc C_lt * c ^ (-(15 / 8 : ℝ)) = C_lt * (c ^ (-2 : ℝ) * c ^ (1 / 8 : ℝ)) := by rw [h1]
      _ ≤ C_lt * (c ^ (-2 : ℝ) * (2.468 * L⁻¹)) := by gcongr; exact h2.trans h3
      _ = 2.468 * C_lt * (c ^ (-2 : ℝ) * L⁻¹) := by ring
  -- conversion `c^{-2} L^{-1} = α_fl⁻¹ T c^{-1} L^{1/2}`
  have hconv : c ^ (-2 : ℝ) * L⁻¹ = uctAlphaFl⁻¹ * (T * (c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ))) := by
    have e1 : c⁻¹ * c ^ (-1 : ℝ) = c ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    have e2 : L ^ (-(3 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) = L⁻¹ := by
      rw [← Real.rpow_add hL_pos, show -(3 / 2 : ℝ) + 1 / 2 = -1 by norm_num, Real.rpow_neg_one]
    simp only [T, Ifl, uctIfl]
    rw [← e1, ← e2]
    field_simp
  have herr_tot : |Pf * warpSqOutK kind K4 ε c L1 α L| + |warpRightTailDensityK kind h ε c (fctXi1 L)| +
      |warpLeftTailDensityK kind h ε c (fctXi1 L)| ≤ Kerr * (c ^ (-2 : ℝ) * L⁻¹) := by
    have hrt' : |warpRightTailDensityK kind h ε c (fctXi1 L)| ≤ C_rt * (c ^ (-2 : ℝ) * L⁻¹) := by
      calc _ ≤ C_rt * c ^ (-2 : ℝ) * L⁻¹ := hrt_L
        _ = _ := by ring
    calc _ ≤ 4 * |uctCAi| * C_out * (c ^ (-2 : ℝ) * L⁻¹) + C_rt * (c ^ (-2 : ℝ) * L⁻¹) +
          2.468 * C_lt * (c ^ (-2 : ℝ) * L⁻¹) := by linarith only [hout_term, hrt', hlt_L']
      _ = Kerr * (c ^ (-2 : ℝ) * L⁻¹) := by simp only [Kerr]; ring
  have herr_E : Kerr * (c ^ (-2 : ℝ) * L⁻¹) ≤ T * (Kerr / uctAlphaFl * E) := by
    rw [hconv]
    have h1 : c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ) ≤ E := by linarith only [hE2, hE3]
    calc Kerr * (uctAlphaFl⁻¹ * (T * (c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ))))
        = T * (Kerr / uctAlphaFl * (c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ))) := by ring
      _ ≤ T * (Kerr / uctAlphaFl * E) := by gcongr
  -- assembly
  rw [h_ns.1, h_ns.2, hmain]
  have hexp : T * (c_fl_lo * cg * K4 * L ^ 2 - Cmid * E) =
      T * (c_fl_lo * cg * K4 * L ^ 2 - c_fl_hi * Cm * E) - T * (Kerr / uctAlphaFl * E) := by
    simp only [Cmid]; ring
  have hsplit2 : κ * (1 / 2 * airyAi û ^ 2 + v ^ (-(1 / 2 : ℝ)) * X) =
      κ * (1 / 2 * airyAi û ^ 2) + κ * v ^ (-(1 / 2 : ℝ)) * X := by ring
  have hdist : Pf * (pref0 * Sχ.re + warpSqOutK kind K4 ε c L1 α L) =
      Pf * (pref0 * Sχ.re) + Pf * warpSqOutK kind K4 ε c L1 α L := by ring
  have h1 := (abs_le.mp (show |Pf * warpSqOutK kind K4 ε c L1 α L| ≤ _ from le_refl _)).1
  have h2 := (abs_le.mp (show |warpRightTailDensityK kind h ε c (fctXi1 L)| ≤ _ from le_refl _)).1
  have h3 := (abs_le.mp (show |warpLeftTailDensityK kind h ε c (fctXi1 L)| ≤ _ from le_refl _)).1
  rw [hdist, hexp]
  linarith only [ha_part, hcor, hlow1, hsplit2, herr_tot, herr_E, h1, h2, h3]

/-- **Middle-band lower bound for `ctWwarp`** (`fct:warp-mid`). -/
theorem fct_warp_mid_bound :
    ∃ K4z : ℝ, 1 ≤ K4z ∧ ∀ {K4 : ℝ}, K4z ≤ K4 → ∀ (h : FctWarpSolveStmt K4),
      ∃ Sw cm Cmid c₀ : ℝ, 900 ≤ Sw ∧ 0 < cm ∧ 0 ≤ Cmid ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ},
        (ε = 1 ∨ ε = -1) → c₀ ≤ c → Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * physDelta c →
        MidBandGeom h ε c L Sw ∧
        (1 / 3 : ℝ) * (ceK / ceCs) * winAiryQuot (winUhat K4 ε c (fctWarpAlpha h ε c) L) +
          c⁻¹ * uctIfl L * (cm * K4 * L ^ 2 - Cmid * (c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ) +
            c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹)) ≤
          normDensity (ctWwarp (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h)) ε c) c (fctXi1 L) :=
  fct_warp_mid_boundK .star

/-- info: 'FormalResearch.SignUncertainty.fct_warp_mid_boundK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fct_warp_mid_boundK

/-- info: 'FormalResearch.SignUncertainty.fct_warp_mid_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fct_warp_mid_bound

end FormalResearch.SignUncertainty
