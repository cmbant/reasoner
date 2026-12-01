/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacAmpFam
public import FormalResearch.SignUncertainty.FctWarpMacLeft
public import FormalResearch.SignUncertainty.FctWarpMacRight
public import FormalResearch.SignUncertainty.FctWarpMacSaddleB
public import FormalResearch.SignUncertainty.FctWarpMacSaddleC

/-!
# Macroscopic band `fct:warp-asymp` (3), regime A: the lower bound on `Re J_L`

`macCoreA`: for `3 δ_L ≤ L ≤ R̃(s_m)` (`s_m` a small absolute constant) there is a saddle `s ∈ [τ₁, s_m]`, `R̃(s) = L`, and
`Re J_L ≥ (π²/12) √(π/(c u)) (1 - 5π² c (c u)^{-3}/96) - M_saddle - C ((cu)^{-1/2}(c⁻¹ + (cu)^{-2}) + c^{-3/2})`,
`J_L = warpPhaseIntegral`, `u = L - θ₁^ε/c`, `M_saddle` the modulus bound of `saddle_piece_A`.
The proof splits `J_L = I_ρ + I_L + I_R` by the partition of unity `ρ + cutL + cutR = 1` and bounds the pieces by
`saddle_piece_A`, `macLeft`, `macRight`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- A bounded measurable multiplier preserves integrability. -/
lemma integrableOn_cut_mul {f : ℝ → ℂ} {g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : Continuous g)
    (hg1 : ∀ τ, |g τ| ≤ 1) : IntegrableOn (fun τ => ((g τ : ℝ) : ℂ) * f τ) (Ioi 0) := by
  refine hf.norm.mono' ((Complex.continuous_ofReal.comp hg).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun τ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |g τ| * ‖f τ‖ ≤ 1 * ‖f τ‖ := mul_le_mul_of_nonneg_right (hg1 τ) (norm_nonneg _)
    _ = ‖f τ‖ := one_mul _

/-- The decomposition of the phase integral along the partition of unity. -/
lemma phaseInt_split {f : ℝ → ℂ} {ρ ρL ρR : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hρ : Continuous ρ) (hρL : Continuous ρL) (hρR : Continuous ρR)
    (h1 : ∀ τ, |ρ τ| ≤ 1) (h2 : ∀ τ, |ρL τ| ≤ 1) (h3 : ∀ τ, |ρR τ| ≤ 1)
    (hsum : ∀ τ, ρ τ + ρL τ + ρR τ = 1) :
    ∫ τ in Ioi (0 : ℝ), f τ =
      (∫ τ in Ioi (0 : ℝ), ((ρ τ : ℝ) : ℂ) * f τ) + (∫ τ in Ioi (0 : ℝ), ((ρL τ : ℝ) : ℂ) * f τ) +
        ∫ τ in Ioi (0 : ℝ), ((ρR τ : ℝ) : ℂ) * f τ := by
  have i1 := integrableOn_cut_mul hf hρ h1
  have i2 := integrableOn_cut_mul hf hρL h2
  have i3 := integrableOn_cut_mul hf hρR h3
  have i12 : IntegrableOn (fun τ => ((ρ τ : ℝ) : ℂ) * f τ + ((ρL τ : ℝ) : ℂ) * f τ) (Ioi 0) := i1.add i2
  rw [← integral_add i1 i2, ← integral_add i12 i3]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  have : (((ρ τ : ℝ) : ℂ) + ((ρL τ : ℝ) : ℂ) + ((ρR τ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, hsum τ]; simp
  rw [← add_mul, ← add_mul, this, one_mul]

/-- The standard size facts for `c` large: `τ₁ ≤ D`, `K₄ τ₁² ≤ 1`, `|L₁| ≤ 3 c^{-1/2}`, `|α| ≤ 2 τ₁²`. -/
lemma mac_basic (kind : StripKernelChoice) (K4 : ℝ) (hK4 : 1 ≤ K4) (KL : ℝ) :
    ∃ c₀ : ℝ, 16 ≤ c₀ ∧ ∀ {c L1 α : ℝ}, c₀ ≤ c → |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) →
      |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose ∧
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 ∧ |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) ∧ |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
  have hτD0 : 0 < (fct_comp_D_part1 kind).choose :=
    (fct_comp_D_part1 kind).choose_spec.1
  have hK40 : 0 < K4 := by linarith only [hK4]
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := (fct_comp_D_part1 kind).choose)
    (by norm_num) hτD0
  obtain ⟨M2, -, hM2⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := 1 / K4) (by norm_num) (by positivity)
  obtain ⟨M3, -, hM3⟩ := FctSym.exists_rpow_neg_le (p := (1 / 6 : ℝ)) (η := 3 / (|KL| + 1)) (by norm_num) (by positivity)
  refine ⟨max 16 (max M1 (max M2 M3)), le_max_left _ _, fun {c L1 α} hc hL1 hα => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc16, hM1c, hM2c, hM3c⟩ := hc
  have hc0' : 0 < c := by linarith only [hc16]
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0' _
  have hτ₁2 : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0'.le]; norm_num
  refine ⟨hM1 c hM1c, ?_, ?_, by nlinarith only [hα, sq_nonneg τ₁]⟩
  · have := hM2 c hM2c
    rw [← hτ₁2] at this
    calc K4 * τ₁ ^ 2 ≤ K4 * (1 / K4) := mul_le_mul_of_nonneg_left this hK40.le
      _ = 1 := by field_simp
  · have h1 := hM3 c hM3c
    have e : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0']; norm_num
    have h2 : |KL| * c ^ (-(1 / 6 : ℝ)) ≤ 3 := by
      have : |KL| * c ^ (-(1 / 6 : ℝ)) ≤ |KL| * (3 / (|KL| + 1)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      refine this.trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [abs_nonneg KL]
    have h3 := hL1.trans (mul_le_mul_of_nonneg_right (le_abs_self KL) (Real.rpow_nonneg hc0'.le _))
    rw [e] at h3
    have hp : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0'.le _
    nlinarith only [h3, h2, hp, mul_nonneg hp (sub_nonneg.mpr h2)]

/-- Integrability of the phase-integral integrand on `(0, ∞)`. -/
lemma phaseInt_integrable (kind : StripKernelChoice) (amp : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ) (adm : ℝ → ℝ → ℝ → ℝ → Prop) (hamp : EdgeAmpFamily kind 0 adm amp) (K4 : ℝ) (hK4 : 1 ≤ K4) (KL : ℝ) :
    ∃ c₀ : ℝ, 16 ≤ c₀ ∧ ∀ {ε c L1 α L : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → adm K4 c L1 α → |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) →
      |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      IntegrableOn (fun τ : ℝ => Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        amp K4 c L1 α τ) (Ioi 0) := by
  obtain ⟨A, cA, hA0, hcA16, hAmp⟩ := hamp
  obtain ⟨cB, hcB16, hB⟩ := mac_basic kind K4 hK4 KL
  refine ⟨max cA cB, le_trans hcA16 (le_max_left _ _), fun {ε c L1 α L} hε hc hadm hL1 hα => ?_⟩
  have hcA : cA ≤ c := (le_max_left _ _).trans hc
  have hcB : cB ≤ c := (le_max_right _ _).trans hc
  have hc0' : 0 < c := by linarith only [hcA16, hcA]
  obtain ⟨hτD, hK4τ, hL1', hα2⟩ := hB hcB hL1 hα
  obtain ⟨hacd, habd⟩ := hAmp (K4 := K4) (c := c) (L1 := L1) (α := α) hadm hK4 hcA hτD hK4τ hL1' hα2
  have hΦcd := concretePhiTilde_contDiffOnK kind (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) hK4 hc0' hτD
  have hΦc : ContinuousOn (fun τ : ℝ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) (Ioi 0) :=
    hΦcd.continuousOn.add (continuous_const.mul continuous_id).continuousOn
  have hcont : ContinuousOn (fun τ : ℝ => Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        amp K4 c L1 α τ) (Ioi 0) := by
    refine ContinuousOn.mul ?_ (hacd.continuousOn)
    refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
    exact Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul hΦc).sub continuousOn_const)
  have hdom := integrableOn_cuspDom.const_mul A
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
  have hτ0 : 0 < τ := mem_Ioi.mp hτ
  rw [norm_mul, norm_exp_I_real, one_mul]
  have := habd 0 (le_refl 0) τ hτ0
  simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at this
  rw [← mul_assoc]; exact this

/-- `u = L - θ₁^ε/c > 0` for `L ≥ 3 δ_L`. -/
lemma mac_u_pos : ∃ c₀ : ℝ, 32 ^ 4 ≤ c₀ ∧ ∀ {ε c L : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → 3 / 4 * physDelta c ≤ L →
    0 < L - ctTheta1 ε / c := by
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  obtain ⟨M, -, hM⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := 1 / (10 * (|Kθ| + 1))) (by norm_num) (by positivity)
  refine ⟨max (32 ^ 4) M, le_max_left _ _, fun {ε c L} hε hc hL => ?_⟩
  have hc32 : (32 : ℝ) ^ 4 ≤ c := (le_max_left _ _).trans hc
  have hMc : M ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by nlinarith only [hc32]
  have hδ := physDelta_ge hc32
  have hq := hM c hMc
  have hcq : 0 < c ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have e : c⁻¹ = c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hc0, ← Real.rpow_neg_one]; norm_num
  have h1 : |ctTheta1 ε / c| ≤ c ^ (-(1 / 2 : ℝ)) / 10 := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hc0), e]
    have hK' : |ctTheta1 ε| ≤ |Kθ| := (hKθ ε).trans (le_abs_self _)
    have h2 : |Kθ| * c ^ (-(1 / 2 : ℝ)) ≤ 1 / 10 := by
      calc |Kθ| * c ^ (-(1 / 2 : ℝ)) ≤ |Kθ| * (1 / (10 * (|Kθ| + 1))) := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
        _ ≤ 1 / 10 := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [abs_nonneg Kθ]
    nlinarith only [hK', h2, hcq, mul_le_mul_of_nonneg_right hK' hcq.le,
      mul_le_mul_of_nonneg_right h2 hcq.le, abs_nonneg (ctTheta1 ε)]
  have := (abs_le.mp h1).2
  nlinarith only [this, hδ, hL, hcq]

set_option maxHeartbeats 3200000 in
theorem macCoreA (K4 : ℝ) (hK4 : 1 ≤ K4) (KL : ℝ) (hKL : 0 ≤ KL) :
    ∃ C sm c₀ K K' K'' : ℝ, 0 ≤ C ∧ 0 < sm ∧ sm ≤ 1 / 10 ∧ 1048576 ≤ c₀ ∧ 0 ≤ K ∧ 0 ≤ K' ∧ 0 ≤ K'' ∧
      ∀ {ε c L1 α L u sa : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) →
        |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → 3 * physDelta c ≤ L → c ^ (-(1 / 4 : ℝ)) ≤ sa → sa ≤ sm →
        L ≤ farRt StripKernelChoice.star K4 ε c α sa → u = L - ctTheta1 ε / c →
        ∃ s μ : ℝ, c ^ (-(1 / 4 : ℝ)) ≤ s ∧ s ≤ sa ∧ L = farRt StripKernelChoice.star K4 ε c α s ∧
          μ = c * s ^ 2 * deriv (farRt StripKernelChoice.star K4 ε c α) s ∧ π ^ 2 * c * s ^ 3 / 16 ≤ μ ∧
          π ^ 2 * s ^ 2 / 24 ≤ L ∧ L ≤ π ^ 2 * s ^ 2 / 8 ∧ |L - π ^ 2 * s ^ 2 / 12| ≤ 1 * s ^ 2 ∧
          (π ^ 2 / 12) * Real.sqrt (π / (c * u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)) -
            s * ampE K4 c α s * ‖1 + zetaM c L1 s‖ * Real.sqrt (2 * π / μ) *
              (1 - 5 / (2 * μ ^ 2) +
                K * ((s ^ 4 + (1 + K4) * ((c ^ (-(1 / 4 : ℝ))) ^ 4 + (c ^ (-(1 / 4 : ℝ))) ^ 6 / s)) / L +
                    (s ^ 2 + (c ^ (-(1 / 4 : ℝ))) ^ 2 + c⁻¹)) / μ ^ 2 +
                K' / μ ^ 4 + K'' * ((KL + 1) * s ^ 6) / μ) -
            C * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹) + c ^ (-(3 / 2 : ℝ))) ≤
          (warpPhaseIntegralK StripKernelChoice.star K4 ε c L1 α L).re := by
  obtain ⟨sA, cA, w₁, K, K', K'', Kρ, hsA0, hsA1, hcA16, hw₁, hK0, hK'0, hK''0, hKρ0, hsad⟩ :=
    saddle_piece_A K4 KL 1 hK4 hKL one_pos
  set w : ℝ := min w₁ (1 / 48) with hw
  have hw0 : 0 < w := lt_min hw₁ (by norm_num)
  have hw1 : w ≤ 1 / 48 := min_le_right _ _
  have hww : w ≤ w₁ := min_le_left _ _
  obtain ⟨CL, sBL, cL, hCL0, hsBL0, hsBL1, hcL, hleft⟩ := macLeft StripKernelChoice.star K4 hK4 w hw0 hw1 Kρ hKρ0 KL
  obtain ⟨CR, sBR, cR, hCR0, hsBR0, hsBR1, hcR16, hright⟩ := macRight StripKernelChoice.star (concreteEdgeAmpK StripKernelChoice.star) (fun _ _ _ _ => True) (edgeAmpFamily_concrete StripKernelChoice.star 81) K4 hK4 w hw0 hw1 Kρ hKρ0 KL
  obtain ⟨cS, hcS16, hexist⟩ := saddle_exists StripKernelChoice.star K4 hK4
  obtain ⟨cI, hcI16, hint⟩ := phaseInt_integrable StripKernelChoice.star (concreteEdgeAmpK StripKernelChoice.star) (fun _ _ _ _ => True) (edgeAmpFamily_concrete StripKernelChoice.star 0) K4 hK4 KL
  obtain ⟨cU, hcU, hupos⟩ := mac_u_pos
  have hsm0 : 0 < min sA (min sBL sBR) := lt_min hsA0 (lt_min hsBL0 hsBR0)
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := min sA (min sBL sBR)) (by norm_num) hsm0
  refine ⟨CL + CR, min sA (min sBL sBR), max (max (max cA cL) (max cR cS)) (max (max cI cU) M1), K, K', K'', by positivity, hsm0,
    (min_le_left _ _).trans hsA1, ?_, hK0, hK'0, hK''0, ?_⟩
  · exact hcL.trans ((le_max_right cA cL).trans ((le_max_left _ (max cR cS)).trans (le_max_left _ (max (max cI cU) M1))))
  intro ε c L1 α L u sa hε hc hL1 hα hL3 hτsa hsasm hLs hu
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcAc, hcLc⟩, hcRc, hcSc⟩, ⟨hcIc, hcUc⟩, hM1c⟩ := hc
  have hc0 : 0 < c := by linarith only [hcA16, hcAc]
  set sm : ℝ := min sA (min sBL sBR) with hsmdef
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hδ0' : 0 ≤ physDelta c := (uctM_pos (Real.rpow_pos_of_pos hc0 _)).le
  obtain ⟨s, ⟨-, hssa⟩, hsL, himp⟩ := hexist hε hcSc hα
    (by have := Real.rpow_pos_of_pos hc0 (-(1 / 4 : ℝ)); linarith only [hτsa, this]) hLs
    (by linarith only [hL3, hδ0'])
  have hτs : c ^ (-(1 / 4 : ℝ)) ≤ s := himp hL3
  have hssm : s ≤ sm := hssa.trans hsasm
  have hsA : s ≤ sA := hssm.trans (min_le_left _ _)
  have hsBL : s ≤ sBL := hssm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsBR : s ≤ sBR := hssm.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hL24, hL8, hL12, ρ, μ, hρcd, hρ01, hρ0, hρ1, hρb, hμ, hμ16, hbd⟩ :=
    hsad hε hcAc hα hL1 hτs hsA
  have hL' : L = farRt StripKernelChoice.star K4 ε c α s := hsL.symm
  rw [hsL] at hL24 hL8 hL12 hbd
  have hρw : ∀ τ, |τ - s| ≤ w * s → ρ τ = 1 := by
    intro τ hτ
    apply hρ1
    have hs0 : 0 ≤ s := (lt_of_lt_of_le (Real.rpow_pos_of_pos hc0 _) hτs).le
    exact hτ.trans (mul_le_mul_of_nonneg_right hww hs0)
  have hτs2 : c ^ (-(1 / 4 : ℝ)) ≤ 2 * s := by
    have := Real.rpow_pos_of_pos hc0 (-(1 / 4 : ℝ))
    linarith only [hτs, this]
  have hδ0 : 0 ≤ physDelta c := (uctM_pos (Real.rpow_pos_of_pos hc0 _)).le
  have hhL := hleft hε hcLc hL1 hα hτs2 hsBL hL' (by linarith only [hL3, hδ0]) hu hρcd hρ01 hρw hρ0 hρb
  have hhR := hright hε hcRc trivial hL1 hα hτs2 hsBR hL' hρcd hρ01 hρw hρ0 hρb
  have hs0 : 0 < s := lt_of_lt_of_le (Real.rpow_pos_of_pos hc0 _) hτs
  have hfint := hint (L := L) hε hcIc trivial hL1 hα
  have hcLc' := cutL_contDiff hρcd hw0 hs0 hρw
  have hcRc' := cutR_contDiff hρcd hw0 hs0 hρw
  have hLabs : ∀ τ, |cutL s ρ τ| ≤ 1 := fun τ => by
    unfold cutL
    split_ifs
    · rw [abs_le]; constructor <;> linarith [(hρ01 τ).1, (hρ01 τ).2]
    · simp
  have hRabs : ∀ τ, |cutR s ρ τ| ≤ 1 := fun τ => by
    unfold cutR
    split_ifs
    · simp
    · rw [abs_le]; constructor <;> linarith [(hρ01 τ).1, (hρ01 τ).2]
  have hρabs : ∀ τ, |ρ τ| ≤ 1 := fun τ => by
    rw [abs_le]; constructor <;> linarith [(hρ01 τ).1, (hρ01 τ).2]
  have hsplit := phaseInt_split hfint hρcd.continuous hcLc'.continuous hcRc'.continuous hρabs hLabs hRabs
    (cutL_add_cutR s ρ)
  -- real parts
  set X : ℝ := (π ^ 2 / 12) * Real.sqrt (π / (c * u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)) with hX
  set Iρ : ℂ := ∫ τ in Ioi (0 : ℝ), ((ρ τ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.star K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        concreteEdgeAmpK StripKernelChoice.star K4 c L1 α τ) with hIρ
  set IL : ℂ := ∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.star K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        concreteEdgeAmpK StripKernelChoice.star K4 c L1 α τ) with hIL
  set IR : ℂ := ∫ τ in Ioi (0 : ℝ), ((cutR s ρ τ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.star K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        concreteEdgeAmpK StripKernelChoice.star K4 c L1 α τ) with hIR
  have hJ : (warpPhaseIntegralK StripKernelChoice.star K4 ε c L1 α L) = Iρ + IL + IR := hsplit
  have hre : (warpPhaseIntegralK StripKernelChoice.star K4 ε c L1 α L).re = Iρ.re + IL.re + IR.re := by
    rw [hJ, Complex.add_re, Complex.add_re]
  have hρre : -‖Iρ‖ ≤ Iρ.re := by
    have := Complex.abs_re_le_norm Iρ
    linarith only [(abs_le.mp this).1]
  have hRre : -‖IR‖ ≤ IR.re := by
    have := Complex.abs_re_le_norm IR
    linarith only [(abs_le.mp this).1]
  have hLre : X - ‖IL - (X : ℂ)‖ ≤ IL.re := by
    have h1 := Complex.abs_re_le_norm (IL - (X : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    linarith only [(abs_le.mp h1).1]
  have hRbd : ‖IR‖ ≤ CR * c ^ (-(3 / 2 : ℝ)) := hhR
  have hCL : ‖IL - (X : ℂ)‖ ≤ CL * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹)) := hhL
  refine ⟨s, μ, hτs, hssa, hL', hμ, hμ16, hL24, hL8, ?_, ?_⟩
  · exact hL12
  · rw [hre]
    have hu0 : 0 < u := by rw [hu]; exact hupos hε hcUc (by linarith only [hL3, hδ0])
    have h3 : (CL + CR) * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹) + c ^ (-(3 / 2 : ℝ))) =
        CL * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹)) + CR * c ^ (-(3 / 2 : ℝ)) +
          (CR * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹)) + CL * c ^ (-(3 / 2 : ℝ))) := by ring
    have h4 : 0 ≤ CR * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹)) + CL * c ^ (-(3 / 2 : ℝ)) := by
      have hc1 : 0 ≤ c⁻¹ + ((c * u) ^ 2)⁻¹ := by positivity
      have : 0 ≤ (c * u) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (mul_pos hc0 hu0).le _
      positivity
    linarith only [hρre, hRre, hLre, hRbd, hCL, hbd, h3, h4]

/-- info: 'FormalResearch.SignUncertainty.macCoreA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macCoreA

end FormalResearch.SignUncertainty
