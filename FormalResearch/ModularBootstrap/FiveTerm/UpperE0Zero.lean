module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Neg

/-!
# FIVE-U package E0: the value at `τ = 0`

`Ψ_δ(0) = 3 c_1(δ)/(8√2)` with `c_1(δ) = F_δ'(0) = -g_1 - δ/2` (`slope0_fDelta`) is the value of the holomorphic candidate at `0`:
`Y_0(0) = Y = π/(2√2)`, `T_out(0) = g_1`, `A_δ(0) = δ`, `√Y/(3π k_tip) = 3/(8√2)`.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

lemma aArcR_zero (δ : ℝ) : aArcR δ 0 = δ := by
  unfold aArcR
  simp only [mul_zero, add_zero, div_one]
  rw [intervalIntegral.integral_const]
  simp

lemma sqrt_slitY_div_tipC : √slitY / tipC = 3 / (8 * √2) := by
  have hpi := Real.pi_pos
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hY_pos : 0 < slitY := by unfold slitY; positivity
  have hsY_pos : 0 < √slitY := Real.sqrt_pos.mpr hY_pos
  have hsY_sq : √slitY ^ 2 = π / (2 * √2) := by
    rw [Real.sq_sqrt hY_pos.le]; rfl
  have hk_eq : KTip = 2 * π * kTip := rfl
  have hbt : betaTip ^ (3 / 2 : ℝ) = (3 / 4 : ℝ) * KTip := by linarith only [four_thirds_betaTip_rpow]
  have hbt' : betaTip ^ (3 / 2 : ℝ) = 8 / (3 * √2) * √slitY := by
    rw [hbt, hk_eq, kTip_eq_slit]
    have hc3 : √slitY ^ 3 = (π / (2 * √2)) * √slitY := by
      rw [pow_succ, hsY_sq]
    rw [hc3]
    field_simp [hpi.ne', h2pos.ne']
    norm_num
  have htip : tipC = 2 * betaTip ^ (3 / 2 : ℝ) := by
    rw [hbt]; unfold tipC; rw [hk_eq]; ring
  rw [htip, hbt']
  field_simp [hsY_pos.ne', h2pos.ne']
  nlinarith only [h2sq]

/-- `realPsi δ 0 = -(√Y/(3π k_tip)) (g_1 + δ/2)`. -/
lemma realPsi_zero (δ : ℝ) : realPsi δ 0 = -(3 / (8 * √2)) * (g1Vir + δ / 2) := by
  have hY : Yr 0 = slitY := by
    unfold Yr
    have := psiBase.hY0_0
    simpa using congrArg Complex.re this
  unfold realPsi
  rw [hY, zero_mul]
  have hT : (psiBase.Tout (((0 : ℝ)) : ℂ)).re = g1Vir := by
    have := psiBase.hTout_0
    simpa using congrArg Complex.re this
  rw [hT, aArcR_zero, ← sqrt_slitY_div_tipC]

/-- `Ψ_δ(0) = 3 c_1(δ)/(8√2)` is the value of the candidate: `psiDelta δ 0 = realPsi δ 0`, `0 < δ < 1`. -/
lemma psiDelta_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : psiDelta δ 0 = realPsi δ 0 := by
  have hG : OuterDatum Wslit Kedge g1Vir Gout := g1Out_eq_g1Vir ▸ gout_outerDatum_g1Out
  have hc1 : c1Delta δ = -g1Vir - δ / 2 := by
    unfold c1Delta
    rw [slope0_fDelta hG hδ0 hδ1]
    simp
  unfold psiDelta
  simp only [lt_irrefl, ↓reduceIte]
  rw [hc1, realPsi_zero]
  ring

/-! ### Parametrised value at `τ = 0` over `D : OuterTipDatum` -/

/-- `realPsiOf D δ 0 = -(3/(8√2)) (D.g1 + δ/2)`. -/
lemma realPsiOf_zero (D : OuterTipDatum) (δ : ℝ) : realPsiOf D δ 0 = -(3 / (8 * √2)) * (D.g1 + δ / 2) := by
  have hY : Yr 0 = slitY := by
    unfold Yr
    have := psiBase.hY0_0
    simpa using congrArg Complex.re this
  unfold realPsiOf
  rw [hY, zero_mul]
  have hT : (D.Tout (((0 : ℝ)) : ℂ)).re = D.g1 := by
    have := D.toutPack.hTout_0
    simpa using congrArg Complex.re this
  rw [hT, aArcR_zero, ← sqrt_slitY_div_tipC]

/-- `psiDeltaOf D δ 0 = realPsiOf D δ 0` for `0 < δ < 1` (`cts:cutoffs`, `ctu:tip-window`). -/
lemma psiDeltaOf_zero (D : OuterTipDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    psiDeltaOf D δ 0 = realPsiOf D δ 0 := by
  unfold psiDeltaOf
  simp only [lt_irrefl, ↓reduceIte]
  rw [D.c1Delta_eq hδ0 hδ1, realPsiOf_zero]
  ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
