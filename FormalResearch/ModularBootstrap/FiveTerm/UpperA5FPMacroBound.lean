module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQFinal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPDefect

/-! # A5 defect, `Q` structure: the I1/macro defect majorant

`Q_defect` (`UpperA5FPQFinal`) fed into `defect_pointwise` / `defectEps_integral` (`UpperA5FPDefect`): the pointwise defect
`|a w^{-5/2} Q - a Q(0) w^{-5/2} - a Q'(0) w^{-3/2}| ≤ ε(w)` of `fp_matching` with
`∫_0^W ε ≤ 2a(55 L² s'² √w₁ + 30 L³ s'² w₁^{-1/2} + 15 L³ δ s' √W)`, together with the identity of `a w^{-5/2} Q` with `A ρ - T_reg - T_tip`.
Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMacroBound

open FiveTerm.UpperDesign UpperA5FPDefect UpperA5WindowCombQuad FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Comb FiveTerm.OuterStrip

theorem macro_defect : ∃ L τ1 : ℝ, 1 ≤ L ∧ 0 < τ1 ∧ τ1 ≤ 1 ∧ ∀ (P : CutoffParams) {c : ℝ}, 0 < c → 0 < delta P c →
    delta P c ≤ 1 / 4 → ∀ s' : ℝ, lam c / kappaComb ≤ s' → delta P c ≤ s' → L * s' ≤ 1 / 2 →
    ∀ {a w1 W : ℝ}, 0 ≤ a → 0 < w1 → w1 ≤ W → s' * W ≤ τ1 →
    ∃ (Q ε : ℝ → ℝ), ContDiff ℝ 2 Q ∧ IntervalIntegrable ε volume 0 W ∧
      (∫ w in (0 : ℝ)..W, ε w) ≤ 2 * a * (55 * L ^ 2 * s' ^ 2) * Real.sqrt w1 + 2 * a * (30 * L ^ 3 * s' ^ 2) * w1 ^ (-(1 / 2) : ℝ) +
        2 * a * (15 * L ^ 3 * delta P c * s') * Real.sqrt W ∧
      (∀ w ∈ Ioc (0 : ℝ) W, |a * w ^ (-(5 / 2) : ℝ) * Q w - a * Q 0 * w ^ (-(5 / 2) : ℝ) -
        a * deriv Q 0 * w ^ (-(3 / 2) : ℝ)| ≤ ε w) ∧
      |Q 0| ≤ 4 * L ^ 3 * s' ∧ |deriv Q 0| ≤ 15 * L ^ 3 * s' ^ 2 ∧
      (∃ Au : ℝ → ℝ, ContDiff ℝ 2 Au ∧
        (∀ w ∈ Ioc (0 : ℝ) W, Au w = windowCombWeight P c (langerTauInv (lam c / kappaComb * w))) ∧
        Au 0 = Real.exp (lam c * cSmTip) ∧ Q 0 = |airyZero 1| * (Au 0 - 1) ∧
        deriv Q 0 = (Au 0 - 1 - lam c * cSmTip) +
          |airyZero 1| * (deriv Au 0 - lam c / kappaComb * g1GeoZero)) ∧
      ∀ w ∈ Ioc (0 : ℝ) W,
        windowCombWeight P c (langerTauInv (lam c / kappaComb * w)) *
              (a * w ^ (-(3 / 2) : ℝ) + a * |airyZero 1| * w ^ (-(5 / 2) : ℝ)) -
            Ggeo P c (langerTauInv (lam c / kappaComb * w)) * a * w ^ (-(3 / 2) : ℝ) /
              UpperA5FPMacro.Udet (delta P c) (yOfX (langerTauInv (lam c / kappaComb * w))) -
            (Ggeo P c (langerTauInv (lam c / kappaComb * w)) * a * w ^ (-(3 / 2) : ℝ) /
              UpperA5FPMacro.Udet (delta P c) (yOfX (langerTauInv (lam c / kappaComb * w)))) *
              epsTip c (langerTauInv (lam c / kappaComb * w)) = a * w ^ (-(5 / 2) : ℝ) * Q w := by
  obtain ⟨L, τ1, hL, hτ1, hτ1', H⟩ := UpperA5FPQFinal.Q_defect
  refine ⟨L, τ1, hL, hτ1, hτ1', fun P c hc hδ0 hδ1 s' hss' hδs' hLs a w1 W ha hw1 hw1W hsW => ?_⟩
  have hs0 : 0 < lam c / kappaComb := by
    have hκ : 0 < kappaComb := by unfold kappaComb; positivity
    have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
    exact div_pos hl hκ
  have hs'0 : 0 < s' := lt_of_lt_of_le hs0 hss'
  have hW0 : 0 ≤ W := (hw1.le.trans hw1W)
  obtain ⟨Q, hQc, hM, hR, hQ0, hQ1, hAu, hid⟩ := H P hc hδ0 hδ1 s' hss' hδs' hLs W hW0 hsW
  have hL0 : 0 ≤ L := by linarith
  have hK : 0 ≤ 30 * L ^ 3 * s' ^ 2 := by positivity
  have hK' : 0 ≤ 15 * L ^ 3 * delta P c * s' := by positivity
  obtain ⟨hint, hbound⟩ := defectEps_integral (M := 55 * L ^ 2 * s' ^ 2) ha hK hK' hw1 hw1W
  refine ⟨Q, defectEps a (55 * L ^ 2 * s' ^ 2) (30 * L ^ 3 * s' ^ 2) (15 * L ^ 3 * delta P c * s') w1, hQc, hint, ?_, ?_,
    hQ0, hQ1, hAu, hid a⟩
  · calc _ ≤ _ := hbound
      _ = _ := by ring
  · intro w hw
    exact defect_pointwise hQc ha
      (fun z hz => hM z ⟨hz.1, hz.2.trans hw1W⟩)
      (fun z hz => hR z ⟨hw1.le.trans hz.1, hz.2⟩) hw

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMacroBound.macro_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macro_defect

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMacroBound
