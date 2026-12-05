module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFreeze

/-! The physical window pairing against the E7 comb, reduced to the signed Airy window. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysComb

open UpperDesign OuterStrip UpperE8 UpperE10 UpperA4Pref UpperA5WindowDensity UpperA5WindowCardy
open UpperA5WindowCombQuad UpperA5WindowPhysical UpperA5WindowFreeze
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- General-weight relative multiplier of the Cardy density and of the shifted Jacobian, minus one
(`cts:upper-vac`, `ctu:upper-transfer`). -/
noncomputable def windowPhysicalMultiplierOf (D : UpperDatum) (P : CutoffParams) (c x : ℝ) : ℝ :=
  (1 + windowCardyRelativeOf D c x) /
    (1 + c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c)) (langerTau x)) - 1

/-- The relative multiplier of the Cardy density and of the shifted Jacobian, minus one. -/
noncomputable def windowPhysicalMultiplier (P : CutoffParams) (c x : ℝ) : ℝ :=
  (1 + windowCardyRelative c x) /
    (1 + c⁻¹ * deriv (psiDelta (delta P c)) (langerTau x)) - 1

/-- Generic reduction of the physical comb integral to the frozen signed Airy window from a
pointwise factorisation identity. -/
private theorem window_physical_comb_freeze_gen {lo hi x₀ r M S T V X ℓ : ℝ}
    {pw uP wC W J H Esm Xi : ℝ → ℝ}
    (hlo : lo ≤ hi) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hM : 0 ≤ M) (hℓ : 0 ≤ ℓ)
    (hA : ContinuousOn wC (Icc lo hi)) (hAb : ∀ x ∈ Icc lo hi, |wC x| ≤ M)
    (hW : ContinuousOn W (Icc lo hi)) (hJ : ContinuousOn J (Icc lo hi))
    (hH : ContinuousOn H (Icc lo hi)) (hEs : ContinuousOn Esm (Icc lo hi))
    (hX : ContinuousOn Xi (Icc lo hi))
    (hJ0 : ∀ x ∈ Icc lo hi, 0 ≤ J x)
    (hHb : ∀ x ∈ Icc lo hi, |H x| ≤ r) (hEb : ∀ x ∈ Icc lo hi, |Esm x + Xi x| ≤ r)
    (hvar : ∀ x ∈ Icc lo hi, |H x + Esm x - (H x₀ + Esm x₀)| ≤ ℓ * |x - x₀|)
    (hs : |∫ x in lo..hi, wC x * W x * J x| ≤ S)
    (ht : (∫ x in lo..hi, |W x| * J x) ≤ T)
    (hv : (∫ x in lo..hi, |W x| * J x * |x - x₀|) ≤ V)
    (hx : (∫ x in lo..hi, |W x| * J x * |Xi x - Xi x₀|) ≤ X)
    (hpt : ∀ x ∈ Icc lo hi, pw x * uP x = wC x * W x * J x * ((1 + H x) * Real.exp (Esm x + Xi x))) :
    |(∫ x in lo..hi, pw x * uP x) - ∫ x in lo..hi, wC x * W x * J x| ≤
      |H x₀ + Esm x₀ + Xi x₀| * S + M * (ℓ * V + X + 3 * r ^ 2 * T) := by
  have hfr := freeze_signed_window (lo := lo) (hi := hi) (x₀ := x₀) (r := r) (M := M) (S := S)
    (T := T) (V := V) (X := X) (ℓ := ℓ) hlo hr hr1 hM hℓ
    hA hW hJ hH hEs hX hJ0 hAb hHb hEb hvar hs ht hv hx
  have hcong : (∫ x in lo..hi, pw x * uP x) =
      ∫ x in lo..hi, wC x * W x * J x * ((1 + H x) * Real.exp (Esm x + Xi x)) := by
    refine intervalIntegral.integral_congr fun x hx' => ?_
    rw [uIcc_of_le hlo] at hx'
    exact hpt x hx'
  rwa [hcong]

/-- General-weight physical comb integral against the undetuned comb integral up to the frozen
`E7Of` and Cardy factors over `(D, T)` with `ThermalMatches D T` (`cts:upper-vac`,
`ctu:upper-transfer`). -/
theorem window_physical_comb_freezeOf (D : UpperDatum)
    (T : TipThermalDatum D.toOuterTipDatum) (hT : ThermalMatches D T)
    (P : UpperParams) {c d lo hi x₀ r M S T_ V X ℓ : ℝ}
    {Esm Xi : ℝ → ℝ} (hc : 0 < c) (hlo0 : 0 < lo) (hlo : lo ≤ hi) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hM : 0 ≤ M) (hℓ : 0 ≤ ℓ)
    (hA : ContinuousOn (windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c) (Icc lo hi))
    (hAb : ∀ x ∈ Icc lo hi, |windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x| ≤ M)
    (hψ : ∀ x ∈ Icc lo hi, DifferentiableAt ℝ (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P.toCutoffParams c)) (langerTau x))
    (hden : ∀ x ∈ Icc lo hi,
      1 + c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P.toCutoffParams c)) (langerTau x) ≠ 0)
    (hτ : ∀ x ∈ Icc lo hi, DifferentiableAt ℝ langerTau x)
    (hE : ∀ x ∈ Icc lo hi, uProfOf D P c d x * Real.exp (c * Lfun x) =
      windowPrefOf D.toOuterTipDatum P.toCutoffParams c x *
        (WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
          Real.exp (Esm x + Xi x))
    (hW : ContinuousOn (fun x => (WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re)
      (Icc lo hi))
    (hJ : ContinuousOn (fun x => kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) (Icc lo hi))
    (hH : ContinuousOn (windowPhysicalMultiplierOf D P.toCutoffParams c) (Icc lo hi))
    (hEs : ContinuousOn Esm (Icc lo hi)) (hX : ContinuousOn Xi (Icc lo hi))
    (hJ0 : ∀ x ∈ Icc lo hi, 0 ≤ kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)
    (hHb : ∀ x ∈ Icc lo hi, |windowPhysicalMultiplierOf D P.toCutoffParams c x| ≤ r)
    (hEb : ∀ x ∈ Icc lo hi, |Esm x + Xi x| ≤ r)
    (hvar : ∀ x ∈ Icc lo hi,
      |windowPhysicalMultiplierOf D P.toCutoffParams c x + Esm x -
        (windowPhysicalMultiplierOf D P.toCutoffParams c x₀ + Esm x₀)| ≤ ℓ * |x - x₀|)
    (hs : |∫ x in lo..hi, windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x *
      (WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
      (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)| ≤ S)
    (ht : (∫ x in lo..hi, |(WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re| *
      (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)) ≤ T_)
    (hv : (∫ x in lo..hi, |(WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re| *
      (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) * |x - x₀|) ≤ V)
    (hx : (∫ x in lo..hi, |(WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re| *
      (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) * |Xi x - Xi x₀|) ≤ X) :
    |(∫ x in lo..hi, windowPhysicalWeightOf D c x * (uProfOf D P c d x * Real.exp (c * Lfun x))) -
      ∫ x in lo..hi, windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x *
        (WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
        (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)| ≤
      |windowPhysicalMultiplierOf D P.toCutoffParams c x₀ + Esm x₀ + Xi x₀| * S +
        M * (ℓ * V + X + 3 * r ^ 2 * T_) :=
  window_physical_comb_freeze_gen hlo hr hr1 hM hℓ hA hAb hW hJ hH hEs hX hJ0 hHb hEb hvar hs ht hv hx
    fun x hx' => by
      have hx0 : 0 < x := hlo0.trans_le hx'.1
      rw [window_e7_physical_pointwiseOf D T hT P hc hx0 (hψ x hx') (hden x hx') (hτ x hx') (hE x hx')]
      unfold windowPhysicalMultiplierOf
      rw [show 1 + ((1 + windowCardyRelativeOf D c x) /
        (1 + c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P.toCutoffParams c)) (langerTau x)) - 1) =
        (1 + windowCardyRelativeOf D c x) /
        (1 + c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P.toCutoffParams c)) (langerTau x)) by ring]

/-- The physical comb integral equals the undetuned comb integral up to the frozen E7 and
Cardy factors. The hypotheses are exactly the E7 identity on the window, the pointwise
regularity needed for the shifted Jacobian, and the four moment bounds of the window
(signed integral `S`, absolute mass `T`, first absolute moment `V`, `Xi` oscillation `X`). -/
theorem window_physical_comb_freeze (P : UpperParams) {c d lo hi x₀ r M S T V X ℓ : ℝ}
    {Esm Xi : ℝ → ℝ} (hc : 0 < c) (hlo0 : 0 < lo) (hlo : lo ≤ hi) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hM : 0 ≤ M) (hℓ : 0 ≤ ℓ)
    (hA : ContinuousOn (windowCombWeight P.toCutoffParams c) (Icc lo hi))
    (hAb : ∀ x ∈ Icc lo hi, |windowCombWeight P.toCutoffParams c x| ≤ M)
    (hψ : ∀ x ∈ Icc lo hi, DifferentiableAt ℝ (psiDelta (delta P.toCutoffParams c)) (langerTau x))
    (hden : ∀ x ∈ Icc lo hi,
      1 + c⁻¹ * deriv (psiDelta (delta P.toCutoffParams c)) (langerTau x) ≠ 0)
    (hτ : ∀ x ∈ Icc lo hi, DifferentiableAt ℝ langerTau x)
    (hE : ∀ x ∈ Icc lo hi, uProf P c d x * Real.exp (c * Lfun x) =
      PrefA4 P.toCutoffParams c x *
        (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
          Real.exp (Esm x + Xi x))
    (hW : ContinuousOn (fun x => (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re)
      (Icc lo hi))
    (hJ : ContinuousOn (fun x => kappaComb * deriv (sigmaHat P.toCutoffParams c) x) (Icc lo hi))
    (hH : ContinuousOn (windowPhysicalMultiplier P.toCutoffParams c) (Icc lo hi))
    (hEs : ContinuousOn Esm (Icc lo hi)) (hX : ContinuousOn Xi (Icc lo hi))
    (hJ0 : ∀ x ∈ Icc lo hi, 0 ≤ kappaComb * deriv (sigmaHat P.toCutoffParams c) x)
    (hHb : ∀ x ∈ Icc lo hi, |windowPhysicalMultiplier P.toCutoffParams c x| ≤ r)
    (hEb : ∀ x ∈ Icc lo hi, |Esm x + Xi x| ≤ r)
    (hvar : ∀ x ∈ Icc lo hi,
      |windowPhysicalMultiplier P.toCutoffParams c x + Esm x -
        (windowPhysicalMultiplier P.toCutoffParams c x₀ + Esm x₀)| ≤ ℓ * |x - x₀|)
    (hs : |∫ x in lo..hi, windowCombWeight P.toCutoffParams c x * (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
      (kappaComb * deriv (sigmaHat P.toCutoffParams c) x)| ≤ S)
    (ht : (∫ x in lo..hi, |(Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re| *
      (kappaComb * deriv (sigmaHat P.toCutoffParams c) x)) ≤ T)
    (hv : (∫ x in lo..hi, |(Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re| *
      (kappaComb * deriv (sigmaHat P.toCutoffParams c) x) * |x - x₀|) ≤ V)
    (hx : (∫ x in lo..hi, |(Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re| *
      (kappaComb * deriv (sigmaHat P.toCutoffParams c) x) * |Xi x - Xi x₀|) ≤ X) :
    |(∫ x in lo..hi, windowPhysicalWeight c x * (uProf P c d x * Real.exp (c * Lfun x))) -
      ∫ x in lo..hi, windowCombWeight P.toCutoffParams c x *
        (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
        (kappaComb * deriv (sigmaHat P.toCutoffParams c) x)| ≤
      |windowPhysicalMultiplier P.toCutoffParams c x₀ + Esm x₀ + Xi x₀| * S +
        M * (ℓ * V + X + 3 * r ^ 2 * T) :=
  window_physical_comb_freeze_gen hlo hr hr1 hM hℓ hA hAb hW hJ hH hEs hX hJ0 hHb hEb hvar hs ht hv hx
    fun x hx' => by
      have hx0 : 0 < x := hlo0.trans_le hx'.1
      rw [window_e7_physical_pointwise P hc hx0 (hψ x hx') (hden x hx') (hτ x hx') (hE x hx')]
      unfold windowPhysicalMultiplier
      rw [show 1 + ((1 + windowCardyRelative c x) /
        (1 + c⁻¹ * deriv (psiDelta (delta P.toCutoffParams c)) (langerTau x)) - 1) =
        (1 + windowCardyRelative c x) /
        (1 + c⁻¹ * deriv (psiDelta (delta P.toCutoffParams c)) (langerTau x)) by ring]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysComb.window_physical_comb_freezeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_physical_comb_freezeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysComb.window_physical_comb_freeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_physical_comb_freeze

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysComb
