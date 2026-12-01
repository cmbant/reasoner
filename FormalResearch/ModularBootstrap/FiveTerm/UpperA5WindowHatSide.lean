module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical

/-! The window integral splits into the comb side and the transform side, and the transform
side is the E4 representation by definition of its remainder. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowHatSide

open UpperDesign UpperA5WindowCardy UpperA5WindowPhysical UpperA5WindowCombQuad
open FormalResearch.Special FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- The physical weight is continuous on a positive interval. -/
theorem windowPhysicalWeight_continuousOn {c lo hi : ℝ} (hc : 0 < c) (hlo : 0 < lo) :
    ContinuousOn (windowPhysicalWeight c) (Icc lo hi) := by
  have hV : Continuous (fun x : ℝ => Vker c (c * x ^ 2 / 3) * Real.exp (-(c * Lfun x)) *
      (2 * c * x / 3) / FcVir c) := by
    unfold Lfun Vker
    have := srcVir.continuous_cardyV (c / 12)
    fun_prop
  refine hV.continuousOn.congr fun x hx => ?_
  exact (window_cardy_relative_eq hc (hlo.trans_le hx.1)).symm

/-- **The window splits.** The exact physical pairing is the comb integral minus the transform
integral, the integrability coming from the continuity of `h_0` and `ĥ_0` (E5). -/
theorem window_split_of_continuous (P : UpperParams) {c d lo hi : ℝ} (hc : 0 < c) (hlo : 0 < lo)
    (hlh : lo ≤ hi)
    (hu : ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0))
    (hh : ContinuousOn (hankelTransform srcVir.w (envProfile c (h0Vir P c d))) (Ici 0)) :
    (∫ t in Ioc (c / 3 * lo ^ 2) (c / 3 * hi ^ 2),
      (envProfile c (h0Vir P c d) t -
        hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t) / FcVir c =
      (∫ x in lo..hi, windowPhysicalWeight c x * (uProf P c d x * Real.exp (c * Lfun x))) -
        ∫ x in lo..hi, windowPhysicalWeight c x * (hhatProf P c d x * Real.exp (c * Lfun x)) := by
  rw [window_physical_pairing P hc hlo hlh]
  have hw := windowPhysicalWeight_continuousOn (hi := hi) hc hlo
  have hf : ContinuousOn (fun x : ℝ => c * x ^ 2 / 3) (Icc lo hi) := by fun_prop
  have hmaps : MapsTo (fun x : ℝ => c * x ^ 2 / 3) (Icc lo hi) (Ici 0) := fun x hx =>
    show 0 ≤ c * x ^ 2 / 3 by have := hlo.trans_le hx.1; positivity
  have hex : ContinuousOn (fun x : ℝ => Real.exp (c * Lfun x)) (Icc lo hi) := by
    unfold Lfun; fun_prop
  have hu' : ContinuousOn (uProf P c d) (Icc lo hi) := by
    refine (hu.comp hf hmaps).congr fun x hx => ?_
    unfold uProf envProfile
    simp only [Function.comp_apply]
    rw [xOf_comp hc (hlo.trans_le hx.1).le]
  have hh' : ContinuousOn (hhatProf P c d) (Icc lo hi) := hh.comp hf hmaps
  have i1 : IntervalIntegrable (fun x => windowPhysicalWeight c x * (uProf P c d x * Real.exp (c * Lfun x)))
      MeasureTheory.volume lo hi :=
    (hw.mul (hu'.mul hex)).intervalIntegrable_of_Icc hlh
  have i2 : IntervalIntegrable (fun x => windowPhysicalWeight c x * (hhatProf P c d x * Real.exp (c * Lfun x)))
      MeasureTheory.volume lo hi :=
    (hw.mul (hh'.mul hex)).intervalIntegrable_of_Icc hlh
  rw [← intervalIntegral.integral_sub i1 i2]
  exact intervalIntegral.integral_congr fun x _ => by ring

/-- The Airy odd term of the E4 representation. -/
noncomputable def windowEodd (c : ℝ) (P : UpperParams) (B1 : ℝ → ℝ) (x : ℝ) : ℝ :=
  4 * π * Real.sqrt (2 * π / (3 * x)) * B1 (aOfX x) *
    airyAi (-(kappaComb * sigmaHat P.toCutoffParams c x)) *
    airyAi' (-(kappaComb * sigmaHat P.toCutoffParams c x)) *
    (if 1 ≤ kappaComb * sigmaHat P.toCutoffParams c x then 1 else 0)

/-- The remainder `Ẽ` of E4, exactly as defined there. -/
noncomputable def windowEtilde (P : UpperParams) (c d : ℝ) (Cpre B1 : ℝ → ℝ) (x : ℝ) : ℝ :=
  -hhatProf P c d x * Real.exp (c * Lfun x) -
    Cpre x * c ^ (1 / 3 : ℝ) *
      Ihalf (-(kappaComb * sigmaHat P.toCutoffParams c x))
        (tauReg P.toCutoffParams c (aOfX x)) -
    CsubUp x * c ^ (-(1 / 3) : ℝ) *
      J32 (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
    windowEodd c P B1 x

/-- The transform integrand is the E4 representation (by the definition of `Ẽ`). -/
theorem window_hat_integrand (P : UpperParams) (c d : ℝ) (Cpre B1 : ℝ → ℝ) (x : ℝ) :
    hhatProf P c d x * Real.exp (c * Lfun x) =
      -(Cpre x * c ^ (1 / 3 : ℝ) *
          Ihalf (-(kappaComb * sigmaHat P.toCutoffParams c x))
            (tauReg P.toCutoffParams c (aOfX x)) +
        CsubUp x * c ^ (-(1 / 3) : ℝ) *
          J32 (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) +
        windowEodd c P B1 x + windowEtilde P c d Cpre B1 x) := by
  unfold windowEtilde
  ring

/-- The transform integral over the window, as an integral of the E4 pieces. -/
theorem window_hat_integral (P : UpperParams) (c d lo hi : ℝ) (Cpre B1 : ℝ → ℝ) :
    (∫ x in lo..hi, windowPhysicalWeight c x * (hhatProf P c d x * Real.exp (c * Lfun x))) =
      -∫ x in lo..hi, windowPhysicalWeight c x *
        (Cpre x * c ^ (1 / 3 : ℝ) *
            Ihalf (-(kappaComb * sigmaHat P.toCutoffParams c x))
              (tauReg P.toCutoffParams c (aOfX x)) +
          CsubUp x * c ^ (-(1 / 3) : ℝ) *
            J32 (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) +
          windowEodd c P B1 x + windowEtilde P c d Cpre B1 x) := by
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [window_hat_integrand P c d Cpre B1 x]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowHatSide.window_split_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_split_of_continuous

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowHatSide.window_hat_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_hat_integral

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowHatSide

