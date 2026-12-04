module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The physical C14 window in the real saddle coordinate. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical

open UpperDesign OuterStrip UpperA4Pref UpperA5WindowDensity UpperA5WindowCardy UpperA5WindowCombQuad
open FormalResearch.Special FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- General-weight scaled Cardy density multiplying the profiles from `E4` and `E7`
(`cts:upper-vac`, `ctu:V-exp`, `ctu:upper-transfer`). -/
noncomputable def windowPhysicalWeightOf (D : UpperDatum) (c x : ℝ) : ℝ :=
  windowCardyDensityOf D c x * (1 + windowCardyRelativeOf D c x)

/-- The scaled Cardy density multiplying the profiles from E4 and E7. -/
noncomputable def windowPhysicalWeight (c x : ℝ) : ℝ :=
  windowCardyDensity c x * (1 + windowCardyRelative c x)

lemma windowPhysicalWeightOf_virasoro :
    windowPhysicalWeightOf virasoroUpperDatum = windowPhysicalWeight := by
  ext c x
  unfold windowPhysicalWeightOf windowPhysicalWeight
  rw [windowCardyDensityOf_virasoro, windowCardyRelativeOf_virasoro]

/-- Global exact slit invariance of the full geometric comb weight (`ctu:moduli`, `ctu:tip-kernel` (2)):
for every `x ≥ ξ_*`, `windowCombWeightOf D T P c x = windowCombWeight P c x`. -/
theorem windowCombWeightOf_eq_virasoro_slit (D : OuterTipDatum) (T : UpperE10.TipThermalDatum D)
    (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    windowCombWeightOf D T P c x = windowCombWeight P c x := by
  unfold windowCombWeightOf windowCombWeight
  rw [(UpperE10.GgeoOf_eq_virasoro_slit D T P c hx).2]

/-- Exact across-the-tip invariance of the full geometric comb weight (`ctu:tip-kernel` (2)):
on a neighbourhood `|langerTau x| < r` of `ξ_*` (including the lobe `x < ξ_*`),
`windowCombWeightOf D T P c x = windowCombWeight P c x`. -/
theorem windowCombWeightOf_eq_virasoro (D : OuterTipDatum) (T : UpperE10.TipThermalDatum D) :
    ∃ r : ℝ, 0 < r ∧ ∀ (P : CutoffParams) (c x : ℝ), 0 < delta P c → delta P c < 1 / 4 →
      0 < x → |langerTau x| < r →
      windowCombWeightOf D T P c x = windowCombWeight P c x := by
  obtain ⟨r, hr, hG⟩ := UpperE10.GgeoOf_eq_virasoro D T
  refine ⟨r, hr, fun P c x hδ hδQ hx ht => ?_⟩
  unfold windowCombWeightOf windowCombWeight
  rw [(hG P c x hδ hδQ hx ht).2]

/-- Generic exact substitution `t = c * x² / 3` on a bounded positive window for any `h : ℂ → ℂ`
over `D : UpperDatum` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem window_physical_pairing_gen (D : UpperDatum) (h : ℂ → ℂ) {a b c : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Ioc (c / 3 * a ^ 2) (c / 3 * b ^ 2),
      (envProfile c h t -
        hankelTransform D.prob.w (envProfile c h) t) * VkerOf D c t) / FcOf D c =
      ∫ x in a..b, windowPhysicalWeightOf D c x *
        (((h (x : ℂ)).re - hankelTransform D.prob.w (envProfile c h) (c * x ^ 2 / 3)) *
          Real.exp (c * Lfun x)) := by
  let f (x : ℝ) := c * x ^ 2 / 3
  let f' (x : ℝ) := 2 * c * x / 3
  let g (t : ℝ) := (envProfile c h t -
    hankelTransform D.prob.w (envProfile c h) t) * VkerOf D c t / FcOf D c
  have hmono : StrictMonoOn f (Icc a b) := by
    intro x hx y _ hxy
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hxy (ha.le.trans hx.1) (by norm_num)) hc) (by norm_num)
  have hfd (x : ℝ) : HasDerivAt f (f' x) x := by
    exact (((hasDerivAt_id x).pow 2).const_mul c |>.div_const 3).congr_deriv (by
      simp only [f', id_eq, Nat.cast_ofNat]
      ring)
  have himage : f '' Ioc a b = Ioc (f a) (f b) :=
    (show Continuous f by fun_prop).continuousOn.image_Ioc_of_strictMonoOn hab hmono
  have hjac := integral_image_eq_integral_deriv_smul_of_monotoneOn (f := f) (f' := f')
    measurableSet_Ioc (fun x _ => (hfd x).hasDerivWithinAt)
    (hmono.monotoneOn.mono Ioc_subset_Icc_self) g
  rw [himage] at hjac
  rw [← MeasureTheory.integral_div, show c / 3 * a ^ 2 = f a by dsimp only [f]; ring,
    show c / 3 * b ^ 2 = f b by dsimp only [f]; ring, hjac,
    intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx0 := ha.trans hx.1
  have henv : envProfile c h (f x) = (h (x : ℂ)).re := by
    unfold envProfile f
    rw [xOf_comp hc hx0.le]
  have hCardy := window_cardy_relative_eqOf D hc hx0
  change VkerOf D c (f x) * Real.exp (-(c * Lfun x)) * f' x / FcOf D c =
    windowPhysicalWeightOf D c x at hCardy
  change f' x * ((envProfile c h (f x) - hankelTransform D.prob.w (envProfile c h) (f x)) *
    VkerOf D c (f x) / FcOf D c) = windowPhysicalWeightOf D c x *
    (((h (x : ℂ)).re - hankelTransform D.prob.w (envProfile c h) (f x)) * Real.exp (c * Lfun x))
  rw [henv, ← hCardy, Real.exp_neg]
  field_simp [Real.exp_ne_zero _, (FcOf_pos D hc).ne']

/-- General-weight exact substitution `t = c * x² / 3` on the bounded positive window
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem window_physical_pairingOf (D : UpperDatum) (P : UpperParams) {a b c d : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Ioc (c / 3 * a ^ 2) (c / 3 * b ^ 2),
      (envProfile c (h0Of D P c d) t -
        hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t) * VkerOf D c t) / FcOf D c =
      ∫ x in a..b, windowPhysicalWeightOf D c x *
        ((uProfOf D P c d x - hhatProfOf D P c d x) * Real.exp (c * Lfun x)) :=
  window_physical_pairing_gen D (h0Of D P c d) hc ha hab

/-- The exact substitution `t = c * x² / 3` on the bounded positive window. -/
theorem window_physical_pairing (P : UpperParams) {a b c d : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Ioc (c / 3 * a ^ 2) (c / 3 * b ^ 2),
      (envProfile c (h0Vir P c d) t -
        hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t) / FcVir c =
      ∫ x in a..b, windowPhysicalWeight c x *
        ((uProf P c d x - hhatProf P c d x) * Real.exp (c * Lfun x)) := by
  have h := window_physical_pairing_gen virasoroUpperDatum (h0Vir P c d) hc ha hab
  rwa [VkerOf_virasoro, FcOf_virasoro, windowPhysicalWeightOf_virasoro] at h

/-- General-weight `E7` comb contribution with the shifted Jacobian and the exact relative Cardy
multiplier made explicit (`cts:upper-vac`, `ctu:tip-kernel` (2)). -/
theorem window_e7_physical_pointwiseOf (D : UpperDatum)
    (T : UpperE10.TipThermalDatum D.toOuterTipDatum) (hT : ThermalMatches D T)
    (P : UpperParams) {c d x E W : ℝ}
    (hc : 0 < c) (hx : 0 < x)
    (hψ : DifferentiableAt ℝ (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P.toCutoffParams c)) (langerTau x))
    (hden : 1 + c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P.toCutoffParams c)) (langerTau x) ≠ 0)
    (hτ : DifferentiableAt ℝ langerTau x)
    (hE : uProfOf D P c d x * Real.exp (c * Lfun x) =
      windowPrefOf D.toOuterTipDatum P.toCutoffParams c x * W * Real.exp E) :
    windowPhysicalWeightOf D c x * (uProfOf D P c d x * Real.exp (c * Lfun x)) =
      (windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x * W *
        (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)) *
      ((1 + windowCardyRelativeOf D c x) /
        (1 + c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P.toCutoffParams c)) (langerTau x)) *
        Real.exp E) := by
  let q := 1 + c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P.toCutoffParams c)) (langerTau x)
  have hq : q ≠ 0 := hden
  have hd : deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x =
      q * deriv langerTau x / lam c := by
    unfold UpperE1.sigmaHatOf UpperE1.tauHatOf
    refine ((hτ.hasDerivAt.add ((hψ.hasDerivAt.comp x hτ.hasDerivAt).const_mul c⁻¹)).div_const
      (lam c)).deriv.trans ?_
    dsimp only [q]
    ring
  rw [hE, windowPhysicalWeightOf, show ∀ a b p w e : ℝ, a * b * (p * w * e) =
    (a * p) * (b * w * e) by intros; ring, window_comb_normalizationOf D T hT _ hc hx, hd]
  rw [show 1 + c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P.toCutoffParams c)) (langerTau x) =
    q from rfl]
  field_simp [hq, (UpperE7.lam_pos' hc).ne']

/-- The E7 comb contribution with the shifted Jacobian and the exact
relative Cardy multiplier made explicit. -/
theorem window_e7_physical_pointwise (P : UpperParams) {c d x E : ℝ}
    (hc : 0 < c) (hx : 0 < x)
    (hψ : DifferentiableAt ℝ (psiDelta (delta P.toCutoffParams c)) (langerTau x))
    (hden : 1 + c⁻¹ * deriv (psiDelta (delta P.toCutoffParams c)) (langerTau x) ≠ 0)
    (hτ : DifferentiableAt ℝ langerTau x)
    (hE : uProf P c d x * Real.exp (c * Lfun x) = PrefA4 P.toCutoffParams c x *
      (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re * Real.exp E) :
    windowPhysicalWeight c x * (uProf P c d x * Real.exp (c * Lfun x)) =
      (windowCombWeight P.toCutoffParams c x *
        (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
        (kappaComb * deriv (sigmaHat P.toCutoffParams c) x)) *
      ((1 + windowCardyRelative c x) /
        (1 + c⁻¹ * deriv (psiDelta (delta P.toCutoffParams c)) (langerTau x)) * Real.exp E) := by
  let q := 1 + c⁻¹ * deriv (psiDelta (delta P.toCutoffParams c)) (langerTau x)
  have hq : q ≠ 0 := hden
  have hd : deriv (sigmaHat P.toCutoffParams c) x = q * deriv langerTau x / lam c := by
    unfold sigmaHat tauHat
    refine ((hτ.hasDerivAt.add ((hψ.hasDerivAt.comp x hτ.hasDerivAt).const_mul c⁻¹)).div_const
      (lam c)).deriv.trans ?_
    dsimp only [q]
    ring
  rw [hE, windowPhysicalWeight, show ∀ a b p w e : ℝ, a * b * (p * w * e) =
    (a * p) * (b * w * e) by intros; ring, window_comb_normalization _ hc hx, hd]
  unfold windowCombWeight
  rw [show 1 + c⁻¹ * deriv (psiDelta (delta P.toCutoffParams c)) (langerTau x) = q from rfl]
  field_simp [hq, (UpperE7.lam_pos' hc).ne']

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical.windowCombWeightOf_eq_virasoro_slit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms windowCombWeightOf_eq_virasoro_slit

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical.windowCombWeightOf_eq_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms windowCombWeightOf_eq_virasoro

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical.window_physical_pairingOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_physical_pairingOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical.window_e7_physical_pointwiseOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_e7_physical_pointwiseOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical.window_physical_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_physical_pairing

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical.window_e7_physical_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_e7_physical_pointwise

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical
