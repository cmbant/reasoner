module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatumGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPw

/-!
# General-weight A5 Cardy window objects and density-amplitude invariance (`cts:upper-vac`, `ctu:main`)

Instantiates the A5 Cardy window objects, normalisations, exact density-amplitude invariance,
transform slit-integral invariance, `C¹` relative Cardy error, and window weight jets at
`(gwUpperDatum prob, gwTipThermalDatum prob)` for every fixed-weight problem
`prob : FixedWeightProblem`, and exercises them concretely at:

* `probW2Q1` (`w = 2, Q ≡ 1`, where `c₁(δ) < 0`);
* `probFracMu` (`w = 1, m = 1, μ = 1/8 < 1/4`, where `gwDecayRateX = π / 4 < π`).
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW

open UpperDesign OuterStrip UpperE3 UpperE10
open UpperA5Slit UpperA5Density UpperA5WindowDensity UpperA5WindowCardy UpperA5WindowPhysical
open UpperA5FPI2Def UpperA5FPPwF UpperA5HatPw
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.GeneralWeight
open FormalResearch.ModularBootstrap.Mixtures FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

/-! ### 1. Compatibility of `gwUpperDatum prob` and `gwTipThermalDatum prob` -/

/-- For every fixed-weight problem `prob`, `gwTipThermalDatum prob` matches `tipThermalOf (gwUpperDatum prob)`
on `(0, ∞)` (`ctu:moduli`, `ctu:tip-kernel` (2)). -/
theorem gw_thermalMatches (prob : FixedWeightProblem) :
    ThermalMatches (gwUpperDatum prob) (gwTipThermalDatum prob) := by
  intro x _
  change tipThermalProbReal prob x = tipThermalOf (gwUpperDatum prob) x
  unfold tipThermalProbReal tipThermalOf nullAmp
  simp only [gwUpperDatum_prob, show ∀ y : ℝ, -4 * π * y = -(4 * π * y) by intro y; ring]

/-! ### 2. General-weight A5 core theorems at every `prob : FixedWeightProblem` -/

/-- General-weight band density identity before inserting the slit modulus (`cts:upper-vac`, `ctu:moduli`). -/
theorem gw_bandAmplitude_cardy (prob : FixedWeightProblem) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    2 / yOfX x ^ 3 * ((2 * x) ^ (prob.w - 1) * prob.nullPoly (Real.exp (-(4 * π * x)))) /
        √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcOf (gwUpperDatum prob) c =
      c ^ (-(1 / 3) : ℝ) / cStar * alphaC *
        (WslitWA prob.w (nullAmp prob) (yOfX x) / yOfX x ^ 2 * slitJacobian (yOfX x)) :=
  bandAmplitude_cardyOf (gwUpperDatum prob) hc hx

/-- **Exact slit weight-invariance** (`cts:upper-vac`, `ctu:moduli`, `ctu:upper-transfer`):
for every fixed-weight problem `prob`, `c > 0`, `δ : ℝ`, and `x > ξ_*`, the product of the
general-weight Cardy window density and the general-weight comb amplitude equals the Virasoro product. -/
theorem gw_density_combAmp_invariant (prob : FixedWeightProblem) {c δ x : ℝ}
    (hc : 0 < c) (hx : xiStar < x) :
    windowCardyDensityOf (gwUpperDatum prob) c x * combAmpOf (gwOuterStripDatum prob) δ x =
      windowCardyDensity c x * combAmp δ x :=
  density_combAmp_invariant (gwUpperDatum prob) hc hx

/-- General-weight comb prefactor normalisation in the unshifted Langer coordinate on `x > 0`
(`cts:upper-vac`, `ctu:tip-kernel` (2)). -/
theorem gw_window_comb_normalization (prob : FixedWeightProblem) (P : CutoffParams) {c x : ℝ}
    (hc : 0 < c) (hx : 0 < x) :
    windowCardyDensityOf (gwUpperDatum prob) c x * windowPrefOf (gwOuterTipDatum prob) P c x =
      windowCombWeightOf (gwOuterTipDatum prob) (gwTipThermalDatum prob) P c x *
        (kappaComb * deriv langerTau x / lam c) :=
  window_comb_normalizationOf (gwUpperDatum prob) (gwTipThermalDatum prob)
    (gw_thermalMatches prob) P hc hx

/-- Across-the-tip invariance of the full geometric comb weight (`ctu:tip-kernel` (2)):
on a neighbourhood `|langerTau x| < r` of `ξ_*` (including the lobe `x < ξ_*`),
`windowCombWeightOf` at `(gwOuterTipDatum prob, gwTipThermalDatum prob)` equals `windowCombWeight`. -/
theorem gw_windowCombWeight_eq_virasoro (prob : FixedWeightProblem) :
    ∃ r : ℝ, 0 < r ∧ ∀ (P : CutoffParams) (c x : ℝ), 0 < delta P c → delta P c < 1 / 4 →
      0 < x → |langerTau x| < r →
      windowCombWeightOf (gwOuterTipDatum prob) (gwTipThermalDatum prob) P c x =
        UpperA5WindowCombQuad.windowCombWeight P c x :=
  windowCombWeightOf_eq_virasoro (gwOuterTipDatum prob) (gwTipThermalDatum prob)

/-- General-weight unshifted leading transform term has the exact weight-free `q`-primitive at the tip
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem gw_window_transform_slit_integral (prob : FixedWeightProblem) :
    ∃ r : ℝ, 0 < r ∧ ∀ {c s : ℝ}, 0 < c → xiStar < s → s - xiStar < r →
      IntegrableOn (transformWindowModelOf (gwUpperDatum prob) c) (Ioc xiStar s) ∧
      (∫ x in Ioc xiStar s, transformWindowModelOf (gwUpperDatum prob) c x) =
        c ^ (-(1 / 3) : ℝ) / cStar * alphaC * (4 * yOfX s / (1 + yOfX s ^ 2)) :=
  window_transform_slit_integralOf (gwUpperDatum prob)

/-- General-weight `C¹` `O(c⁻¹)` bound on the relative Cardy error on compact `[a, b] ⊂ (0, ∞)`
(`cts:upper-vac`, `n1:L4`(f)). -/
theorem gw_window_cardy_c1 (prob : FixedWeightProblem) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C c₀ : ℝ, 0 < C ∧ 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      ∀ x ∈ Icc a b, DifferentiableAt ℝ (windowCardyRelativeOf (gwUpperDatum prob) c) x ∧
        |windowCardyRelativeOf (gwUpperDatum prob) c x| +
          |deriv (windowCardyRelativeOf (gwUpperDatum prob) c) x| ≤ C / c :=
  window_cardy_c1Of (gwUpperDatum prob) ha hab

/-- General-weight `C¹` bounds on `F = pw C_pre c^{1/3}` on compact `[a, b] ⊂ (0, ∞)`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem gw_F_bounds (prob : FixedWeightProblem) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ K c0 : ℝ, 0 < K ∧ 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ∀ {Cpre : ℝ → ℝ}, ContDiff ℝ 1 Cpre → ∀ {B C' : ℝ},
      ∀ x ∈ Icc a b, |Cpre x| ≤ B → |deriv Cpre x| ≤ C' →
        HasDerivAt (fun x => windowPhysicalWeightOf (gwUpperDatum prob) c x * Cpre x * c ^ (1 / 3 : ℝ))
          (deriv (fun x => windowPhysicalWeightOf (gwUpperDatum prob) c x * Cpre x * c ^ (1 / 3 : ℝ)) x) x ∧
        |windowPhysicalWeightOf (gwUpperDatum prob) c x * Cpre x * c ^ (1 / 3 : ℝ)| ≤ K * B ∧
        |deriv (fun x => windowPhysicalWeightOf (gwUpperDatum prob) c x * Cpre x * c ^ (1 / 3 : ℝ)) x| ≤
          K * (B + C') :=
  F_boundsOf (gwUpperDatum prob) ha hab

/-- General-weight jets of the physical weight `pw = cd (1 + r)` on `[x_0, X]`, `0 < x_0`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem gw_pw_jets (prob : FixedWeightProblem) {x0 X : ℝ} (hx0 : 0 < x0) (hX : x0 ≤ X) :
    ∃ Apw Pd c1 : ℝ, 0 ≤ Apw ∧ 0 ≤ Pd ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc x0 X,
      HasDerivAt (windowPhysicalWeightOf (gwUpperDatum prob) c)
        (deriv (windowPhysicalWeightOf (gwUpperDatum prob) c) x) x ∧
      |windowPhysicalWeightOf (gwUpperDatum prob) c x| ≤ Apw * c ^ (-(1 / 3) : ℝ) ∧
      |deriv (windowPhysicalWeightOf (gwUpperDatum prob) c) x| ≤ Pd * c ^ (-(1 / 3) : ℝ) :=
  pw_jetsOf (gwUpperDatum prob) hx0 hX

/-! ### 3. Concrete exercises: `w = 2, Q ≡ 1` (`c₁(δ) < 0`) and `μ = 1 / 8 < 1 / 4` -/

/-- Slit density-amplitude invariance exercised at `w = 2, Q ≡ 1`. -/
theorem probW2Q1_density_combAmp_invariant {c δ x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    windowCardyDensityOf (gwUpperDatum probW2Q1) c x * combAmpOf (gwOuterStripDatum probW2Q1) δ x =
      windowCardyDensity c x * combAmp δ x :=
  gw_density_combAmp_invariant probW2Q1 hc hx

/-- `C¹` relative Cardy error bound exercised at `w = 2, Q ≡ 1`. -/
theorem probW2Q1_window_cardy_c1 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C c₀ : ℝ, 0 < C ∧ 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      ∀ x ∈ Icc a b, DifferentiableAt ℝ (windowCardyRelativeOf (gwUpperDatum probW2Q1) c) x ∧
        |windowCardyRelativeOf (gwUpperDatum probW2Q1) c x| +
          |deriv (windowCardyRelativeOf (gwUpperDatum probW2Q1) c) x| ≤ C / c :=
  gw_window_cardy_c1 probW2Q1 ha hab

/-- Slit density-amplitude invariance exercised at `w = 1, m = 1, μ = 1 / 8 < 1 / 4`. -/
theorem probFracMu_density_combAmp_invariant {c δ x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    windowCardyDensityOf (gwUpperDatum probFracMu) c x * combAmpOf (gwOuterStripDatum probFracMu) δ x =
      windowCardyDensity c x * combAmp δ x :=
  gw_density_combAmp_invariant probFracMu hc hx

/-- `C¹` relative Cardy error bound exercised at `w = 1, m = 1, μ = 1 / 8 < 1 / 4`. -/
theorem probFracMu_window_cardy_c1 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C c₀ : ℝ, 0 < C ∧ 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      ∀ x ∈ Icc a b, DifferentiableAt ℝ (windowCardyRelativeOf (gwUpperDatum probFracMu) c) x ∧
        |windowCardyRelativeOf (gwUpperDatum probFracMu) c x| +
          |deriv (windowCardyRelativeOf (gwUpperDatum probFracMu) c) x| ≤ C / c :=
  gw_window_cardy_c1 probFracMu ha hab

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW.gw_thermalMatches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_thermalMatches

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW.gw_bandAmplitude_cardy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_bandAmplitude_cardy

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW.gw_density_combAmp_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_density_combAmp_invariant

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW.gw_window_comb_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_window_comb_normalization

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW.gw_windowCombWeight_eq_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_windowCombWeight_eq_virasoro

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW.gw_window_transform_slit_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_window_transform_slit_integral

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW.gw_window_cardy_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_window_cardy_c1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW.gw_F_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_F_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW.gw_pw_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_pw_jets

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW.probW2Q1_density_combAmp_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_density_combAmp_invariant

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW.probW2Q1_window_cardy_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_window_cardy_c1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW.probFracMu_density_combAmp_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_density_combAmp_invariant

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW.probFracMu_window_cardy_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_window_cardy_c1

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW
