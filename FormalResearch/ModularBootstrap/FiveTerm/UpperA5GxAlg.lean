module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelJac
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowJ32
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton
public import FormalResearch.ModularBootstrap.FiveTerm.UpperSmoothEnv
public import FormalResearch.ModularBootstrap.FiveTerm.VirasoroDatum
public import FormalResearch.ModularBootstrap.FiveTerm.DefectIdentity
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandTarget
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCombAmpPos

/-! # A5 step (3.2a): the exact algebra of `G_x - T`

With `a = windowCardyDensity`, `k = combAmp * Rdel`, `Θ = 1 - e^{-2^{2/3} τ_reg v}`, `Q = C_sub c^{-1/3} windowJ32Main(v, τ_reg)`, `v = κ σ̂`:
`G_x = a k Θ - a Q` (`gx_split`, exact: `combAmp * qSub = Q`), and the comparison term of the transform side is
`T = pw (C_pre c^{1/3} Mker - Q) = a (1 + r) (B' Θ - Q)` with `B' = C_pre c^{1/3} 2^{-1/3} √π v^{-1/2}` (`Cpre_mul_Mker`), `pw = a (1 + r)`.
Hence `G_x - T = a Θ (k - (1 + r) B') + a r Q` and, under the band clause `|B' - k| <= ε k`, `|r| <= ρ`:
`|G_x - T| <= a k Θ (ε + ρ (1 + ε)) + a ρ |Q|` (`gx_sub_T`).  Class: proved (exact algebra). -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxAlg

open UpperDesign UpperA5WindowDensity UpperA5ModelJac UpperA5WindowJ32 UpperA5WindowPhysical UpperA5WindowCardy
  UpperE1 UpperE2 UpperE3 OuterStrip FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.Upper.Comb

/-- General-weight `G_x^{(D)} = a (combAmp^{(D)} R) Θ - a (C_sub^{(D)} c^{-1/3} J_main)`, exactly
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem gx_splitOf (D : UpperDatum) (P : CutoffParams) {c x : ℝ}
    (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1) (hx : xiStar < x)
    (hv : 0 < kappaComb * sigmaHatOf D.toOuterTipDatum P c x) :
    GxOf D P c x =
      windowCardyDensityOf D c x * (combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) *
            (kappaComb * sigmaHatOf D.toOuterTipDatum P c x)))) -
        windowCardyDensityOf D c x * (D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
          windowJ32Main (kappaComb * sigmaHatOf D.toOuterTipDatum P c x) (tauReg P c (aOfX x))) := by
  have h := qSubOf_mul_combAmpOf D P c x (combAmpOf_pos D hδ0 hδ1 hx).ne'
  unfold GxOf YxOf windowJ32Main
  simp only [hv, ite_true]
  linear_combination (-windowCardyDensityOf D c x) * h

/-- `G_x = a (combAmp R) Θ - a (C_sub c^{-1/3} J_main)`, exactly. -/
theorem gx_split (P : CutoffParams) {c x : ℝ} (hx : xiStar < x) (hv : 0 < kappaComb * sigmaHat P c x) :
    Gx P c x = windowCardyDensity c x * (UpperDesign.combAmp (delta P c) x * Rdel (delta P c) x) *
        (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) * (kappaComb * sigmaHat P c x)))) -
      windowCardyDensity c x * (CsubUp x * c ^ (-(1 / 3) : ℝ) *
        windowJ32Main (kappaComb * sigmaHat P c x) (tauReg P c (aOfX x))) := by
  have h := qSub_mul_combAmp P c x (combAmp_pos (δ := delta P c) hx).ne'
  unfold Gx Yx windowJ32Main
  simp only [hv, ite_true]
  linear_combination (-windowCardyDensity c x) * h

/-- The abstract pointwise bound. -/
theorem gx_sub_T_abs {a k Θ Bp r Q ε ρ : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hΘ : 0 ≤ Θ)
    (hρ : 0 ≤ ρ) (hB : |k - Bp| ≤ ε * k) (hr : |r| ≤ ρ) :
    |a * k * Θ - a * Q - a * (1 + r) * (Bp * Θ - Q)| ≤
      a * k * Θ * (ε + ρ * (1 + ε)) + a * ρ * |Q| := by
  have hBp : |Bp| ≤ (1 + ε) * k := by
    have h1 : |Bp| ≤ |k| + |Bp - k| := by
      have := abs_sub_abs_le_abs_sub Bp k
      linarith only [this]
    rw [abs_sub_comm] at h1
    rw [abs_of_nonneg hk] at h1
    linarith only [h1, hB]
  have e : a * k * Θ - a * Q - a * (1 + r) * (Bp * Θ - Q) =
      a * Θ * ((k - Bp) - r * Bp) + a * r * Q := by ring
  rw [e]
  have h1 : |a * Θ * ((k - Bp) - r * Bp)| ≤ a * Θ * (ε * k + ρ * ((1 + ε) * k)) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg ha hΘ)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha hΘ)
    refine (abs_sub _ _).trans (add_le_add hB ?_)
    rw [abs_mul]
    exact mul_le_mul hr hBp (abs_nonneg _) hρ
  have h2 : |a * r * Q| ≤ a * ρ * |Q| := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr ha) (abs_nonneg _)
  calc |a * Θ * ((k - Bp) - r * Bp) + a * r * Q|
      ≤ |a * Θ * ((k - Bp) - r * Bp)| + |a * r * Q| := abs_add_le _ _
    _ ≤ a * Θ * (ε * k + ρ * ((1 + ε) * k)) + a * ρ * |Q| := add_le_add h1 h2
    _ = a * k * Θ * (ε + ρ * (1 + ε)) + a * ρ * |Q| := by ring

/-- Nonnegativity of `windowCardyDensityOf D` on `c > 0`, `x > 0` (`cts:upper-vac`, `ctu:V-exp`). -/
theorem cdOf_nonneg (D : UpperDatum) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    0 ≤ windowCardyDensityOf D c x := by
  unfold windowCardyDensityOf
  have hF := UpperDesign.FcOf_pos D hc
  have hQ : 0 < D.prob.nullPoly (Real.exp (-(4 * π * x))) := UpperA5WindowCardy.nullPoly_exp_pos D.prob hx
  have hS : 0 ≤ Real.sqrt (2 * π * (c * Lfun x)) := Real.sqrt_nonneg _
  positivity

theorem cd_nonneg {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : 0 ≤ windowCardyDensity c x := by
  rw [← windowCardyDensityOf_virasoro]
  exact cdOf_nonneg virasoroUpperDatum hc hx

/-- **General-weight `G_x^{(D)} - T^{(D)}`, concrete** (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem gx_sub_TOf (D : UpperDatum) (P : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x)
    (hv : 0 < kappaComb * sigmaHatOf D.toOuterTipDatum P c x) (hδ0 : 0 < delta P c)
    (hδ1 : delta P c ≤ 1 / 4) (hΘ : 0 ≤ tauReg P c (aOfX x)) (Cpre : ℝ → ℝ) {ε ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hband : |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
        (kappaComb * sigmaHatOf D.toOuterTipDatum P c x) ^ (-(1 / 2) : ℝ)) -
          combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x| ≤
      ε * (combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x))
    (hr : |windowCardyRelativeOf D c x| ≤ ρ) :
    |GxOf D P c x - windowPhysicalWeightOf D c x *
        (Cpre x * c ^ (1 / 3 : ℝ) *
            Mker (kappaComb * sigmaHatOf D.toOuterTipDatum P c x) (tauReg P c (aOfX x)) -
          D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
            windowJ32Main (kappaComb * sigmaHatOf D.toOuterTipDatum P c x) (tauReg P c (aOfX x)))| ≤
      windowCardyDensityOf D c x * (combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) *
            (kappaComb * sigmaHatOf D.toOuterTipDatum P c x)))) *
          (ε + ρ * (1 + ε)) +
        windowCardyDensityOf D c x * ρ * |D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
          windowJ32Main (kappaComb * sigmaHatOf D.toOuterTipDatum P c x) (tauReg P c (aOfX x))| := by
  have hxp : 0 < x := xiStar_pos.trans hx
  have hδlt1 : delta P c < 1 := by linarith
  have hRd := (UpperE1.Rdel_facts (δ := delta P c) hx hδ0 hδ1).1
  have hk : 0 ≤ combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x :=
    mul_nonneg (combAmpOf_pos D hδ0 hδlt1 hx).le hRd.le
  have hΘ' : 0 ≤ 1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) *
      (kappaComb * sigmaHatOf D.toOuterTipDatum P c x))) := by
    refine sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    have : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have := mul_nonneg (mul_nonneg this hΘ) hv.le
    linarith only [this]
  have h := gx_sub_T_abs
    (Q := D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
      windowJ32Main (kappaComb * sigmaHatOf D.toOuterTipDatum P c x) (tauReg P c (aOfX x)))
    (cdOf_nonneg D hc hxp) hk hΘ' hρ (by rw [abs_sub_comm]; exact hband) hr
  rw [gx_splitOf D P hδ0 hδlt1 hx hv, windowPhysicalWeightOf, Cpre_mul_Mker]
  exact h

/-- **`G_x - T`, concrete.**  `T = pw (C_pre c^{1/3} Mker - C_sub c^{-1/3} J_main)` (the comparison of the E4 transform side),
under the E4 band clause (relative error `ε`), `|r| <= ρ` for the Cardy relative factor and `Θ >= 0`. -/
theorem gx_sub_T (P : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x)
    (hv : 0 < kappaComb * sigmaHat P c x) (hδ0 : 0 < delta P c) (hδ1 : delta P c ≤ 1 / 4)
    (hΘ : 0 ≤ tauReg P c (aOfX x)) (Cpre : ℝ → ℝ) {ε ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hband : |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
        (kappaComb * sigmaHat P c x) ^ (-(1 / 2) : ℝ)) - UpperDesign.combAmp (delta P c) x * Rdel (delta P c) x| ≤
      ε * (UpperDesign.combAmp (delta P c) x * Rdel (delta P c) x))
    (hr : |windowCardyRelative c x| ≤ ρ) :
    |Gx P c x - windowPhysicalWeight c x *
        (Cpre x * c ^ (1 / 3 : ℝ) * Mker (kappaComb * sigmaHat P c x) (tauReg P c (aOfX x)) -
          CsubUp x * c ^ (-(1 / 3) : ℝ) *
            windowJ32Main (kappaComb * sigmaHat P c x) (tauReg P c (aOfX x)))| ≤
      windowCardyDensity c x * (UpperDesign.combAmp (delta P c) x * Rdel (delta P c) x) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) * (kappaComb * sigmaHat P c x)))) *
          (ε + ρ * (1 + ε)) +
        windowCardyDensity c x * ρ * |CsubUp x * c ^ (-(1 / 3) : ℝ) *
          windowJ32Main (kappaComb * sigmaHat P c x) (tauReg P c (aOfX x))| := by
  have h := gx_sub_TOf virasoroUpperDatum P hc hx
    (by rwa [virasoroUpperDatum_toOuterTipDatum, sigmaHatOf_virasoro P c hx.le])
    hδ0 hδ1 hΘ Cpre hρ
    (by
      rw [virasoroUpperDatum_toOuterStripDatum, combAmpOf_virasoro,
        virasoroUpperDatum_toOuterTipDatum, sigmaHatOf_virasoro P c hx.le]
      exact hband)
    (by rwa [windowCardyRelativeOf_virasoro])
  rwa [GxOf_virasoro P c hx.le, windowPhysicalWeightOf_virasoro, windowCardyDensityOf_virasoro,
    virasoroUpperDatum_toOuterStripDatum, combAmpOf_virasoro,
    virasoroUpperDatum_toOuterTipDatum, sigmaHatOf_virasoro P c hx.le,
    virasoroUpperDatum_CsubUp] at h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxAlg.gx_splitOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gx_splitOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxAlg.gx_sub_TOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gx_sub_TOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxAlg.gx_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gx_split

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxAlg.gx_sub_T_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gx_sub_T_abs

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxAlg.gx_sub_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gx_sub_T

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxAlg
