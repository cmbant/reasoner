module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombSide
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelX
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Chi1Le
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5CoreGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10GW

/-!
# General-weight A5 comb side of the window term (`cts:upper-vac`, `ctu:upper-transfer`)

Assembles the full comb side of the A5 window term over any `(D, T)` with `ThermalMatches D T` and
instantiates it unconditionally at `(gwUpperDatum prob, gwTipThermalDatum prob)` for every
`prob : FixedWeightProblem`:

* `gw_window_comb_side`: unconditional `C14CombSideOf (gwUpperDatum prob) (gwTipThermalDatum prob)`
  (the `H1` input of `window_of_parts`), discharging `gw_thermalMatches`, `gw_e7`, `gw_e8`,
  `gw_e8vi`, and `gw_e10`;
* `WindowCombPackageOf D T τ0 a0 T1` / `window_comb_package_ofOf` / `window_comb_packageOf` /
  `gw_window_comb_package`: simultaneously packages `C14CombSideOf D T`, `SiteModelOutOf D T`, and
  all six comb hypotheses (`hwC`, `hrad`, `hwin`, `hchi`, `hGint`, `hSum`) consumed by
  `UpperA5HatGW.WindowHatSideOf D T τ0 T1`;
* Concrete checks at `probW2Q1` (`w = 2, Q ≡ 1`, where `c₀* > 0`) and
  `probFracMu` (`w = 1, m = 1, μ = 1/8 < 1/4`).
-/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5CombGW

open UpperDesign OuterStrip UpperE1 UpperE8 UpperE10
open UpperA5WindowDensity UpperA5WindowCombSide UpperA5WindowSiteModel UpperA5WindowShell
open UpperA5ModelX UpperA5ModelJac UpperA5Chi1Le
open FormalResearch.Special FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.GeneralWeight FormalResearch.ModularBootstrap.Upper.Ramped

/-! ### 1. General-weight monotonicity and charge-smallness helpers -/

/-- `SiteModelOutOf` is monotone in both constants for `c ≥ 1`. -/
theorem SiteModelOutOf_mono {D : UpperDatum} {T : TipThermalDatum D.toOuterTipDatum}
    {τ0 a0 rs C C₁ C' C₁' : ℝ} {P : UpperParams} {c d : ℝ}
    (hc : 1 ≤ c) (hC : C ≤ C₁) (hC' : C' ≤ C₁')
    (h : SiteModelOutOf D T τ0 a0 rs C C' P c d) :
    SiteModelOutOf D T τ0 a0 rs C₁ C₁' P c d := by
  have hε : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c :=
    mul_nonneg (Real.rpow_nonneg (by linarith only [hc]) _) (Real.log_nonneg hc)
  obtain ⟨A, g1, Mw, Km, Kw, mt, W, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17⟩ := h
  exact ⟨A, g1, Mw, Km, Kw, mt, W, h0, h1.trans hC, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, fun t ht1 ht2 => (h15 t ht1 ht2).trans (mul_le_mul_of_nonneg_right hC' hε), h16,
    h17.trans (mul_le_mul_of_nonneg_right hC' hε)⟩

private theorem d_small_hundredth {Dv c : ℝ} (hD : 0 < Dv) (hc1 : 1 ≤ c) (hcD : 300 * Dv ≤ c) :
    Dv * c ^ (-(4 / 3) : ℝ) * Real.log c ≤ 1 / 100 := by
  have hc0 : 0 < c := by linarith only [hc1]
  have hlog : Real.log c ≤ 3 * c ^ (1 / 3 : ℝ) := by
    have := Real.log_le_rpow_div hc0.le (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [div_div_eq_mul_div, div_one] at this
    linarith only [this]
  have h1 : c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c⁻¹ := by
    rw [← Real.rpow_add hc0, show (-(4 / 3) : ℝ) + 1 / 3 = -1 by norm_num, Real.rpow_neg_one]
  have h2 : 0 ≤ c ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  calc Dv * c ^ (-(4 / 3) : ℝ) * Real.log c ≤ Dv * c ^ (-(4 / 3) : ℝ) * (3 * c ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 3 * Dv * c⁻¹ := by rw [← h1]; ring
    _ ≤ 1 / 100 := by
        rw [mul_inv_le_iff₀ hc0]; linarith only [hcD]

/-! ### 2. Full comb-side package (H1 + SiteModelOutOf + all 6 comb inputs of WindowHatSideOf) -/

/-- **Complete comb-side window package over `(D, T)`** (`cts:upper-vac`, `ctu:upper-transfer`):
simultaneously supplies `C14CombSideOf D T` (the `H1` input of `window_of_parts`),
`SiteModelOutOf D T τ0 a0` (consumed by `FinitePartWindowOf`), and all six comb hypotheses
(`hwC`, `hrad`, `hwin`, `hchi`, `hGint`, `hSum`) consumed by `UpperA5HatGW.WindowHatSideOf D T τ0 T1`. -/
def WindowCombPackageOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (τ0 a0 T1 : ℝ) (rs C C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let lo := xiStar - rs
  let hi := xsplitOf D.toOuterTipDatum P0 c
  let S := ∑ n ∈ Finset.Icc 2 (Nsplit P0 c),
    windowCombWeightOf D.toOuterTipDatum T P0 c
      (chiTildeOf D.toOuterTipDatum P0 c n) * Pi0Of D P c n
  C14CombSideOf D T rs C' P c d ∧
  SiteModelOutOf D T τ0 a0 rs C C' P c d ∧
  (∀ x : ℝ, xiStar < x → x ≤ hi →
    |windowCombWeightOf D.toOuterTipDatum T P0 c x| ≤ C) ∧
  (∀ x : ℝ, lo ≤ x → x ≤ hi →
    |kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x| < kappaComb * τ0 / (2 * lam c)) ∧
  (∀ t : ℝ, 2 ≤ t → t ≤ (Nsplit P0 c : ℝ) →
    lo ≤ chiTildeOf D.toOuterTipDatum P0 c t ∧
    chiTildeOf D.toOuterTipDatum P0 c t ≤ hi ∧
    sigmaHatOf D.toOuterTipDatum P0 c (chiTildeOf D.toOuterTipDatum P0 c t) = airySite t) ∧
  chi1Of D.toOuterTipDatum P0 c d ≤ chiTildeOf D.toOuterTipDatum P0 c T1 ∧
  IntervalIntegrable (GxOf D P0 c) volume
    (chiTildeOf D.toOuterTipDatum P0 c T1)
    (chiTildeOf D.toOuterTipDatum P0 c (Nsplit P0 c : ℝ)) ∧
  |S - ∫ x in chiTildeOf D.toOuterTipDatum P0 c T1..chiTildeOf D.toOuterTipDatum P0 c (Nsplit P0 c : ℝ),
    GxOf D P0 c x| ≤ C' * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- **Full comb-side window package from the datum contracts** (`cts:upper-vac`,
`ctu:upper-transfer`): given `ThermalMatches D T`, `E7Of D`, `E8Of D`, `E8viOf D`, and
`E10Of D.toOuterTipDatum T`, produces uniform `τ0 > 0`, `a0 ≥ 1`, `T1 ≥ 2`, and
`UniformEstBuf (WindowCombPackageOf D T τ0 a0 T1)`. -/
theorem window_comb_package_ofOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (hT : ThermalMatches D T)
    (h7 : UpperE7.E7Of D) (h8 : E8Of D) (h8vi : E8viOf D) (h10 : E10Of D.toOuterTipDatum T) :
    ∃ τ0 a0 T1 : ℝ, 0 < τ0 ∧ 1 ≤ a0 ∧ 2 ≤ T1 ∧
      UniformEstBuf (WindowCombPackageOf D T τ0 a0 T1) := by
  have hcomb := window_comb_side_ofOf D T hT h7 h8 h8vi h10
  obtain ⟨τ0, hτ0, a0, ha0, hsite⟩ := window_site_model_ofOf D T h10
  obtain ⟨T1, hT1, hmx⟩ := model_to_xOf_unif D T hτ0 a0
  refine ⟨τ0, a0, T1, hτ0, ha0, hT1, ?_⟩
  have A1 := UniformEstBuf.plus hcomb
  have A2 := UniformEstBuf.plus hsite
  have hall := UniformEstBuf.and A1 A2 MonoSt.plus MonoSt.plus
  refine UniformEstBuf.bind' hall ?_
  refine ⟨1, one_pos, fun rs hrs _ => ⟨⟨kTip / 10, fun _ => 0, 0, 0⟩,
    by have := kTip_pos; positivity, fun P₀ hP₀ C₁ hC₁ => ⟨C₁, hC₁, fun P hP _ C₁' hC₁' => ?_⟩⟩⟩
  have hν : P.toCutoffParams.ν0 ≤ kTip / 10 := hP ▸ hP₀.1
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  obtain ⟨K, c0m, hK, hmx'⟩ := hmx P hν
  obtain ⟨c1χ, hc1χ, hχ⟩ := chi1_le_chiTildeOf D T P
  refine ⟨C₁' + K * (C₁ * C₁'), by positivity, fun Dv hDv => ?_⟩
  refine ⟨max (max c0m c1χ) (max (300 * Dv) 1), fun c hc d hd hS => ?_⟩
  have hcm : c0m ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcχ : c1χ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc300 : 300 * Dv ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc1]
  have hε0 : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c :=
    mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.log_nonneg hc1)
  have hd1 : |d| ≤ 1 / 100 := hd.trans (d_small_hundredth hDv hc1 hc300)
  obtain ⟨⟨_, Cb', -, -, hCb'0, hCb'le, hcombS⟩, ⟨Cm, Cm', hCm0, hCmle, hCm'0, hCm'le, hsiteS⟩⟩ := hS
  have hC'ge : C₁' ≤ C₁' + K * (C₁ * C₁') := le_add_of_nonneg_right (by positivity)
  have hsiteS' : SiteModelOutOf D T τ0 a0 rs C₁ (C₁' + K * (C₁ * C₁')) P c d :=
    SiteModelOutOf_mono hc1 hCmle (hCm'le.trans hC'ge) hsiteS
  obtain ⟨hwC, hrad, hwin⟩ := hsiteS'.comb_hypotheses hrs
  obtain ⟨hξ, hT1N, hGint, hSum⟩ := hmx' c hcm rs Cm Cm' d hsiteS
  have hchi := hχ c hcχ d hd1 T1 hT1 hT1N hsiteS hξ
  have hcomb' : C14CombSideOf D T rs (C₁' + K * (C₁ * C₁')) P c d :=
    hcombS.trans (mul_le_mul_of_nonneg_right (hCb'le.trans hC'ge) hε0)
  have hSum' :
      |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
          windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
            (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * Pi0Of D P c n -
        ∫ x in chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1..chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
          GxOf D P.toCutoffParams c x| ≤
        (C₁' + K * (C₁ * C₁')) * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
    refine hSum.trans (mul_le_mul_of_nonneg_right ?_ hε0)
    have hprod : Cm * Cm' ≤ C₁ * C₁' := mul_le_mul hCmle hCm'le hCm'0 hC₁0
    have hKprod : K * (Cm * Cm') ≤ K * (C₁ * C₁') := mul_le_mul_of_nonneg_left hprod hK
    linarith only [hCm'le, hKprod]
  exact ⟨hcomb', hsiteS', hwC, hrad, hwin, hchi, hGint, hSum'⟩

/-- **Unconditional comb-side window package over any `(D, T)` with `ThermalMatches D T`**
(`cts:upper-vac`, `ctu:upper-transfer`), discharging `UpperE7.e7Of`, `UpperE8.e8Of`,
`UpperE8.e8viOf`, and `UpperE10.e10Of`. -/
theorem window_comb_packageOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (hT : ThermalMatches D T) :
    ∃ τ0 a0 T1 : ℝ, 0 < τ0 ∧ 1 ≤ a0 ∧ 2 ≤ T1 ∧
      UniformEstBuf (WindowCombPackageOf D T τ0 a0 T1) :=
  window_comb_package_ofOf D T hT (UpperE7.e7Of D) (UpperE8.e8Of D) (UpperE8.e8viOf D)
    (UpperE10.e10Of D.toOuterTipDatum T)

/-! ### 3. Unconditional general-weight headlines (`gw_window_comb_side`, `gw_window_comb_package`) -/

/-- **Unconditional comb side of the A5 window term at general fixed weight** (`cts:upper-vac`,
`ctu:upper-transfer`): instantiates `window_comb_side_ofOf` at `(gwUpperDatum prob,
gwTipThermalDatum prob)` from `gw_thermalMatches`, `gw_e7`, `gw_e8`, `gw_e8vi`, and `gw_e10` for
every `prob : FixedWeightProblem`. -/
theorem gw_window_comb_side (prob : FixedWeightProblem) :
    UniformEstBuf fun rs _ C P c d =>
      C14CombSideOf (gwUpperDatum prob) (gwTipThermalDatum prob) rs C P c d :=
  window_comb_side_ofOf (gwUpperDatum prob) (gwTipThermalDatum prob)
    (UpperA5CoreGW.gw_thermalMatches prob)
    (UpperE7GW.gw_e7 prob) (UpperE8GW.gw_e8 prob) (UpperE8GW.gw_e8vi prob)
    (UpperE10.gw_e10 prob)

/-- **Unconditional full comb-side window package at general fixed weight** (`cts:upper-vac`,
`ctu:upper-transfer`): simultaneously supplies `C14CombSideOf`, `SiteModelOutOf`, and all six
comb hypotheses (`hwC`, `hrad`, `hwin`, `hchi`, `hGint`, `hSum`) consumed by `gw_window_hat_side`
for every `prob : FixedWeightProblem`. -/
theorem gw_window_comb_package (prob : FixedWeightProblem) :
    ∃ τ0 a0 T1 : ℝ, 0 < τ0 ∧ 1 ≤ a0 ∧ 2 ≤ T1 ∧
      UniformEstBuf (WindowCombPackageOf (gwUpperDatum prob) (gwTipThermalDatum prob) τ0 a0 T1) :=
  window_comb_package_ofOf (gwUpperDatum prob) (gwTipThermalDatum prob)
    (UpperA5CoreGW.gw_thermalMatches prob)
    (UpperE7GW.gw_e7 prob) (UpperE8GW.gw_e8 prob) (UpperE8GW.gw_e8vi prob)
    (UpperE10.gw_e10 prob)

/-! ### 4. Concrete exercises at `probW2Q1` (`w = 2, Q ≡ 1`) and `probFracMu` (`w = 1, m = 1, μ = 1/8`) -/

/-- Concrete check at `w = 2, Q ≡ 1` (`c₀* > 0`): unconditional comb side of the A5 window term. -/
theorem probW2Q1_window_comb_side :
    UniformEstBuf fun rs _ C P c d =>
      C14CombSideOf (gwUpperDatum probW2Q1) (gwTipThermalDatum probW2Q1) rs C P c d :=
  gw_window_comb_side probW2Q1

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional comb side of the A5 window term. -/
theorem probFracMu_window_comb_side :
    UniformEstBuf fun rs _ C P c d =>
      C14CombSideOf (gwUpperDatum probFracMu) (gwTipThermalDatum probFracMu) rs C P c d :=
  gw_window_comb_side probFracMu

/-- Concrete check at `w = 2, Q ≡ 1` (`c₀* > 0`): unconditional full comb-side window package. -/
theorem probW2Q1_window_comb_package :
    ∃ τ0 a0 T1 : ℝ, 0 < τ0 ∧ 1 ≤ a0 ∧ 2 ≤ T1 ∧
      UniformEstBuf (WindowCombPackageOf (gwUpperDatum probW2Q1) (gwTipThermalDatum probW2Q1) τ0 a0 T1) :=
  gw_window_comb_package probW2Q1

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional full comb-side window package. -/
theorem probFracMu_window_comb_package :
    ∃ τ0 a0 T1 : ℝ, 0 < τ0 ∧ 1 ≤ a0 ∧ 2 ≤ T1 ∧
      UniformEstBuf (WindowCombPackageOf (gwUpperDatum probFracMu) (gwTipThermalDatum probFracMu) τ0 a0 T1) :=
  gw_window_comb_package probFracMu

/-! ### 5. Dependency checks on all headlines -/

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CombGW.window_comb_package_ofOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_comb_package_ofOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CombGW.window_comb_packageOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_comb_packageOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CombGW.gw_window_comb_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_window_comb_side

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CombGW.gw_window_comb_package' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_window_comb_package

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CombGW.probW2Q1_window_comb_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_window_comb_side

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CombGW.probFracMu_window_comb_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_window_comb_side

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CombGW.probW2Q1_window_comb_package' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_window_comb_package

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5CombGW.probFracMu_window_comb_package' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_window_comb_package

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5CombGW
