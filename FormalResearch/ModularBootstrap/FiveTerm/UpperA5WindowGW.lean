module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowOf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5CombGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinalOf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandGW

/-!
# A5 top: the datum window assembly and the unconditional vacuum estimate (`cts:upper-vac`, `ctu:main`)

Assembles the three window packages of A5 over a datum `D : UpperDatum` and `T : TipThermalDatum D.toOuterTipDatum`:

* the comb package `WindowCombPackageOf D T τ0 a0 T1` (`UpperA5CombGW`: the comb side `H1`, the site model, the six comb hypotheses),
* the Hankel side `WindowHatSideOf D T τ0 T1` (`UpperA5HatGW`: the window split, `C_pre`, the comparison `H2`),
* the finite part `FinitePartWindowOf D T τ0` (`UpperA5FPFinalOf`: `H3`),

into the window clause `C14WindowOf D` (`window_of_packages`, the datum form of `UpperA5WindowOf.c14_window_of`), then with the band
reduction `UpperA5Assemble.c14_vacuum_of_windowOf` into the vacuum estimate `C14VacuumOf D` (`c14_vacuumOf`), and instantiates it
unconditionally at `gwUpperDatum prob` (`gw_c14_window`, `gw_c14_vacuum`), checked at `probW2Q1` and `probFracMu`.

Quantifier alignment: the comb package is a `UniformEstBuf` whose constants `(C, C')` become the weight bound `Cm` of the Hankel side and of
`FPSite` and the buffer `Bmx` of the sample-sum comparison; the window constant is `C' + (K + C') + K₄`, with `K` the Hankel-side constant
(after `P`, `Cm`) and `K₄` the finite-part constant (after `P`, `rs`, `CE`, `Cm`, `KC0`).  No reordering lemma was needed.
Class: proved.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowGW

open UpperDesign OuterStrip UpperE1 UpperE10 UpperA5WinFP UpperA5WindowOf UpperA5WindowPhysical UpperA5WindowDensity
  UpperA5WindowCombSide UpperA5WindowSiteModel UpperA5WindowShell UpperA5CombGW UpperA5HatGW UpperA5Reduce
  UpperA5Assemble UpperA5FPFinalOf
open FormalResearch.Special FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.GeneralWeight
  FormalResearch.ModularBootstrap.Mixtures FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Ramped

/-- Pure bookkeeping, abstract in the window split: if `W = u - h`, `nh = -h`, and the comb side, the Hankel side and the finite part
estimate `u + d ≈ S + J`, `S + nh ≈ L`, `J + L ≈ sv`, then `W + d ≈ sv` with the sum of the three errors.  This is the datum form of
`UpperA5WinFP.window_of_parts` (which has this proof with the Virasoro objects). -/
theorem window_parts_core {W u h nh d S J L sv B1 B2 B3 : ℝ} (hW : W = u - h) (hnh : nh = -h)
    (H1 : |u + d - (S + J)| ≤ B1) (H2 : |S + nh - L| ≤ B2) (H3 : |J + L - sv| ≤ B3) :
    |W + d - sv| ≤ B1 + B2 + B3 := by
  subst hW hnh
  rw [abs_le] at H1 H2 H3 ⊢
  constructor <;> linarith only [H1.1, H1.2, H2.1, H2.2, H3.1, H3.2]

/-- `FPSite` is the projection of `SiteModelOutOf D T` (the fields the finite-part estimate uses). -/
theorem fpSite_of_siteModelOutOf {D : UpperDatum} {T : TipThermalDatum D.toOuterTipDatum} {τ0 a0 rs C C' : ℝ}
    {P : UpperParams} {c d : ℝ} (hS : SiteModelOutOf D T τ0 a0 rs C C' P c d) :
    FPSite τ0 rs C P.toCutoffParams c (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
      (xsplitOf D.toOuterTipDatum P.toCutoffParams c) (windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c) := by
  obtain ⟨A, g1, Mw, Km, Kw, mt, Wf, hMw0, hMwC, -, -, hNR, hσR, hAd, hAb, hAid, hg1, hTay, -⟩ := hS
  exact ⟨A, g1, Mw, hMw0, hMwC, hNR, hσR, hAd, hAb, hAid, hg1, hTay⟩

/-- **The datum window assembly** (`cts:upper-vac`, `ctu:upper-transfer`): the comb package, the Hankel side and the finite part give
the window clause `C14WindowOf D`. -/
theorem window_of_packages (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum) {τ0 a0 T1 : ℝ}
    (hpkg : UniformEstBuf (WindowCombPackageOf D T τ0 a0 T1))
    (hhat : WindowHatSideOf D T τ0 T1) (hfp : FinitePartWindowOf D T τ0) :
    UniformEstBuf fun rs _ C P c d => C14WindowOf D rs C P c d := by
  obtain ⟨rg, hrg, hhat⟩ := hhat
  obtain ⟨rg4, ν1, hrg4, hν1, hfp'⟩ := hfp
  refine UniformEstBuf.bind' hpkg ⟨min rg rg4, lt_min hrg hrg4, fun rs hrs hrsr => ?_⟩
  obtain ⟨Rh, hRh, hhat⟩ := hhat rs hrs (hrsr.trans (min_le_left _ _))
  have hrs4 : rs ≤ rg4 := hrsr.trans (min_le_right _ _)
  let Rx : ParamRange := ⟨ν1, fun _ => 0, 0, 0⟩
  refine ⟨joinR Rh Rx, lt_min hRh hν1, fun P₀ hP₀ C₁ hC₁ => ?_⟩
  have hP₀h : Rh.ok0 P₀ := joinR_ok0_l hP₀
  have hP₀x : Rx.ok0 P₀ := joinR_ok0_r hP₀
  obtain ⟨CE, KC0, hCE, hKC0, hhatP⟩ := hhat P₀ hP₀h
  refine ⟨C₁, hC₁, fun P hP hPR C₁' hC₁' => ?_⟩
  have hPh : Rh.ok P := joinR_ok_l hPR
  have hPx : Rx.ok P := joinR_ok_r hPR
  have hν : P.ν0 ≤ ν1 := hP ▸ hP₀x.1
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  obtain ⟨K, hK, hKD⟩ := hhatP P hP hPh C₁ hC₁0
  obtain ⟨K4, c04, hK4, hF4⟩ := hfp' P hν rs hrs hrs4 CE C₁ KC0 hCE hC₁0 hKC0
  refine ⟨C₁' + (K + C₁') + K4, by positivity, fun Dd hDd => ?_⟩
  obtain ⟨c0h, hKc⟩ := hKD Dd hDd
  refine ⟨max (max c0h c04) (max (300 * Dd) 1), fun c hc d hd hS => ?_⟩
  have hch : c0h ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc4 : c04 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc300 : 300 * Dd ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hd1 : |d| ≤ 1 / 100 := hd.trans (d_small hDd hc1 hc300)
  obtain ⟨hcomb, hsite, hwC, hrad, hwin, hchi, hGint, hSum⟩ := hS
  obtain ⟨hsplit, Cpre, hCp, hCpK, hpt, hrest⟩ := hKc c hch d hd
  have hH2 := hrest _ C₁' hwC hrad hwin hchi hGint hSum
  have hH3 := hF4 c hc4 d hd1 (fpSite_of_siteModelOutOf hsite) Cpre hCp hCpK hpt
  have hneg : (∫ x in (xiStar - rs)..(xsplitOf D.toOuterTipDatum P.toCutoffParams c),
        windowPhysicalWeightOf D c x * (-hhatProfOf D P c d x * Real.exp (c * Lfun x))) =
      -∫ x in (xiStar - rs)..(xsplitOf D.toOuterTipDatum P.toCutoffParams c),
        windowPhysicalWeightOf D c x * (hhatProfOf D P c d x * Real.exp (c * Lfun x)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have hfin := window_parts_core hsplit hneg hcomb hH2 hH3
  unfold C14WindowOf
  refine hfin.trans (le_of_eq ?_)
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowGW.window_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_of_packages

/-- **The window clause `C14WindowOf D` over a datum** (`cts:upper-vac`, `ctu:upper-transfer`): from `ThermalMatches D T` and the four
Hankel-side datum contracts `E4Of D`, `E5Of D`, `ETauRegOf D`, `ECsubRegOf D`; the comb side and the finite part are unconditional. -/
theorem c14_windowOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum) (hT : ThermalMatches D T)
    (h4 : E4Of D) (h5 : E5Of D) (hτ : ETauRegOf D) (hcs : ECsubRegOf D) :
    UniformEstBuf fun rs _ C P c d => C14WindowOf D rs C P c d := by
  obtain ⟨τ0, a0, T1, hτ0, -, hT1, hpkg⟩ := window_comb_packageOf D T hT
  exact window_of_packages D T hpkg (window_hat_side_of_contracts D T h4 h5 hτ hcs hτ0 hT1)
    (finitePartWindowOf D T τ0 hτ0)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowGW.c14_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_windowOf

/-- **The vacuum estimate `C14VacuumOf D` over a datum** (Lemma C14, `cts:upper-vac`): the window clause `c14_windowOf` with the band
reduction `c14_vacuum_of_windowOf`.  The hypotheses are the datum contracts (`ThermalMatches D T`, `E1Of`, `E3Of`, `E4Of`, `E5Of`,
`E6Of`, `E9Of`, `ETauRegOf`, `ECsubRegOf`) and the outer datum `hG`; all are proved at general weight (`gw_c14_vacuum`). -/
theorem c14_vacuumOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum) (hT : ThermalMatches D T)
    (hG : OuterDatum D.Wslit (KedgeW D.prob.w) D.g1 D.Gout)
    (h1 : E1Of D) (h3 : UpperE3.E3Of D) (h4 : E4Of D) (h5 : E5Of D) (h6 : UpperE6.E6Of D)
    (h9 : UpperE9.E9Of D) (hτ : ETauRegOf D) (hcs : ECsubRegOf D) :
    UniformEstBuf fun _ _ CV P c d => C14VacuumOf D CV P c d :=
  c14_vacuum_of_windowOf D hG h1 h3 h5 h6 h9 (c14_windowOf D T hT h4 h5 hτ hcs)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowGW.c14_vacuumOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_vacuumOf

/-- **Unconditional general-weight window clause** (`cts:upper-vac`, `ctu:upper-transfer`): `C14WindowOf (gwUpperDatum prob)` for every
`prob : FixedWeightProblem`. -/
theorem gw_c14_window (prob : FixedWeightProblem) :
    UniformEstBuf fun rs _ C P c d => C14WindowOf (gwUpperDatum prob) rs C P c d :=
  c14_windowOf (gwUpperDatum prob) (gwTipThermalDatum prob) (UpperA5CoreGW.gw_thermalMatches prob)
    (UpperE4A1A2GW.gw_e4 prob) (UpperE6GW.gw_e5 prob) (gw_etauReg prob) (UpperE8GW.gw_ecsubreg prob)

/-- **Unconditional general-weight vacuum estimate** (Lemma C14, `cts:upper-vac`, `ctu:main` Step 3): for every `prob : FixedWeightProblem`,
`C14VacuumOf (gwUpperDatum prob)` holds uniformly in the `UniformEstBuf` shell.  This is the hypothesis `hV` of
`UpperAssemblyGW.five_term_upper_gw_of_vacuum` and `CtuMainGW.ctu_main_gw_of_vacuum`. -/
theorem gw_c14_vacuum (prob : FixedWeightProblem) :
    UniformEstBuf fun _ _ CV P c d => C14VacuumOf (gwUpperDatum prob) CV P c d :=
  UpperA5BandGW.gw_c14_vacuum_of_window prob (gw_c14_window prob)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowGW.gw_c14_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_c14_window

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowGW.gw_c14_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_c14_vacuum

/-- Concrete check at `w = 2, Q ≡ 1` (`c₀* > 0`): the unconditional vacuum estimate. -/
theorem probW2Q1_c14_vacuum :
    UniformEstBuf fun _ _ CV P c d => C14VacuumOf (gwUpperDatum probW2Q1) CV P c d :=
  gw_c14_vacuum probW2Q1

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: the unconditional vacuum estimate. -/
theorem probFracMu_c14_vacuum :
    UniformEstBuf fun _ _ CV P c d => C14VacuumOf (gwUpperDatum probFracMu) CV P c d :=
  gw_c14_vacuum probFracMu

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowGW.probW2Q1_c14_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_c14_vacuum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowGW.probFracMu_c14_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_c14_vacuum

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowGW
