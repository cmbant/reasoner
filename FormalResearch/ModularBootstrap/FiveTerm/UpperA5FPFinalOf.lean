module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Window
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidX
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatumGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10GW

/-! # A5 step (4), general weight: `FinitePartWindowOf D T τ0`

`finitePartWindowOf D T τ0 : FinitePartWindowOf D T τ0` is the instance of the abstract finite-part estimate
`UpperA5FPFinal.finitePartWindowGen` at the datum objects `σ̂^{(D)}` (`sigmaHatOf`), `x_split^{(D)}` (`xsplitOf`), `χ'^{(D)}_1`
(`chi1Of`) and the comb weight `windowCombWeightOf D.toOuterTipDatum T`.  Its inputs are the datum forms of the chart facts
(`window_chart_boundsOf`, `psiDeltaOf_smooth`, `psiDeltaOf_zero_uniform`, `xsplit_geOf`, `chi1_le_of_sigmaFP`) and the slit
invariance of the comb weight (`windowCombWeightOf_eq_virasoro_slit`).  No hypothesis beyond `0 < τ0`, no `T`-dependence beyond
the slit identity.  The site-model hypothesis of the statement is `FPSite`, which is a projection of `SiteModelOutOf D T`.
Class: proved. -/

@[expose] public section

open Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinalOf

open UpperDesign OuterStrip UpperE1 UpperE10 FormalResearch.Special UpperA5WinFP UpperA5HatChart

/-- Comparison `χ'^{(D)}_1(d) ≤ y` from `|a_1| + d ≤ κ σ̂^{(D)}(y)` (the same statement as `UpperA5Chi1Le.chi1_le_of_sigmaOf`
of the comb-side batch; a local copy so that this module does not depend on it). -/
theorem chi1_le_of_sigmaFP (D : OuterTipDatum) (P0 : CutoffParams) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
      ∀ y : ℝ, xiStar < y → |airyZero 1| + d ≤ kappaComb * sigmaHatOf D P0 c y →
        chi1Of D P0 c d ≤ y := by
  obtain ⟨r, c1a, hr, hc1a, h2⟩ := UpperA4MidX.sigma_two_pointOf D P0
  obtain ⟨c1s, hc1s, hs⟩ := UpperE1.chi1Of_spec D P0
  obtain ⟨c1i, hc1i, hinv⟩ := UpperE1.tauHatInvOf_spec D P0
  obtain ⟨c1l, hc1l, hlams⟩ := UpperE1.lam_le_of_large (ε := 1 / 2) (by norm_num)
  refine ⟨max (max c1a c1s) (max c1i c1l), le_trans hc1i ((le_max_left _ _).trans (le_max_right _ _)),
    fun c hc d hd y hy hσ => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcs : c1s ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hci : c1i ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcl : c1l ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc1a, hca]
  obtain ⟨hξ1, hτ1⟩ := hs c hcs d hd
  have hkc := UpperA4.kappa_sigmaHatOf_chi1 D hc0 hτ1
  have hκ := kappaComb_pos
  have hl : 0 < lam c := UpperE7.lam_pos' hc0
  have hlam1 : lam c ≤ 1 / 2 := hlams c hcl
  obtain ⟨ha1, ha2⟩ := airyZero_one
  obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
  have habs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
  have hd2 := abs_le.mp hd
  have hle : chi1Of D P0 c d ≤ xiStar + 1 := by
    have hlev1 : 3 / 4 ≤ (|airyZero 1| + d) / kappaComb := by
      rw [le_div_iff₀ kappaComb_pos, habs]; nlinarith
    have hlev2 : (|airyZero 1| + d) / kappaComb ≤ 1 := by
      rw [div_le_iff₀ kappaComb_pos, habs]; nlinarith
    obtain ⟨-, h, -⟩ := hinv c hci (lam c * (|airyZero 1| + d) / kappaComb)
      (by rw [mul_div_assoc]; nlinarith) (by rw [mul_div_assoc]; nlinarith)
    exact h
  by_contra hcon
  push Not at hcon
  have h3 := h2 c hca (chi1Of D P0 c d) y (by linarith only [hy, hr, xiStar_pos]) hcon.le hle
  have hp : 0 < kappaComb * (chi1Of D P0 c d - y) / (4 * lam c) :=
    div_pos (mul_pos hκ (by linarith only [hcon])) (by positivity)
  linarith only [h3, hp, hkc, hσ]

/-- The datum form of `UpperA5FPWinGeom.WinChartBounds`, from `window_chart_boundsOf`. -/
theorem winChartBounds_of (D : OuterTipDatum) :
    UpperA5FPWinGeom.WinChartBounds (fun P => sigmaHatOf D P) (fun P => xsplitOf D P) := by
  obtain ⟨r, hr, hrξ, h⟩ := window_chart_boundsOf D
  refine ⟨r, hr, hrξ, fun rs hrs hrsr P hν => ?_⟩
  filter_upwards [h rs hrs hrsr P hν] with c hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, h9, h10⟩
  · unfold windowChartUOf at h6; exact h6
  · unfold windowChartUOf at h7; exact h7
  · unfold windowChartUOf at h8; rw [← h8]

/-- **The general-weight finite-part estimate** (`cts:upper-vac`, `ctu:upper-transfer`, A5 step (4)): for every
`D : UpperDatum`, `T : TipThermalDatum D.toOuterTipDatum` and `τ0 > 0`, the continuous Airy-kernel integral of the comb weight
plus the finite-part integral `∫ pw^{(D)} C_pre c^{1/3} g(κ σ̂^{(D)})` equals the slit vacuum mean
`slitVacuumMain c (yOfX x_split^{(D)})` up to `O(c^{-4/3} log c)`, under the pointwise clauses on `C_pre` and the site-model
data `FPSite` (a projection of `SiteModelOutOf D T`). -/
theorem finitePartWindowOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum) (τ0 : ℝ) (h0 : 0 < τ0) :
    FinitePartWindowOf D T τ0 :=
  UpperA5FPFinal.finitePartWindowGen D (σf := fun P => sigmaHatOf D.toOuterTipDatum P)
    (xsf := fun P => xsplitOf D.toOuterTipDatum P) (chif := fun P c d => chi1Of D.toOuterTipDatum P c d)
    (cwf := fun P c x => UpperA5WindowDensity.windowCombWeightOf D.toOuterTipDatum T P c x)
    (ψ := UpperE0.psiDeltaOf D.toOuterTipDatum) (fun _ _ _ => rfl) (UpperE7.psiDeltaOf_smooth D.toOuterTipDatum)
    (UpperE10Disc.psiDeltaOf_zero_uniform D.toOuterTipDatum) (winChartBounds_of D.toOuterTipDatum)
    (fun P hν => xsplit_geOf D.toOuterTipDatum P hν) (fun P0 => chi1_le_of_sigmaFP D.toOuterTipDatum P0)
    (fun P c x hx => UpperA5WindowPhysical.windowCombWeightOf_eq_virasoro_slit D.toOuterTipDatum T P c hx) τ0 h0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinalOf.finitePartWindowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finitePartWindowOf

/-- **General weight**: the finite-part estimate holds at `(gwUpperDatum prob, gwTipThermalDatum prob)` for every
`prob : FixedWeightProblem` and `τ0 > 0`. -/
theorem gw_finitePartWindow (prob : FormalResearch.ModularBootstrap.Crossing.FixedWeightProblem) (τ0 : ℝ) (h0 : 0 < τ0) :
    FinitePartWindowOf (gwUpperDatum prob) (gwTipThermalDatum prob) τ0 :=
  finitePartWindowOf _ _ τ0 h0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinalOf.gw_finitePartWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_finitePartWindow

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinalOf
