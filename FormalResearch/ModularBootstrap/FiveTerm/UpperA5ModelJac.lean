module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelCut
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity

/-! # A5 step (3.1b): the model integrand against the physical weight, exactly (`cts:upper-vac`,
`ctu:upper-transfer`)

With `x = χ̃^{(D)}_t`, `τ = langerTau x`, `τ̂ = tauHatOf D x = λ s_Ai(t)`, `v_u = κ τ / λ`, the exact
identity `GmodelOf D T t = GxOf D x * (χ̃^{(D)'}(t)) * Jraw(t)`, where
`Jraw = v_u^{3/2} s' τ̂' / (π τ' s)`. Generalised over `(D, T)` (`gmodel_eqOf`), with the Virasoro
`gmodel_eq` re-derived from it. Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelJac

open UpperDesign OuterStrip UpperA5WindowDensity UpperA5ModelCut UpperA5ModelIntegrand
open UpperE1 UpperE8 UpperE10 FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped

/-- General-weight `Y^{(D)}(x) = R_δ(x) (1 - e^{-2^{2/3} τ_reg κ σ̂^{(D)}}) - q_sub^{(D)}(x)`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
noncomputable def YxOf (D : UpperDatum) (P : CutoffParams) (c x : ℝ) : ℝ :=
  Rdel (delta P c) x *
      (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) *
        (kappaComb * sigmaHatOf D.toOuterTipDatum P c x)))) -
    qSubOf D P c x

/-- General-weight physical-weight integrand `cd^{(D)}(x) combAmp^{(D)}(x) Y^{(D)}(x)`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
noncomputable def GxOf (D : UpperDatum) (P : CutoffParams) (c x : ℝ) : ℝ :=
  windowCardyDensityOf D c x * combAmpOf D.toOuterStripDatum (delta P c) x * YxOf D P c x

/-- `Y(x) = R_δ(x) (1 - e^{-2^{2/3} τ_reg κ σ̂}) - q_sub(x)`. -/
noncomputable def Yx (P : CutoffParams) (c x : ℝ) : ℝ :=
  Rdel (delta P c) x * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) * (kappaComb * sigmaHat P c x)))) - qSub P c x

/-- The physical-weight integrand `cd(x) combAmp(x) Y(x)`. -/
noncomputable def Gx (P : CutoffParams) (c x : ℝ) : ℝ := windowCardyDensity c x * combAmp (delta P c) x * Yx P c x

lemma YxOf_virasoro (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    YxOf virasoroUpperDatum P c x = Yx P c x := by
  unfold YxOf Yx
  rw [virasoroUpperDatum_toOuterTipDatum, sigmaHatOf_virasoro P c hx, qSubOf_virasoro P c hx]

lemma GxOf_virasoro (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    GxOf virasoroUpperDatum P c x = Gx P c x := by
  unfold GxOf Gx
  rw [windowCardyDensityOf_virasoro, virasoroUpperDatum_toOuterStripDatum, combAmpOf_virasoro,
    YxOf_virasoro P c hx]

/-- On `x > ξ_*`, the density-amplitude prefactor of `GxOf D` is weight-free
(`cts:upper-vac`, `ctu:moduli`, `ctu:upper-transfer`). -/
theorem GxOf_eq_virasoro_prefactor (D : UpperDatum) (P : CutoffParams) {c x : ℝ}
    (hc : 0 < c) (hx : xiStar < x) :
    GxOf D P c x = windowCardyDensity c x * combAmp (delta P c) x * YxOf D P c x := by
  unfold GxOf
  rw [density_combAmp_invariant D hc hx]

/-- The Jacobian factor `v_u^{3/2} s' τ̂' / (π τ' s)`. -/
noncomputable def Jraw (c τ τ' τh' s s' : ℝ) : ℝ :=
  (kappaComb * τ / lam c) ^ (3 / 2 : ℝ) * s' * τh' / (π * τ' * s)

theorem alg_jac {Gg cdc ca Y κ la V τ' τh' s s' : ℝ} (hκ : 0 < κ) (hla : 0 < la) (hV : 0 < V) (hτ' : τ' ≠ 0)
    (hτh : τh' ≠ 0) (hs : s ≠ 0)
    (hd : cdc * ca = Gg * (κ * τ' / la) / (2 * π * V)) :
    Gg * (κ * s' ^ 2 / (2 * π ^ 2) / s) * Y = cdc * ca * Y * (la * s' / τh') * (V * s' * τh' / (π * τ' * s)) := by
  have hp := Real.pi_pos
  have hGg : Gg = cdc * ca * (2 * π * V) * la / (κ * τ') := by
    rw [hd]; field_simp
  rw [hGg]; field_simp

/-- **General-weight model integrand in the physical variable** over `D : UpperDatum` and
`T : TipThermalDatum D.toOuterTipDatum` (pointwise, exact; `cts:upper-vac`, `ctu:upper-transfer`). -/
theorem gmodel_eqOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (P : CutoffParams) {c t : ℝ} (hc : 0 < c) {τh' τ' s' : ℝ}
    (hx : xiStar < chiTildeOf D.toOuterTipDatum P c t)
    (hσ : sigmaHatOf D.toOuterTipDatum P c (chiTildeOf D.toOuterTipDatum P c t) = airySite t)
    (hq : qsAmpOf D P c t = qSubOf D P c (chiTildeOf D.toOuterTipDatum P c t))
    (hτ' : deriv langerTau (chiTildeOf D.toOuterTipDatum P c t) = τ')
    (hτ'0 : τ' ≠ 0) (hτh : τh' ≠ 0) (hs : 0 < airySite t) (hs1 : airySite1 t = s') :
    GmodelOf D T P c t = GxOf D P c (chiTildeOf D.toOuterTipDatum P c t) * (lam c * s' / τh') *
      Jraw c (langerTau (chiTildeOf D.toOuterTipDatum P c t)) τ' τh' (airySite t) s' := by
  have hκ := kappaComb_pos
  have hla := UpperE7.lam_pos' hc
  have hτpos := langerTau_pos_of_gt hx
  have hV : 0 < (kappaComb * langerTau (chiTildeOf D.toOuterTipDatum P c t) / lam c) ^ (3 / 2 : ℝ) := by
    positivity
  have hd := window_density_unshiftedOf_GgeoOf D T P hc hx
  have hd' : windowCardyDensityOf D c (chiTildeOf D.toOuterTipDatum P c t) *
        combAmpOf D.toOuterStripDatum (delta P c) (chiTildeOf D.toOuterTipDatum P c t) =
      GgeoOf D.toOuterTipDatum T P c (chiTildeOf D.toOuterTipDatum P c t) * (kappaComb * τ' / lam c) /
        (2 * π * (kappaComb * langerTau (chiTildeOf D.toOuterTipDatum P c t) / lam c) ^ (3 / 2 : ℝ)) := by
    rw [hd, ← hτ']
    have : kappaComb * (langerTau (chiTildeOf D.toOuterTipDatum P c t) / lam c) =
        kappaComb * langerTau (chiTildeOf D.toOuterTipDatum P c t) / lam c := by ring
    rw [this]
  have hGmodel : GmodelOf D T P c t =
      GgeoOf D.toOuterTipDatum T P c (chiTildeOf D.toOuterTipDatum P c t) *
        (kappaComb * s' ^ 2 / (2 * π ^ 2) / airySite t) *
        YxOf D P c (chiTildeOf D.toOuterTipDatum P c t) := by
    unfold GmodelOf YxOf
    rw [hσ, hq, hs1]
  rw [hGmodel]
  unfold GxOf Jraw
  exact alg_jac (Y := YxOf D P c (chiTildeOf D.toOuterTipDatum P c t)) (s := airySite t) (s' := s')
    hκ hla hV hτ'0 hτh hs.ne' hd'

/-- **The model integrand in the physical variable** (Virasoro specialization, re-derived from
`gmodel_eqOf`). -/
theorem gmodel_eq (P : CutoffParams) {c t : ℝ} (hc : 0 < c) {τh' τ' s' : ℝ}
    (hx : xiStar < chiTilde P c t) (hσ : sigmaHat P c (chiTilde P c t) = airySite t)
    (hq : qsAmp P c t = qSub P c (chiTilde P c t)) (hτ' : deriv langerTau (chiTilde P c t) = τ')
    (hτ'0 : τ' ≠ 0) (hτh : τh' ≠ 0) (hs : 0 < airySite t) (hs1 : airySite1 t = s') :
    Gmodel P c t = Gx P c (chiTilde P c t) * (lam c * s' / τh') *
      Jraw c (langerTau (chiTilde P c t)) τ' τh' (airySite t) s' := by
  have hct : chiTildeOf virasoroOuterTipDatum P c t = chiTilde P c t :=
    UpperE6.chiTildeOf_virasoro_pos P hc t
  have hq' : qsAmpOf virasoroUpperDatum P c t = qsAmp P c t :=
    congrFun (qsAmpOf_virasoro_fun P hc) t
  have hres := gmodel_eqOf virasoroUpperDatum virasoroTipThermalDatum P hc
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hct])
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hct, sigmaHatOf_virasoro P c hx.le])
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hct, hq', qSubOf_virasoro P c hx.le])
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hct]) hτ'0 hτh hs hs1
  rwa [virasoroUpperDatum_toOuterTipDatum, hct, GmodelOf_virasoro P hc hx.le,
    GxOf_virasoro P c hx.le] at hres

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelJac.gmodel_eqOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gmodel_eqOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelJac.gmodel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gmodel_eq

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelJac
