module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelCut
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity

/-! # A5 step (3.1b): the model integrand against the physical weight, exactly

With `x = χ̃_t`, `τ = langerTau x`, `τ̂ = tauHat x = λ s_Ai(t)`, `v_u = κ τ / λ`, the exact identity
`G_model(t) = cd(x) * combAmp(x) * Y(x) * (χ̃'(t)) * Jraw(t)`, where `cd = windowCardyDensity`, `χ̃'(t) = λ s'(t) / τ̂'`,
`Y = R_δ Θ - q_sub` in the chart `κ σ̂(x)`, and `Jraw = v_u^{3/2} s' τ̂' / (π τ' s)`.  `Jraw = 1 + O(t^{-2} + c^{-1/3} t^{-2/3} + c^{-1})` is the
product of the Airy-site Jacobian, `(τ/τ̂)^{3/2}` and `τ̂'/τ'` (separate bounds).  Class: proved (exact algebra from `window_density_unshifted`). -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelJac

open UpperDesign OuterStrip UpperA5WindowDensity UpperA5ModelCut UpperA5ModelIntegrand UpperE1 UpperE8
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped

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

/-- **The model integrand in the physical variable** (pointwise, exact). -/
theorem gmodel_eq (P : CutoffParams) {c t : ℝ} (hc : 0 < c) {τh' τ' s' : ℝ}
    (hx : xiStar < chiTilde P c t) (hσ : sigmaHat P c (chiTilde P c t) = airySite t)
    (hq : qsAmp P c t = qSub P c (chiTilde P c t)) (hτ' : deriv langerTau (chiTilde P c t) = τ')
    (hτ'0 : τ' ≠ 0) (hτh : τh' ≠ 0) (hs : 0 < airySite t) (hs1 : airySite1 t = s') :
    Gmodel P c t = Gx P c (chiTilde P c t) * (lam c * s' / τh') *
      Jraw c (langerTau (chiTilde P c t)) τ' τh' (airySite t) s' := by
  have hκ := kappaComb_pos
  have hla := UpperE7.lam_pos' hc
  have hτpos := langerTau_pos_of_gt hx
  have hV : 0 < (kappaComb * langerTau (chiTilde P c t) / lam c) ^ (3 / 2 : ℝ) := by positivity
  have hd := window_density_unshifted P hc hx
  have hd' : windowCardyDensity c (chiTilde P c t) * combAmp (delta P c) (chiTilde P c t) =
      Ggeo P c (chiTilde P c t) * (kappaComb * τ' / lam c) /
        (2 * π * (kappaComb * langerTau (chiTilde P c t) / lam c) ^ (3 / 2 : ℝ)) := by
    rw [hd, ← hτ']
    have : kappaComb * (langerTau (chiTilde P c t) / lam c) = kappaComb * langerTau (chiTilde P c t) / lam c := by ring
    rw [this]
  have hGmodel : Gmodel P c t = Ggeo P c (chiTilde P c t) * (kappaComb * s' ^ 2 / (2 * π ^ 2) / airySite t) *
      Yx P c (chiTilde P c t) := by
    unfold Gmodel Yx
    rw [hσ, hq, hs1]
  rw [hGmodel]
  unfold Gx Jraw
  have := alg_jac (Y := Yx P c (chiTilde P c t)) (s := airySite t) (s' := s') hκ hla hV hτ'0 hτh hs.ne' hd'
  rw [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelJac.gmodel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gmodel_eq

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelJac
