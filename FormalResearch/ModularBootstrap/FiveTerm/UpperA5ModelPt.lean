module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelErr
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5JrawBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5AiryJacobian

/-! # A5 step (3.1h): the pointwise Jacobian estimate (`cts:upper-vac`, `ctu:upper-transfer`)

At a chart point `x = χ̃^{(D)}_t` (`T_1 ≤ t ≤ N`): `GmodelOf D T t = GxOf D x * χ̃^{(D)'}(t) * J(t)`
with `J = Jraw` and `1/2 ≤ J`, `|J - 1| ≤ 2000 C_Ψ/(cλ) t^{-2/3} + 2M/c + C_a t^{-2}`. Generalised
over `(D, T)` (`jr_pointwiseOf`), with the Virasoro `jr_pointwise` re-derived from it.
Class: proved (`gmodel_eqOf`, `jraw_close`, `airy_jacobian`). -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelPt

open UpperDesign OuterStrip UpperA5WindowDensity UpperA5ModelCut UpperA5ModelIntegrand
open UpperE1 UpperE8 UpperE10 FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped
open UpperA5ModelJac UpperA5JrawBound UpperA5ModelErr

/-- General-weight pointwise Jacobian bound at `x = χ̃^{(D)}_t` over `D : UpperDatum` and
`T : TipThermalDatum D.toOuterTipDatum` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem jr_pointwiseOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (P : CutoffParams) {c : ℝ} (hc : 0 < c) {CΨ M Ca t : ℝ} {t1 : ℝ → ℝ}
    (hCΨ : 0 < CΨ) (hCa : 0 < Ca)
    (hx : xiStar < chiTildeOf D.toOuterTipDatum P c t)
    (h12 : 1 / 2 ≤ t1 (chiTildeOf D.toOuterTipDatum P c t))
    (hΨ : |tauHatOf D.toOuterTipDatum P c (chiTildeOf D.toOuterTipDatum P c t) -
      langerTau (chiTildeOf D.toOuterTipDatum P c t)| ≤ CΨ / c)
    (hψ : ∃ ψ' : ℝ, |ψ'| ≤ M ∧
      t1 (chiTildeOf D.toOuterTipDatum P c t) =
        deriv langerTau (chiTildeOf D.toOuterTipDatum P c t) * (1 + c⁻¹ * ψ'))
    (hσ : sigmaHatOf D.toOuterTipDatum P c (chiTildeOf D.toOuterTipDatum P c t) = airySite t)
    (hq : qsAmpOf D P c t = qSubOf D P c (chiTildeOf D.toOuterTipDatum P c t))
    (ht2 : 2 ≤ t) (hJ : |kappaComb * airySite1 t * √(kappaComb * airySite t) / π - 1| ≤ Ca * t ^ (-2 : ℝ))
    (hTa : 8 * Ca ≤ t) (hcl : 200 * (CΨ + 1) ≤ c * lam c) (hMc : 64 * (M + 1) ≤ c) :
    0 < (t1 (chiTildeOf D.toOuterTipDatum P c t))⁻¹ * (lam c * airySite1 t) ∧
    GmodelOf D T P c t = GxOf D P c (chiTildeOf D.toOuterTipDatum P c t) *
        ((t1 (chiTildeOf D.toOuterTipDatum P c t))⁻¹ * (lam c * airySite1 t)) *
      Jraw c (langerTau (chiTildeOf D.toOuterTipDatum P c t))
        (deriv langerTau (chiTildeOf D.toOuterTipDatum P c t))
        (t1 (chiTildeOf D.toOuterTipDatum P c t)) (airySite t) (airySite1 t) ∧
    1 / 2 ≤ Jraw c (langerTau (chiTildeOf D.toOuterTipDatum P c t))
        (deriv langerTau (chiTildeOf D.toOuterTipDatum P c t))
        (t1 (chiTildeOf D.toOuterTipDatum P c t)) (airySite t) (airySite1 t) ∧
    |Jraw c (langerTau (chiTildeOf D.toOuterTipDatum P c t))
        (deriv langerTau (chiTildeOf D.toOuterTipDatum P c t))
        (t1 (chiTildeOf D.toOuterTipDatum P c t)) (airySite t) (airySite1 t) - 1| ≤
      errProf (2000 * CΨ / (c * lam c)) (2 * M / c) Ca t := by
  obtain ⟨ψ', hψ', ht1e⟩ := hψ
  have hla := UpperE7.lam_pos' hc
  have ht1 : 1 ≤ t := by linarith only [ht2]
  have hs34 := airySite_gt ht1
  have hs : 0 < airySite t := by linarith only [hs34]
  have hsge := airySite_ge_rpow ht1
  have hs1 : 0 < airySite1 t := airySite_scaleHyp.pos t ht1
  set x := chiTildeOf D.toOuterTipDatum P c t with hxdef
  set τ' := deriv langerTau x with hτ'
  set th := t1 x with hth
  have hth0 : 0 < th := by linarith only [h12]
  have hMpos : 0 ≤ M := by
    have := abs_nonneg ψ'; linarith only [hψ', this]
  have hτ'0 : τ' ≠ 0 := by
    intro h; rw [h, zero_mul] at ht1e; linarith only [ht1e, h12]
  have hτpos := langerTau_pos_of_gt hx
  have hD : 0 < c * lam c := by positivity
  have hτhat : tauHatOf D.toOuterTipDatum P c x = lam c * airySite t := by
    have : sigmaHatOf D.toOuterTipDatum P c x = tauHatOf D.toOuterTipDatum P c x / lam c := rfl
    rw [this] at hσ; field_simp at hσ; linarith only [hσ]
  have hpos : 0 < th⁻¹ * (lam c * airySite1 t) := by positivity
  refine ⟨hpos, ?_⟩
  have hgm := gmodel_eqOf D T P hc (t := t) (τh' := th) (τ' := τ') (s' := airySite1 t)
    hx hσ hq rfl hτ'0 hth0.ne' hs rfl
  have hgm' : GmodelOf D T P c t = GxOf D P c x * (th⁻¹ * (lam c * airySite1 t)) *
      Jraw c (langerTau x) τ' th (airySite t) (airySite1 t) := by
    rw [hgm]; congr 2; ring
  -- the three deviations
  set η : ℝ := CΨ / ((c * lam c) * airySite t) with hη
  have hη1 : η * (lam c * airySite t) = CΨ / c := by rw [hη]; field_simp
  have hηle : |langerTau x - lam c * airySite t| ≤ η * (lam c * airySite t) := by
    rw [hη1, ← hτhat, abs_sub_comm]; exact hΨ
  have hη150 : η ≤ 1 / 150 := by
    rw [hη, div_le_iff₀ (by positivity)]
    nlinarith only [hcl, hs34, hCΨ]
  have hηbd : η ≤ 100 * CΨ / (c * lam c) * t ^ (-(2 / 3) : ℝ) := by
    have ht0 : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith only [ht2]) _
    rw [Real.rpow_neg (by linarith only [ht2]), hη, div_le_iff₀ (by positivity)]
    have e : 100 * CΨ / (c * lam c) * (t ^ (2 / 3 : ℝ))⁻¹ * (c * lam c * airySite t) =
        100 * CΨ * airySite t / t ^ (2 / 3 : ℝ) := by field_simp
    rw [e, le_div_iff₀ ht0]
    nlinarith only [hsge, hCΨ]
  have hβ : |th / τ' - 1| ≤ M / c := by
    have : th / τ' - 1 = c⁻¹ * ψ' := by rw [ht1e]; field_simp; ring
    rw [this, abs_mul, abs_of_pos (inv_pos.2 hc), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hψ' hc.le
  have hβ64 : M / c ≤ 1 / 64 := by
    rw [div_le_iff₀ hc]; nlinarith only [hMc, hMpos]
  have hγ16 : Ca * t ^ (-2 : ℝ) ≤ 1 / 16 := by
    have : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by rw [Real.rpow_neg (by linarith only [ht2])]; norm_cast
    rw [this, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith only [hTa, ht2, hCa]
  have hj := jraw_close hc hτpos hs hτ'0 hηle (by linarith only [hη150]) hβ (by linarith only [hβ64]) hJ
    (by linarith only [hγ16, hJ])
  refine ⟨hgm', ?_, ?_⟩
  · have : 20 * η + 2 * (M / c) + Ca * t ^ (-2 : ℝ) ≤ 1 / 2 := by linarith only [hη150, hβ64, hγ16]
    have := (abs_le.1 (hj.trans this)).1
    linarith only [this]
  · refine hj.trans ?_
    unfold errProf
    have e1 : 2000 * CΨ / (c * lam c) * t ^ (-(2 / 3) : ℝ) = 20 * (100 * CΨ / (c * lam c) * t ^ (-(2 / 3) : ℝ)) := by
      ring
    have e2 : 2 * M / c = 2 * (M / c) := by ring
    rw [e1, e2]
    linarith only [hηbd]

/-- Virasoro pointwise Jacobian bound at `x = χ̃_t` (re-derived from `jr_pointwiseOf`). -/
theorem jr_pointwise (P : CutoffParams) {c : ℝ} (hc : 0 < c) {CΨ M Ca t : ℝ} {t1 : ℝ → ℝ}
    (hCΨ : 0 < CΨ) (hCa : 0 < Ca)
    (hx : xiStar < chiTilde P c t) (h12 : 1 / 2 ≤ t1 (chiTilde P c t))
    (hΨ : |tauHat P c (chiTilde P c t) - langerTau (chiTilde P c t)| ≤ CΨ / c)
    (hψ : ∃ ψ' : ℝ, |ψ'| ≤ M ∧ t1 (chiTilde P c t) = deriv langerTau (chiTilde P c t) * (1 + c⁻¹ * ψ'))
    (hσ : sigmaHat P c (chiTilde P c t) = airySite t)
    (hq : qsAmp P c t = qSub P c (chiTilde P c t))
    (ht2 : 2 ≤ t) (hJ : |kappaComb * airySite1 t * √(kappaComb * airySite t) / π - 1| ≤ Ca * t ^ (-2 : ℝ))
    (hTa : 8 * Ca ≤ t) (hcl : 200 * (CΨ + 1) ≤ c * lam c) (hMc : 64 * (M + 1) ≤ c) :
    0 < (t1 (chiTilde P c t))⁻¹ * (lam c * airySite1 t) ∧
    Gmodel P c t = Gx P c (chiTilde P c t) * ((t1 (chiTilde P c t))⁻¹ * (lam c * airySite1 t)) *
      Jraw c (langerTau (chiTilde P c t)) (deriv langerTau (chiTilde P c t)) (t1 (chiTilde P c t))
        (airySite t) (airySite1 t) ∧
    1 / 2 ≤ Jraw c (langerTau (chiTilde P c t)) (deriv langerTau (chiTilde P c t)) (t1 (chiTilde P c t))
        (airySite t) (airySite1 t) ∧
    |Jraw c (langerTau (chiTilde P c t)) (deriv langerTau (chiTilde P c t)) (t1 (chiTilde P c t))
        (airySite t) (airySite1 t) - 1| ≤ errProf (2000 * CΨ / (c * lam c)) (2 * M / c) Ca t := by
  have hct : chiTildeOf virasoroOuterTipDatum P c t = chiTilde P c t :=
    UpperE6.chiTildeOf_virasoro_pos P hc t
  have hq' : qsAmpOf virasoroUpperDatum P c t = qsAmp P c t :=
    congrFun (qsAmpOf_virasoro_fun P hc) t
  have hres := jr_pointwiseOf virasoroUpperDatum virasoroTipThermalDatum P hc hCΨ hCa
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hct])
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hct])
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hct, tauHatOf_virasoro P c hx.le])
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hct])
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hct, sigmaHatOf_virasoro P c hx.le])
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hct, hq', qSubOf_virasoro P c hx.le])
    ht2 hJ hTa hcl hMc
  rwa [virasoroUpperDatum_toOuterTipDatum, hct, GmodelOf_virasoro P hc hx.le,
    GxOf_virasoro P c hx.le] at hres

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelPt.jr_pointwiseOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jr_pointwiseOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelPt.jr_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jr_pointwise

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelPt
