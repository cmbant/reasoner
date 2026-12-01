module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Real
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Pot
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates

/-!
# FIVE-U package E6, step S6: the real-axis identification of the envelope with the continuum potential
(Lemma C12 (1), `cts:regII-fl`, TeX lines 1017-1027)

For `x ≥ ξ_*` the envelope and the continuum potential of the comb combine into one exact identity: with
`Θ(x) = ∫_{ξ_*}^∞ 2 M_c'(y) log |T_y(x)| dy` (`thetaPot`; `realLogT x y = log |T_y(x)|`),
`u(x) e^{c L(x)} = ‖F_δ(i y(x))‖ · B_D(x) · e^{-Θ(x)}`.  This is `ℰ_δ(x) e^{cL(x)} B_D(x)` with
* `‖ℰ_δ(x)‖ e^{Re ΔΦ_δ(x)} = ‖F_δ(iy(x))‖` (`EeExt_modulus_identity`),
* `c ∫ ρ_U log|T_y(x)| dy = -c L(x)` (Paper I, `riesz_real_identities`), and
* `Re ΔΦ_δ(x) = (1/π) ∫ δφ_δ' log|T_y(x)| dy` (`re_DeltaPhi_real`),
and `2 M_c' = c ρ_U + δφ_δ'/π` (`two_deriv_Mc`).  So `log(u e^{cL}) = log ‖F_δ(iy)‖ + log B_D(x) - Θ(x)`, which turns
E6 into a statement about sums versus the integral `Θ`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design
open FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE2

/-- The real-axis continuum potential `Θ(x) = ∫_{ξ_*}^∞ 2 M_c'(y) log |T_y(x)| dy`. -/
noncomputable def thetaPot (P : CutoffParams) (c x : ℝ) : ℝ :=
  ∫ y in Ioi xiStar, 2 * deriv (Mc P c) y * realLogT x y

lemma realLogT_eq (x y : ℝ) :
    realLogT x y = Real.log |Real.tanh (π * (x - y) / 2) * Real.tanh (π * (x + y) / 2)| := by
  unfold realLogT
  rw [blaschkeT_ofReal_eq, Complex.norm_real, Real.norm_eq_abs]

lemma integrableOn_dphi_realLogT {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (x : ℝ) :
    IntegrableOn (fun y : ℝ => deriv (OuterStrip.dphi δ) y * realLogT x y) (Ioi xiStar) := by
  have h := (integrableOn_dphi_phiY_real hδ0 hδ1 x).re
  refine h.congr_fun_ae ?_
  have hne1 : ∀ᵐ y, y ∈ Ioi xiStar → y ≠ x := by
    rw [← ae_restrict_iff' measurableSet_Ioi, ae_iff]
    exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton x)
  have hne2 : ∀ᵐ y, y ∈ Ioi xiStar → y ≠ -x := by
    rw [← ae_restrict_iff' measurableSet_Ioi, ae_iff]
    exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton (-x))
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hne1, hne2] with y hy1 hy2 hy
  simp [re_phiY_real (hy1 hy).symm (by intro h; apply hy2 hy; linarith), realLogT_eq]

/-- **The potential `Θ` on the real axis**: for `x ≥ ξ_*`, `Θ(x) = -c L(x) + Re ΔΦ_δ(x)`. -/
theorem thetaPot_eq (P : CutoffParams) {c : ℝ} (hc : 0 < c) (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1 / 4)
    {x : ℝ} (hx : xiStar ≤ x) :
    thetaPot P c x = -(c * Lfun x) + (DeltaPhi (delta P c) (x : ℂ)).re := by
  have hx0 : 0 ≤ x := xiStar_pos.le.trans hx
  have hint1 : IntegrableOn (fun y : ℝ => rhoU y * realLogT x y) (Ioi xiStar) :=
    integrableOn_rieszU (b := (x : ℂ)) (by simp)
  have hint2 := integrableOn_dphi_realLogT hδ0 hδ1 x
  have hpt : ∀ y ∈ Ioi xiStar, 2 * deriv (Mc P c) y * realLogT x y =
      c * (rhoU y * realLogT x y) + (1 / π) * (deriv (OuterStrip.dphi (delta P c)) y * realLogT x y) := by
    intro y hy
    rw [two_deriv_Mc P c hy]
    have := Real.pi_pos
    field_simp
  unfold thetaPot
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add (hint1.const_mul c) (hint2.const_mul (1 / π)),
    integral_const_mul, integral_const_mul]
  have hid := riesz_real_identities hc hx0 1 le_rfl
  have h1 : ∫ y in Ioi xiStar, rhoU y * realLogT x y = -slitL x := by
    have := hid.1
    have h2 := hid.2.2.2.2 hx
    have hc0 : c ≠ 0 := hc.ne'
    have h3 : ∫ y in Ioi xiStar, rhoU y * realLogT x y = majorantReal x := by
      have := mul_left_cancel₀ hc0 hid.1
      exact this
    rw [h3, h2.1]
  rw [h1, re_DeltaPhi_real hδ0 hδ1 x]
  have hL : slitL x = Lfun x := by
    unfold slitL Lfun; rw [abs_of_nonneg hx0]
  rw [hL]
  have : ∫ y in Ioi xiStar, deriv (OuterStrip.dphi (delta P c)) y * realLogT x y =
      ∫ y in Ioi xiStar, deriv (OuterStrip.dphi (delta P c)) y *
        Real.log |Real.tanh (π * (x - y) / 2) * Real.tanh (π * (x + y) / 2)| :=
    setIntegral_congr_fun measurableSet_Ioi (fun y _ => by rw [realLogT_eq])
  rw [this]; ring

/-- **S6, the real-axis identification**: for `x ≥ ξ_*`, `x > χ'_1`,
`u(x) e^{cL(x)} = ‖F_δ(iy(x))‖ · B_D(x) · e^{-Θ(x)}` with `B_D(x) = r ≥ 0` real. -/
theorem uProf_potential (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 4)
    {x : ℝ} (hxi : xiStar ≤ x) (hx : chi1 P.toCutoffParams c d < x) :
    ∃ r : ℝ, 0 ≤ r ∧ BD P c d (x : ℂ) = (r : ℂ) ∧
      uProf P c d x * Real.exp (c * Lfun x) =
        ‖fDelta Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ * r *
          Real.exp (-thetaPot P.toCutoffParams c x) := by
  obtain ⟨r, hr0, hBD, hu⟩ := uProf_eq P hc d h0 h8 hx
  refine ⟨r, hr0, hBD, ?_⟩
  obtain ⟨hpos, him⟩ := EeExt_real_pos hδ0 hδ1 x
  have hmod := EeExt_modulus_identity hδ0 hδ1 hxi
  have hnorm : ‖EeExt (delta P.toCutoffParams c) (x : ℂ)‖ = (EeExt (delta P.toCutoffParams c) (x : ℂ)).re := by
    have : EeExt (delta P.toCutoffParams c) (x : ℂ) = (((EeExt (delta P.toCutoffParams c) (x : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    conv_lhs => rw [this]
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [thetaPot_eq P.toCutoffParams hc hδ0 hδ1 hxi, hu]
  rw [hnorm] at hmod
  have hexp : Real.exp (-(-(c * Lfun x) + (DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re)) =
      Real.exp (c * Lfun x) * Real.exp (-(DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← hmod]
  have : Real.exp ((DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re) *
      Real.exp (-(DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re) = 1 := by
    rw [← Real.exp_add]; simp
  calc (EeExt (delta P.toCutoffParams c) (x : ℂ)).re * r * Real.exp (c * Lfun x)
      = (EeExt (delta P.toCutoffParams c) (x : ℂ)).re * r * Real.exp (c * Lfun x) * 1 := by ring
    _ = _ := by rw [← this]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.thetaPot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thetaPot_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.uProf_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uProf_potential

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
