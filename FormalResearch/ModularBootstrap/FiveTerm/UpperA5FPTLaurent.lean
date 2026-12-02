module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMatchData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQtJet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurent

/-! # A5 defect: the Laurent hypothesis `hTL` of `fp_matching` for the slit vacuum primitive

In the chart `τ = s w`, `s = λ/κ`, `T(w) = slitVacuumMain c (yOfX (G(s w))) = w^{-3/2} H(w)` with `H(w) = (κ/λ)^{3/2} (p₁ Ha + p₂ Hb)(s w)` `C²` (`tip_primitive_laurent_jet`).
`T_laurent`: for `s < r₀` there is `MT` with `|T w - H₀ w^{-3/2} - H₁ w^{-1/2}| ≤ MT w^{1/2}` on `(0,1]`, `H₀ = H(0)`, `H₁ = H'(0)` the constants of `c12_chart`.
Class: proved. -/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTLaurent

open FiveTerm.UpperDesign FiveTerm.OuterStrip FormalResearch.ModularBootstrap.Upper.Ramped UpperA5Slit UpperA5FPQtJet UpperA5FPLaurent FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Comb UpperA5FPConst

theorem T_laurent : ∃ r0 : ℝ, 0 < r0 ∧ ∀ {c : ℝ}, 0 < c → lam c / kappaComb < r0 →
    ∃ MT : ℝ, ∀ w ∈ Ioc (0 : ℝ) 1,
      |slitVacuumMain c (yOfX (langerTauInv (lam c / kappaComb * w))) -
          ((kappaComb / lam c) ^ (3 / 2 : ℝ) * (3 * |airyZero 1| / (16 * c) * (-(1 / 3) * (√q0 * q0)⁻¹))) *
            w ^ (-(3 / 2) : ℝ) -
          ((kappaComb / lam c) ^ (1 / 2 : ℝ) *
            (c ^ (-(1 / 3) : ℝ) / cStar * alphaC * (-(√q0)⁻¹) +
              3 * |airyZero 1| / (16 * c) *
                ((√q0 * q0 ^ 2)⁻¹ * (7 * π ^ 2 / 30) / 4 + (√q0)⁻¹))) * w ^ (-(1 / 2) : ℝ)| ≤
        MT * w ^ (1 / 2 : ℝ) := by
  obtain ⟨r0, hr0, Ha, Hb, hHa, hHb, hA0, hAd, hB0, hBd, hmain⟩ := tip_primitive_laurent_jet
  refine ⟨r0, hr0, ?_⟩
  intro c hc hs
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  set s : ℝ := lam c / kappaComb with hsdef
  have hs0 : 0 < s := div_pos hl hκ
  set u : ℝ := kappaComb / lam c with hu
  have hu0 : 0 < u := div_pos hκ hl
  have hsu : s = u⁻¹ := by rw [hsdef, hu, inv_div]
  set p1 : ℝ := c ^ (-(1 / 3) : ℝ) / cStar * alphaC with hp1
  set p2 : ℝ := 3 * |airyZero 1| / (16 * c) with hp2
  set H : ℝ → ℝ := fun w => u ^ (3 / 2 : ℝ) * (p1 * Ha (s * w) + p2 * Hb (s * w)) with hH
  have hHc : ContDiff ℝ 2 H := by
    have h1 : ContDiff ℝ 2 (fun w : ℝ => Ha (s * w)) := hHa.comp (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℝ 2 (fun w : ℝ => Hb (s * w)) := hHb.comp (contDiff_const.mul contDiff_id)
    exact contDiff_const.mul ((contDiff_const.mul h1).add (contDiff_const.mul h2))
  have hH0 : H 0 = u ^ (3 / 2 : ℝ) * (p2 * Hb 0) := by
    simp only [hH, mul_zero, hA0]; ring
  have hHd : deriv H 0 = u ^ (1 / 2 : ℝ) * (p1 * deriv Ha 0 + p2 * deriv Hb 0) := by
    have hd1 : HasDerivAt (fun w : ℝ => Ha (s * w)) (deriv Ha 0 * s) 0 := by
      have h := (hHa.differentiable (by norm_num) (s * 0)).hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul s)
      simp only [mul_zero, mul_one] at h
      exact h
    have hd2 : HasDerivAt (fun w : ℝ => Hb (s * w)) (deriv Hb 0 * s) 0 := by
      have h := (hHb.differentiable (by norm_num) (s * 0)).hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul s)
      simp only [mul_zero, mul_one] at h
      exact h
    have hHder : HasDerivAt H (u ^ (3 / 2 : ℝ) * (p1 * (deriv Ha 0 * s) + p2 * (deriv Hb 0 * s))) 0 :=
      ((hd1.const_mul p1).add (hd2.const_mul p2)).const_mul (u ^ (3 / 2 : ℝ))
    have := hHder.deriv
    rw [this]
    have e : u ^ (3 / 2 : ℝ) * s = u ^ (1 / 2 : ℝ) := by
      rw [hsu, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hu0, Real.rpow_one]
      field_simp
    calc _ = (u ^ (3 / 2 : ℝ) * s) * (p1 * deriv Ha 0 + p2 * deriv Hb 0) := by ring
      _ = _ := by rw [e]
  have hdd : Continuous (deriv (deriv H)) := by
    have h1 : ContDiff ℝ 1 (deriv H) := ((contDiff_succ_iff_deriv (n := 1)).mp (by norm_num; exact hHc)).2.2
    exact (contDiff_succ_iff_deriv (n := 0) |>.mp (by norm_num; exact h1)).2.2.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hdd.continuousOn
  refine ⟨M, fun w hw => ?_⟩
  have hM' : ∀ z ∈ uIcc (0 : ℝ) w, |deriv (deriv H) z| ≤ M := fun z hz => by
    rw [uIcc_of_le hw.1.le] at hz
    have := hM z ⟨hz.1, hz.2.trans hw.2⟩
    rwa [Real.norm_eq_abs] at this
  have hrem := laurent_remainder hHc hw.1 hM'
  have hτ : 0 < s * w := mul_pos hs0 hw.1
  have hτr : s * w < r0 := by
    have : s * w ≤ s := by nlinarith only [hw.2, hs0]
    linarith only [this, hs]
  have hT : slitVacuumMain c (yOfX (langerTauInv (s * w))) = w ^ (-(3 / 2) : ℝ) * H w := by
    obtain ⟨h1, h2⟩ := hmain (s * w) ⟨hτ, hτr⟩
    unfold slitVacuumMain
    rw [h1, h2]
    simp only [hH]
    have e1 : (s * w) ^ (3 / 2 : ℝ) = u ^ (-(3 / 2) : ℝ) * w ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow hs0.le hw.1.le, hsu, Real.inv_rpow hu0.le, Real.rpow_neg hu0.le]
    have e2 : (s * w) * √(s * w) = (s * w) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hτ, Real.rpow_one]
    rw [e2, e1, Real.rpow_neg hw.1.le, Real.rpow_neg hu0.le]
    have hu32 : 0 < u ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hu0 _
    have hw32 : 0 < w ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hw.1 _
    simp only [hp1, hp2]
    field_simp
  rw [hT]
  have := hrem
  rw [hH0, hHd] at this
  rw [hB0, hAd, hBd] at this
  simp only [hp1, hp2] at this ⊢
  unfold q0
  exact this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTLaurent.T_laurent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms T_laurent

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTLaurent
