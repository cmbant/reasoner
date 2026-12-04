module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Hol

/-!
# FIVE-U package E0: the real trace of `Ψ_hol` on `τ > 0`

For real `τ ∈ (0, ρ₀)`: `psiDelta δ τ = realPsi δ τ`, where `realPsi δ τ = -(√Y_r/(3π k_tip)) (Re T_out(w) + A_δ(w)/2)`,
`Y_r = Re Y_0(τ)`, `w = τ Y_r` (the band relation `y² = τ Y_0(τ)`, `y T_out(y²) = θ_out(y)`, `arctan y - arctan((1-δ)y) = y A_δ(y²)`),
and `psiHol δ τ = realPsi δ τ`.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- `Y_r(τ) = Re Y_0(τ)` for real `τ`. -/
noncomputable def Yr (τ : ℝ) : ℝ := (psiBase.Y0 (τ : ℂ)).re

/-- The real value of the holomorphic candidate. -/
noncomputable def realPsi (δ τ : ℝ) : ℝ :=
  -(√(Yr τ) / tipC) * ((psiBase.Tout ((τ * Yr τ : ℝ) : ℂ)).re + aArcR δ (τ * Yr τ) / 2)

lemma Y0_real {τ : ℝ} (hτ : |τ| < psiBase.rY) : psiBase.Y0 (τ : ℂ) = ((Yr τ : ℝ) : ℂ) := by
  have hmem : (τ : ℂ) ∈ ball (0 : ℂ) psiBase.rY := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hτ
  have h := psiBase.hY0_conj (τ : ℂ) hmem
  rw [Complex.conj_ofReal] at h
  have him : (psiBase.Y0 (τ : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp h.symm
  apply Complex.ext <;> simp [Yr, him]

lemma Yr_pos {τ : ℝ} (hτ : |τ| < psiBase.rY) : 0 < Yr τ := by
  have hmem : (τ : ℂ) ∈ ball (0 : ℂ) psiBase.rY := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hτ
  exact (psiBase.hY0_pos _ hmem).1

lemma Yr_le {ρ0 MY : ℝ} (h : Rad ρ0 MY) {τ : ℝ} (hτ : |τ| ≤ ρ0) : Yr τ ≤ MY := by
  have : ‖(τ : ℂ)‖ ≤ ρ0 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hτ
  exact (Complex.re_le_norm _).trans (h.hY _ this)

lemma Tout_real {w : ℝ} (hw : |w| < psiBase.rTout) :
    psiBase.Tout (w : ℂ) = ((psiBase.Tout (w : ℂ)).re : ℂ) := by
  have hmem : (w : ℂ) ∈ ball (0 : ℂ) psiBase.rTout := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hw
  have h := psiBase.hTout_conj (w : ℂ) hmem
  rw [Complex.conj_ofReal] at h
  have him : (psiBase.Tout (w : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp h.symm
  apply Complex.ext <;> simp [him]

lemma w_abs_le {ρ0 MY : ℝ} (h : Rad ρ0 MY) {τ : ℝ} (hτ : |τ| ≤ ρ0) :
    |τ * Yr τ| ≤ psiBase.yTout ^ 2 / 2 ∧ |τ * Yr τ| ≤ 1 / 16 := by
  have hY := Yr_pos (τ := τ) (hτ.trans_lt h.ltY)
  have h1 : |τ * Yr τ| ≤ ρ0 * MY := by
    rw [abs_mul, abs_of_pos hY]
    exact mul_le_mul hτ (Yr_le h hτ) hY.le h.pos.le
  exact ⟨h1.trans h.hw, h1.trans h.hw16⟩

lemma psiHol_real {δ ρ0 MY : ℝ} (h : Rad ρ0 MY) {τ : ℝ} (hτ : |τ| ≤ ρ0) :
    psiHol δ (τ : ℂ) = ((realPsi δ τ : ℝ) : ℂ) := by
  have hτr : |τ| < psiBase.rY := hτ.trans_lt h.ltY
  have hY := Y0_real hτr
  have hYp := Yr_pos hτr
  obtain ⟨hw1, hw2⟩ := w_abs_le h hτ
  have hwr : |τ * Yr τ| < psiBase.rTout := by
    have := psiBase.hy2_le; have := psiBase.hrTout_pos; linarith
  have hw : (τ : ℂ) * psiBase.Y0 (τ : ℂ) = ((τ * Yr τ : ℝ) : ℂ) := by rw [hY]; push_cast; ring
  unfold psiHol realPsi
  rw [hw, aArc_ofReal, hY, ← Complex.ofReal_cpow hYp.le, ← Real.sqrt_eq_rpow]
  conv_lhs => rw [Tout_real hwr]
  push_cast
  ring

/-- **The real trace on `τ > 0`.** -/
lemma psiDelta_pos {δ ρ0 MY : ℝ} (h : Rad ρ0 MY) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : τ < ρ0) : psiDelta δ τ = realPsi δ τ := by
  have hτr : |τ| < psiBase.rY := by rw [abs_of_pos hτ0]; exact hτ.trans h.ltY
  obtain ⟨hr0, hrs, him, htau, hyI, hyY⟩ := psiBase.hY0_band τ hτ0 (hτ.trans h.ltY)
  set x1 : ℝ := xiStar + (psiBase.rC (τ : ℂ)).re with hx1def
  have hx1 : xiStar < x1 := by rw [hx1def]; linarith
  have hlt : langerTau x1 = τ := by rw [langerTau_eq_tauPhase hx1.le]; exact htau
  have hinv : langerTauInv τ = x1 := by rw [← hlt]; exact langerTauInv_langerTau hx1.le
  have hYp := Yr_pos hτr
  have hyx : yOfX x1 = lowerYVal x1 := rfl
  set y : ℝ := lowerYVal x1 with hydef
  have hy0 : 0 < y := hyI.1
  have hy2 : y ^ 2 = τ * Yr τ := by rw [hydef]; exact hyY.symm
  have hyle : y < psiBase.yTout := by
    have hw := (w_abs_le h (τ := τ) (by rw [abs_of_pos hτ0]; exact hτ.le)).1
    have h3 : y ^ 2 < psiBase.yTout ^ 2 := by
      have := psiBase.hyTout_pos
      have : τ * Yr τ ≤ |τ * Yr τ| := le_abs_self _
      nlinarith only [hy2, hw, this, psiBase.hyTout_pos]
    exact lt_of_pow_lt_pow_left₀ 2 psiBase.hyTout_pos.le h3
  have hTr := (psiBase.hTout_real y hy0 hyle).1
  have hth : thetaOutX x1 = thetaOut y := (thetaOut_yOfX hx1).symm
  have hdphi : dphi δ x1 = -(y * (psiBase.Tout ((y ^ 2 : ℝ) : ℂ)).re) -
      y * aArcR δ (y ^ 2) / 2 := by
    unfold dphi
    rw [hyx, hth, ← hTr]
    have := arctan_sub_eq δ y
    linarith only [this]
  have hsq : y = √τ * √(Yr τ) := by
    rw [← Real.sqrt_mul hτ0.le, ← hy2, Real.sqrt_sq hy0.le]
  have hst : 0 < √τ := Real.sqrt_pos.mpr hτ0
  unfold psiDelta
  simp only [hτ0, ↓reduceIte]
  rw [hinv, hdphi, hy2]
  unfold realPsi
  rw [hsq] at *
  have hC := tipC_pos
  unfold tipC at hC ⊢
  field_simp
  ring

/-! ### Parametrised real trace over `D : OuterTipDatum` -/

/-- The real value of the holomorphic candidate `psiHolOf D`. -/
noncomputable def realPsiOf (D : OuterTipDatum) (δ τ : ℝ) : ℝ :=
  -(√(Yr τ) / tipC) * ((D.Tout ((τ * Yr τ : ℝ) : ℂ)).re + aArcR δ (τ * Yr τ) / 2)

lemma Yr_leOf {D : OuterTipDatum} {ρ0 MY : ℝ} (h : RadOf D ρ0 MY) {τ : ℝ} (hτ : |τ| ≤ ρ0) : Yr τ ≤ MY := by
  have : ‖(τ : ℂ)‖ ≤ ρ0 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hτ
  exact (Complex.re_le_norm _).trans (h.hY _ this)

lemma ToutOf_real (D : OuterTipDatum) {w : ℝ} (hw : |w| < D.rTout) :
    D.Tout (w : ℂ) = ((D.Tout (w : ℂ)).re : ℂ) := by
  have hmem : (w : ℂ) ∈ ball (0 : ℂ) D.rTout := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hw
  have h := D.toutPack.hTout_conj (w : ℂ) hmem
  rw [Complex.conj_ofReal] at h
  have him : (D.Tout (w : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp h.symm
  apply Complex.ext <;> simp [him]

lemma w_abs_leOf {D : OuterTipDatum} {ρ0 MY : ℝ} (h : RadOf D ρ0 MY) {τ : ℝ} (hτ : |τ| ≤ ρ0) :
    |τ * Yr τ| ≤ D.yTout ^ 2 / 2 ∧ |τ * Yr τ| ≤ 1 / 16 := by
  have hY := Yr_pos (τ := τ) (hτ.trans_lt h.ltY)
  have h1 : |τ * Yr τ| ≤ ρ0 * MY := by
    rw [abs_mul, abs_of_pos hY]
    exact mul_le_mul hτ (Yr_leOf h hτ) hY.le h.pos.le
  exact ⟨h1.trans h.hw, h1.trans h.hw16⟩

lemma psiHolOf_real (D : OuterTipDatum) {δ ρ0 MY : ℝ} (h : RadOf D ρ0 MY) {τ : ℝ} (hτ : |τ| ≤ ρ0) :
    psiHolOf D δ (τ : ℂ) = ((realPsiOf D δ τ : ℝ) : ℂ) := by
  have hτr : |τ| < psiBase.rY := hτ.trans_lt h.ltY
  have hY := Y0_real hτr
  have hYp := Yr_pos hτr
  obtain ⟨hw1, _⟩ := w_abs_leOf h hτ
  have hwr : |τ * Yr τ| < D.rTout := by
    have := D.toutPack.hy2_le; have := D.toutPack.hrTout_pos; linarith
  have hw : (τ : ℂ) * psiBase.Y0 (τ : ℂ) = ((τ * Yr τ : ℝ) : ℂ) := by rw [hY]; push_cast; ring
  unfold psiHolOf realPsiOf
  rw [hw, aArc_ofReal, hY, ← Complex.ofReal_cpow hYp.le, ← Real.sqrt_eq_rpow]
  conv_lhs => rw [ToutOf_real D hwr]
  push_cast
  ring

/-- **The real trace on `τ > 0` for any `D : OuterTipDatum`.** -/
lemma psiDeltaOf_pos (D : OuterTipDatum) {δ ρ0 MY : ℝ} (h : RadOf D ρ0 MY) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : τ < ρ0) : psiDeltaOf D δ τ = realPsiOf D δ τ := by
  have hτr : |τ| < psiBase.rY := by rw [abs_of_pos hτ0]; exact hτ.trans h.ltY
  obtain ⟨hr0, _, _, htau, hyI, hyY⟩ := psiBase.hY0_band τ hτ0 (hτ.trans h.ltY)
  set x1 : ℝ := xiStar + (psiBase.rC (τ : ℂ)).re with hx1def
  have hx1 : xiStar < x1 := by rw [hx1def]; linarith
  have hlt : langerTau x1 = τ := by rw [langerTau_eq_tauPhase hx1.le]; exact htau
  have hinv : langerTauInv τ = x1 := by rw [← hlt]; exact langerTauInv_langerTau hx1.le
  have hyx : yOfX x1 = lowerYVal x1 := rfl
  set y : ℝ := lowerYVal x1 with hydef
  have hy0 : 0 < y := hyI.1
  have hy2 : y ^ 2 = τ * Yr τ := by rw [hydef]; exact hyY.symm
  have hyle : y < D.yTout := by
    have hw := (w_abs_leOf h (τ := τ) (by rw [abs_of_pos hτ0]; exact hτ.le)).1
    have h3 : y ^ 2 < D.yTout ^ 2 := by
      have : τ * Yr τ ≤ |τ * Yr τ| := le_abs_self _
      nlinarith only [hy2, hw, this, D.toutPack.hyTout_pos]
    exact lt_of_pow_lt_pow_left₀ 2 D.toutPack.hyTout_pos.le h3
  have hTr := (D.toutPack.hTout_real y hy0 hyle).1
  have hth : D.thetaOutX x1 = D.thetaOut y := (D.toOuterStripDatum.thetaOut_yOfX hx1).symm
  have hdphi : D.dphi δ x1 = -(y * (D.Tout ((y ^ 2 : ℝ) : ℂ)).re) -
      y * aArcR δ (y ^ 2) / 2 := by
    unfold OuterStripDatum.dphi
    rw [hyx, hth, ← hTr]
    have := arctan_sub_eq δ y
    linarith only [this]
  have hsq : y = √τ * √(Yr τ) := by
    rw [← Real.sqrt_mul hτ0.le, ← hy2, Real.sqrt_sq hy0.le]
  have hst : 0 < √τ := Real.sqrt_pos.mpr hτ0
  unfold psiDeltaOf
  simp only [hτ0, ↓reduceIte]
  rw [hinv, hdphi, hy2]
  unfold realPsiOf
  rw [hsq] at *
  have hC := tipC_pos
  unfold tipC at hC ⊢
  field_simp
  ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
