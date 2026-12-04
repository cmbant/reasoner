module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBridge
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Mc

/-!
# FIVE-U assembly A4, Mid cells: the phase shift `η` and the size of `E_win`

`eta_abs`: `|σ̂(x) - τ(x)/λ| ≤ C_Ψ/(c λ)` for `x > ξ_*` (`σ̂ = τ̂/λ`, `τ̂ = τ + c⁻¹ Ψ_δ`, `|Ψ_δ(τ(x))| ≤ C_Ψ`, `psi_bound`);
`inv_sqrt_le`: `(1 + |σ|)^{-1/2} ≤ κ^{1/2} (n^{2/3})^{-1/2}` when `κ σ ≥ n^{2/3}`.
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidEta

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

/-- **The phase-shift bound over the tip datum `D`** (`eta_abs` with `σ̂^{(D)}`, `Ψ_δ^{(D)}`). -/
theorem eta_absOf (D : OuterTipDatum) (P0 : CutoffParams) : ∃ CΨ : ℝ, 0 < CΨ ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar < x →
    |UpperE1.sigmaHatOf D P0 c x - langerTau x / lam c| ≤ CΨ / (c * lam c) := by
  obtain ⟨CΨ, hCΨ, hΨ⟩ := UpperE1.psiOf_bound D.toOuterStripDatum
  refine ⟨CΨ, hCΨ, (16 * P0.Kδ) ^ 2 + 1, ?_, fun c hc x hx => ?_⟩
  · have : 0 ≤ (16 * P0.Kδ) ^ 2 := sq_nonneg _
    linarith
  have hKδ2 : 0 < (16 * P0.Kδ) ^ 2 := by have := P0.Kδ_pos; positivity
  have hc0 : 0 < c := by linarith
  have hl : 0 < lam c := UpperE7.lam_pos' hc0
  have hδ0 : 0 ≤ delta P0 c := UpperE1.delta_nonneg P0 (by linarith)
  have hδ1 : delta P0 c ≤ 1 := by
    have := UpperE1.delta_le_quarter P0 (show (8 * P0.Kδ) ^ 2 + 1 ≤ c by nlinarith [sq_nonneg (8 * P0.Kδ)])
    linarith
  rw [UpperA4MidBridge.sigmaHatOf_sub]
  have hpsi : |UpperE0.psiDeltaOf D (delta P0 c) (langerTau x)| ≤ CΨ := by
    unfold UpperE0.psiDeltaOf
    rw [if_pos (langerTau_pos_of_gt hx), langerTauInv_langerTau hx.le]
    exact hΨ _ x hδ0 hδ1 hx
  rw [abs_div, abs_mul, abs_of_pos hl, abs_inv, abs_of_pos hc0, div_le_div_iff₀ hl (by positivity)]
  have h1 : |UpperE0.psiDeltaOf D (delta P0 c) (langerTau x)| ≤ CΨ := hpsi
  have : c⁻¹ * |UpperE0.psiDeltaOf D (delta P0 c) (langerTau x)| * (c * lam c) = |UpperE0.psiDeltaOf D (delta P0 c) (langerTau x)| * lam c := by
    field_simp
  rw [this]
  nlinarith only [h1, hl]

/-- **The phase-shift bound** (Virasoro instance of `eta_absOf`, with `σ̂^{(D)} = σ̂` for `x ≥ ξ_*`). -/
theorem eta_abs (P0 : CutoffParams) : ∃ CΨ : ℝ, 0 < CΨ ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar < x →
    |sigmaHat P0 c x - langerTau x / lam c| ≤ CΨ / (c * lam c) := by
  obtain ⟨CΨ, hCΨ, c1, hc1, h⟩ := eta_absOf virasoroOuterTipDatum P0
  refine ⟨CΨ, hCΨ, c1, hc1, fun c hc x hx => ?_⟩
  have hσ := h c hc x hx
  rwa [UpperE1.sigmaHatOf_virasoro P0 c hx.le] at hσ

lemma inv_sqrt_le {σ P : ℝ} (hP : 0 < P) (hσ : P ≤ kappaComb * σ) :
    (1 + |σ|) ^ (-(1 / 2) : ℝ) ≤ kappaComb ^ (1 / 2 : ℝ) * P ^ (-(1 / 2) : ℝ) := by
  have hκ := kappaComb_pos
  have hσ0 : 0 < σ := by
    by_contra h; push Not at h
    nlinarith only [h, hσ, hP, hκ]
  have h1 : σ ≤ 1 + |σ| := by rw [abs_of_pos hσ0]; linarith
  have h2 : (1 + |σ|) ^ (-(1 / 2) : ℝ) ≤ σ ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hσ0 h1 (by norm_num)
  refine h2.trans ?_
  have h3 : P / kappaComb ≤ σ := by rw [div_le_iff₀ hκ]; linarith only [hσ]
  have h4 : σ ^ (-(1 / 2) : ℝ) ≤ (P / kappaComb) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by norm_num)
  refine h4.trans (le_of_eq ?_)
  rw [Real.div_rpow hP.le hκ.le, Real.rpow_neg hκ.le, Real.rpow_neg hP.le]
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidEta.eta_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eta_abs

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidEta
