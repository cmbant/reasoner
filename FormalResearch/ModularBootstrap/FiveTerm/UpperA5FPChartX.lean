module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTipChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartE
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiDet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipMatch

/-! # A5 step (4a-iii): the window chart `x(w) = G(s w)` and `κ σ̂(x(w)) = w + e(w)`

With `s = λ/κ` and `G` the tip inverse (`UpperA5FPTipChart.tip_inverse`): `x(w) = G(s w)` has `τ(x(w)) = s w`, `x'(w) = s/τ'(x(w)) > 0`, and
`κ σ̂(x(w)) = w + Ψ_δ(s w)/(c s)` (`v_eq`): the hat chart is the identity plus the shift `e` of `UpperA5FPChartE`.
Class: proved. -/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartX

open UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped

theorem x_deriv {G : ℝ → ℝ} {s w : ℝ} (hG : HasDerivAt G (deriv langerTau (G (s * w)))⁻¹ (s * w)) :
    HasDerivAt (fun w => G (s * w)) (s * (deriv langerTau (G (s * w)))⁻¹) w := by
  have := hG.comp w ((hasDerivAt_id w).const_mul s)
  exact this.congr_deriv (by ring)

/-- `κ σ̂ = w + ψ(s w)/(c s)` on the window chart, for any tip chart `ψ` and `σ̂ = (τ + c⁻¹ ψ(τ))/λ`. -/
theorem v_eq_gen {ψ : ℝ → ℝ → ℝ} {σ : ℝ → ℝ} {δ c : ℝ} (hc : 0 < c)
    (hσ : ∀ x, σ x = (langerTau x + c⁻¹ * ψ δ (langerTau x)) / lam c) {G : ℝ → ℝ} {w : ℝ}
    (hτ : langerTau (G (lam c / kappaComb * w)) = lam c / kappaComb * w) :
    kappaComb * σ (G (lam c / kappaComb * w)) =
      w + ψ δ (lam c / kappaComb * w) / (c * (lam c / kappaComb)) := by
  have hl : 0 < lam c := UpperE7.lam_pos7 hc
  have hk : 0 < kappaComb := kappaComb_pos
  rw [hσ, hτ]
  field_simp

theorem v_eq (P : CutoffParams) {c : ℝ} (hc : 0 < c) {G : ℝ → ℝ} {w : ℝ}
    (hτ : langerTau (G (lam c / kappaComb * w)) = lam c / kappaComb * w) :
    kappaComb * sigmaHat P c (G (lam c / kappaComb * w)) =
      w + psiDelta (delta P c) (lam c / kappaComb * w) / (c * (lam c / kappaComb)) :=
  v_eq_gen (ψ := psiDelta) (σ := sigmaHat P c) hc (fun _ => rfl) hτ

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartX.v_eq_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v_eq_gen

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartX.v_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v_eq

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartX
