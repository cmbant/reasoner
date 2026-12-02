module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5JrawBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidEta
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartD2
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Quantile

/-! # A5 step (3.1e): the shift `τ̂ = τ + c^{-1} Ψ_δ(τ)` against `τ`

For `x > ξ_*`, `c ≥ c_1`: `|τ̂(x) - τ(x)| ≤ C_Ψ / c`, and if `t_1` is the derivative of `tauHat` at `x` then `t_1 = τ'(x) (1 + c^{-1} Ψ_δ'(τ(x)))`
with `|Ψ_δ'| ≤ M`.  Class: proved (`eta_abs`, `psiDelta_d2`). -/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5ShiftBound

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped

theorem shift_bounds (P : CutoffParams) : ∃ CΨ M c1 : ℝ, 0 < CΨ ∧ 0 < M ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar < x →
    |tauHat P c x - langerTau x| ≤ CΨ / c ∧ DifferentiableAt ℝ langerTau x ∧
      ∀ t1 : ℝ, HasDerivAt (tauHat P c) t1 x →
        ∃ ψ' : ℝ, |ψ'| ≤ M ∧ t1 = deriv langerTau x * (1 + c⁻¹ * ψ') := by
  obtain ⟨CΨ, hCΨ, c1, hc1, heta⟩ := UpperA4MidEta.eta_abs P
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := UpperE7.psiDelta_d2
  refine ⟨CΨ, M, max c1 ((16 * P.Kδ) ^ 2 + 2), hCΨ, hM, le_trans hc1 (le_max_left _ _), fun c hc x hx => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hcK2 : (16 * P.Kδ) ^ 2 + 2 ≤ c := (le_max_right _ _).trans hc
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := by linarith only [hcK2]
  have hc0 : 1 < c := by
    have : 0 ≤ (16 * P.Kδ) ^ 2 := sq_nonneg _
    linarith only [hcK2, this]
  have hla := UpperE7.lam_pos' (by linarith only [hc0] : 0 < c)
  have hxp : 0 < x := xiStar_pos.trans hx
  have hτd : DifferentiableAt ℝ langerTau x :=
    ((contDiffOn_langerTau 1).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hxp)
  have hτ := langerTau_pos_of_gt hx
  have hδ0 := UpperE1.delta_pos P hc0
  have hδ1 := UpperE1.delta_lt_quarter P hcK
  obtain ⟨hψd, -, hψb, -⟩ := hψ _ hδ0 hδ1 (langerTau x) (by linarith only [hτ, hτ0])
  refine ⟨?_, hτd, fun t1 ht1 => ⟨deriv (psiDelta (delta P c)) (langerTau x), hψb, ?_⟩⟩
  · have h := heta c hcc1 x hx
    have e : tauHat P c x - langerTau x = lam c * (sigmaHat P c x - langerTau x / lam c) := by
      unfold sigmaHat; field_simp
    rw [e, abs_mul, abs_of_pos hla]
    calc lam c * |sigmaHat P c x - langerTau x / lam c| ≤ lam c * (CΨ / (c * lam c)) := by gcongr
      _ = CΨ / c := by field_simp
  · have hd : HasDerivAt (tauHat P c) (deriv langerTau x + c⁻¹ * (deriv (psiDelta (delta P c)) (langerTau x) *
        deriv langerTau x)) x := by
      have h1 := hτd.hasDerivAt
      have h2 := (hψd.hasDerivAt).comp x h1
      exact h1.add (h2.const_mul c⁻¹)
    rw [ht1.unique hd]
    ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ShiftBound.shift_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shift_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5ShiftBound
