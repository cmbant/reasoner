module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton
public import FormalResearch.ModularBootstrap.Upper.Ramped.RampedRegionOneAiry

/-! # A5 defect, window range: `M s |a_{N+1}| ≤ τ₁` for small `ν₀`

With `s = λ/κ = 1/(β c^{2/3})` and `N = N_split = ⌊ν₀ c⌋`: `|a_{N+1}| ≤ 3 (N+1)^{2/3} ≤ 6 ν₀^{2/3} c^{2/3}` (for `ν₀ c ≥ 1`), so
`M s · 3 (N+1)^{2/3} ≤ 6 M ν₀^{2/3}/β ≤ τ₁` once `ν₀ ≤ ν₁(M, τ₁)`.  This is the window-range input of `UpperA5FPQFinal.Q_defect`.
Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange

open UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

theorem lam_div_kappa {c : ℝ} (hc : 0 < c) : lam c / kappaComb = (betaTip * c ^ (2 / 3 : ℝ))⁻¹ := by
  rw [betaTip_mul_rpow hc, inv_div]

theorem window_range (M τ1 : ℝ) (hM : 1 ≤ M) (hτ1 : 0 < τ1) :
    ∃ ν1 : ℝ, 0 < ν1 ∧ ∀ (P : CutoffParams) {c : ℝ}, 0 < c → 1 ≤ P.ν0 * c → P.ν0 ≤ ν1 →
      M * (lam c / kappaComb) * (3 * ((Nsplit P c : ℝ) + 1) ^ (2 / 3 : ℝ)) ≤ τ1 := by
  have hβ := betaTip_pos
  refine ⟨(τ1 * betaTip / (6 * M)) ^ (3 / 2 : ℝ), by positivity, fun P c hc h1 hν => ?_⟩
  have hν0 := P.ν0_pos
  have hN : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hN1 : (Nsplit P c : ℝ) + 1 ≤ 2 * (P.ν0 * c) := by linarith
  have hp : ((Nsplit P c : ℝ) + 1) ^ (2 / 3 : ℝ) ≤ (2 * (P.ν0 * c)) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hN1 (by norm_num)
  have h2 : (2 * (P.ν0 * c)) ^ (2 / 3 : ℝ) ≤ 2 * (P.ν0 ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hν0.le hc.le]
    have : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by norm_num
    have hpos : 0 ≤ P.ν0 ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) := by positivity
    nlinarith only [this, hpos]
  have hcp : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  have hν23 : P.ν0 ^ (2 / 3 : ℝ) ≤ τ1 * betaTip / (6 * M) := by
    have := Real.rpow_le_rpow hν0.le hν (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rwa [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at this
  rw [lam_div_kappa hc]
  have hM0 : 0 < M := by linarith
  calc M * (betaTip * c ^ (2 / 3 : ℝ))⁻¹ * (3 * ((Nsplit P c : ℝ) + 1) ^ (2 / 3 : ℝ)) ≤
      M * (betaTip * c ^ (2 / 3 : ℝ))⁻¹ * (3 * (2 * (P.ν0 ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith only [hp, h2]
    _ = 6 * M * P.ν0 ^ (2 / 3 : ℝ) / betaTip := by field_simp; norm_num
    _ ≤ τ1 := by
        rw [div_le_iff₀ hβ]
        have := mul_le_mul_of_nonneg_left hν23 (by positivity : (0 : ℝ) ≤ 6 * M)
        have e : 6 * M * (τ1 * betaTip / (6 * M)) = τ1 * betaTip := by field_simp
        nlinarith only [this, e]

/-- `|a_{N+1}| ≤ 3 (N+1)^{2/3}`. -/
theorem airy_abs_le (N : ℕ) : |airyZero (N + 1)| ≤ 3 * ((N : ℝ) + 1) ^ (2 / 3 : ℝ) := by
  have := airyZero_abs_le_pow (n := N + 1) (by omega)
  simpa using this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange.window_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_range

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange.airy_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_abs_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange
