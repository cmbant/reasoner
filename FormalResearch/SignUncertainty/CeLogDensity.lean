module

public import FormalResearch.SignUncertainty.CeDensity

/-!
# `eq:ce-log-density`: the Cohn-Elkies bound on the packing density, conditional form (Paper I)

Source: `CFT/sign_uncertainty/paper/ce_radius.tex`, `gt:7.12a` (`cor:ce-density`), the display `eq:ce-log-density`.

The paper deduces `eq:ce-log-density` from `eq:ce-density-exact` and `Δ_d ≤ V_CE(d)`, the latter being the
Cohn-Elkies linear-programming bound `[CE2003]` (`gt:7.10`) for the sphere-packing density `Δ_d`.

**Not proved here: the classical Cohn-Elkies bound.** Reasoner has no definition of the sphere-packing density, and the
linear-programming bound for packings (Poisson summation over a packing) is not formalised in this repository. The
theorem `ce_log_density_of_cohnElkies` therefore takes an arbitrary `Δ : ℕ → ℝ` and the explicit hypotheses

* `hbound : ∀ d ≥ 1, Δ d ≤ optimalSchwartzCEBound d` (the classical `[CE2003]` bound for Schwartz functions: the density of
  every packing in `ℝ^d` is at most the infimum of `h(0)/ĥ(0) · vol B_{r/2}` over Schwartz Cohn-Elkies functions);
* `hpos : ∀ d ≥ 1, 0 < Δ d` (a packing density is positive; needed only because `Real.log` is not monotone on negatives).

Given these, the conclusion is the paper's display (with `c = d/2`, `I₀ = ctI0`, `θ₃^- = ctTheta3 (-1)`, `A = airyOrderCoeff`),
for `d ≥ d₀`, with a remainder `C d^{-3/4}` (not effective). The unconditional ingredients are `ce_density_exact`
(`CeDensity.lean`), `ce_schwartz_bound_eq_optimalCohnElkiesBound` and `ce_schwartz_radius_eq_L1_radius`
(`CohnElkiesRadius.lean`).
Axioms: `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Real FourierTransform

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctSym FormalResearch.CohnElkies FormalResearch.Special

/-- `(d/2)^{-3/4} = 2^{3/4} d^{-3/4}` for `d ≥ 0`. -/
lemma half_rpow_neg_three_quarter {x : ℝ} (hx : 0 ≤ x) :
    (x / 2) ^ (-(3 / 4 : ℝ)) = (2 : ℝ) ^ (3 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ)) := by
  rw [Real.div_rpow hx (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hx]
  field_simp

/-- The model `ceDensityLogModel (-1) (d/2)` in the paper's form of `eq:ce-log-density`. -/
lemma ceDensityLogModel_neg_one_eq {d : ℕ} (hd : 1 ≤ d) :
    ceDensityLogModel (-1) ((d : ℝ) / 2) =
      (d : ℝ) / 2 * Real.log (Real.exp 1 / (2 * π)) + π ^ 2 * airyOrderCoeff * ((d : ℝ) / 2) ^ (1 / 3 : ℝ)
        - 1 / 2 * Real.log d + CtOuter.ctI0 - Real.log 8 - 1 / 2 * Real.log π
        - 7 * π ^ 4 * airyOrderCoeff ^ 2 / 50 * ((d : ℝ) / 2) ^ (-(1 / 3) : ℝ)
        + 12 * airyOrderCoeff * CtOuter.ctTheta3 (-1) * ((d : ℝ) / 2) ^ (-(2 / 3) : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hlog : Real.log (2 * π * ((d : ℝ) / 2)) = Real.log π + Real.log d := by
    rw [show 2 * π * ((d : ℝ) / 2) = π * d by ring, Real.log_mul Real.pi_pos.ne' hd0.ne']
  unfold ceDensityLogModel
  rw [hlog, ctTheta1_neg_one, h8]
  ring

/-- **`eq:ce-log-density`, conditional on the classical Cohn-Elkies bound** (`gt:7.12a`, `ce_radius.tex`).
Let `Δ : ℕ → ℝ` be positive (`hpos`) and satisfy the classical `[CE2003]` bound `Δ d ≤ optimalSchwartzCEBound d`
for `d ≥ 1` (`hbound`; **this hypothesis is the Cohn-Elkies linear-programming bound for sphere packings and is not
proved here**, see the module docstring). Then, for `d` large and with `A = airyOrderCoeff`, `I₀ = ctI0`,
`θ₃^- = ctTheta3 (-1)`:
`log Δ_d ≤ (d/2) log(e/2π) + π²A (d/2)^{1/3} - ½ log d + I₀ - log 8 - ½ log π - (7π⁴A²/50)(d/2)^{-1/3}
  + 12 A θ₃^- (d/2)^{-2/3} + C d^{-3/4}`. -/
theorem ce_log_density_of_cohnElkies (Δ : ℕ → ℝ)
    (hbound : ∀ d : ℕ, 1 ≤ d → Δ d ≤ optimalSchwartzCEBound d)
    (hpos : ∀ d : ℕ, 1 ≤ d → 0 < Δ d) :
    ∃ C : ℝ, ∃ d₀ : ℕ, 0 ≤ C ∧ ∀ d : ℕ, d₀ ≤ d →
      Real.log (Δ d) ≤
        (d : ℝ) / 2 * Real.log (Real.exp 1 / (2 * π)) + π ^ 2 * airyOrderCoeff * ((d : ℝ) / 2) ^ (1 / 3 : ℝ)
          - 1 / 2 * Real.log d + CtOuter.ctI0 - Real.log 8 - 1 / 2 * Real.log π
          - 7 * π ^ 4 * airyOrderCoeff ^ 2 / 50 * ((d : ℝ) / 2) ^ (-(1 / 3) : ℝ)
          + 12 * airyOrderCoeff * CtOuter.ctTheta3 (-1) * ((d : ℝ) / 2) ^ (-(2 / 3) : ℝ)
          + C * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨C, d₀, hC, hexact⟩ := ce_density_exact
  refine ⟨C * (2 : ℝ) ^ (3 / 4 : ℝ), max d₀ 1, by positivity, fun d hd => ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hd
  have hdd : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨hSB, hVol⟩ := ce_schwartz_bound_eq_optimalCohnElkiesBound hd1
  have hV : Δ d ≤ (volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2)) := by
    rw [← ce_schwartz_radius_eq_L1_radius hd1, ← hVol, ← hSB]
    exact hbound d hd1
  have hVpos := lt_of_lt_of_le (hpos d hd1) hV
  have hle := Real.log_le_log (hpos d hd1) hV
  have hab := (abs_le.mp (hexact d hdd)).2
  rw [ceDensityLogModel_neg_one_eq hd1, half_rpow_neg_three_quarter hd0] at hab
  have : C * (2 : ℝ) ^ (3 / 4 : ℝ) * (d : ℝ) ^ (-(3 / 4 : ℝ)) =
      C * ((2 : ℝ) ^ (3 / 4 : ℝ) * (d : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
  rw [this]
  linarith only [hle, hab]

/-- info: 'FormalResearch.SignUncertainty.ce_log_density_of_cohnElkies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ce_log_density_of_cohnElkies

end FormalResearch.SignUncertainty
