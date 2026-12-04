module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterStripGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Main
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0ii
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1QHalf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TauJet
public import FormalResearch.ModularBootstrap.GeneralWeight.OuterPhaseChart

/-!
# General-weight `OuterTipDatum`, `E0`, `E0ii'`, and outer-phase `E1` bounds (`ctu:jets`, `ctu:strip`, `ctu:tip-window`)

Instantiates `OuterTipDatum` for every fixed-weight problem `prob : FixedWeightProblem`
from `gwOuterStripDatum prob` and `GeneralWeight.goutWA_log_taylor`, discharging:

* `gwOuterTipDatum (prob : FixedWeightProblem) : OuterTipDatum`;
* `gw_e0 (prob : FixedWeightProblem) : UpperE0.E0Of (gwOuterTipDatum prob)` (full `E0`: CFU tip chart,
  holomorphic extension across `τ = 0` with `‖Ψ_c'(0) - γ₀(w, Q)‖ ≤ C δ`, and `|Ψ_δ^{(j)}| ≤ C (1+τ)^{-1/2-j}`);
* `gw_e0ii' (prob : FixedWeightProblem) : UpperE0.E0ii'Of (gwOuterTipDatum prob)` (`O(δ)` complex disc closeness);
* `gw_dphi_abs_le_sqrt`, `gw_dphi_third`, `gw_dphi_jet`, `gw_quantile_clauses`, `gw_first_site_slope`,
  `gw_ray_bounds`, and `gw_ray_third` (the phase- and rate-reading `E1` bounds over `gwOuterStripDatum prob`).

Exercised concretely at:
* `probW2Q1` (`w = 2, Q ≡ 1`), where `g₁ = 1 - 2/π > 0` and hence `c₁(δ) = -g₁ - δ/2 < 0` for all `δ ∈ (0, 1)`;
* `probFracMu` (`w = 1, m = 1, μ = 1/8 < 1/4`), where `gwDecayRateX probFracMu = π / 4 < 1 < π`.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.GeneralWeight
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open FormalResearch.ModularBootstrap.Upper.Comb

namespace FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-! ### General-weight `OuterTipDatum` from `goutWA_log_taylor` -/

/-- General-weight `OuterTipDatum` for any `prob : FixedWeightProblem`, combining
`gwOuterStripDatum prob` with the local holomorphic logarithm `goutWA_log_taylor` (`ctu:jets`). -/
noncomputable def gwOuterTipDatum (prob : FixedWeightProblem) : OuterTipDatum where
  toOuterStripDatum := gwOuterStripDatum prob
  g1 := g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob)
  g3 := g3OutWA prob.w prob.hw (jetAmplitude_nullAmp prob)
  ρLog := Classical.choose (goutWA_log_taylor prob.w prob.hw (jetAmplitude_nullAmp prob))
  hρLog_pos := (Classical.choose_spec (goutWA_log_taylor prob.w prob.hw (jetAmplitude_nullAmp prob))).1
  logG := Classical.choose (Classical.choose_spec (goutWA_log_taylor prob.w prob.hw (jetAmplitude_nullAmp prob))).2
  hlogG_diff :=
    (Classical.choose_spec (Classical.choose_spec (goutWA_log_taylor prob.w prob.hw (jetAmplitude_nullAmp prob))).2).1
  hlogG_conj :=
    (Classical.choose_spec (Classical.choose_spec (goutWA_log_taylor prob.w prob.hw (jetAmplitude_nullAmp prob))).2).2.1
  hlogG_exp :=
    (Classical.choose_spec (Classical.choose_spec (goutWA_log_taylor prob.w prob.hw (jetAmplitude_nullAmp prob))).2).2.2.1
  hlogG_0 :=
    (Classical.choose_spec (Classical.choose_spec (goutWA_log_taylor prob.w prob.hw (jetAmplitude_nullAmp prob))).2).2.2.2.1
  hlogG_d1 :=
    (Classical.choose_spec (Classical.choose_spec (goutWA_log_taylor prob.w prob.hw (jetAmplitude_nullAmp prob))).2).2.2.2.2.1
  hlogG_d3 :=
    (Classical.choose_spec (Classical.choose_spec (goutWA_log_taylor prob.w prob.hw (jetAmplitude_nullAmp prob))).2).2.2.2.2.2.2
  hWslit_nonneg := fun y hy => by
    show 0 ≤ WslitWA prob.w (nullAmp prob) y
    rw [← goutWA_modulus prob.w prob.hw (jetAmplitude_nullAmp prob) hy]
    exact norm_nonneg _

lemma gwOuterTipDatum_toOuterStripDatum (prob : FixedWeightProblem) :
    (gwOuterTipDatum prob).toOuterStripDatum = gwOuterStripDatum prob := rfl

lemma gwOuterTipDatum_gamma0 (prob : FixedWeightProblem) :
    (gwOuterTipDatum prob).gamma0 =
      gamma0Of (g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob))
        (g3OutWA prob.w prob.hw (jetAmplitude_nullAmp prob)) := rfl

lemma gwOuterTipDatum_c1Delta_eq (prob : FixedWeightProblem) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (gwOuterTipDatum prob).c1Delta δ = -g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob) - δ / 2 :=
  (gwOuterTipDatum prob).c1Delta_eq hδ0 hδ1

/-! ### General-weight `E0`, `E0ii'`, and outer-phase `E1` theorems -/

/-- Full `E0` (`E0Of (gwOuterTipDatum prob)`) for every `prob : FixedWeightProblem`
(`ctu:jets`, `ctu:strip`, `ctu:tip-window`). -/
theorem gw_e0 (prob : FixedWeightProblem) : E0Of (gwOuterTipDatum prob) :=
  e0Of (gwOuterTipDatum prob)

/-- Full `E0ii'` (`E0ii'Of (gwOuterTipDatum prob)`) for every `prob : FixedWeightProblem`. -/
theorem gw_e0ii' (prob : FixedWeightProblem) : E0ii'Of (gwOuterTipDatum prob) :=
  e0ii'Of (gwOuterTipDatum prob)

/-- General-weight tip `O(√r)` slit-phase bound (`UpperE1Dphi`). -/
theorem gw_dphi_abs_le_sqrt (prob : FixedWeightProblem) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ x : ℝ, 0 ≤ δ → δ ≤ 1 → xiStar < x →
      |(gwOuterStripDatum prob).dphi δ x| ≤ C * √(x - xiStar) :=
  dphiOf_abs_le_sqrt (gwOuterStripDatum prob)

/-- General-weight third-derivative slit-phase bound with physical rate `gwDecayRateX prob`
(`UpperE1Dphi3`, `ctu:piece4-decay`). -/
theorem gw_dphi_third (prob : FixedWeightProblem) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ x : ℝ, xiStar < x →
      DifferentiableAt ℝ (deriv (deriv ((gwOuterStripDatum prob).dphi δ))) x ∧
        |deriv (deriv (deriv ((gwOuterStripDatum prob).dphi δ))) x| ≤
          C * ((min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) * Real.exp (-(gwDecayRateX prob * x))) :=
  dphiOf_third (gwOuterStripDatum prob)

/-- General-weight weight-`1/2` jet of `δφ_δ` near the tip (`UpperE1TauJet`, `ctu:strip`). -/
theorem gw_dphi_jet (prob : FixedWeightProblem) :
    ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      WJet ((gwOuterStripDatum prob).dphi δ)
        (deriv ((gwOuterStripDatum prob).dphi δ))
        (deriv (deriv ((gwOuterStripDatum prob).dphi δ)))
        (deriv (deriv (deriv ((gwOuterStripDatum prob).dphi δ)))) (1 / 2) B :=
  dphiOf_jet (gwOuterStripDatum prob)

/-- General-weight `E1` first-block quantile clauses (`UpperE1Quantile`, `ctu:strip`). -/
theorem gw_quantile_clauses (prob : FixedWeightProblem) (P : CutoffParams) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
      McOf (gwOuterStripDatum prob) P c (chiShOf (gwOuterStripDatum prob) P c a) = a - 1 / 4 ∧
      0 < deriv (deriv (McOf (gwOuterStripDatum prob) P c)) (chiShOf (gwOuterStripDatum prob) P c a) ∧
      (16 : ℝ)⁻¹ ≤ deriv (McOf (gwOuterStripDatum prob) P c) (chiShOf (gwOuterStripDatum prob) P c a) /
        (c * rhoU (chiShOf (gwOuterStripDatum prob) P c a)) ∧
      deriv (McOf (gwOuterStripDatum prob) P c) (chiShOf (gwOuterStripDatum prob) P c a) /
        (c * rhoU (chiShOf (gwOuterStripDatum prob) P c a)) ≤ 16 ∧
      1 / (deriv (McOf (gwOuterStripDatum prob) P c) (chiShOf (gwOuterStripDatum prob) P c a) *
        (chiShOf (gwOuterStripDatum prob) P c a - xiStar)) ≤ 16 / a ∧
      |deriv (deriv (McOf (gwOuterStripDatum prob) P c)) (chiShOf (gwOuterStripDatum prob) P c a)| /
        deriv (McOf (gwOuterStripDatum prob) P c) (chiShOf (gwOuterStripDatum prob) P c a) ^ 2 ≤ 16 / a :=
  quantile_clausesOf (gwOuterStripDatum prob) P

/-- General-weight `E1` first-site slope bound (`UpperE1Quantile`, `ctu:strip`). -/
theorem gw_first_site_slope (prob : FixedWeightProblem) (P : CutoffParams) :
    ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      1 / deriv (McOf (gwOuterStripDatum prob) P c) (chiShOf (gwOuterStripDatum prob) P c 1) ≤ C * lam c :=
  first_site_slopeOf (gwOuterStripDatum prob) P

/-- General-weight weighted `M_c` bounds on the ray `x ≥ ξ_* + r_0` (`UpperE1Ray`, `ctu:strip`). -/
theorem gw_ray_bounds (prob : FixedWeightProblem) (P : CutoffParams) {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar + r0 ≤ x →
        C⁻¹ * (c * (1 + x)) ≤ deriv (McOf (gwOuterStripDatum prob) P c) x ∧
        deriv (McOf (gwOuterStripDatum prob) P c) x ≤ C * (c * (1 + x)) ∧
        |deriv (deriv (McOf (gwOuterStripDatum prob) P c)) x| ≤ C * c :=
  ray_boundsOf (gwOuterStripDatum prob) P hr0

/-- General-weight third-derivative `M_c'''` bound on the ray `x ≥ ξ_* + r_0` (`UpperE1Ray3`, `ctu:strip`). -/
theorem gw_ray_third (prob : FixedWeightProblem) (P : CutoffParams) {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar + r0 ≤ x →
        DifferentiableAt ℝ (deriv (deriv (McOf (gwOuterStripDatum prob) P c))) x ∧
        |deriv (deriv (deriv (McOf (gwOuterStripDatum prob) P c))) x| ≤ C * c / (1 + x) :=
  ray_thirdOf (gwOuterStripDatum prob) P hr0

/-! ### Worked exercises: `w = 2, Q = 1` (`c₁(δ) < 0`) and `μ = 1 / 8 < 1 / 4` -/

/-- At `w = 2, Q ≡ 1`, `g₁(2, 1) = 1 - 2 / π > 0` (`ctu:g13`). -/
lemma probW2Q1_g1_eq : (gwOuterTipDatum probW2Q1).g1 = 1 - 2 / π := by
  show g1OutWA probW2Q1.w probW2Q1.hw (jetAmplitude_nullAmp probW2Q1) = 1 - 2 / π
  rw [g1OutWA_eq, I1Amp_nullAmp]
  have hsum : ∑ l : Fin probW2Q1.m,
      I1Amp (fun x => 1 - Real.exp (-4 * π * probW2Q1.μ l * x)) = 0 := by
    change ∑ l : Fin 0, I1Amp (fun x => 1 - Real.exp (-4 * π * probW2Q1.μ l * x)) = 0
    exact Fintype.sum_empty _
  rw [hsum]
  dsimp [probW2Q1]
  norm_num

/-- At `w = 2, Q ≡ 1`, `g₁(2, 1) > 0`, so `c₁(δ) = -g₁(2, 1) - δ / 2 < 0` for every `δ ∈ (0, 1)`
(opposite sign from Virasoro). -/
theorem probW2Q1_c1Delta_neg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (gwOuterTipDatum probW2Q1).c1Delta δ < 0 := by
  rw [(gwOuterTipDatum probW2Q1).c1Delta_eq hδ0 hδ1, probW2Q1_g1_eq]
  have hpi : 3 < π := Real.pi_gt_three
  have hpi_pos : 0 < π := Real.pi_pos
  have h1 : 2 / π < 1 := (div_lt_one hpi_pos).mpr (by linarith)
  linarith

theorem probW2Q1_e0 : E0Of (gwOuterTipDatum probW2Q1) := gw_e0 probW2Q1

theorem probW2Q1_e0ii' : E0ii'Of (gwOuterTipDatum probW2Q1) := gw_e0ii' probW2Q1

theorem probW2Q1_dphi_third :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ x : ℝ, xiStar < x →
      DifferentiableAt ℝ (deriv (deriv ((gwOuterStripDatum probW2Q1).dphi δ))) x ∧
        |deriv (deriv (deriv ((gwOuterStripDatum probW2Q1).dphi δ))) x| ≤
          C * ((min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) * Real.exp (-((π / 2) * x))) := by
  simpa [gwDecayRateX_probW2Q1] using gw_dphi_third probW2Q1

theorem probW2Q1_ray_third (P : CutoffParams) {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar + r0 ≤ x →
        DifferentiableAt ℝ (deriv (deriv (McOf (gwOuterStripDatum probW2Q1) P c))) x ∧
        |deriv (deriv (deriv (McOf (gwOuterStripDatum probW2Q1) P c))) x| ≤ C * c / (1 + x) :=
  gw_ray_third probW2Q1 P hr0

theorem probFracMu_e0 : E0Of (gwOuterTipDatum probFracMu) := gw_e0 probFracMu

theorem probFracMu_e0ii' : E0ii'Of (gwOuterTipDatum probFracMu) := gw_e0ii' probFracMu

theorem probFracMu_dphi_third :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ x : ℝ, xiStar < x →
      DifferentiableAt ℝ (deriv (deriv ((gwOuterStripDatum probFracMu).dphi δ))) x ∧
        |deriv (deriv (deriv ((gwOuterStripDatum probFracMu).dphi δ))) x| ≤
          C * ((min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) * Real.exp (-((π / 4) * x))) := by
  simpa [gwDecayRateX_probFracMu] using gw_dphi_third probFracMu

/-- Exercises `ray_thirdOf` at `μ = 1/8 < 1/4`, where `gwDecayRateX probFracMu = π / 4 < 1`. -/
theorem probFracMu_ray_third (P : CutoffParams) {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar + r0 ≤ x →
        DifferentiableAt ℝ (deriv (deriv (McOf (gwOuterStripDatum probFracMu) P c))) x ∧
        |deriv (deriv (deriv (McOf (gwOuterStripDatum probFracMu) P c))) x| ≤ C * c / (1 + x) :=
  gw_ray_third probFracMu P hr0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gwOuterTipDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gwOuterTipDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_e0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_e0ii'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e0ii'

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_quantile_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_quantile_clauses

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_ray_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_ray_third

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probW2Q1_e0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probFracMu_ray_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_ray_third

end FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
