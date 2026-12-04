module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedTrunc

/-!
# `cts:rosc-uncond` (4) and Unconditional General-Weight Lower Half of `ctu:five` (`LowerCombinedAssembly`)

* `virasoro_combined`: `cts:rosc-uncond` (4) at spinless Virasoro;
* `gw_combined`: `cts:rosc-uncond` (4) at arbitrary `(prob : FixedWeightProblem)` and
  `(Q : LemmaQData prob)` (no sign assumption on `c0StarOf`);
* `generalWeight_lowerPhaseSharp` / `generalWeight_lowerPhaseSharp_uncond`: unconditional sharp
  log-free `LowerPhaseStatementSharp prob (c0StarOf ...) (gamma0WA ...) C` for every
  `prob : FixedWeightProblem`;
* `generalWeight_ctu_five_lower`: unconditional general-weight lower bound of `ctu:five`
  (`Δ_best(c) ≥ c/Λ_V + A_opt c^{1/3} + c_0^*(w, Q) + c_1^Langer c^{-1/3} + d_2^*(w, Q) c^{-2/3} - C_- c^{-1}`),
  via `delta_best_ge_of_phase_sharp`.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.FixedWeightBand
open FormalResearch.ModularBootstrap.GeneralWeight
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Contour
open FormalResearch.ModularBootstrap.Upper.Comb

noncomputable section

/-- **`cts:rosc-uncond` (4) at Virasoro** (the combined dual identity at every good radius on the band
`T ≤ Δ_c(-A_thr)`), with the vacuum term `g_vac / (2π M[g])` normalised by the Cardy norm. -/
theorem virasoro_combined :
    ∃ cc C : ℝ, ∀ c : ℝ, cc ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ),
      virasoroProblem.IsWeaklyFeasible (c / 12) T g →
      LowerViolator virasoroPhi c T → T ≤ virasoroDeltaChart c (-virasoroAThr) →
      ∀ (N : ℕ) (R : ℝ), LowerGoodCircle N R → LowerRadiusRange virasoroC1 c R →
        |lowerPNodes N (lowerH virasoroProblem virasoroPhi c g R) +
            virasoroProblem.gVac (c / 12) g / (2 * π * virasoroProblem.cardyNorm (c / 12) g) +
            lowerBand virasoroProblem Gout virasoroPhi virasoroUhat c R g| ≤
          C * (c ^ (-1 : ℝ) * lowerEta virasoroProblem virasoroPhi c g R + c ^ (-(4 / 3 : ℝ))) := by
  obtain ⟨cc_r, C_r, hcc_r, hCr, hRosc⟩ := virasoro_rosc_band_untrunc
  obtain ⟨cc_d, C_d, hcc_d, hCd, hDual⟩ := virasoro_dual_pairing_bound
  refine ⟨max cc_r cc_d, C_r + C_d, fun c hc T g hwf hviol hT N R hgood hR => ?_⟩
  have hc_r : cc_r ≤ c := (le_max_left _ _).trans hc
  have hc_d : cc_d ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by
    have := virasoroCQEnv_ge; linarith only [this, hcc_r, hc_r]
  have h1 := hRosc hc_r hwf hviol hT hgood hR
  have h2 := hDual hc_d hwf hviol hT
  have hR0 : 0 ≤ R := by
    have : 0 ≤ lowerRmin virasoroC1 c := by unfold lowerRmin; positivity
    exact this.trans hR.1
  have hη0 : 0 ≤ lowerEta virasoroProblem virasoroPhi c g R :=
    intervalIntegral.integral_nonneg (by positivity) (fun θ _ =>
      div_nonneg (mul_nonneg hR0 (add_nonneg (norm_nonneg _) (norm_nonneg _))) (airyEnv_pos _).le)
  have hm1 : c ^ (-1 : ℝ) = c⁻¹ := Real.rpow_neg_one c
  have hE0 : 0 ≤ c⁻¹ * lowerEta virasoroProblem virasoroPhi c g R := mul_nonneg (inv_nonneg.2 hc0.le) hη0
  have hd0 : 0 ≤ c ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hc0.le _
  rw [hm1]
  set A := lowerPNodes N (lowerH virasoroProblem virasoroPhi c g R) +
    virasoroProblem.gVac (c / 12) g / (2 * π * virasoroProblem.cardyNorm (c / 12) g) +
    lowerBand virasoroProblem Gout virasoroPhi virasoroUhat c R g
  set Y := 2 * ((virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
    ∫ t in Ioi (virasoroDeltaChart c 0),
      g t * virasoroProblem.cardyV (c / 12) t * lowerSc Gout c (√(3 * t / c)))
  have hAY : |A| ≤ |A - Y| + |Y| := by
    calc |A| = |(A - Y) + Y| := by ring_nf
      _ ≤ |A - Y| + |Y| := abs_add_le _ _
  have h2' : |Y| ≤ C_d * c ^ (-(4 / 3 : ℝ)) := h2
  calc |A| ≤ |A - Y| + |Y| := hAY
    _ ≤ C_r * (c⁻¹ * lowerEta virasoroProblem virasoroPhi c g R + c ^ (-(4 / 3 : ℝ))) +
          C_d * c ^ (-(4 / 3 : ℝ)) := add_le_add h1 h2'
    _ ≤ (C_r + C_d) * (c⁻¹ * lowerEta virasoroProblem virasoroPhi c g R + c ^ (-(4 / 3 : ℝ))) := by
        nlinarith only [hCd, hE0, hd0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.virasoro_combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms virasoro_combined

/-- **`cts:rosc-uncond` (4) at general fixed weight `(w, Q)`** (`ctu:five` lower half):
at every good radius `R ∈ [c₁² c^{2/3}, 4 c₁² c^{2/3}]` (`c₁ = gwJointC1 prob Q`) on the band
`T ≤ Δ_c(-virasoroAThr)`, with no sign assumption on `c0StarOf`,
`|P_R(H) + g_vac/(2π M) + lowerBand| ≤ C (c⁻¹ η_R + c^{-4/3})`. -/
theorem gw_combined (prob : FixedWeightProblem) (Q : LemmaQData prob) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w prob.hw hA
    let uhat := gwUhat prob.w prob.hw hA
    ∃ cc C : ℝ, ∀ c : ℝ, cc ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ),
      prob.IsWeaklyFeasible (c / 12) T g →
      LowerViolator phi c T → T ≤ virasoroDeltaChart c (-virasoroAThr) →
      ∀ (N : ℕ) (R : ℝ), LowerGoodCircle N R → LowerRadiusRange (gwJointC1 prob Q) c R →
        |lowerPNodes N (lowerH prob phi c g R) +
            prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
            lowerBand prob (GoutWA prob.w (nullAmp prob)) phi uhat c R g| ≤
          C * (c ^ (-1 : ℝ) * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ))) := by
  intro hA phi uhat
  obtain ⟨cc_r, C_r, hcc_r, hCr, hRosc⟩ := gw_rosc_band_untrunc prob Q
  obtain ⟨cc_d, C_d, hcc_d, hCd, hDual⟩ := gw_dual_pairing_bound prob Q
  refine ⟨max cc_r cc_d, C_r + C_d, fun c hc T g hwf hviol hT N R hgood hR => ?_⟩
  have hc_r : cc_r ≤ c := (le_max_left _ _).trans hc
  have hc_d : cc_d ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by
    have := Q.hcQ_10000; linarith only [this, hcc_r, hc_r]
  have h1 := hRosc hc_r hwf hviol hT hgood hR
  have h2 := hDual hc_d hwf hviol hT
  have hR0 : 0 ≤ R := by
    have : 0 ≤ lowerRmin (gwJointC1 prob Q) c := by unfold lowerRmin; positivity
    exact this.trans hR.1
  have hη0 : 0 ≤ lowerEta prob phi c g R :=
    intervalIntegral.integral_nonneg (by positivity) (fun θ _ =>
      div_nonneg (mul_nonneg hR0 (add_nonneg (norm_nonneg _) (norm_nonneg _))) (airyEnv_pos _).le)
  have hm1 : c ^ (-1 : ℝ) = c⁻¹ := Real.rpow_neg_one c
  have hE0 : 0 ≤ c⁻¹ * lowerEta prob phi c g R := mul_nonneg (inv_nonneg.2 hc0.le) hη0
  have hd0 : 0 ≤ c ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hc0.le _
  rw [hm1]
  set A := lowerPNodes N (lowerH prob phi c g R) +
    prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
    lowerBand prob (GoutWA prob.w (nullAmp prob)) phi uhat c R g
  set Y := 2 * ((prob.cardyNorm (c / 12) g)⁻¹ *
    ∫ t in Ioi (virasoroDeltaChart c 0),
      g t * prob.cardyV (c / 12) t * lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))
  have hAY : |A| ≤ |A - Y| + |Y| := by
    calc |A| = |(A - Y) + Y| := by ring_nf
      _ ≤ |A - Y| + |Y| := abs_add_le _ _
  calc |A| ≤ |A - Y| + |Y| := hAY
    _ ≤ C_r * (c⁻¹ * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ))) +
          C_d * c ^ (-(4 / 3 : ℝ)) := add_le_add h1 h2
    _ ≤ (C_r + C_d) * (c⁻¹ * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ))) := by
        nlinarith only [hCd, hE0, hd0]

/-- **Unconditional general-weight sharp lower phase bound (`ctu:five` lower half, `cts:lower-main`)**:
for every `(prob : FixedWeightProblem)` and `(Q : LemmaQData prob)` with **no sign hypothesis on
`c0StarOf`**, `∃ C ≥ 0, LowerPhaseStatementSharp prob (c0StarOf ...) (gamma0WA ...) C`. -/
theorem generalWeight_lowerPhaseSharp (prob : FixedWeightProblem) (Q : LemmaQData prob) :
    ∃ C : ℝ, 0 ≤ C ∧
      LowerPhaseStatementSharp prob
        (Mixtures.c0StarOf prob.w prob.hw prob)
        (gamma0WA prob.w prob.hw (jetAmplitude_nullAmp prob)) C := by
  obtain ⟨cc, C_d, _, _, hDual⟩ := gw_dual_pairing_bound prob Q
  exact fixedWeight_lowerPhase_of_dual_pairing prob Q
    ⟨cc, C_d, fun c hc T g hwf hviol hT => hDual hc hwf hviol hT⟩

/-- **Unconditional `Q`-free general-weight sharp lower phase bound (`ctu:five` lower half)**:
discharges `Q` via `LemmaQData.nonempty prob`. -/
theorem generalWeight_lowerPhaseSharp_uncond (prob : FixedWeightProblem) :
    ∃ C : ℝ, 0 ≤ C ∧
      LowerPhaseStatementSharp prob
        (Mixtures.c0StarOf prob.w prob.hw prob)
        (gamma0WA prob.w prob.hw (jetAmplitude_nullAmp prob)) C := by
  obtain ⟨Q⟩ := LemmaQData.nonempty prob
  exact generalWeight_lowerPhaseSharp prob Q

/-- **Unconditional lower half of `ctu:five` (`ctu:main`, Paper II) for every `prob : FixedWeightProblem`**:
with `c₀* = c0StarOf prob.w prob.hw prob` (arbitrary sign) and
`γ₀ = gamma0WA prob.w prob.hw (jetAmplitude_nullAmp prob)`, there exist `Cm, c₁` such that for all `c ≥ c₁`,
`c / Λ_V + A_opt c^{1/3} + c₀* + c₁^Langer c^{-1/3} + d₂*(c₀*, γ₀) c^{-2/3} - Cm c^{-1} ≤ prob.Delta_best c`. -/
theorem generalWeight_ctu_five_lower (prob : FixedWeightProblem) :
    let c0 := Mixtures.c0StarOf prob.w prob.hw prob
    let γ0 := gamma0WA prob.w prob.hw (jetAmplitude_nullAmp prob)
    ∃ Cm c₁ : ℝ, ∀ c : ℝ, c₁ ≤ c →
      c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + c0 + c1Langer * c ^ (-(1 / 3) : ℝ) +
        d2Of c0 γ0 * c ^ (-(2 / 3) : ℝ) - Cm * c ^ (-1 : ℝ) ≤
      prob.Delta_best c := by
  obtain ⟨C, hC, hL⟩ := generalWeight_lowerPhaseSharp_uncond prob
  exact delta_best_ge_of_phase_sharp prob _ _ C hC hL

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_combined

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.generalWeight_lowerPhaseSharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalWeight_lowerPhaseSharp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.generalWeight_lowerPhaseSharp_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalWeight_lowerPhaseSharp_uncond

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.generalWeight_ctu_five_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalWeight_ctu_five_lower

end
end FormalResearch.ModularBootstrap.FiveTerm
