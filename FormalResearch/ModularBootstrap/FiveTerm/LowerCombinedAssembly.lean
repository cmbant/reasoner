module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedTrunc

/-!
# `cts:rosc-uncond` (4) at Virasoro: the combined dual identity (`LowerCombinedAssembly`)

`virasoro_combined`: at every good radius `R ∈ [c₁² c^{2/3}, 4 c₁² c^{2/3}]` on the band `T ≤ Δ_c(-A_thr)`,
`|P_R(H) + g_vac/(2π M) + lowerBand| ≤ C (c⁻¹ η_R + c^{-4/3})`, where `M = cardyNorm`.  This is the sum of
`virasoro_rosc_band_untrunc` (which reduces the left side to `2 Y_all`) and `virasoro_dual_pairing_bound`
(`|2 Y_all| ≤ C c^{-4/3}`).  The vacuum term is normalised by `M` (Paper II fixes `M[g] = 1`).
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

end
end FormalResearch.ModularBootstrap.FiveTerm
