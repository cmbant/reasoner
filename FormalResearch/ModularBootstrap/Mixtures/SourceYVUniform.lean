module

public import FormalResearch.ModularBootstrap.Mixtures.SourceLemmaZ

/-!
# Band-feedback input for `CommonSource`, uniform in the cutoff radius

Source port of `LemmaQData.yvInputForW_uniform` (`FixedWeightBand/BootstrapWYV.lean`, `vlo:YV`, `wone:ftlfw` Step 3):
for a cap `A_cap > 0` and a scale `0 < b ≤ b_V` with `2 b² ≤ scaleThresh` there are `C_fb ≥ 1` and `c_YV ≥ 10000` such that
`YVInputAtForSrcThr C.src A_thr b (psiTildeSrc C.src) C_fb c_YV` holds for every `0 < A_thr ≤ A_cap`.

* `yvInputForSrc_uniform`: the uniform input (the constants are those of the cap `A_cap`; the cutoff radius only enters
  through the hypotheses `A_thr ≤ R`, `T ≤ Δ(-A_thr) ≤ Δ(-A_cap)`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.TwoEdgeBootstrap FormalResearch.ModularBootstrap.Chart
  FormalResearch.ModularBootstrap.ConcreteBootstrap FormalResearch.ModularBootstrap.FixedWeightBand

/-- **Band-feedback input, uniform in the cutoff radius, for `CommonSource`** (`vlo:YV`, `wone:ftlfw` Step 3): for every
cap `A_cap > 0` and scale `0 < b ≤ b_V` with `2 b² ≤ scaleThresh` there are `C_fb ≥ 1` and `c_YV ≥ 10000` with
`YVInputAtForSrcThr C.src A_thr b (psiTildeSrc C.src) C_fb c_YV` for every `0 < A_thr ≤ A_cap`. -/
theorem yvInputForSrc_uniform {C : CommonSource} (Q : LemmaQSrcData C) {A_cap b : ℝ} (hA : 0 < A_cap)
    (hb_pos : 0 < b) (hb_le : b ≤ Q.bV) (hScale : 2 * b ^ 2 ≤ Q.scaleThresh) :
    ∃ C_fb c_YV : ℝ, 1 ≤ C_fb ∧ 10000 ≤ c_YV ∧
      ∀ ⦃A_thr : ℝ⦄, 0 < A_thr → A_thr ≤ A_cap →
        YVInputAtForSrcThr C.src A_thr b (psiTildeSrc C.src) C_fb c_YV := by
  obtain ⟨C_fb, c₀, hC_fb, hc₀, hY⟩ := yvInputForSrc_of_scaleCompat_thr Q hA hb_pos hb_le hScale
  have hb2 : 0 < b ^ 2 := by positivity
  refine ⟨C_fb, max c₀ ((A_cap / b ^ 2) ^ (3 / 2 : ℝ)), hC_fb, hc₀.trans (le_max_left _ _), ?_⟩
  intro A_thr hA_thr hA_le c' T R hc' hR_thr hR_lo hR_hi η g hg hT_lo hT_hi
  have hc'_pos : 0 < c' := by
    have := Q.hcQ_10000
    have h1 : 10000 ≤ c₀ := hc₀
    have := (le_max_left c₀ ((A_cap / b ^ 2) ^ (3 / 2 : ℝ))).trans hc'
    linarith
  have hc'_c₀ : c₀ ≤ c' := (le_max_left _ _).trans hc'
  have hc'_pow : (A_cap / b ^ 2) ^ (3 / 2 : ℝ) ≤ c' := (le_max_right _ _).trans hc'
  have hcap_le : A_cap ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) := by
    have h1 : ((A_cap / b ^ 2) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤ c' ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hA.le hb2.le) _) hc'_pow (by norm_num)
    rw [← Real.rpow_mul (div_nonneg hA.le hb2.le), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
      Real.rpow_one, div_le_iff₀ hb2] at h1
    linarith
  have hAcap_R : A_cap ≤ R := hcap_le.trans hR_lo
  have hAC : chartACAt b c' ^ 2 ≤ Q.AC c' ^ 2 := Q.ACAt_sq_le hb_pos.le hb_le hc'_pos.le
  have hT_cap : T ≤ virasoroDeltaChart c' (-A_cap) :=
    hT_hi.trans ((Q.deltaChart_strictAnti hc'_pos).antitoneOn
      ⟨by linarith, by linarith [sq_nonneg (Q.AC c')]⟩
      ⟨by linarith, by linarith [sq_nonneg (Q.AC c')]⟩ (by linarith))
  exact hY hc'_c₀ hAcap_R hR_lo hR_hi hg hT_lo hT_cap

end FormalResearch.ModularBootstrap.Mixtures

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.yvInputForSrc_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.yvInputForSrc_uniform
