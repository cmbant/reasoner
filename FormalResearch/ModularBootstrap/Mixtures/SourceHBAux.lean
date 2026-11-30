module

public import FormalResearch.ModularBootstrap.Mixtures.SourceNodes
public import FormalResearch.ModularBootstrap.FixedWeightBand.HBInstance

/-!
# Chart and Parameter Lemmas at a General Strict HB Level for Signed Common Sources

Source: `CFT/modular_bootstrap/paper/lower_o1_two_edge.tex`, Theorem `FT-L.FW` (`wone:ftlfw`), Steps 0-2, for
`C : CommonSource` and `Q : LemmaQSrcData C` (the analogues of `LemmaQData.deltaChart_err`,
`LemmaQData.exists_chartPoint_near`, `uT_facts`, `uT_range_of_violatorHB`, `bootstrapParamsForHB`).

* `LemmaQSrcData.exists_chartPoint_near`: a prescribed level within `R_off` of the linearised chart is a chart image;
* `uT_range_of_violatorHB_src`: range `t_{m₀} < u_T ≤ -1` of the violator threshold;
* `bootstrapParamsForHBSrc`: concrete `BootstrapParams` at the HB level `D`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.Special FormalResearch.TwoEdgeBootstrap
open Crossing PoissonJensen TipFront ConcreteBootstrap FixedWeightTip FixedWeightBand WeightAxioms
open FormalResearch.ModularBootstrap.Chart FormalResearch.SignUncertainty

/-- The quadratic chart error of Step 5 of `wone:ftlfw` in two-sided form on the full-scale disc. -/
lemma LemmaQSrcData.deltaChart_err {C : CommonSource} (Q : LemmaQSrcData C) {c' u : ℝ} (hc' : 0 < c')
    (hu : |u| ≤ Q.AC c' ^ 2) :
    |virasoroDeltaChart c' u - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * u)| ≤
      chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * u ^ 2 :=
  virasoro_deltaChart_err hc' (Q.abs_le_virasoro hc'.le hu)

/-- **The prescribed level is a chart image** (Step 1 of `wone:ftlfw`, prescribed nodes): if
`|t - (ξ̄ c' - c_* c'^{1/3} u₁)| ≤ R_off`, `D = (R_off + 1)/c_*`, the window `|u₁| + D c'^{-1/3}` lies in the disc and the
chart remainder is at most `1` there, then `t = Δ(ũ)` with `|ũ - u₁| ≤ D c'^{-1/3}`. -/
lemma LemmaQSrcData.exists_chartPoint_near {C : CommonSource} (Q : LemmaQSrcData C) {c' u₁ R_off D : ℝ} (hc' : 0 < c')
    (hR : 0 ≤ R_off) (hD : D = (R_off + 1) / cStar)
    (hdom : |u₁| + D * c' ^ (-(1 / 3 : ℝ)) ≤ Q.AC c' ^ 2)
    (herr : chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * (|u₁| + D * c' ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 1)
    {t : ℝ} (ht : |t - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * u₁)| ≤ R_off) :
    ∃ ũ : ℝ, |ũ - u₁| ≤ D * c' ^ (-(1 / 3 : ℝ)) ∧ virasoroDeltaChart c' ũ = t := by
  have hc := cStar_pos
  have hD_nn : 0 ≤ D := by rw [hD]; positivity
  set s : ℝ := D * c' ^ (-(1 / 3 : ℝ)) with hs
  have hp : 0 < c' ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc' _
  have hs_nn : 0 ≤ s := by positivity
  have hcs : c' ^ (1 / 3 : ℝ) * s = D := by
    rw [hs, ← mul_assoc, mul_comm (c' ^ (1 / 3 : ℝ)) D, mul_assoc, rpow_third_mul_rpow_neg_third hc',
      mul_one]
  have hcD : cStar * D = R_off + 1 := by rw [hD]; field_simp
  have hCξ := chartParams.hCxi_nn
  have hε_nn : 0 ≤ chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) := by positivity
  set L : ℝ := xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * u₁ with hL
  have hmem : ∀ u : ℝ, |u - u₁| ≤ s → |u| ≤ Q.AC c' ^ 2 ∧
      chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * u ^ 2 ≤ 1 := by
    intro u hu
    have h1 : |u| ≤ |u₁| + s := by
      calc |u| = |(u - u₁) + u₁| := by ring_nf
        _ ≤ |u - u₁| + |u₁| := abs_add_le _ _
        _ ≤ |u₁| + s := by linarith
    refine ⟨h1.trans hdom, ?_⟩
    have h2 : u ^ 2 ≤ (|u₁| + s) ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * u ^ 2
        ≤ chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * (|u₁| + s) ^ 2 := by gcongr
      _ ≤ 1 := herr
  have hlo : u₁ - s ≤ u₁ + s := by linarith
  have hcont : ContinuousOn (virasoroDeltaChart c') (Icc (u₁ - s) (u₁ + s)) := by
    intro u hu
    have hu' : |u - u₁| ≤ s := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (virasoroDeltaChart_hasDerivAt hc' (Q.abs_le_virasoro hc'.le (hmem u hu').1)).continuousAt.continuousWithinAt
  have hab := abs_le.mp ht
  have hleft : t ≤ virasoroDeltaChart c' (u₁ - s) := by
    have hu' : |(u₁ - s) - u₁| ≤ s := by rw [show u₁ - s - u₁ = -s by ring, abs_neg, abs_of_nonneg hs_nn]
    obtain ⟨-, hE⟩ := hmem _ hu'
    have h := (abs_le.mp (Q.deltaChart_err hc' (hmem _ hu').1)).1
    have e1 : cStar * c' ^ (1 / 3 : ℝ) * (u₁ - s) = cStar * c' ^ (1 / 3 : ℝ) * u₁ - cStar * D := by
      rw [← hcs]; ring
    rw [e1] at h
    linarith
  have hright : virasoroDeltaChart c' (u₁ + s) ≤ t := by
    have hu' : |(u₁ + s) - u₁| ≤ s := by rw [show u₁ + s - u₁ = s by ring, abs_of_nonneg hs_nn]
    obtain ⟨-, hE⟩ := hmem _ hu'
    have h := (abs_le.mp (Q.deltaChart_err hc' (hmem _ hu').1)).2
    have e1 : cStar * c' ^ (1 / 3 : ℝ) * (u₁ + s) = cStar * c' ^ (1 / 3 : ℝ) * u₁ + cStar * D := by
      rw [← hcs]; ring
    rw [e1] at h
    linarith
  obtain ⟨u, hu, hut⟩ := intermediate_value_Icc' hlo hcont ⟨hright, hleft⟩
  exact ⟨u, abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩, hut⟩


/-- `u_T` lies above `z` when `T < Δ(z)`, below `A_{c'}²`, and `Δ(u_T) = T`. -/
lemma uT_facts_src {C : CommonSource} (Q : LemmaQSrcData C) {c' T z : ℝ} (hc' : Q.cQ ≤ c')
    (hz_lo : -(Q.AC c' ^ 2) ≤ z) (hz_hi : z ≤ Q.AC c' ^ 2)
    (hT_A2 : virasoroDeltaChart c' (Q.AC c' ^ 2) ≤ T)
    (hT_z : T < virasoroDeltaChart c' z) :
    z < virasoroUT c' T ∧ virasoroUT c' T ≤ Q.AC c' ^ 2 ∧
      virasoroDeltaChart c' (virasoroUT c' T) = T := by
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) hc'
  have hu_mem := Q.UT_between hc'_pos hz_lo le_rfl hz_hi hT_A2 hT_z.le
  refine ⟨?_, hu_mem.1.2, hu_mem.2⟩
  by_contra hle
  have := (Q.deltaChart_strictAnti hc'_pos).antitoneOn
    ⟨hz_lo.trans hu_mem.1.1, hu_mem.1.2⟩ ⟨hz_lo, hz_hi⟩ (not_lt.mp hle)
  linarith [hu_mem.2]


/-- Concrete `BootstrapParams` for the HB level `D` at scale `b > 0`: the line constant `C_line` bounds
`lineCaW A_thr` at the cutoff radius in use; `(28/5)` is the good-circle factor `168 √π/(30 √π)`. -/
noncomputable def bootstrapParamsForHBSrc {C : CommonSource} (Q : LemmaQSrcData C) (D : ShellHBData)
    (b : ℝ) (hb : 0 < b) (C_fb : ℝ) (hC_fb : 1 ≤ C_fb)
    (C_gap κ_gap : ℝ) (hκ_gap : 0 < κ_gap) (C_line D_1 : ℝ) (hD_1 : 0 < D_1) :
    BootstrapParams where
  b := b
  C_a := max ((28 / 5 : ℝ) * virasoroArcCovConst) (C_line + 3 * Q.C0)
  C_unc := (28 / 5 : ℝ) * Q.arcUncConst
  C_1 := Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) * (shellHBQuantData D).1.2.2
  w_star := 1 / hbWeight D (D.tm : ℂ)
  κ_star := (shellHBQuantData D).1.2.1
  C_α := 0
  C_fb := C_fb
  D_1 := D_1
  η_0 := hbZeroGapBelow D
  δ_star := (shellHBQuantData D).1.1
  κ := κ_gap
  C_0 := max 1 C_gap
  C_L := 4 * C_fb
  γ := 1
  k_0 := 5
  hb := hb
  hCa := le_trans (mul_nonneg (by norm_num) virasoroArcCovConst_pos.le) (le_max_left _ _)
  hCunc := mul_nonneg (by norm_num) Q.arcUncConst_pos.le
  hC1 := mul_pos (Real.exp_pos _) (shellHBQuantData D).2.2.2.2.1
  hw_star := one_div_pos.mpr (hbWeight_eq_real D (D.S_zero D.tm_mem)).2
  hκ_star := (shellHBQuantData D).2.2.2.1
  hCα := le_rfl
  hCfb := hC_fb
  hD1 := hD_1.le
  hη0 := hbZeroGapBelow_pos D
  hδ_star := (shellHBQuantData D).2.1
  hκ := hκ_gap
  hC0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  hCL := by linarith
  hγ := zero_le_one
  hk0 := by omega


/-- Range of a violator threshold at the HB level `D`: `u_T ∈ (t_{m₀}, t_{m₀} + 1/2]`, so `u_T ≤ -1`, and the chart
inequalities `Δ(-1), Δ(0) ≤ T ≤ Δ(-R)` for `|t_{m₀}| ≤ R ≤ A²`. -/
lemma uT_range_of_violatorHB_src {C : CommonSource} (Q : LemmaQSrcData C) {c' T z R : ℝ} (hc' : Q.cQ ≤ c')
    (hz_lo : -(Q.AC c' ^ 2) ≤ z) (hz_a1 : z ≤ airyZero 1)
    (hAC : 4 ≤ Q.AC c' ^ 2)
    (hT_A2 : virasoroDeltaChart c' (Q.AC c' ^ 2) ≤ T)
    (hT_z : T < virasoroDeltaChart c' z) (hx : virasoroUT c' T - z ≤ 1 / 2)
    (hzR : |z| ≤ R) (hR_ub : R ≤ Q.AC c' ^ 2) :
    z < virasoroUT c' T ∧ virasoroUT c' T ≤ -1 ∧ virasoroDeltaChart c' (-1) ≤ T ∧
      virasoroDeltaChart c' 0 ≤ T ∧ T ≤ virasoroDeltaChart c' (-R) := by
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) hc'
  have ha1 := airyZero_one
  have hz_neg : z < 0 := by linarith [ha1.2]
  obtain ⟨huT_gt, huT_AC, huT_Δ⟩ := uT_facts_src Q (z := z) hc' hz_lo
    (by linarith [sq_nonneg (Q.AC c')]) hT_A2 hT_z
  set u_T := virasoroUT c' T
  have huT_m1 : u_T ≤ -1 := by linarith [ha1.2]
  have hlo : -(Q.AC c' ^ 2) ≤ u_T := by linarith
  have hanti := Q.deltaChart_strictAnti hc'_pos
  refine ⟨huT_gt, huT_m1, ?_, ?_, ?_⟩
  · rw [← huT_Δ]
    exact hanti.antitoneOn ⟨hlo, huT_AC⟩ ⟨by linarith, by linarith⟩ huT_m1
  · rw [← huT_Δ]
    exact hanti.antitoneOn ⟨hlo, huT_AC⟩ ⟨by linarith, by linarith⟩ (by linarith)
  · rw [← huT_Δ]
    have hzR' : -R ≤ z := by linarith [neg_abs_le z]
    exact hanti.antitoneOn ⟨by linarith, by linarith [sq_nonneg (Q.AC c')]⟩ ⟨hlo, huT_AC⟩
      (by linarith)

end FormalResearch.ModularBootstrap.Mixtures
