module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurentChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Deriv

/-! # A5 step (4a-iii): the inverse chart through the tip

`tip_inverse`: there is `G : ℝ → ℝ` and `ε > 0` with `G = langerTauInv` on `[0, ∞)`, `G 0 = ξ_*`, and for every `s > -ε`: `G s > 0`, `τ(G s) = s`,
`τ'(G s) > 0`, `HasDerivAt G (τ'(G s))⁻¹ s`.  (`G` is the `C³` local inverse of `τ` at `ξ_*` below `0`, `langerTauInv` above.)  This is the chart
`x(w) = G(λ w/κ)` of the signed Airy window through the tip, used to change variables in the `gfin` integral (where `w` runs below `0`).
Class: proved. -/

@[expose] public section

open Set Filter Topology Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTipChart

open FiveTerm.UpperDesign UpperA5FPLaurentChart FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Upper.Ramped FiveTerm.OuterStrip

theorem tip_inverse : ∃ (G : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ (∀ s, 0 ≤ s → G s = langerTauInv s) ∧ G 0 = xiStar ∧
    ∀ s, -ε < s → 0 < G s ∧ langerTau (G s) = s ∧ 0 < deriv langerTau (G s) ∧
      HasDerivAt G (deriv langerTau (G s))⁻¹ s := by
  obtain ⟨g, ε0, hε0, hgc, hgd, hg0, hev, hgeq⟩ := local_inverse
  have hca : ContDiffAt ℝ 1 langerTau xiStar := (contDiffOn_langerTau 1).contDiffAt (Ioi_mem_nhds xiStar_pos)
  -- a neighbourhood of `0` where everything holds
  have hcg : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 g s := hgc.eventually (by simp)
  have hgc0 : ContinuousAt g 0 := hgd.continuousAt
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < g s := hgc0.eventually (lt_mem_nhds (by rw [hg0]; exact xiStar_pos))
  have hτ'c : ContinuousAt (deriv langerTau) xiStar :=
    ((contDiffOn_langerTau 1).continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).continuousAt (Ioi_mem_nhds xiStar_pos)
  have hτ'pos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < deriv langerTau (g s) := by
    have : ContinuousAt (fun s => deriv langerTau (g s)) 0 := by
      have := hτ'c.comp_of_eq (f := g) (x := 0) hgc0 hg0
      exact this
    exact this.eventually (lt_mem_nhds (by show (0:ℝ) < deriv langerTau (g 0); rw [hg0, deriv_langerTau_xiStar]; norm_num))
  have hall := (hcg.and hpos).and (hτ'pos.and hev)
  obtain ⟨ε1, hε1, hU⟩ := Metric.eventually_nhds_iff.mp hall
  set ε := min ε0 ε1 with hε
  have hεpos : 0 < ε := lt_min hε0 hε1
  -- derivative of `g` at points of the neighbourhood
  have hgder : ∀ s, |s| < ε1 → HasDerivAt g (deriv langerTau (g s))⁻¹ s := by
    intro s hs
    obtain ⟨⟨hcs, hps⟩, hts, hes⟩ := hU (by rwa [Real.dist_eq, sub_zero])
    have hgs : DifferentiableAt ℝ g s := (hcs.differentiableAt (by norm_num))
    have hτd : HasDerivAt langerTau (deriv langerTau (g s)) (g s) :=
      (((contDiffOn_langerTau 1).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hps)).hasDerivAt
    have hcomp := hτd.comp s hgs.hasDerivAt
    have hid : (langerTau ∘ g) =ᶠ[𝓝 s] id := by
      have : IsOpen {t : ℝ | |t| < ε1} := isOpen_lt continuous_abs continuous_const
      filter_upwards [this.mem_nhds hs] with t ht
      exact (hU (by rwa [Real.dist_eq, sub_zero])).2.2
    have h1 : deriv langerTau (g s) * deriv g s = 1 := by
      have := (hcomp.congr_of_eventuallyEq hid.symm)
      have h2 := (hasDerivAt_id s).unique this
      simpa using h2.symm
    have hne : deriv langerTau (g s) ≠ 0 := hts.ne'
    have : deriv g s = (deriv langerTau (g s))⁻¹ := by field_simp; linarith only [h1]
    rw [← this]; exact hgs.hasDerivAt
  let G : ℝ → ℝ := fun s => if 0 ≤ s then langerTauInv s else g s
  have hG_nonneg : ∀ s, 0 ≤ s → G s = langerTauInv s := fun s hs => by simp [G, hs]
  have hG_g : ∀ s, s < ε0 → G s = g s := by
    intro s hs
    by_cases h : 0 ≤ s
    · rw [hG_nonneg s h]; exact (hgeq s h hs).symm
    · simp [G, h]
  have hG0 : G 0 = xiStar := by rw [hG_g 0 hε0, hg0]
  refine ⟨G, ε, hεpos, hG_nonneg, hG0, fun s hs => ?_⟩
  rcases lt_trichotomy s 0 with hneg | hzero | hpos'
  · have hsε1 : |s| < ε1 := by
      rw [abs_lt]; constructor <;> linarith only [hs, min_le_right ε0 ε1, hneg, hε1]
    obtain ⟨⟨hcs, hps⟩, hts, hes⟩ := hU (by rwa [Real.dist_eq, sub_zero])
    have hGs : G s = g s := hG_g s (by linarith only [hneg, hε0])
    have hev' : G =ᶠ[𝓝 s] g := by
      filter_upwards [Iio_mem_nhds (show s < ε0 by linarith only [hneg, hε0])] with t ht using hG_g t ht
    rw [hGs]
    exact ⟨hps, hes, hts, (hgder s hsε1).congr_of_eventuallyEq hev'⟩
  · subst hzero
    have hev' : G =ᶠ[𝓝 0] g := by
      filter_upwards [Iio_mem_nhds hε0] with t ht using hG_g t ht
    rw [hG0]
    refine ⟨xiStar_pos, langerTau_xiStar, by rw [deriv_langerTau_xiStar]; norm_num, ?_⟩
    have := (hgder 0 (by simpa using hε1)).congr_of_eventuallyEq hev'
    rw [hg0] at this
    exact this
  · have hGs : G s = langerTauInv s := hG_nonneg s hpos'.le
    have hx : xiStar < langerTauInv s := FiveTerm.UpperE0.langerTauInv_gt hpos'
    have hx0 : 0 < langerTauInv s := xiStar_pos.trans hx
    have hev' : G =ᶠ[𝓝 s] langerTauInv := by
      filter_upwards [Ioi_mem_nhds hpos'] with t ht using hG_nonneg t ht.le
    rw [hGs]
    exact ⟨hx0, langerTau_langerTauInv hpos'.le, deriv_langerTau_pos hx0,
      (hasDerivAt_langerTauInv hpos').congr_of_eventuallyEq hev'⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTipChart.tip_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_inverse

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTipChart
