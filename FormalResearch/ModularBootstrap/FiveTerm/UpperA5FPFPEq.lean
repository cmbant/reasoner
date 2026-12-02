module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift4

/-! # A5 defect: the Airy finite part depends only on the amplitude on `(0, W]`

`jet_eq_of_eq`: two `C¹` functions that agree on `(0, W]` have the same value and derivative at `0`.
`fp_eq_of_eq`: hence `airyWindowFinitePart f (f 0) (f' 0) W = airyWindowFinitePart g (g 0) (g' 0) W`.
Used to replace the chart amplitude `Au` (from `Q_defect`) by the shifted trace `Ae ∘ φ` of the E10 weight (`Hyp.fp_shift`).
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFPEq

open UpperA5WindowFinitePart

theorem jet_eq_of_eq {f g : ℝ → ℝ} {W : ℝ} (hW : 0 < W) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (h : ∀ w ∈ Ioc 0 W, f w = g w) : f 0 = g 0 ∧ deriv f 0 = deriv g 0 := by
  have hc : ContinuousWithinAt (fun w => f w - g w) (Ioc 0 W) 0 :=
    ((hf.continuous.sub hg.continuous).continuousAt).continuousWithinAt
  have hd : ContinuousWithinAt (fun w => deriv f w - deriv g w) (Ioc 0 W) 0 :=
    (((hf.continuous_deriv le_rfl).sub (hg.continuous_deriv le_rfl)).continuousAt).continuousWithinAt
  have hne : (𝓝[Ioc 0 W] (0 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hW.ne]
    exact ⟨le_rfl, hW.le⟩
  have hz : ∀ᶠ w in 𝓝[Ioc 0 W] (0 : ℝ), f w - g w = 0 :=
    eventually_nhdsWithin_of_forall fun w hw => sub_eq_zero.2 (h w hw)
  have hnb : Ioo 0 W ∈ 𝓝[Ioc 0 W] (0 : ℝ) := by
    refine mem_nhdsWithin.2 ⟨Iio W, isOpen_Iio, hW, ?_⟩
    rintro w ⟨hw1, hw2⟩
    exact ⟨hw2.1, hw1⟩
  have hz' : ∀ᶠ w in 𝓝[Ioc 0 W] (0 : ℝ), deriv f w - deriv g w = 0 := by
    filter_upwards [hnb] with w hw
    have : deriv f w = deriv g w := Filter.EventuallyEq.deriv_eq (by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with y hy using h y (Ioo_subset_Ioc_self hy))
    rw [this, sub_self]
  have e1 := tendsto_nhds_unique hc.tendsto (Tendsto.congr' (hz.mono fun w hw => hw.symm) tendsto_const_nhds)
  have e2 := tendsto_nhds_unique hd.tendsto (Tendsto.congr' (hz'.mono fun w hw => hw.symm) tendsto_const_nhds)
  exact ⟨by linarith only [e1], by linarith only [e2]⟩

theorem fp_eq_of_eq {f g : ℝ → ℝ} {W : ℝ} (hW : 0 < W) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (h : ∀ w ∈ Ioc 0 W, f w = g w) :
    airyWindowFinitePart f (f 0) (deriv f 0) W = airyWindowFinitePart g (g 0) (deriv g 0) W := by
  obtain ⟨h0, h1⟩ := jet_eq_of_eq hW hf hg h
  rw [h0, h1]
  unfold airyWindowFinitePart
  congr 1
  rw [intervalIntegral.integral_of_le hW.le, intervalIntegral.integral_of_le hW.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  simp only [h v hv]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFPEq.fp_eq_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fp_eq_of_eq

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFPEq
