module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPtermIbp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJ32

/-! # A5 step (3.2b): the `P` term integrability helpers

`intInt_of_dom` (dominated integrability on an interval), `dv_integrable` (`u ∂_vP(v,τ) v'` is integrable across the point `v = 0`, where `∂_v P` has the
integrable singularity `v^{-1/2}`), and the cut-off comparisons used by `UpperA5HatPterm2`.  Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPterm

open UpperDesign FormalResearch.Special UpperA5WindowLaplace UpperA5HatDvX UpperA5HatCalc UpperA5GxCalc UpperA5HatJ32

theorem intInt_of_dom {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a b))) (hB : ∀ x ∈ Ioc a b, |f x| ≤ g x) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
  refine Integrable.mono' hg (hf.mono_set Ioc_subset_Icc_self) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun x hx => by simpa [Real.norm_eq_abs] using hB x hx

theorem aesm_of_hasDerivAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s) (h : ∀ x ∈ s, HasDerivAt f (f' x) x) :
    AEStronglyMeasurable f' (volume.restrict s) :=
  (measurable_deriv f).aestronglyMeasurable.congr
    (ae_restrict_of_forall_mem hs fun x hx => (h x hx).deriv)

theorem integrable_sub_rpow_half (x0 hi : ℝ) :
    IntervalIntegrable (fun x : ℝ => (x - x0) ^ (-(1 / 2) : ℝ)) volume x0 hi := by
  have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := hi - x0) (r := (-(1 / 2) : ℝ)) (by norm_num)).comp_sub_right x0
  simpa using this

theorem dv_integrable (h : E4cAll) (h4b : E4b) (h4bL : E4bLobe) {lo x0 hi : ℝ} (hl : lo ≤ x0) (hh : x0 ≤ hi)
    {v v' τ u : ℝ → ℝ} {m0 Bu : ℝ} (hm0 : 0 < m0)
    (hvc : ContinuousOn v (Icc lo hi)) (hv'c : ContinuousOn v' (Icc lo hi)) (hτc : ContinuousOn τ (Icc lo hi))
    (huc : ContinuousOn u (Icc lo hi))
    (hτr : ∀ x ∈ Icc lo hi, 0 < τ x ∧ τ x < 1) (hv0 : ∀ x ∈ Icc lo hi, x ≠ x0 → v x ≠ 0)
    (hlow : ∀ x ∈ Icc x0 hi, m0 * (x - x0) ≤ v x) (hneg : ∀ x ∈ Icc lo x0, v x ≤ 0)
    (hu : ∀ x ∈ Icc lo hi, |u x| ≤ Bu) :
    IntervalIntegrable (fun x => u x * (windowPprimDv (v x) (τ x) * v' x)) volume lo hi := by
  obtain ⟨AD, AD2, hAD, hAD2, hD⟩ := dv_bound h4b h4bL
  obtain ⟨Bv, hBv⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hv'c
  have hab : lo ≤ hi := hl.trans hh
  have hBu : 0 ≤ Bu := (abs_nonneg _).trans (hu lo ⟨le_rfl, hab⟩)
  have hBv0 : 0 ≤ Bv := (norm_nonneg _).trans (hBv lo ⟨le_rfl, hab⟩)
  have hmeas : AEStronglyMeasurable (fun x => u x * (windowPprimDv (v x) (τ x) * v' x))
      (volume.restrict (Icc lo hi)) :=
    huc.aestronglyMeasurable measurableSet_Icc |>.mul
      ((dv_aesm h hvc hτc hτr hv0).mul (hv'c.aestronglyMeasurable measurableSet_Icc))
  have hpt : ∀ x ∈ Icc lo hi, ∀ D : ℝ, |windowPprimDv (v x) (τ x)| ≤ D →
      |u x * (windowPprimDv (v x) (τ x) * v' x)| ≤ Bu * D * Bv := by
    intro x hx D hD
    rw [abs_mul, abs_mul]
    have h1 := hu x hx
    have h2 := hBv x hx
    rw [Real.norm_eq_abs] at h2
    have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
    calc |u x| * (|windowPprimDv (v x) (τ x)| * |v' x|) ≤ Bu * (D * Bv) :=
          mul_le_mul h1 (mul_le_mul hD h2 (abs_nonneg _) hD0) (by positivity) hBu
      _ = Bu * D * Bv := by ring
  have hleft : IntervalIntegrable (fun x => u x * (windowPprimDv (v x) (τ x) * v' x)) volume lo x0 := by
    refine intInt_of_dom hl (g := fun _ => Bu * AD * Bv) intervalIntegrable_const
      (hmeas.mono_set (Icc_subset_Icc le_rfl hh)) fun x hx => ?_
    have hxI : x ∈ Icc lo hi := ⟨hx.1.le, hx.2.trans hh⟩
    refine hpt x hxI AD ?_
    have := hD (τ x) (hτr x hxI).1 (hτr x hxI).2 (v x)
    simp only [not_lt.mpr (hneg x ⟨hx.1.le, hx.2⟩), ite_false] at this
    simpa using this
  have hright : IntervalIntegrable (fun x => u x * (windowPprimDv (v x) (τ x) * v' x)) volume x0 hi := by
    have hg : IntervalIntegrable (fun x : ℝ => Bu * (AD + AD2 * m0 ^ (-(1 / 2) : ℝ) * (x - x0) ^ (-(1 / 2) : ℝ)) * Bv)
        volume x0 hi :=
      ((((intervalIntegrable_const (c := AD)).add
        ((integrable_sub_rpow_half x0 hi).const_mul (AD2 * m0 ^ (-(1 / 2) : ℝ)))).const_mul Bu).mul_const Bv)
    refine intInt_of_dom hh hg (hmeas.mono_set (Icc_subset_Icc hl le_rfl)) fun x hx => ?_
    have hxI : x ∈ Icc lo hi := ⟨hl.trans hx.1.le, hx.2⟩
    have hxp : 0 < x - x0 := sub_pos.mpr hx.1
    have hvx : m0 * (x - x0) ≤ v x := hlow x ⟨hx.1.le, hx.2⟩
    have hvp : 0 < v x := lt_of_lt_of_le (by positivity) hvx
    have := hD (τ x) (hτr x hxI).1 (hτr x hxI).2 (v x)
    simp only [hvp, ite_true] at this
    refine hpt x hxI _ (this.trans ?_)
    have e : (v x) ^ (-(1 / 2) : ℝ) ≤ (m0 * (x - x0)) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hvx (by norm_num)
    rw [Real.mul_rpow hm0.le hxp.le] at e
    nlinarith only [mul_le_mul_of_nonneg_left e hAD2]
  have := hleft.trans hright
  exact this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPterm.dv_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dv_integrable

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPterm
