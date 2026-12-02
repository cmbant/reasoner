module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cauchy's theorem with integrable singularities along the lower edge

The rectangle used in `ctu:tip-kernel` (1) can meet the square-root tip and
the logarithmic pole on its lower edge. This lemma moves the lower edge up
and then uses an integrable majorant to take its limit. The corners of the
lower edge must be regular.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open Complex

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

private theorem tendsto_vertical_integral {g : ℂ → ℂ} {x H : ℝ} (hH : 0 < H)
    (hc : ContinuousOn (fun s : ℝ => g ((x : ℂ) + s * I)) (Icc 0 H)) :
    Tendsto (fun ε : ℝ => ∫ s in ε..H, g ((x : ℂ) + s * I)) (𝓝[>] 0)
      (𝓝 (∫ s in (0 : ℝ)..H, g ((x : ℂ) + s * I))) := by
  have hi : IntegrableOn (fun s : ℝ => g ((x : ℂ) + s * I)) (uIcc 0 H) := by
    rw [uIcc_of_le hH.le]
    exact hc.integrableOn_compact isCompact_Icc
  exact ((intervalIntegral.continuousOn_primitive_interval_left hi _ left_mem_uIcc).tendsto).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hH)
      (fun s hs => mem_uIcc_of_le hs.1.le hs.2.le))))

/-- Cauchy's theorem for the contour in `ctu:tip-kernel` (1), allowing finitely
many exceptions on the real edge and using an integrable majorant there. -/
theorem integral_boundary_rect_eq_zero_of_bottom_majorant
    {a b H : ℝ} (hab : a ≤ b) (hH : 0 < H)
    (g : ℂ → ℂ) (S : Set ℝ) (hS : S.Finite) (haS : a ∉ S) (hbS : b ∉ S)
    (hc : ContinuousOn g ((Icc a b ×ℂ Icc 0 H) \ (Complex.ofReal '' S)))
    (hd : DifferentiableOn ℂ g (Ioo a b ×ℂ Ioo 0 H))
    (G : ℝ → ℝ) (hGint : IntervalIntegrable G volume a b)
    (hG : ∀ x ∈ Icc a b, x ∉ S → ∀ ε ∈ Ioo 0 H, ‖g ((x : ℂ) + ε * I)‖ ≤ G x) :
    (∫ x : ℝ in a..b, g (x : ℂ)) - (∫ x : ℝ in a..b, g ((x : ℂ) + H * I)) +
      I * (∫ s : ℝ in (0 : ℝ)..H, g ((b : ℂ) + s * I)) -
      I * (∫ s : ℝ in (0 : ℝ)..H, g ((a : ℂ) + s * I)) = 0 := by
  have hnot {x ε : ℝ} (h : ε ≠ 0 ∨ x ∉ S) :
      (x : ℂ) + ε * I ∉ Complex.ofReal '' S := by
    rintro ⟨t, ht, he⟩
    have him := congrArg Complex.im he
    have hre := congrArg Complex.re he
    simp at him hre
    rcases h with h | h
    · exact h him.symm
    · exact h (hre ▸ ht)
  have hmem {x ε : ℝ} (hx : x ∈ Icc a b) (hε : ε ∈ Icc 0 H) (he : ε ≠ 0 ∨ x ∉ S) :
      (x : ℂ) + ε * I ∈ (Icc a b ×ℂ Icc 0 H) \ (Complex.ofReal '' S) := by
    exact ⟨by simpa [mem_reProdIm] using And.intro hx hε, hnot he⟩
  have hhor {ε : ℝ} (hε : ε ∈ Ioo 0 H) :
      ContinuousOn (fun x : ℝ => g ((x : ℂ) + ε * I)) (Icc a b) :=
    hc.comp (by fun_prop) (fun x hx => hmem hx ⟨hε.1.le, hε.2.le⟩ (Or.inl hε.1.ne'))
  have hvert {x : ℝ} (hx : x ∈ Icc a b) (hxS : x ∉ S) :
      ContinuousOn (fun ε : ℝ => g ((x : ℂ) + ε * I)) (Icc 0 H) :=
    hc.comp (by fun_prop) (fun ε hε => hmem hx hε (Or.inr hxS))
  have hbottom : Tendsto (fun ε : ℝ => ∫ x : ℝ in a..b, g ((x : ℂ) + ε * I)) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ in a..b, g (x : ℂ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hGint ?_
    · filter_upwards [Ioo_mem_nhdsGT hH] with ε hε
      rw [uIoc_of_le hab]
      exact ((hhor hε).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT hH] with ε hε
      filter_upwards [hS.countable.ae_notMem (μ := volume)] with x hxS hx
      rw [uIoc_of_le hab] at hx
      exact hG x (Ioc_subset_Icc_self hx) hxS ε hε
    · filter_upwards [hS.countable.ae_notMem (μ := volume)] with x hxS hx
      rw [uIoc_of_le hab] at hx
      have h := (hvert (Ioc_subset_Icc_self hx) hxS 0 (left_mem_Icc.mpr hH.le)).tendsto
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 H] 0 :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset
          (Ioo_mem_nhdsGT hH) Ioo_subset_Icc_self))
      simpa only [ofReal_zero, zero_mul, add_zero] using h.mono_left hle
  have hright := tendsto_vertical_integral hH (hvert (right_mem_Icc.mpr hab) hbS)
  have hleft := tendsto_vertical_integral hH (hvert (left_mem_Icc.mpr hab) haS)
  apply tendsto_nhds_unique
    (((hbottom.sub tendsto_const_nhds).add (tendsto_const_nhds.mul hright)).sub
      (tendsto_const_nhds.mul hleft))
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hH] with ε hε
  have hrect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    g ⟨a, ε⟩ ⟨b, H⟩
  simp only [uIcc_of_le hab, uIcc_of_le hε.2.le, min_eq_left hab, max_eq_right hab,
    min_eq_left hε.2.le, max_eq_right hε.2.le, smul_eq_mul] at hrect
  symm
  apply hrect
  · apply hc.mono
    intro z hz
    rw [mem_reProdIm] at hz
    refine ⟨⟨hz.1, hε.1.le.trans hz.2.1, hz.2.2⟩, ?_⟩
    rintro ⟨x, _, rfl⟩
    exact (hε.1.trans_le hz.2.1).ne' (Complex.ofReal_im x)
  · exact hd.mono (fun z hz => ⟨hz.1, hε.1.trans hz.2.1, hz.2.2⟩)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integral_boundary_rect_eq_zero_of_bottom_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_boundary_rect_eq_zero_of_bottom_majorant

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
