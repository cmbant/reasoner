module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartArc
public import Mathlib.Analysis.Complex.ReImTopology

/-!
# Separation of the rectangle in the shifted Langer chart

The rectangle with left edge at `-R/4` and height `R/4` stays inside the
holomorphic disc of `ctu:tip-kernel` (1). With a right endpoint bounded away
from the tip, the three regular sides stay separated from both the tip and
the evaluation window after a sufficiently small chart shift.
-/

@[expose] public section

open Set Metric

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- The three regular sides are contained in the closed rectangle, including
the vertical sides' real endpoints. -/
theorem chartLogArcSides_subset_rectangle {a b H : ℝ} (hab : a ≤ b) (hH : 0 ≤ H) :
    chartLogArcSides a b H ⊆ Icc a b ×ℂ Icc 0 H := by
  intro w hw
  rw [Complex.mem_reProdIm]
  rcases hw with ⟨hre, him⟩ | ⟨hre, him⟩
  · exact ⟨hre, him.symm ▸ right_mem_Icc.mpr hH⟩
  · exact ⟨hre.elim (fun h => h.symm ▸ left_mem_Icc.mpr hab)
      (fun h => h.symm ▸ right_mem_Icc.mpr hab), him⟩

private theorem chartRectangle_norm_le {R r : ℝ} (hR : 0 < R) (hr : r ≤ R / 8) {w : ℂ}
    (hw : w ∈ Icc (-R / 4) r ×ℂ Icc 0 (R / 4)) : ‖w‖ ≤ R / 2 := by
  rw [Complex.mem_reProdIm] at hw
  obtain ⟨⟨hre₁, hre₂⟩, him₁, him₂⟩ := hw
  have hre : |w.re| ≤ R / 4 :=
    abs_le.mpr ⟨by linarith only [hre₁], by linarith only [hre₂, hr, hR]⟩
  rw [← abs_of_nonneg him₁] at him₂
  exact (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith only [hre, him₂])

/-- The fixed-height rectangle of `ctu:tip-kernel` (1) is contained in the
holomorphic disc of radius `R`. Its three regular sides stay away from zero,
and the open real parameter interval is contained in the same disc. -/
theorem chartLogRectangle_geometry {R m r : ℝ} (hm : 0 < m) (hmR : m ≤ R / 64)
    (hr : r ∈ Icc (8 * m) (R / 8)) :
    (Icc (-R / 4) r ×ℂ Icc 0 (R / 4)) ⊆ ball (0 : ℂ) R ∧
    (∀ w ∈ chartLogArcSides (-R / 4) r (R / 4), m ≤ ‖w‖) ∧
    ∀ t ∈ Ioo (-R / 4 + 4 * m) (r - 4 * m), |t| < R := by
  have hR : 0 < R := by linarith only [hm, hmR]
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [mem_ball, dist_zero_right]
    exact (chartRectangle_norm_le hR hr.2 hw).trans_lt (by linarith only [hR])
  · intro w hw
    rcases hw with ⟨_, him⟩ | ⟨hre, _⟩
    · have hs := (le_abs_self w.im).trans (Complex.abs_im_le_norm w)
      linarith only [hs, him, hmR, hR]
    · rcases hre with hre | hre
      · have hs := (neg_le_abs w.re).trans (Complex.abs_re_le_norm w)
        linarith only [hs, hre, hmR, hR]
      · have hs := (le_abs_self w.re).trans (Complex.abs_re_le_norm w)
        linarith only [hs, hre, hr.1, hm]
  · intro t ht
    exact abs_lt.mpr ⟨by linarith only [ht.1, hm, hR], by linarith only [ht.2, hr.2, hm, hR]⟩

/-- With a uniform shift bound `m` on the rectangle of `ctu:tip-kernel` (1),
the shifted logarithm arguments have a uniform upper norm bound on the entire
rectangle and a lower norm bound `m` on the three regular sides. -/
theorem chartLogRectangle_separation {R m r : ℝ} {f : ℂ → ℂ}
    (hm : 0 < m) (hmR : m ≤ R / 64) (hr : r ∈ Icc (8 * m) (R / 8))
    (hf : ∀ w ∈ Icc (-R / 4) r ×ℂ Icc 0 (R / 4), ‖f w - w‖ ≤ m) :
    (∀ t ∈ Ioo (-R / 4 + 4 * m) (r - 4 * m), ∀ w ∈ Icc (-R / 4) r ×ℂ Icc 0 (R / 4),
      ‖f w - (t : ℂ)‖ ≤ 2 * R + 1) ∧
    ∀ t ∈ Ioo (-R / 4 + 4 * m) (r - 4 * m), ∀ w ∈ chartLogArcSides (-R / 4) r (R / 4),
      m ≤ ‖f w - (t : ℂ)‖ ∧ ‖f w - (t : ℂ)‖ ≤ 2 * R + 1 := by
  have hR : 0 < R := by linarith only [hm, hmR]
  have harc : chartLogArcSides (-R / 4) r (R / 4) ⊆ Icc (-R / 4) r ×ℂ Icc 0 (R / 4) :=
    chartLogArcSides_subset_rectangle (by linarith only [hR, hr.1, hm]) (by positivity)
  have hupper (t : ℝ) (ht : t ∈ Ioo (-R / 4 + 4 * m) (r - 4 * m)) (w : ℂ)
      (hw : w ∈ Icc (-R / 4) r ×ℂ Icc 0 (R / 4)) : ‖f w - (t : ℂ)‖ ≤ 2 * R + 1 := by
    have ht' : |t| ≤ R / 4 :=
      abs_le.mpr ⟨by linarith only [ht.1, hm], by linarith only [ht.2, hr.2, hm, hR]⟩
    have hy := chartRectangle_norm_le hR hr.2 hw
    have hf' := hf w hw
    have hb := norm_add_le (f w - w) (w - (t : ℂ))
    rw [sub_add_sub_cancel] at hb
    have hbt := norm_sub_le w (t : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at hbt
    linarith only [hf', hb, hbt, ht', hy, hmR, hR]
  refine ⟨hupper, ?_⟩
  intro t ht w hw
  refine ⟨?_, hupper t ht w (harc hw)⟩
  have hbase : 4 * m ≤ ‖w - (t : ℂ)‖ := by
    rcases hw with ⟨_, him⟩ | ⟨hre, _⟩
    · have hs := (le_abs_self _).trans (Complex.abs_im_le_norm (w - (t : ℂ)))
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at hs
      linarith only [him, hs, hmR, hR]
    · have hs := Complex.abs_re_le_norm (w - (t : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at hs
      rcases hre with hre | hre
      · have hs' := (neg_le_abs (w.re - t)).trans hs
        linarith only [ht.1, hre, hs']
      · have hs' := (le_abs_self (w.re - t)).trans hs
        linarith only [ht.2, hre, hs']
  have ht' := norm_sub_le (f w - (t : ℂ)) (f w - w)
  rw [sub_sub_sub_cancel_left] at ht'
  linarith only [hbase, ht', hf w (harc hw), hm]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartLogRectangle_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartLogRectangle_geometry

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartLogRectangle_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartLogRectangle_separation

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
