module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5WOn

/-! # A5 step (2): comparison of a `WOn` function at two indices

For a `WOn A w K` function (positive, `|w'| ≤ K w / a`) and `1 ≤ s ≤ t ≤ A`:
`w t ≤ w s (t/s)^K` and `w s ≤ w t (t/s)^K`.  Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidGronwall

open UpperE8

theorem wOn_up {A K : ℝ} {w : ℝ → ℝ} (hw : WOn A w K) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (htA : t ≤ A) :
    w t ≤ w s * (t / s) ^ K := by
  obtain ⟨w1, w2, h⟩ := hw
  have hs0 : 0 < s := by linarith
  have hmono : ∀ a ∈ Icc s t, 1 ≤ a ∧ a ≤ A := fun a ha => ⟨by linarith [ha.1], ha.2.trans htA⟩
  have hd : ∀ a ∈ Icc s t, HasDerivAt (fun a => w a * a ^ (-K)) (w1 a * a ^ (-K) + w a * (-K * a ^ (-K - 1))) a := by
    intro a ha
    obtain ⟨h1, h2⟩ := hmono a ha
    have ha0 : 0 < a := by linarith
    exact (h.d0 a h1 h2).mul (Real.hasDerivAt_rpow_const (Or.inl ha0.ne'))
  have hanti : AntitoneOn (fun a => w a * a ^ (-K)) (Icc s t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun a ha => (hd a ha).continuousAt.continuousWithinAt) (fun a ha => ?_) (fun a ha => ?_)
    · rw [interior_Icc] at ha
      exact (hd a ⟨ha.1.le, ha.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ha
      have ha' : a ∈ Icc s t := ⟨ha.1.le, ha.2.le⟩
      rw [(hd a ha').deriv]
      obtain ⟨h1, h2⟩ := hmono a ha'
      have ha0 : 0 < a := by linarith
      have hb := h.b1 a h1 h2
      have hwp := h.pos a h1 h2
      have hr : 0 < a ^ (-K) := Real.rpow_pos_of_pos ha0 _
      have e : a ^ (-K - 1) = a ^ (-K) / a := by rw [Real.rpow_sub ha0, Real.rpow_one]
      rw [e]
      have hb' : w1 a ≤ K * w a / a := (abs_le.mp hb).2
      have : w1 a * a ^ (-K) + w a * (-K * (a ^ (-K) / a)) = a ^ (-K) * (w1 a - K * w a / a) := by
        field_simp
        ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
  have := hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only at this
  have ht0 : 0 < t := by linarith
  have hr : 0 < s ^ (-K) := Real.rpow_pos_of_pos hs0 _
  have hrt : 0 < t ^ (-K) := Real.rpow_pos_of_pos ht0 _
  have e : (t / s) ^ K = t ^ K * s ^ (-K) := by
    rw [Real.div_rpow ht0.le hs0.le, Real.rpow_neg hs0.le, div_eq_mul_inv]
  rw [e]
  have h3 : t ^ (-K) * t ^ K = 1 := by rw [← Real.rpow_add ht0]; simp
  calc w t = w t * (t ^ (-K) * t ^ K) := by rw [h3, mul_one]
    _ = (w t * t ^ (-K)) * t ^ K := by ring
    _ ≤ (w s * s ^ (-K)) * t ^ K := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg ht0.le _)
    _ = w s * (t ^ K * s ^ (-K)) := by ring

theorem wOn_down {A K : ℝ} {w : ℝ → ℝ} (hw : WOn A w K) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (htA : t ≤ A) :
    w s ≤ w t * (t / s) ^ K := by
  obtain ⟨w1, w2, h⟩ := hw
  have hs0 : 0 < s := by linarith
  have hmono : ∀ a ∈ Icc s t, 1 ≤ a ∧ a ≤ A := fun a ha => ⟨by linarith [ha.1], ha.2.trans htA⟩
  have hd : ∀ a ∈ Icc s t, HasDerivAt (fun a => w a * a ^ K) (w1 a * a ^ K + w a * (K * a ^ (K - 1))) a := by
    intro a ha
    obtain ⟨h1, h2⟩ := hmono a ha
    have ha0 : 0 < a := by linarith
    exact (h.d0 a h1 h2).mul (Real.hasDerivAt_rpow_const (Or.inl ha0.ne'))
  have hmon : MonotoneOn (fun a => w a * a ^ K) (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun a ha => (hd a ha).continuousAt.continuousWithinAt) (fun a ha => ?_) (fun a ha => ?_)
    · rw [interior_Icc] at ha
      exact (hd a ⟨ha.1.le, ha.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ha
      have ha' : a ∈ Icc s t := ⟨ha.1.le, ha.2.le⟩
      rw [(hd a ha').deriv]
      obtain ⟨h1, h2⟩ := hmono a ha'
      have ha0 : 0 < a := by linarith
      have hb := h.b1 a h1 h2
      have hr : 0 < a ^ K := Real.rpow_pos_of_pos ha0 _
      have e : a ^ (K - 1) = a ^ K / a := by rw [Real.rpow_sub ha0, Real.rpow_one]
      rw [e]
      have hb' : -(K * w a / a) ≤ w1 a := (abs_le.mp hb).1
      have : w1 a * a ^ K + w a * (K * (a ^ K / a)) = a ^ K * (w1 a + K * w a / a) := by
        field_simp
      rw [this]
      exact mul_nonneg hr.le (by linarith)
  have := hmon ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only at this
  have ht0 : 0 < t := by linarith
  have hr : 0 < s ^ K := Real.rpow_pos_of_pos hs0 _
  have hrt : 0 < t ^ (-K) := Real.rpow_pos_of_pos ht0 _
  have e : (t / s) ^ K = t ^ K * s ^ (-K) := by
    rw [Real.div_rpow ht0.le hs0.le, Real.rpow_neg hs0.le, div_eq_mul_inv]
  rw [e]
  have h2 : s ^ K * s ^ (-K) = 1 := by rw [← Real.rpow_add hs0]; simp
  calc w s = w s * (s ^ K * s ^ (-K)) := by rw [h2, mul_one]
    _ = (w s * s ^ K) * s ^ (-K) := by ring
    _ ≤ (w t * t ^ K) * s ^ (-K) := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hs0.le _)
    _ = w t * (t ^ K * s ^ (-K)) := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidGronwall.wOn_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wOn_up

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidGronwall.wOn_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wOn_down

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidGronwall
