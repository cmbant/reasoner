module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartSideReg
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The three regular sides of the E7 logarithmic contour

The regular contour contribution to `ctu:tip-kernel` (1) has a continuous
real-parameter derivative whenever the logarithm arguments on the three
sides have uniform positive separation from zero.
-/

@[expose] public section

open Set
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- The top and vertical sides of the closed rectangle used in the
logarithmic comparison of `ctu:tip-kernel` (1). -/
def chartLogArcSides (a b H : ℝ) : Set ℂ :=
  {w | (w.re ∈ Icc a b ∧ w.im = H) ∨
    ((w.re = a ∨ w.re = b) ∧ w.im ∈ Icc 0 H)}

/-- The real part of the three separated sides in `ctu:tip-kernel` (1).
The right side is traversed upwards, the top from right to left, and the
left side downwards. -/
noncomputable def chartLogArc (a b H : ℝ) (slope f : ℂ → ℂ) (t : ℝ) : ℝ :=
  let g := fun w : ℂ => slope w * Complex.log (f w - (t : ℂ))
  (- (∫ x : ℝ in a..b, g ((x : ℂ) + H * Complex.I)) +
    Complex.I * (∫ s : ℝ in (0 : ℝ)..H, g ((b : ℂ) + s * Complex.I)) -
    Complex.I * (∫ s : ℝ in (0 : ℝ)..H, g ((a : ℂ) + s * Complex.I))).re

private theorem abs_re_arc_le (T R L : ℂ) :
    |(-T + Complex.I * R - Complex.I * L).re| ≤ ‖T‖ + ‖R‖ + ‖L‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  simpa only [norm_neg, norm_mul, Complex.norm_I, one_mul] using
    add_le_add (norm_add_le (-T) (Complex.I * R)) (le_refl ‖L‖)

/-- On an open interval of real parameters with uniformly separated
logarithm arguments, the arc in `ctu:tip-kernel` (1) is `C¹`. Its value
and derivative are controlled by the supremum bound on the slope
integrand times the total length of the three sides. -/
theorem chartLogArc_reg {a b H m R Q : ℝ} {slope f : ℂ → ℂ} {U : Set ℝ}
    (hab : a ≤ b) (hH : 0 < H) (hm : 0 < m) (hU : IsOpen U)
    (hslope : ContinuousOn slope (chartLogArcSides a b H))
    (hf : ContinuousOn f (chartLogArcSides a b H))
    (hi : ∀ w ∈ chartLogArcSides a b H, 0 ≤ (f w).im)
    (hQ : ∀ w ∈ chartLogArcSides a b H, ‖slope w‖ ≤ Q)
    (hsep : ∀ t ∈ U, ∀ w ∈ chartLogArcSides a b H,
      m ≤ ‖f w - (t : ℂ)‖ ∧ ‖f w - (t : ℂ)‖ ≤ R) :
    ContDiffOn ℝ 1 (chartLogArc a b H slope f) U ∧
      ∀ t ∈ U, |chartLogArc a b H slope f t| + |deriv (chartLogArc a b H slope f) t| ≤
        Q * (|b - a| + 2 * H) * (max |Real.log m| |Real.log R| + π + 1 / m) := by
  let L := max |Real.log m| |Real.log R| + π
  let side : ℝ → ℝ → (ℝ → ℂ) → ℝ → ℂ :=
    fun u v w t => ∫ s in u..v, slope (w s) * Complex.log (f (w s) - (t : ℂ))
  let dside : ℝ → ℝ → (ℝ → ℂ) → ℝ → ℂ :=
    fun u v w t => ∫ s in u..v, -(slope (w s) / (f (w s) - (t : ℂ)))
  have hside (u v : ℝ) (w : ℝ → ℂ) (hw : Continuous w)
      (hwS : MapsTo w (uIcc u v) (chartLogArcSides a b H)) (t : ℝ) (ht : t ∈ U) :
      HasDerivAt (side u v w) (dside u v w t) t ∧ ContinuousAt (dside u v w) t ∧
        ‖side u v w t‖ ≤ Q * L * |v - u| ∧ ‖dside u v w t‖ ≤ Q / m * |v - u| := by
    have hlow : ∀ x ∈ U, ∀ s ∈ uIcc u v, m ≤ ‖f (w s) - (x : ℂ)‖ :=
      fun x hx s hs => (hsep x hx _ (hwS hs)).1
    obtain ⟨hd, hcont⟩ := log_side_hasDerivAt hU (hslope.comp hw.continuousOn hwS)
      (hf.comp hw.continuousOn hwS) (fun s hs => hi _ (hwS hs)) hm hlow ht
    exact ⟨hd, hcont, log_side_norm_bounds hm (fun s hs => hQ _ (hwS hs)) (hlow t ht)
      (fun s hs => norm_log_le_of_norm_bounds hm (hlow t ht s hs) (hsep t ht _ (hwS hs)).2)⟩
  let top : ℝ → ℂ := fun x => (x : ℂ) + H * Complex.I
  let vert : ℝ → ℝ → ℂ := fun x s => (x : ℂ) + s * Complex.I
  have htop : MapsTo top (uIcc a b) (chartLogArcSides a b H) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact Or.inl (by simpa [top] using hx)
  have hvert (x : ℝ) (hx : x = a ∨ x = b) :
      MapsTo (vert x) (uIcc 0 H) (chartLogArcSides a b H) := by
    intro s hs
    rw [uIcc_of_le hH.le] at hs
    exact Or.inr (by simpa [vert] using And.intro hx hs)
  have htopC : Continuous top := by
    change Continuous (fun x : ℝ => (x : ℂ) + H * Complex.I)
    fun_prop
  have hvertC (x : ℝ) : Continuous (vert x) := by
    change Continuous (fun s : ℝ => (x : ℂ) + s * Complex.I)
    fun_prop
  let DAR : ℝ → ℝ := fun t =>
    (- dside a b top t + Complex.I * dside 0 H (vert b) t -
      Complex.I * dside 0 H (vert a) t).re
  have hDAR (t : ℝ) (ht : t ∈ U) :
      HasDerivAt (chartLogArc a b H slope f) (DAR t) t ∧ ContinuousAt DAR t := by
    obtain ⟨hT, hTC, _, _⟩ := hside a b top htopC htop t ht
    obtain ⟨hR, hRC, _, _⟩ := hside 0 H (vert b) (hvertC b) (hvert b (Or.inr rfl)) t ht
    obtain ⟨hL, hLC, _, _⟩ := hside 0 H (vert a) (hvertC a) (hvert a (Or.inl rfl)) t ht
    refine ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (hT.neg.add (hR.const_mul _) |>.sub (hL.const_mul _)), ?_⟩
    exact Complex.continuous_re.continuousAt.comp
      ((hTC.neg.add (continuousAt_const.mul hRC)).sub (continuousAt_const.mul hLC))
  constructor
  · rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun t ht => (hDAR t ht).1.differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
    have hContD : ContinuousOn DAR U := fun t ht => (hDAR t ht).2.continuousWithinAt
    exact hContD.congr (fun t ht => (hDAR t ht).1.deriv)
  · intro t ht
    obtain ⟨_, _, hTb, hTdb⟩ := hside a b top htopC htop t ht
    obtain ⟨_, _, hRb, hRdb⟩ := hside 0 H (vert b) (hvertC b) (hvert b (Or.inr rfl)) t ht
    obtain ⟨_, _, hLb, hLdb⟩ := hside 0 H (vert a) (hvertC a) (hvert a (Or.inl rfl)) t ht
    rw [(hDAR t ht).1.deriv]
    change |(-side a b top t + Complex.I * side 0 H (vert b) t -
      Complex.I * side 0 H (vert a) t).re| +
      |(-dside a b top t + Complex.I * dside 0 H (vert b) t -
        Complex.I * dside 0 H (vert a) t).re| ≤ _
    refine (add_le_add (abs_re_arc_le _ _ _) (abs_re_arc_le _ _ _)).trans
      ((add_le_add (add_le_add (add_le_add hTb hRb) hLb)
        (add_le_add (add_le_add hTdb hRdb) hLdb)).trans (le_of_eq ?_))
    rw [sub_zero, abs_of_pos hH]
    dsimp only [L]
    ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartLogArc_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartLogArc_reg

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
