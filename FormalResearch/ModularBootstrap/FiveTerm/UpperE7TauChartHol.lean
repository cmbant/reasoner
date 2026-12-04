module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartD2

/-!
# The complex extension of the shifted chart

The E0 extension of Ψ gives the chart for the finite contour in
`ctu:tip-kernel` (1). On a smaller ball the shift and its derivative are
bounded by a charge-independent constant divided by the charge. For large
charge the chart preserves the upper half-plane locally and is injective.
-/

@[expose] public section

open Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open _root_.Complex FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- A uniform complex neighbourhood for the shifted chart of `ctu:tip-kernel`
(1), with real trace, derivative bounds, and lower Lipschitz and imaginary-part
bounds. The charge threshold here only controls the shift. -/
theorem exists_chartShift :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∀ c : ℝ, 0 < c → 2 * C ≤ c → ∃ f : ℂ → ℂ,
        DifferentiableOn ℂ f (ball 0 R) ∧
        (∀ x : ℝ, |x| < R → f x = ((x + c⁻¹ * psiDelta δ x : ℝ) : ℂ)) ∧
        (∀ z ∈ ball 0 R, ‖f z - z‖ ≤ C / c ∧ ‖deriv f z - 1‖ ≤ C / c ∧
          (0 ≤ z.im → z.im / 2 ≤ (f z).im)) ∧
        (∀ z ∈ ball 0 R, ∀ w ∈ ball 0 R, ‖z - w‖ / 2 ≤ ‖f z - f w‖) := by
  obtain ⟨-, r, B, hr, hB, he0⟩ := FormalResearch.ModularBootstrap.FiveTerm.UpperE0.e0
  let R := r / 4
  let C := max B (B / (r / 2))
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨R, C, hR, hC, fun δ hδ0 hδ1 c hc hcC => ?_⟩
  obtain ⟨⟨Ψ, hd, hreal, hΨ, -⟩, -⟩ := he0 δ hδ0 hδ1
  let h : ℂ → ℂ := fun z => (c : ℂ)⁻¹ * Ψ z
  let f : ℂ → ℂ := fun z => z + h z
  have hRr : R ≤ r := by dsimp [R]; linarith only [hr]
  have hdR := hd.mono (ball_subset_ball (x := (0 : ℂ)) hRr)
  have hhd : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt h ((c : ℂ)⁻¹ * deriv Ψ z) z :=
    fun z hz => ((hdR.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).const_mul _
  have hfd : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (1 + (c : ℂ)⁻¹ * deriv Ψ z) z :=
    fun z hz => (hasDerivAt_id z).add (hhd z hz)
  have hfr : ∀ x : ℝ, |x| < R → f x = ((x + c⁻¹ * psiDelta δ x : ℝ) : ℂ) := by
    intro x hx
    have := hreal x (hx.trans_le hRr)
    simp only [f, h, this, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv]
  have hhbd : ∀ z ∈ ball (0 : ℂ) R, ‖h z‖ ≤ C / c := by
    intro z hz
    have hz' := ball_subset_ball (x := (0 : ℂ)) hRr hz
    change ‖(c : ℂ)⁻¹ * Ψ z‖ ≤ _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((hΨ z hz').trans (le_max_left _ _)) (inv_nonneg.mpr hc.le)
  have hhdbd : ∀ z ∈ ball (0 : ℂ) R, ‖deriv h z‖ ≤ C / c := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    have hΨd : ‖deriv Ψ z‖ ≤ B / (r / 2) :=
      e7_cauchy_deriv_bound (by positivity) hd (by dsimp [R] at hz; linarith only [hz, hr]) hΨ
    rw [(hhd z (mem_ball_zero_iff.mpr hz)).deriv, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hΨd.trans (le_max_right _ _)) (inv_nonneg.mpr hc.le)
  have hhalf : C / c ≤ 1 / 2 := (div_le_iff₀ hc).2 (by linarith only [hcC])
  have hhlip : ∀ z ∈ ball (0 : ℂ) R, ∀ w ∈ ball (0 : ℂ) R,
      ‖h z - h w‖ ≤ ‖z - w‖ / 2 := by
    intro z hz w hw
    calc
      _ ≤ (C / c) * ‖z - w‖ :=
        (convex_ball (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
          (fun z hz => (hhd z hz).differentiableAt) hhdbd hw hz
      _ ≤ (1 / 2) * ‖z - w‖ := mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)
      _ = _ := by ring
  refine ⟨f, fun z hz => (hfd z hz).differentiableAt.differentiableWithinAt, hfr, ?_, ?_⟩
  · intro z hz
    refine ⟨?_, ?_, ?_⟩
    · simpa only [f, add_sub_cancel_left] using hhbd z hz
    · simpa only [(hfd z hz).deriv, add_sub_cancel_left, ← (hhd z hz).deriv] using hhdbd z hz
    · intro hy
      have hzr : |z.re| < R := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
      have hzr' : (z.re : ℂ) ∈ ball (0 : ℂ) R := by
        simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hzr
      have hr0 : (h (z.re : ℂ)).im = 0 := by
        have he := congrArg Complex.im (hfr z.re hzr)
        simpa only [f, add_im, ofReal_im, zero_add] using he
      have hdist : ‖z - (z.re : ℂ)‖ = |z.im| := by
        rw [norm_eq_sqrt_sq_add_sq]
        simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_self, zero_pow (by decide : 2 ≠ 0),
          zero_add, sub_zero, Real.sqrt_sq_eq_abs]
      have hLip := hhlip z hz (z.re : ℂ) hzr'
      rw [hdist] at hLip
      have him := (abs_im_le_norm (h z - h (z.re : ℂ))).trans hLip
      rw [sub_im, hr0, sub_zero] at him
      rw [abs_of_nonneg hy] at him
      have hn := (abs_le.mp him).1
      simp only [f, add_im]
      linarith only [hn]
  · intro z hz w hw
    have he : z - w = (f z - f w) - (h z - h w) := by dsimp [f]; ring
    have ht := norm_sub_le (f z - f w) (h z - h w)
    rw [← he] at ht
    linarith only [ht, hhlip z hz w hw]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.exists_chartShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_chartShift

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- A uniform complex neighbourhood for the shifted chart of `ctu:tip-kernel`
(1), with real trace, derivative bounds, and lower Lipschitz and imaginary-part
bounds. The charge threshold here only controls the shift. -/
theorem exists_chartShiftOf (D : OuterTipDatum) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∀ c : ℝ, 0 < c → 2 * C ≤ c → ∃ f : ℂ → ℂ,
        DifferentiableOn ℂ f (ball 0 R) ∧
        (∀ x : ℝ, |x| < R → f x = ((x + c⁻¹ * UpperE0.psiDeltaOf D δ x : ℝ) : ℂ)) ∧
        (∀ z ∈ ball 0 R, ‖f z - z‖ ≤ C / c ∧ ‖deriv f z - 1‖ ≤ C / c ∧
          (0 ≤ z.im → z.im / 2 ≤ (f z).im)) ∧
        (∀ z ∈ ball 0 R, ∀ w ∈ ball 0 R, ‖z - w‖ / 2 ≤ ‖f z - f w‖) := by
  obtain ⟨-, r, B, hr, hB, he0⟩ := FormalResearch.ModularBootstrap.FiveTerm.UpperE0.e0Of D
  let R := r / 4
  let C := max B (B / (r / 2))
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨R, C, hR, hC, fun δ hδ0 hδ1 c hc hcC => ?_⟩
  obtain ⟨⟨Ψ, hd, hreal, hΨ, -⟩, -⟩ := he0 δ hδ0 hδ1
  let h : ℂ → ℂ := fun z => (c : ℂ)⁻¹ * Ψ z
  let f : ℂ → ℂ := fun z => z + h z
  have hRr : R ≤ r := by dsimp [R]; linarith only [hr]
  have hdR := hd.mono (ball_subset_ball (x := (0 : ℂ)) hRr)
  have hhd : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt h ((c : ℂ)⁻¹ * deriv Ψ z) z :=
    fun z hz => ((hdR.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).const_mul _
  have hfd : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (1 + (c : ℂ)⁻¹ * deriv Ψ z) z :=
    fun z hz => (hasDerivAt_id z).add (hhd z hz)
  have hfr : ∀ x : ℝ, |x| < R → f x = ((x + c⁻¹ * UpperE0.psiDeltaOf D δ x : ℝ) : ℂ) := by
    intro x hx
    have := hreal x (hx.trans_le hRr)
    simp only [f, h, this, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv]
  have hhbd : ∀ z ∈ ball (0 : ℂ) R, ‖h z‖ ≤ C / c := by
    intro z hz
    have hz' := ball_subset_ball (x := (0 : ℂ)) hRr hz
    change ‖(c : ℂ)⁻¹ * Ψ z‖ ≤ _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((hΨ z hz').trans (le_max_left _ _)) (inv_nonneg.mpr hc.le)
  have hhdbd : ∀ z ∈ ball (0 : ℂ) R, ‖deriv h z‖ ≤ C / c := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    have hΨd : ‖deriv Ψ z‖ ≤ B / (r / 2) :=
      e7_cauchy_deriv_bound (by positivity) hd (by dsimp [R] at hz; linarith only [hz, hr]) hΨ
    rw [(hhd z (mem_ball_zero_iff.mpr hz)).deriv, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hΨd.trans (le_max_right _ _)) (inv_nonneg.mpr hc.le)
  have hhalf : C / c ≤ 1 / 2 := (div_le_iff₀ hc).2 (by linarith only [hcC])
  have hhlip : ∀ z ∈ ball (0 : ℂ) R, ∀ w ∈ ball (0 : ℂ) R,
      ‖h z - h w‖ ≤ ‖z - w‖ / 2 := by
    intro z hz w hw
    calc
      _ ≤ (C / c) * ‖z - w‖ :=
        (convex_ball (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
          (fun z hz => (hhd z hz).differentiableAt) hhdbd hw hz
      _ ≤ (1 / 2) * ‖z - w‖ := mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)
      _ = _ := by ring
  refine ⟨f, fun z hz => (hfd z hz).differentiableAt.differentiableWithinAt, hfr, ?_, ?_⟩
  · intro z hz
    refine ⟨?_, ?_, ?_⟩
    · simpa only [f, add_sub_cancel_left] using hhbd z hz
    · simpa only [(hfd z hz).deriv, add_sub_cancel_left, ← (hhd z hz).deriv] using hhdbd z hz
    · intro hy
      have hzr : |z.re| < R := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
      have hzr' : (z.re : ℂ) ∈ ball (0 : ℂ) R := by
        simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hzr
      have hr0 : (h (z.re : ℂ)).im = 0 := by
        have he := congrArg Complex.im (hfr z.re hzr)
        simpa only [f, add_im, ofReal_im, zero_add] using he
      have hdist : ‖z - (z.re : ℂ)‖ = |z.im| := by
        rw [norm_eq_sqrt_sq_add_sq]
        simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_self, zero_pow (by decide : 2 ≠ 0),
          zero_add, sub_zero, Real.sqrt_sq_eq_abs]
      have hLip := hhlip z hz (z.re : ℂ) hzr'
      rw [hdist] at hLip
      have him := (abs_im_le_norm (h z - h (z.re : ℂ))).trans hLip
      rw [sub_im, hr0, sub_zero] at him
      rw [abs_of_nonneg hy] at him
      have hn := (abs_le.mp him).1
      simp only [f, add_im]
      linarith only [hn]
  · intro z hz w hw
    have he : z - w = (f z - f w) - (h z - h w) := by dsimp [f]; ring
    have ht := norm_sub_le (f z - f w) (h z - h w)
    rw [← he] at ht
    linarith only [ht, hhlip z hz w hw]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.exists_chartShiftOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_chartShiftOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
