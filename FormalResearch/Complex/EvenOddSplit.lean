module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Even/odd splitting of a holomorphic function on a disc

Generic complex analysis.  A function `h` holomorphic on `ball 0 r` splits as
`h s = E (s ^ 2) + s * O (s ^ 2)` with `E`, `O` holomorphic on `ball 0 (r ^ 2)`.

The formulas `E q = (h w + h (-w)) / 2`, `O q = (h w - h (-w)) / (2 w)` (`O 0 = h' 0`) do not depend on the
choice of the square root `w` of `q`; with the principal root they are holomorphic off `(-∞, 0]`, with the root
`I * (-q) ^ (1/2)` off `[0, ∞)`, and continuous at `0`, so they are holomorphic by the removable singularity theorem.

* `evenPart h`, `oddPart h` (the explicit `E`, `O`), `differentiableOn_evenPart`, `differentiableOn_oddPart`,
  `split_eq` (**proved**);
* `norm_evenPart_le`, `norm_oddPart_le` (**proved**): `‖h‖ ≤ M` on `ball 0 r` gives `‖E‖ ≤ M` on `ball 0 (r ^ 2)`
  and `‖O‖ ≤ M / ρ` on `closedBall 0 (ρ ^ 2)`, `0 < ρ < r`;
* `evenPart_conj`, `oddPart_conj` (**proved**): if `h (-conj s) = conj (h s)` then `E (conj q) = conj (E q)` and
  `O (conj q) = -conj (O q)`, i.e. `E` is real and `O` is imaginary on real arguments.
-/

@[expose] public section

open Complex Filter Metric Set Topology

namespace FormalResearch.EvenOddSplit

/-- The even kernel `w ↦ (h w + h (-w)) / 2`. -/
noncomputable def evenKernel (h : ℂ → ℂ) (w : ℂ) : ℂ := (h w + h (-w)) / 2

/-- The odd kernel `w ↦ (h w - h (-w)) / (2 w)`, with value `h' 0` at `0`. -/
noncomputable def oddKernel (h : ℂ → ℂ) (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) * dslope (fun w => h w - h (-w)) 0 w

/-- The even part `E` in `h s = E (s ^ 2) + s * O (s ^ 2)`. -/
noncomputable def evenPart (h : ℂ → ℂ) (q : ℂ) : ℂ := evenKernel h (q ^ (2⁻¹ : ℂ))

/-- The odd part `O` in `h s = E (s ^ 2) + s * O (s ^ 2)`. -/
noncomputable def oddPart (h : ℂ → ℂ) (q : ℂ) : ℂ := oddKernel h (q ^ (2⁻¹ : ℂ))

lemma evenKernel_neg (h : ℂ → ℂ) (w : ℂ) : evenKernel h (-w) = evenKernel h w := by
  unfold evenKernel; rw [neg_neg]; ring

lemma dslope_odd_neg (h : ℂ → ℂ) (w : ℂ) :
    dslope (fun w => h w - h (-w)) 0 (-w) = dslope (fun w => h w - h (-w)) 0 w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hw' : -w ≠ 0 := neg_ne_zero.mpr hw
    rw [dslope_of_ne _ hw', dslope_of_ne _ hw, slope_def_field, slope_def_field]
    simp only [neg_neg, sub_self, sub_zero, neg_zero]
    field_simp
    ring

lemma oddKernel_neg (h : ℂ → ℂ) (w : ℂ) : oddKernel h (-w) = oddKernel h w := by
  unfold oddKernel; rw [dslope_odd_neg]

lemma sq_cpow_inv_two (q : ℂ) : (q ^ (2⁻¹ : ℂ)) ^ 2 = q := Complex.cpow_nat_inv_pow q two_ne_zero

/-- Every kernel value at a square root of `q` equals the one at the principal root. -/
lemma kernel_eq_of_sq {K : ℂ → ℂ} (hK : ∀ w, K (-w) = K w) {q w : ℂ} (hw : w ^ 2 = q) :
    K w = K (q ^ (2⁻¹ : ℂ)) := by
  have h2 : (q ^ (2⁻¹ : ℂ)) ^ 2 = w ^ 2 := by rw [sq_cpow_inv_two, hw]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
  · rw [h]
  · rw [h, hK]

lemma evenPart_sq (h : ℂ → ℂ) (s : ℂ) : evenPart h (s ^ 2) = evenKernel h s :=
  (kernel_eq_of_sq (evenKernel_neg h) rfl).symm

lemma oddPart_sq (h : ℂ → ℂ) (s : ℂ) : oddPart h (s ^ 2) = oddKernel h s :=
  (kernel_eq_of_sq (oddKernel_neg h) rfl).symm

/-- **Splitting identity.** -/
theorem split_eq (h : ℂ → ℂ) (s : ℂ) : h s = evenPart h (s ^ 2) + s * oddPart h (s ^ 2) := by
  rw [evenPart_sq, oddPart_sq]
  unfold evenKernel oddKernel
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [neg_zero, zero_mul, add_zero]; ring
  · rw [dslope_of_ne _ hs, slope_def_field]
    simp only [sub_zero, neg_zero, sub_self]
    field_simp
    ring

lemma differentiableOn_evenKernel {h : ℂ → ℂ} {r : ℝ} (hh : DifferentiableOn ℂ h (ball 0 r)) :
    DifferentiableOn ℂ (evenKernel h) (ball 0 r) := by
  intro w hw
  have h1 : DifferentiableAt ℂ h w := hh.differentiableAt (isOpen_ball.mem_nhds hw)
  have h2 : DifferentiableAt ℂ (fun w => h (-w)) w := by
    have : -w ∈ ball (0 : ℂ) r := by simpa using hw
    exact (hh.differentiableAt (isOpen_ball.mem_nhds this)).comp w differentiableAt_id.neg
  exact ((h1.add h2).div_const 2).differentiableWithinAt

lemma differentiableOn_oddKernel {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hh : DifferentiableOn ℂ h (ball 0 r)) :
    DifferentiableOn ℂ (oddKernel h) (ball 0 r) := by
  have hH : DifferentiableOn ℂ (fun w => h w - h (-w)) (ball 0 r) := by
    intro w hw
    have h1 : DifferentiableAt ℂ h w := hh.differentiableAt (isOpen_ball.mem_nhds hw)
    have h2 : DifferentiableAt ℂ (fun w => h (-w)) w := by
      have : -w ∈ ball (0 : ℂ) r := by simpa using hw
      exact (hh.differentiableAt (isOpen_ball.mem_nhds this)).comp w differentiableAt_id.neg
    exact (h1.sub h2).differentiableWithinAt
  have := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hr))).2 hH
  exact this.const_mul _

lemma norm_cpow_inv_two (q : ℂ) : ‖q ^ (2⁻¹ : ℂ)‖ = ‖q‖ ^ (1 / 2 : ℝ) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [Complex.norm_cpow_of_ne_zero hq]
    have : (2⁻¹ : ℂ).re = 1 / 2 := by norm_num
    have h2 : (2⁻¹ : ℂ).im = 0 := by norm_num
    rw [this, h2]; simp

lemma norm_cpow_inv_two_lt {q : ℂ} {r : ℝ} (hr : 0 ≤ r) (hq : q ∈ ball (0 : ℂ) (r ^ 2)) :
    q ^ (2⁻¹ : ℂ) ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff] at hq ⊢
  rw [norm_cpow_inv_two]
  calc ‖q‖ ^ (1 / 2 : ℝ) < (r ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow (norm_nonneg _) hq (by norm_num)
    _ = r := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr]

lemma norm_cpow_inv_two_le {q : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hq : ‖q‖ ≤ ρ ^ 2) :
    ‖q ^ (2⁻¹ : ℂ)‖ ≤ ρ := by
  rw [norm_cpow_inv_two]
  calc ‖q‖ ^ (1 / 2 : ℝ) ≤ (ρ ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hq (by norm_num)
    _ = ρ := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hρ]

lemma continuousAt_cpow_inv_two_zero : ContinuousAt (fun q : ℂ => q ^ (2⁻¹ : ℂ)) 0 :=
  Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)

/-- Near `q₀ ≠ 0` there is a holomorphic square root. -/
lemma exists_local_root {q₀ : ℂ} (hq₀ : q₀ ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g q₀ ∧ ∀ᶠ q in 𝓝 q₀, g q ^ 2 = q := by
  by_cases hs : q₀ ∈ slitPlane
  · refine ⟨fun q => q ^ (2⁻¹ : ℂ), differentiableAt_id.cpow_const hs, ?_⟩
    exact Filter.Eventually.of_forall sq_cpow_inv_two
  · have hs' : -q₀ ∈ slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      push Not at hs
      obtain ⟨h1, h2⟩ := hs
      refine Or.inl ?_
      have : q₀.re ≠ 0 := fun h0 => hq₀ (Complex.ext h0 h2)
      simp only [Complex.neg_re]
      exact neg_pos.mpr (lt_of_le_of_ne h1 this)
    refine ⟨fun q => Complex.I * (-q) ^ (2⁻¹ : ℂ), ?_, ?_⟩
    · exact (differentiableAt_const _).mul ((differentiableAt_id.neg).cpow_const hs')
    · refine Filter.Eventually.of_forall fun q => ?_
      rw [mul_pow, sq_cpow_inv_two, Complex.I_sq]; ring

lemma continuousAt_evenPart_zero {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hh : DifferentiableOn ℂ h (ball 0 r)) :
    ContinuousAt (evenPart h) 0 := by
  have hk : ContinuousAt (evenKernel h) ((0 : ℂ) ^ (2⁻¹ : ℂ)) := by
    rw [Complex.zero_cpow (by norm_num)]
    exact ((differentiableOn_evenKernel hh).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt
  exact ContinuousAt.comp (g := evenKernel h) hk continuousAt_cpow_inv_two_zero

lemma continuousAt_oddPart_zero {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hh : DifferentiableOn ℂ h (ball 0 r)) :
    ContinuousAt (oddPart h) 0 := by
  have hk : ContinuousAt (oddKernel h) ((0 : ℂ) ^ (2⁻¹ : ℂ)) := by
    rw [Complex.zero_cpow (by norm_num)]
    exact ((differentiableOn_oddKernel hr hh).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt
  exact ContinuousAt.comp (g := oddKernel h) hk continuousAt_cpow_inv_two_zero

/-- Generic holomorphy transfer: an even kernel holomorphic on `ball 0 r` gives a holomorphic function of `q`
on `ball 0 (r ^ 2)` away from `0`. -/
lemma differentiableAt_kernel_comp {K : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hK : ∀ w, K (-w) = K w)
    (hd : DifferentiableOn ℂ K (ball 0 r)) {q₀ : ℂ} (hq₀ : q₀ ≠ 0) (hq : q₀ ∈ ball (0 : ℂ) (r ^ 2)) :
    DifferentiableAt ℂ (fun q => K (q ^ (2⁻¹ : ℂ))) q₀ := by
  obtain ⟨g, hg, hgq⟩ := exists_local_root hq₀
  have hgb : g q₀ ∈ ball (0 : ℂ) r := by
    have h1 : g q₀ ^ 2 = q₀ := hgq.self_of_nhds
    have h2 : g q₀ ^ 2 ∈ ball (0 : ℂ) (r ^ 2) := by rwa [h1]
    rw [mem_ball_zero_iff, norm_pow] at h2
    rw [mem_ball_zero_iff]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le h2
  have hKg : DifferentiableAt ℂ (fun q => K (g q)) q₀ :=
    (hd.differentiableAt (isOpen_ball.mem_nhds hgb)).comp q₀ hg
  refine hKg.congr_of_eventuallyEq ?_
  filter_upwards [hgq] with q hq
  exact (kernel_eq_of_sq hK hq).symm

theorem differentiableOn_evenPart {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hh : DifferentiableOn ℂ h (ball 0 r)) :
    DifferentiableOn ℂ (evenPart h) (ball 0 (r ^ 2)) := by
  have hs : ball (0 : ℂ) (r ^ 2) ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self (by positivity))
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).mp ⟨?_, continuousAt_evenPart_zero hr hh⟩
  intro q hq
  exact (differentiableAt_kernel_comp hr (evenKernel_neg h) (differentiableOn_evenKernel hh) hq.2 hq.1).differentiableWithinAt

theorem differentiableOn_oddPart {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hh : DifferentiableOn ℂ h (ball 0 r)) :
    DifferentiableOn ℂ (oddPart h) (ball 0 (r ^ 2)) := by
  have hs : ball (0 : ℂ) (r ^ 2) ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self (by positivity))
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).mp ⟨?_, continuousAt_oddPart_zero hr hh⟩
  intro q hq
  exact (differentiableAt_kernel_comp hr (oddKernel_neg h) (differentiableOn_oddKernel hr hh) hq.2 hq.1).differentiableWithinAt

/-- **Even/odd split** (generic): `h` holomorphic on `ball 0 r` is `E (s ^ 2) + s * O (s ^ 2)` with `E`, `O`
holomorphic on `ball 0 (r ^ 2)`. -/
theorem exists_even_odd_split {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hh : DifferentiableOn ℂ h (ball 0 r)) :
    ∃ E O : ℂ → ℂ, DifferentiableOn ℂ E (ball 0 (r ^ 2)) ∧ DifferentiableOn ℂ O (ball 0 (r ^ 2)) ∧
      ∀ s : ℂ, h s = E (s ^ 2) + s * O (s ^ 2) :=
  ⟨evenPart h, oddPart h, differentiableOn_evenPart hr hh, differentiableOn_oddPart hr hh, split_eq h⟩

lemma oddKernel_of_ne (h : ℂ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    oddKernel h w = (h w - h (-w)) / (2 * w) := by
  unfold oddKernel
  rw [dslope_of_ne _ hw, slope_def_field]
  simp only [sub_zero, neg_zero, sub_self]
  field_simp

lemma norm_evenKernel_le {h : ℂ → ℂ} {r M : ℝ} (hM : ∀ w ∈ ball (0 : ℂ) r, ‖h w‖ ≤ M) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) r) : ‖evenKernel h w‖ ≤ M := by
  have h1 := hM w hw
  have h2 := hM (-w) (by simpa using hw)
  unfold evenKernel
  rw [norm_div]
  have : ‖h w + h (-w)‖ ≤ 2 * M := (norm_add_le _ _).trans (by linarith)
  simp only [Complex.norm_ofNat]
  linarith

lemma norm_oddKernel_le {h : ℂ → ℂ} {r ρ M : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hh : DifferentiableOn ℂ h (ball 0 r)) (hM : ∀ w ∈ ball (0 : ℂ) r, ‖h w‖ ≤ M) {w : ℂ}
    (hw : ‖w‖ ≤ ρ) : ‖oddKernel h w‖ ≤ M / ρ := by
  have hr : 0 < r := hρ.trans hρr
  have hd : DifferentiableOn ℂ (oddKernel h) (closure (ball (0 : ℂ) ρ)) := by
    refine (differentiableOn_oddKernel hr hh).mono ?_
    rw [closure_ball _ hρ.ne']
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]; linarith
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball) hd.diffContOnCl ?_
    (by rw [closure_ball _ hρ.ne']; simpa using hw)
  intro z hz
  rw [frontier_ball _ hρ.ne', mem_sphere_zero_iff_norm] at hz
  have hzr : z ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; linarith
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
  rw [oddKernel_of_ne h hz0, norm_div, norm_mul, hz]
  have h1 := hM z hzr
  have h2 := hM (-z) (by simpa using hzr)
  have : ‖h z - h (-z)‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith)
  simp only [Complex.norm_ofNat]
  rw [div_le_div_iff₀ (by positivity) hρ]
  nlinarith only [this, hρ]

/-- `‖h‖ ≤ M` on `ball 0 r` gives `‖E‖ ≤ M` on `ball 0 (r ^ 2)`. -/
theorem norm_evenPart_le {h : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hM : ∀ w ∈ ball (0 : ℂ) r, ‖h w‖ ≤ M) {q : ℂ}
    (hq : q ∈ ball (0 : ℂ) (r ^ 2)) : ‖evenPart h q‖ ≤ M :=
  norm_evenKernel_le hM (norm_cpow_inv_two_lt hr.le hq)

/-- `‖h‖ ≤ M` on `ball 0 r` gives `‖O‖ ≤ M / ρ` on `closedBall 0 (ρ ^ 2)`, `0 < ρ < r`. -/
theorem norm_oddPart_le {h : ℂ → ℂ} {r ρ M : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hh : DifferentiableOn ℂ h (ball 0 r)) (hM : ∀ w ∈ ball (0 : ℂ) r, ‖h w‖ ≤ M) {q : ℂ}
    (hq : ‖q‖ ≤ ρ ^ 2) : ‖oddPart h q‖ ≤ M / ρ :=
  norm_oddKernel_le hρ hρr hh hM (norm_cpow_inv_two_le hρ.le hq)

/-- `E (conj q) = conj (E q)` for a function with `h (-conj s) = conj (h s)`: `E` is real on real arguments. -/
theorem evenPart_conj {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hH : ∀ s ∈ ball (0 : ℂ) r, h (-starRingEnd ℂ s) = starRingEnd ℂ (h s)) {q : ℂ}
    (hq : q ∈ ball (0 : ℂ) (r ^ 2)) : evenPart h (starRingEnd ℂ q) = starRingEnd ℂ (evenPart h q) := by
  set w := q ^ (2⁻¹ : ℂ) with hw
  have hwb : w ∈ ball (0 : ℂ) r := norm_cpow_inv_two_lt hr.le hq
  have hwq : w ^ 2 = q := sq_cpow_inv_two q
  have hsq : (-starRingEnd ℂ w) ^ 2 = starRingEnd ℂ q := by
    rw [neg_sq, ← map_pow, hwq]
  have e1 : evenPart h (starRingEnd ℂ q) = evenKernel h (-starRingEnd ℂ w) := by
    rw [← hsq, evenPart_sq]
  have e2 : evenPart h q = evenKernel h w := by rw [← hwq, evenPart_sq]
  rw [e1, e2]
  have h1 := hH w hwb
  have h2 := hH (-w) (by simpa using hwb)
  rw [map_neg, neg_neg] at h2
  unfold evenKernel
  rw [neg_neg, h1, h2, map_div₀, map_add]
  simp only [map_ofNat]

lemma oddKernel_conj {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (ball 0 r))
    (hH : ∀ s ∈ ball (0 : ℂ) r, h (-starRingEnd ℂ s) = starRingEnd ℂ (h s)) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) r) :
    oddKernel h (-starRingEnd ℂ w) = -starRingEnd ℂ (oddKernel h w) := by
  have hb : ∀ w ∈ ball (0 : ℂ) r, -starRingEnd ℂ w ∈ ball (0 : ℂ) r := fun w hw => by
    simpa using hw
  have hne : ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 →
      oddKernel h (-starRingEnd ℂ w) = -starRingEnd ℂ (oddKernel h w) := by
    intro w hw hw0
    have hc0 : starRingEnd ℂ w ≠ 0 := by simpa using hw0
    rw [oddKernel_of_ne h hw0, oddKernel_of_ne h (neg_ne_zero.mpr hc0)]
    have h1 := hH w hw
    have h2 := hH (-w) (by simpa using hw)
    rw [map_neg, neg_neg] at h2
    rw [neg_neg, h1, h2]
    simp only [map_div₀, map_sub, map_mul, map_ofNat]
    field_simp
  by_cases hw0 : w = 0
  · subst hw0
    have hdk := differentiableOn_oddKernel hr hh
    have hc : ContinuousAt (oddKernel h) 0 :=
      (hdk.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt
    have hf : ContinuousAt (fun w : ℂ => oddKernel h (-starRingEnd ℂ w)) 0 := by
      have : ContinuousAt (fun w : ℂ => -starRingEnd ℂ w) 0 :=
        (Complex.continuous_conj.neg).continuousAt
      exact ContinuousAt.comp_of_eq (g := oddKernel h) (f := fun w : ℂ => -starRingEnd ℂ w) hc this (by simp)
    have hg : ContinuousAt (fun w : ℂ => -starRingEnd ℂ (oddKernel h w)) 0 :=
      (Complex.continuous_conj.neg.continuousAt).comp hc
    have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        oddKernel h (-starRingEnd ℂ w) = -starRingEnd ℂ (oddKernel h w) := by
      have : ball (0 : ℂ) r ∈ 𝓝[≠] (0 : ℂ) :=
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))
      filter_upwards [this, self_mem_nhdsWithin] with w hw hw0
      exact hne w hw hw0
    exact tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
      (hg.tendsto.mono_left nhdsWithin_le_nhds) hev
  · exact hne w hw hw0

/-- `O (conj q) = -conj (O q)` for a function with `h (-conj s) = conj (h s)`. -/
theorem oddPart_conj {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hh : DifferentiableOn ℂ h (ball 0 r))
    (hH : ∀ s ∈ ball (0 : ℂ) r, h (-starRingEnd ℂ s) = starRingEnd ℂ (h s)) {q : ℂ}
    (hq : q ∈ ball (0 : ℂ) (r ^ 2)) : oddPart h (starRingEnd ℂ q) = -starRingEnd ℂ (oddPart h q) := by
  set w := q ^ (2⁻¹ : ℂ) with hw
  have hwb : w ∈ ball (0 : ℂ) r := norm_cpow_inv_two_lt hr.le hq
  have hwq : w ^ 2 = q := sq_cpow_inv_two q
  have hsq : (-starRingEnd ℂ w) ^ 2 = starRingEnd ℂ q := by
    rw [neg_sq, ← map_pow, hwq]
  have e1 : oddPart h (starRingEnd ℂ q) = oddKernel h (-starRingEnd ℂ w) := by
    rw [← hsq, oddPart_sq]
  have e2 : oddPart h q = oddKernel h w := by rw [← hwq, oddPart_sq]
  rw [e1, e2, oddKernel_conj hr hh hH hwb]

/-- The odd part in the form `h s = E (s ^ 2) + I * s * Õ (s ^ 2)`: `Õ = -I * O`. -/
noncomputable def oddPartI (h : ℂ → ℂ) (q : ℂ) : ℂ := -Complex.I * oddPart h q

theorem split_eq_I (h : ℂ → ℂ) (s : ℂ) :
    h s = evenPart h (s ^ 2) + Complex.I * s * oddPartI h (s ^ 2) := by
  have := split_eq h s
  unfold oddPartI
  calc h s = evenPart h (s ^ 2) + s * oddPart h (s ^ 2) := this
    _ = _ := by
      have : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I]; ring
      linear_combination (-(s * oddPart h (s ^ 2))) * this

theorem differentiableOn_oddPartI {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hh : DifferentiableOn ℂ h (ball 0 r)) :
    DifferentiableOn ℂ (oddPartI h) (ball 0 (r ^ 2)) :=
  (differentiableOn_oddPart hr hh).const_mul _

theorem norm_oddPartI_le {h : ℂ → ℂ} {r ρ M : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hh : DifferentiableOn ℂ h (ball 0 r)) (hM : ∀ w ∈ ball (0 : ℂ) r, ‖h w‖ ≤ M) {q : ℂ}
    (hq : ‖q‖ ≤ ρ ^ 2) : ‖oddPartI h q‖ ≤ M / ρ := by
  unfold oddPartI
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact norm_oddPart_le hρ hρr hh hM hq

/-- `Õ (conj q) = conj (Õ q)`: `Õ` is real on real arguments when `h (-conj s) = conj (h s)`. -/
theorem oddPartI_conj {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hh : DifferentiableOn ℂ h (ball 0 r))
    (hH : ∀ s ∈ ball (0 : ℂ) r, h (-starRingEnd ℂ s) = starRingEnd ℂ (h s)) {q : ℂ}
    (hq : q ∈ ball (0 : ℂ) (r ^ 2)) : oddPartI h (starRingEnd ℂ q) = starRingEnd ℂ (oddPartI h q) := by
  unfold oddPartI
  rw [oddPart_conj hr hh hH hq, map_mul, map_neg, Complex.conj_I]
  ring

/-- **Even/odd split with real structure** (generic).  If `h` is holomorphic on `ball 0 r` and
`h (-conj s) = conj (h s)`, then `h s = E (s ^ 2) + I * s * Õ (s ^ 2)` with `E`, `Õ` holomorphic on `ball 0 (r ^ 2)` and
real on real arguments (`E (conj q) = conj (E q)`, likewise `Õ`); if moreover `‖h‖ ≤ M` on `ball 0 r` then
`‖E‖ ≤ M` on `ball 0 (r ^ 2)` and `‖Õ‖ ≤ M / ρ` on `closedBall 0 (ρ ^ 2)` for `0 < ρ < r`. -/
theorem exists_even_odd_split_real {h : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hh : DifferentiableOn ℂ h (ball 0 r))
    (hH : ∀ s ∈ ball (0 : ℂ) r, h (-starRingEnd ℂ s) = starRingEnd ℂ (h s))
    (hM : ∀ w ∈ ball (0 : ℂ) r, ‖h w‖ ≤ M) :
    ∃ E O : ℂ → ℂ, DifferentiableOn ℂ E (ball 0 (r ^ 2)) ∧ DifferentiableOn ℂ O (ball 0 (r ^ 2)) ∧
      (∀ s : ℂ, h s = E (s ^ 2) + Complex.I * s * O (s ^ 2)) ∧
      (∀ q ∈ ball (0 : ℂ) (r ^ 2), E (starRingEnd ℂ q) = starRingEnd ℂ (E q)) ∧
      (∀ q ∈ ball (0 : ℂ) (r ^ 2), O (starRingEnd ℂ q) = starRingEnd ℂ (O q)) ∧
      (∀ q ∈ ball (0 : ℂ) (r ^ 2), ‖E q‖ ≤ M) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ q : ℂ, ‖q‖ ≤ ρ ^ 2 → ‖O q‖ ≤ M / ρ) :=
  ⟨evenPart h, oddPartI h, differentiableOn_evenPart hr hh, differentiableOn_oddPartI hr hh, split_eq_I h,
    fun _ hq => evenPart_conj hr hH hq, fun _ hq => oddPartI_conj hr hh hH hq,
    fun _ hq => norm_evenPart_le hr hM hq, fun _ hρ hρr _ hq => norm_oddPartI_le hρ hρr hh hM hq⟩

/-- info: 'FormalResearch.EvenOddSplit.exists_even_odd_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_even_odd_split

/-- info: 'FormalResearch.EvenOddSplit.exists_even_odd_split_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_even_odd_split_real

end FormalResearch.EvenOddSplit
