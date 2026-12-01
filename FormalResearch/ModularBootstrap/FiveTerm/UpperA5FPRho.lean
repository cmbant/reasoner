module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFinitePart

/-! # A5 step (4a-ii) tools: bounds for the Airy window density, a two-term Taylor bound, power integrals

* `rho_nonneg`, `rho_le`, `rho_diff_le`: `airyWindowDensity` is `a v^{-3/2} + b v^{-5/2}` with `a, b ≥ 0`; on `v ≥ q/…` it is `O(v^{-3/2})` with
  Lipschitz constant `O(v^{-5/2})`.
* `taylor_two`: `|f''| ≤ M` on `[0,t]` gives `|f t - f 0 - f'(0) t| ≤ M t²` and `|f'(t) - f'(0)| ≤ M |t|`.
* `affinePrim_hasDerivAt`: the derivative of `windowAffinePrimitive`.
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho

open UpperA5WindowAiry UpperA5WindowFinitePart UpperDesign FormalResearch.Special

/-- The coefficient `b = (-z_1)/(2π)` of the density. -/
theorem airy_tau1_pos : 0 < -airyZero 1 := neg_pos.mpr (airyZero_neg 1)

theorem rho_eq (x : ℝ) : airyWindowDensity x =
    1 / (2 * π) * x ^ (-(3 / 2) : ℝ) + (-airyZero 1) / (2 * π) * x ^ (-(5 / 2) : ℝ) := rfl

theorem rho_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ airyWindowDensity x := by
  have := airy_tau1_pos
  rw [rho_eq]
  have h1 := Real.rpow_nonneg hx (-(3 / 2) : ℝ)
  have h2 := Real.rpow_nonneg hx (-(5 / 2) : ℝ)
  positivity

/-- `x^{-s-1} ≤ 2 x^{-s}` for `x ≥ 1/2`. -/
theorem rpow_neg_succ_le {x : ℝ} (hx : 1 / 2 ≤ x) (s : ℝ) :
    x ^ (-(s + 1)) ≤ 2 * x ^ (-s) := by
  have hx0 : 0 < x := by linarith only [hx]
  have : x ^ (-(s + 1)) = x ^ (-s) * x⁻¹ := by
    rw [neg_add, Real.rpow_add hx0, Real.rpow_neg_one]
  rw [this]
  have hp := Real.rpow_pos_of_pos hx0 (-s)
  have : x⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hx0 (by norm_num)]; linarith only [hx]
  nlinarith only [this, hp]

theorem rho_le {x : ℝ} (hx : 1 / 2 ≤ x) :
    airyWindowDensity x ≤ (1 / (2 * π) + 2 * ((-airyZero 1) / (2 * π))) * x ^ (-(3 / 2) : ℝ) := by
  have := airy_tau1_pos
  rw [rho_eq]
  have h := rpow_neg_succ_le hx (3 / 2)
  rw [show -(3 / 2 + 1 : ℝ) = -(5 / 2) by norm_num] at h
  have hb : 0 ≤ (-airyZero 1) / (2 * π) := by positivity
  nlinarith only [h, hb]

theorem rho_hasDerivAt {x : ℝ} (hx : 0 < x) : HasDerivAt airyWindowDensity
    (1 / (2 * π) * (-(3 / 2) * x ^ (-(5 / 2) : ℝ)) +
      (-airyZero 1) / (2 * π) * (-(5 / 2) * x ^ (-(7 / 2) : ℝ))) x := by
  have h (p : ℝ) := Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')
  have h1 := (h (-(3 / 2))).const_mul (1 / (2 * π))
  have h2 := (h (-(5 / 2))).const_mul ((-airyZero 1) / (2 * π))
  have := h1.add h2
  simp only [show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num, show -(5 / 2 : ℝ) - 1 = -(7 / 2) by norm_num] at this
  exact this

theorem rho_deriv_le {x : ℝ} (hx : 1 / 2 ≤ x) :
    |1 / (2 * π) * (-(3 / 2) * x ^ (-(5 / 2) : ℝ)) +
      (-airyZero 1) / (2 * π) * (-(5 / 2) * x ^ (-(7 / 2) : ℝ))| ≤
      (3 / (2 * π) + 5 * ((-airyZero 1) / (2 * π))) * x ^ (-(5 / 2) : ℝ) := by
  have := airy_tau1_pos
  have hx0 : 0 < x := by linarith only [hx]
  have h := rpow_neg_succ_le hx (5 / 2)
  rw [show -(5 / 2 + 1 : ℝ) = -(7 / 2) by norm_num] at h
  have h2 := Real.rpow_pos_of_pos hx0 (-(5 / 2) : ℝ)
  have h3 := Real.rpow_pos_of_pos hx0 (-(7 / 2) : ℝ)
  have hb : 0 ≤ (-airyZero 1) / (2 * π) := by positivity
  have ha : 0 ≤ 1 / (2 * π) := by positivity
  have hneg : 1 / (2 * π) * (-(3 / 2) * x ^ (-(5 / 2) : ℝ)) +
      (-airyZero 1) / (2 * π) * (-(5 / 2) * x ^ (-(7 / 2) : ℝ)) ≤ 0 := by
    nlinarith only [mul_nonneg ha h2.le, mul_nonneg hb h3.le]
  rw [abs_of_nonpos hneg]
  have e : 3 / (2 * π) = 3 * (1 / (2 * π)) := by ring
  rw [e]
  nlinarith only [mul_nonneg hb (sub_nonneg.mpr h), mul_nonneg ha h2.le, h, hb, h3]

/-- Lipschitz bound for the density on `[q, ∞)`, `q ≥ 1/2`. -/
theorem rho_diff_le {x y q : ℝ} (hq : 1 / 2 ≤ q) (hx : q ≤ x) (hy : q ≤ y) :
    |airyWindowDensity x - airyWindowDensity y| ≤
      (3 / (2 * π) + 5 * ((-airyZero 1) / (2 * π))) * q ^ (-(5 / 2) : ℝ) * |x - y| := by
  have hK : 0 ≤ (3 / (2 * π) + 5 * ((-airyZero 1) / (2 * π))) := by
    have := airy_tau1_pos; positivity
  have hq0 : 0 < q := by linarith only [hq]
  have hconv : Convex ℝ (Ici q) := convex_Ici q
  have := hconv.norm_image_sub_le_of_norm_deriv_le (f := airyWindowDensity)
    (C := (3 / (2 * π) + 5 * ((-airyZero 1) / (2 * π))) * q ^ (-(5 / 2) : ℝ))
    (fun z hz => (rho_hasDerivAt (by linarith only [mem_Ici.mp hz, hq0] : (0:ℝ) < z)).differentiableAt)
    (fun z hz => by
      have hz' : q ≤ z := hz
      rw [(rho_hasDerivAt (by linarith only [hz', hq0] : (0:ℝ) < z)).deriv, Real.norm_eq_abs]
      refine (rho_deriv_le (by linarith only [hz', hq] : 1 / 2 ≤ z)).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hq0 hz' (by norm_num)) hK)
    hy hx
  simpa [Real.norm_eq_abs] using this

/-- Two-term Taylor bound from a second-derivative bound on the segment `[0,t]`. -/
theorem taylor_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M t : ℝ}
    (hM : ∀ z ∈ uIcc 0 t, |deriv (deriv f) z| ≤ M) :
    |deriv f t - deriv f 0| ≤ M * |t| ∧ |f t - f 0 - deriv f 0 * t| ≤ M * t ^ 2 := by
  have hf2 : ContDiff ℝ (1 + 1) f := by norm_num; exact hf
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf2).2.2
  have hd1 : Differentiable ℝ (deriv f) := hd.differentiable (by norm_num)
  have hseg : Convex ℝ (uIcc 0 t) := convex_uIcc 0 t
  have hzt : ∀ z ∈ uIcc 0 t, |z| ≤ |t| := by
    intro z hz
    rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
    · rw [abs_of_nonpos h2, abs_of_nonpos (h2.trans' h1 |>.trans (le_refl _) |> fun _ => by linarith only [h1, h2])]
      linarith only [h1]
  have h1 : ∀ z ∈ uIcc 0 t, |deriv f z - deriv f 0| ≤ M * |z| := by
    intro z hz
    have hz0 : uIcc 0 z ⊆ uIcc 0 t := by
      apply uIcc_subset_uIcc left_mem_uIcc hz
    have := (convex_uIcc 0 z).norm_image_sub_le_of_norm_deriv_le (f := deriv f) (C := M)
      (fun y _ => hd1 y) (fun y hy => by rw [Real.norm_eq_abs]; exact hM y (hz0 hy)) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    simpa using this
  refine ⟨?_, ?_⟩
  · simpa using h1 t right_mem_uIcc
  · let g : ℝ → ℝ := fun y => f y - deriv f 0 * y
    have hg : ∀ y, HasDerivAt g (deriv f y - deriv f 0) y := fun y =>
      ((hf1 y).hasDerivAt.sub ((hasDerivAt_id y).const_mul (deriv f 0))).congr_deriv (by simp)
    have := hseg.norm_image_sub_le_of_norm_deriv_le (f := g) (C := M * |t|)
      (fun y _ => (hg y).differentiableAt)
      (fun y hy => by
        rw [(hg y).deriv, Real.norm_eq_abs]
        exact (h1 y hy).trans (mul_le_mul_of_nonneg_left (hzt y hy) (le_trans (abs_nonneg _) (hM 0 left_mem_uIcc))))
      left_mem_uIcc right_mem_uIcc
    simp only [g, Real.norm_eq_abs, mul_zero, sub_zero, sub_zero] at this
    calc |f t - f 0 - deriv f 0 * t| = |f t - deriv f 0 * t - f 0| := by ring_nf
      _ ≤ M * |t| * |t| := this
      _ = M * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- `v² ρ(v) = a v^{1/2} + b v^{-1/2}` for `v ≥ 0` (both vanish at `0`). -/
theorem sq_mul_rho {v : ℝ} (hv : 0 ≤ v) : v ^ 2 * airyWindowDensity v =
    1 / (2 * π) * v ^ (1 / 2 : ℝ) + (-airyZero 1) / (2 * π) * v ^ (-(1 / 2) : ℝ) := by
  rcases hv.eq_or_lt with h | h
  · subst h
    rw [rho_eq]; simp [Real.zero_rpow]
  · rw [rho_eq]
    have e : ∀ s : ℝ, v ^ 2 * v ^ s = v ^ (s + 2) := fun s => by
      rw [Real.rpow_add h, Real.rpow_two]; ring
    calc v ^ 2 * (1 / (2 * π) * v ^ (-(3 / 2) : ℝ) + (-airyZero 1) / (2 * π) * v ^ (-(5 / 2) : ℝ))
        = 1 / (2 * π) * (v ^ 2 * v ^ (-(3 / 2) : ℝ)) + (-airyZero 1) / (2 * π) * (v ^ 2 * v ^ (-(5 / 2) : ℝ)) := by ring
      _ = _ := by
        rw [e, e]; norm_num

/-- The dominating function for a quadratically small amplitude against the density. -/
noncomputable def domF (v : ℝ) : ℝ :=
  1 / (2 * π) * v ^ (1 / 2 : ℝ) + (-airyZero 1) / (2 * π) * v ^ (-(1 / 2) : ℝ)

theorem domF_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ domF v := by
  have hb' := airy_tau1_pos
  have h1 := Real.rpow_nonneg hv (1 / 2 : ℝ)
  have h2 := Real.rpow_nonneg hv (-(1 / 2) : ℝ)
  unfold domF; positivity

theorem domF_integrable (t : ℝ) : IntervalIntegrable domF volume 0 t :=
  ((intervalIntegral.intervalIntegrable_rpow' (r := 1 / 2) (by norm_num)).const_mul _).add
    ((intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)).const_mul _)

theorem dens_pt {g : ℝ → ℝ} {M v : ℝ} (hv : 0 ≤ v) (hg : |g v| ≤ M * v ^ 2) :
    |g v * airyWindowDensity v| ≤ M * domF v := by
  rw [abs_mul, abs_of_nonneg (rho_nonneg hv)]
  calc |g v| * airyWindowDensity v ≤ M * v ^ 2 * airyWindowDensity v :=
        mul_le_mul_of_nonneg_right hg (rho_nonneg hv)
    _ = M * (v ^ 2 * airyWindowDensity v) := by ring
    _ = M * domF v := by rw [sq_mul_rho hv]; rfl

theorem dens_quad_integrable {g : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hg : ContinuousOn g (Icc 0 t)) (hb : ∀ v ∈ Icc 0 t, |g v| ≤ M * v ^ 2) :
    IntervalIntegrable (fun v => g v * airyWindowDensity v) volume 0 t := by
  refine ((domF_integrable t).const_mul M).mono_fun' ?_ ?_
  · rw [uIoc_of_le ht]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine (hg.mono Ioc_subset_Icc_self).mul ?_
    intro v hv
    have hv0 : 0 < v := hv.1
    unfold airyWindowDensity
    exact (((Real.continuousAt_rpow_const v _ (Or.inl hv0.ne')).const_mul _).add
      ((Real.continuousAt_rpow_const v _ (Or.inl hv0.ne')).const_mul _)).continuousWithinAt
  · rw [uIoc_of_le ht]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun v hv => ?_)
    have := dens_pt hv.1.le (hb v ⟨hv.1.le, hv.2⟩)
    simpa [Real.norm_eq_abs] using this

/-- The fixed constant `∫_0^2 domF`. -/
noncomputable def nearConst : ℝ := ∫ v in (0 : ℝ)..2, domF v

theorem nearConst_nonneg : 0 ≤ nearConst :=
  intervalIntegral.integral_nonneg (by norm_num) fun v hv => domF_nonneg hv.1

theorem dens_quad_bound {g : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2) (hM : 0 ≤ M)
    (hg : ContinuousOn g (Icc 0 t)) (hb : ∀ v ∈ Icc 0 t, |g v| ≤ M * v ^ 2) :
    |∫ v in (0 : ℝ)..t, g v * airyWindowDensity v| ≤ M * nearConst := by
  have hint := dens_quad_integrable ht hg hb
  have h1 : |∫ v in (0 : ℝ)..t, g v * airyWindowDensity v| ≤ ∫ v in (0 : ℝ)..t, M * domF v :=
    (intervalIntegral.abs_integral_le_integral_abs ht).trans
      (intervalIntegral.integral_mono_on ht hint.abs ((domF_integrable t).const_mul M)
        fun v hv => dens_pt hv.1 (hb v hv))
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, nearConst]
  refine mul_le_mul_of_nonneg_left ?_ hM
  refine intervalIntegral.integral_mono_interval le_rfl ht ht2 ?_ (domF_integrable 2)
  exact (ae_restrict_iff' measurableSet_Ioc).mpr
    (Filter.Eventually.of_forall fun v hv => domF_nonneg hv.1.le)

theorem affinePrim_hasDerivAt (A₀ A₁ : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (windowAffinePrimitive A₀ A₁) ((A₀ + A₁ * v) * airyWindowDensity v) v := by
  have h (p : ℝ) := Real.hasDerivAt_rpow_const (x := v) (p := p) (Or.inl hv.ne')
  have h₁ := (h (-(1 / 2))).const_mul (1 / π)
  have h₃ := (h (-(3 / 2))).const_mul ((-airyZero 1) / (3 * π))
  have h₅ := ((hasDerivAt_id v).sqrt hv.ne').div_const π
  have h₇ := (h (-(1 / 2))).const_mul ((-airyZero 1) / π)
  have hdiff := ((h₁.add h₃).neg.const_mul A₀).add ((h₅.sub h₇).const_mul A₁)
  change HasDerivAt (windowAffinePrimitive A₀ A₁) _ v at hdiff
  refine hdiff.congr_deriv ?_
  simp only [id_eq, show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num,
    show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num, airyWindowDensity]
  have hs : (2 * √v)⁻¹ = v ^ (-(1 / 2) : ℝ) / 2 := by
    rw [Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow]
    ring
  rw [one_div (2 * √v), hs]
  have e1 : v ^ (-(1 / 2) : ℝ) = v * v ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' hv.le (by norm_num)]; norm_num
  have e2 : v ^ (-(3 / 2) : ℝ) = v * v ^ (-(5 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' hv.le (by norm_num)]; norm_num
  rw [e1, e2]
  ring

theorem affinePrim_eq (a b x : ℝ) : windowAffinePrimitive a b x =
    a * windowAffinePrimitive 1 0 x + b * windowAffinePrimitive 0 1 x := by
  unfold windowAffinePrimitive; ring

theorem rpow_le_rpow_neg {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) {p : ℝ} (hp : 0 ≤ p) :
    y ^ (-p) ≤ x ^ (-p) :=
  Real.rpow_le_rpow_of_nonpos (by linarith only [hx]) hxy (by linarith only [hp])

/-- Size of the affine primitives at a point `x ≥ 1`. -/
theorem affinePrim_size : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x →
    |windowAffinePrimitive 1 0 x| ≤ K * x ^ (-(1 / 2) : ℝ) ∧
    |windowAffinePrimitive 0 1 x| ≤ K * x ^ (1 / 2 : ℝ) := by
  have hb := airy_tau1_pos
  refine ⟨1 / π + (-airyZero 1) / (3 * π) + (-airyZero 1) / π, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hm : x ^ (-(3 / 2) : ℝ) ≤ x ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hp1 : 0 < x ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hp3 : 0 < x ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hs : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hone : x ^ (-(1 / 2) : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hsq : √x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hπ := Real.pi_pos
  constructor
  · simp only [windowAffinePrimitive, zero_mul, add_zero, one_mul]
    rw [abs_neg, abs_of_nonneg (by positivity)]
    have : (-airyZero 1) / (3 * π) * x ^ (-(3 / 2) : ℝ) ≤ (-airyZero 1) / (3 * π) * x ^ (-(1 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    nlinarith only [this, mul_nonneg (show 0 ≤ (-airyZero 1) / π by positivity) hp1.le]
  · simp only [windowAffinePrimitive, zero_mul, one_mul, hsq]
    have h2 : 0 ≤ (-airyZero 1) / π * x ^ (-(1 / 2) : ℝ) := by positivity
    have h3 : 0 ≤ x ^ (1 / 2 : ℝ) / π := by positivity
    rw [abs_le]
    constructor
    · have : (-airyZero 1) / π * x ^ (-(1 / 2) : ℝ) ≤ (-airyZero 1) / π * x ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hone (by positivity)
      have e : x ^ (1 / 2 : ℝ) / π = 1 / π * x ^ (1 / 2 : ℝ) := by ring
      nlinarith only [this, e, mul_nonneg (show 0 ≤ 1 / π by positivity) hs.le,
        mul_nonneg (show 0 ≤ 1 / (3 * π) by positivity) hs.le, mul_nonneg (show 0 ≤ (-airyZero 1) / (3 * π) by positivity) hs.le]
    · have e : x ^ (1 / 2 : ℝ) / π = 1 / π * x ^ (1 / 2 : ℝ) := by ring
      nlinarith only [e, h2, mul_nonneg (show 0 ≤ 1 / π by positivity) hs.le,
        mul_nonneg (show 0 ≤ (-airyZero 1) / (3 * π) by positivity) hs.le,
        mul_nonneg (show 0 ≤ (-airyZero 1) / π by positivity) hs.le]

/-- The affine primitive moves little under a shift of the upper limit by `≤ 1/4` at `W ≥ 2`. -/
theorem affinePrim_diff_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (a b W V : ℝ), 2 ≤ W → |V - W| ≤ 1 / 4 →
    |windowAffinePrimitive a b V - windowAffinePrimitive a b W| ≤
      K * (|a| * W ^ (-(3 / 2) : ℝ) + |b| * W ^ (-(1 / 2) : ℝ)) * |V - W| := by
  have hb := airy_tau1_pos
  set K1 : ℝ := 1 / (2 * π) + 2 * ((-airyZero 1) / (2 * π)) with hK1
  have hK1' : 0 ≤ K1 := by rw [hK1]; positivity
  refine ⟨K1 * ((2 : ℝ) ^ (3 / 2 : ℝ) + (2 : ℝ) ^ (1 / 2 : ℝ)), by positivity, fun a b W V hW hVW => ?_⟩
  have hW0 : 0 < W := by linarith only [hW]
  have hVq : W / 2 ≤ V := by have := (abs_le.mp hVW).1; linarith only [this, hW]
  have hWq : W / 2 ≤ W := by linarith only [hW]
  have hq1 : 1 ≤ W / 2 := by linarith only [hW]
  have hdiv (s : ℝ) (hs : 0 ≤ s) : (W / 2) ^ (-s) = W ^ (-s) * (2 : ℝ) ^ s := by
    rw [Real.div_rpow hW0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  let C : ℝ := K1 * (|a| * (W / 2) ^ (-(3 / 2) : ℝ) + |b| * (W / 2) ^ (-(1 / 2) : ℝ))
  have hconv : Convex ℝ (Ici (W / 2)) := convex_Ici _
  have := hconv.norm_image_sub_le_of_norm_deriv_le (f := windowAffinePrimitive a b) (C := C)
    (fun z hz => (affinePrim_hasDerivAt a b (by linarith only [mem_Ici.mp hz, hq1] : (0:ℝ) < z)).differentiableAt)
    (fun z hz => by
      have hz' : W / 2 ≤ z := hz
      have hz0 : 0 < z := by linarith only [hz', hq1]
      rw [(affinePrim_hasDerivAt a b hz0).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (rho_nonneg hz0.le)]
      have hρ := rho_le (by linarith only [hz', hq1] : 1 / 2 ≤ z)
      have hz1 : 1 ≤ z := by linarith only [hz', hq1]
      have e : z * z ^ (-(3 / 2) : ℝ) = z ^ (-(1 / 2) : ℝ) := by
        rw [← Real.rpow_one_add' hz0.le (by norm_num)]; norm_num
      have m3 : z ^ (-(3 / 2) : ℝ) ≤ (W / 2) ^ (-(3 / 2) : ℝ) := rpow_le_rpow_neg hq1 hz' (by norm_num)
      have m1 : z ^ (-(1 / 2) : ℝ) ≤ (W / 2) ^ (-(1 / 2) : ℝ) := rpow_le_rpow_neg hq1 hz' (by norm_num)
      have h3 := Real.rpow_pos_of_pos hz0 (-(3 / 2) : ℝ)
      calc |a + b * z| * airyWindowDensity z ≤ (|a| + |b| * z) * (K1 * z ^ (-(3 / 2) : ℝ)) := by
            apply mul_le_mul _ hρ (rho_nonneg hz0.le) (by positivity)
            calc |a + b * z| ≤ |a| + |b * z| := abs_add_le _ _
              _ = |a| + |b| * z := by rw [abs_mul, abs_of_pos hz0]
        _ = K1 * (|a| * z ^ (-(3 / 2) : ℝ) + |b| * (z * z ^ (-(3 / 2) : ℝ))) := by ring
        _ ≤ C := by
          rw [e]
          exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left m3 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left m1 (abs_nonneg _))) hK1')
    (mem_Ici.mpr hWq) (mem_Ici.mpr hVq)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  refine this.trans ?_
  have e1 := hdiv (3 / 2) (by norm_num)
  have e2 := hdiv (1 / 2) (by norm_num)
  have hW3 := Real.rpow_pos_of_pos hW0 (-(3 / 2) : ℝ)
  have hW1 := Real.rpow_pos_of_pos hW0 (-(1 / 2) : ℝ)
  have h23 : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have h21 : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hmax : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hCle : C ≤ K1 * ((2 : ℝ) ^ (3 / 2 : ℝ) + (2 : ℝ) ^ (1 / 2 : ℝ)) * (|a| * W ^ (-(3 / 2) : ℝ) + |b| * W ^ (-(1 / 2) : ℝ)) := by
    show K1 * (|a| * (W / 2) ^ (-(3 / 2) : ℝ) + |b| * (W / 2) ^ (-(1 / 2) : ℝ)) ≤ _
    rw [e1, e2]
    have ha := abs_nonneg a; have hb' := abs_nonneg b
    have : |a| * (W ^ (-(3 / 2) : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ)) + |b| * (W ^ (-(1 / 2) : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) ≤
        ((2 : ℝ) ^ (3 / 2 : ℝ) + (2 : ℝ) ^ (1 / 2 : ℝ)) * (|a| * W ^ (-(3 / 2) : ℝ) + |b| * W ^ (-(1 / 2) : ℝ)) := by
      nlinarith only [mul_nonneg (mul_nonneg ha hW3.le) h21.le, mul_nonneg (mul_nonneg hb' hW1.le) h23.le]
    calc _ ≤ K1 * (((2 : ℝ) ^ (3 / 2 : ℝ) + (2 : ℝ) ^ (1 / 2 : ℝ)) * (|a| * W ^ (-(3 / 2) : ℝ) + |b| * W ^ (-(1 / 2) : ℝ))) :=
          mul_le_mul_of_nonneg_left this hK1'
      _ = _ := by ring
  calc C * ‖V - W‖ ≤ _ * |V - W| := by
        rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hCle (abs_nonneg _)

/-- Power integrals on `[1, W]`. -/
theorem int_rpow_half {W : ℝ} (hW : 1 ≤ W) :
    ∫ w in (1 : ℝ)..W, w ^ (-(1 / 2) : ℝ) ≤ 2 * W ^ (1 / 2 : ℝ) := by
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num
  have : 0 ≤ W ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith only [hW]) _
  nlinarith only [this]

theorem int_rpow_threehalf {W : ℝ} (hW : 1 ≤ W) :
    ∫ w in (1 : ℝ)..W, w ^ (1 / 2 : ℝ) ≤ W ^ (3 / 2 : ℝ) := by
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num
  have : 0 ≤ W ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith only [hW]) _
  nlinarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho.rho_diff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rho_diff_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho.taylor_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms taylor_two

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho.dens_quad_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dens_quad_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho.affinePrim_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms affinePrim_hasDerivAt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho.affinePrim_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms affinePrim_size

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho.affinePrim_diff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms affinePrim_diff_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho.int_rpow_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_rpow_half

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho.int_rpow_threehalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_rpow_threehalf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho
