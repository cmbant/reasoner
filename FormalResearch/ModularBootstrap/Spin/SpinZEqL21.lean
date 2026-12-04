module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZSlitJensen
public import FormalResearch.ModularBootstrap.Spin.SpinZSlitL1

/-!
# SPIN-Z Part L (L2, part ii): translated-slit convexity `eq:L20` and pointwise bound `eq:L21`

Paper III, `spinning_integer_liouville.tex`, Lemma `spinnotes:L3`(1), equations `eq:L20` and
`eq:L21`.

Proved:
* Slit map calculus (`hasDerivAt_slitX`, `slitX_image_Ioo`, `slitX_dist_ge`, `slitX_le_log_sharp`,
  `poissonKernel_div_slitXDeriv_le`) and uniform log-singularity bounds on `(0, 1)`.
* `spinL_midpoint_convex` and **`spinZ_eqL20`** (`eq:L20`): midpoint convexity of
  `x ↦ √(x² + Δ) + |x|` gives the slit-integral lower bound `m(δ) * spinL Δ b'`.
* `two_mul_slitMass_gt`: explicit enclosure `1.959 < 2 * slitMass (1 / 100)` (hence
  `1.958 < 2 * slitMass (1 / 100)` with margin `> 0.001`).
* **`spinZ_eqL21`** (`eq:L21`): combining `translatedSlit_poissonJensen` (`SpinZSlitJensen`),
  `spinZ_eqL19` (`SpinZSlitL1`), and `norm_h8F_le_muPlus` (`SpinZH8Pairing`) at `δ = 1 / 100`
  yields the global translated-slit pointwise bound for `h8F a Φ N M j' b'`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

/-! ### Section 1: Calculus of the slit coordinate `slitX A` -/

/-- Derivative of `slitX A v = arsinh(√((A + v²) / (1 - v²))) / π` on `(0, 1)`. -/
noncomputable def slitXDeriv (A v : ℝ) : ℝ :=
  v * √(1 + A) / (π * (1 - v ^ 2) * √(A + v ^ 2))

lemma slitXDeriv_pos {A v : ℝ} (hA : 0 < A) (hv0 : 0 < v) (hv1 : v < 1) :
    0 < slitXDeriv A v := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  unfold slitXDeriv
  positivity

lemma slitXDeriv_ge {A v : ℝ} (hA : 0 < A) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    v / π ≤ slitXDeriv A v := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have h1v_le : 1 - v ^ 2 ≤ 1 := by nlinarith
  have hAv_le : √(A + v ^ 2) ≤ √(1 + A) := Real.sqrt_le_sqrt (by nlinarith)
  have hden_pos : 0 < π * (1 - v ^ 2) * √(A + v ^ 2) := by positivity
  unfold slitXDeriv
  rw [div_le_div_iff₀ Real.pi_pos hden_pos]
  have h1 : (1 - v ^ 2) * √(A + v ^ 2) ≤ 1 * √(1 + A) :=
    mul_le_mul h1v_le hAv_le (Real.sqrt_nonneg _) zero_le_one
  have h2 : 0 ≤ v * π := by positivity
  nlinarith

/-- Exact derivative of `slitX A` on `(0, 1)`. -/
theorem hasDerivAt_slitX {A v : ℝ} (hA : 0 < A) (hv0 : 0 < v) (hv1 : v < 1) :
    HasDerivAt (slitX A) (slitXDeriv A v) v := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have hAv : 0 < A + v ^ 2 := by positivity
  have h1A : 0 < 1 + A := by linarith
  have hq_pos : 0 < (A + v ^ 2) / (1 - v ^ 2) := div_pos hAv h1v
  -- Derivative of `q(t) = (A + t²) / (1 - t²)`
  have hnum : HasDerivAt (fun t : ℝ => A + t ^ 2) (2 * v) v := by
    have h := (hasDerivAt_const v A).add (hasDerivAt_pow 2 v)
    convert h using 1
    norm_num
  have hden : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * v)) v := by
    have h := (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_pow 2 v)
    convert h using 1
    norm_num
  have hq : HasDerivAt (fun t : ℝ => (A + t ^ 2) / (1 - t ^ 2))
      ((2 * v * (1 - v ^ 2) - (A + v ^ 2) * -(2 * v)) / (1 - v ^ 2) ^ 2) v :=
    hnum.div hden h1v.ne'
  -- Derivative of `√(q(t))`
  have hsq : HasDerivAt (fun t : ℝ => √((A + t ^ 2) / (1 - t ^ 2)))
      (((2 * v * (1 - v ^ 2) - (A + v ^ 2) * -(2 * v)) / (1 - v ^ 2) ^ 2) /
        (2 * √((A + v ^ 2) / (1 - v ^ 2)))) v :=
    hq.sqrt hq_pos.ne'
  -- Derivative of `arsinh(√(q(t))) / π`
  have hars : HasDerivAt (fun t : ℝ => Real.arsinh (√((A + t ^ 2) / (1 - t ^ 2))))
      ((√(1 + √((A + v ^ 2) / (1 - v ^ 2)) ^ 2))⁻¹ *
        (((2 * v * (1 - v ^ 2) - (A + v ^ 2) * -(2 * v)) / (1 - v ^ 2) ^ 2) /
          (2 * √((A + v ^ 2) / (1 - v ^ 2))))) v :=
    HasDerivAt.comp (h₂ := Real.arsinh) (h := fun t : ℝ => √((A + t ^ 2) / (1 - t ^ 2))) v
      (Real.hasDerivAt_arsinh _) hsq
  have hdiv : HasDerivAt (slitX A)
      (((√(1 + √((A + v ^ 2) / (1 - v ^ 2)) ^ 2))⁻¹ *
        (((2 * v * (1 - v ^ 2) - (A + v ^ 2) * -(2 * v)) / (1 - v ^ 2) ^ 2) /
          (2 * √((A + v ^ 2) / (1 - v ^ 2))))) / π) v :=
    hars.div_const π
  refine hdiv.congr_deriv ?_
  have h1 : √((A + v ^ 2) / (1 - v ^ 2)) = √(A + v ^ 2) / √(1 - v ^ 2) :=
    Real.sqrt_div hAv.le _
  have h2 : 1 + √((A + v ^ 2) / (1 - v ^ 2)) ^ 2 = (1 + A) / (1 - v ^ 2) := by
    rw [Real.sq_sqrt hq_pos.le]; field_simp; ring
  have h3 : √(1 + √((A + v ^ 2) / (1 - v ^ 2)) ^ 2) = √(1 + A) / √(1 - v ^ 2) := by
    rw [h2, Real.sqrt_div h1A.le _]
  rw [h3, h1]
  unfold slitXDeriv
  have hs1v : 0 < √(1 - v ^ 2) := Real.sqrt_pos.mpr h1v
  have hsAv : 0 < √(A + v ^ 2) := Real.sqrt_pos.mpr hAv
  have hs1A : 0 < √(1 + A) := Real.sqrt_pos.mpr h1A
  have hsq1v : √(1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt h1v.le
  have hsq1A : √(1 + A) ^ 2 = 1 + A := Real.sq_sqrt h1A.le
  field_simp [Real.pi_pos.ne', h1v.ne', hs1v.ne', hsAv.ne', hs1A.ne']
  nlinarith [hsq1v, hsq1A]

lemma slitX_zero {δ : ℝ} (hδ : 0 < δ) : slitX (aOfBt δ) 0 = δ := by
  unfold slitX aOfBt
  have hs : 0 ≤ Real.sinh (π * δ) := Real.sinh_nonneg_iff.mpr (by positivity)
  simp only [sq, mul_zero, add_zero, sub_zero, div_one]
  rw [show Real.sinh (π * δ) * Real.sinh (π * δ) = Real.sinh (π * δ) ^ 2 by ring,
    Real.sqrt_sq hs, Real.arsinh_sinh, mul_div_cancel_left₀ _ Real.pi_pos.ne']

lemma slitX_gt_delta {δ v : ℝ} (hδ : 0 < δ) (hv0 : 0 < v) (hv1 : v < 1) :
    δ < slitX (aOfBt δ) v := by
  have hA := aOfBt_pos hδ
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  calc δ = slitX (aOfBt δ) 0 := (slitX_zero hδ).symm
    _ < slitX (aOfBt δ) v := by
        unfold slitX
        refine div_lt_div_of_pos_right
          (Real.arsinh_strictMono (Real.sqrt_lt_sqrt (by positivity) ?_)) Real.pi_pos
        simp only [sq, mul_zero, add_zero, sub_zero, div_one]
        rw [show v * v = v ^ 2 by ring, lt_div_iff₀ h1v]
        nlinarith

lemma slitX_image_Ioo {δ : ℝ} (hδ : 0 < δ) : slitX (aOfBt δ) '' Ioo 0 1 = Ioi δ := by
  set A := aOfBt δ with hA_def
  have hA := aOfBt_pos hδ
  ext u
  simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
    exact slitX_gt_delta hδ hv0 hv1
  · intro hu
    set S : ℝ := Real.sinh (π * u)
    have hS_gt : Real.sinh (π * δ) < S :=
      Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hu Real.pi_pos)
    have hsδ : 0 < Real.sinh (π * δ) := Real.sinh_pos_iff.mpr (by positivity)
    have hA_lt : A < S ^ 2 := by
      rw [hA_def, aOfBt]; nlinarith
    have hS1 : 0 < S ^ 2 + 1 := by positivity
    set v : ℝ := √((S ^ 2 - A) / (S ^ 2 + 1)) with hv_def
    have hv0 : 0 < v := Real.sqrt_pos.mpr (div_pos (by linarith) hS1)
    have hvsq : v ^ 2 = (S ^ 2 - A) / (S ^ 2 + 1) := Real.sq_sqrt (div_nonneg (by linarith) hS1.le)
    have hv1 : v < 1 := by
      have hlt : v ^ 2 < 1 := by rw [hvsq, div_lt_one hS1]; linarith
      nlinarith
    refine ⟨v, ⟨hv0, hv1⟩, ?_⟩
    unfold slitX
    have hq : (A + v ^ 2) / (1 - v ^ 2) = S ^ 2 := by
      rw [hvsq]
      have h1 : 1 - (S ^ 2 - A) / (S ^ 2 + 1) = (1 + A) / (S ^ 2 + 1) := by field_simp; ring
      have h2 : A + (S ^ 2 - A) / (S ^ 2 + 1) = S ^ 2 * (1 + A) / (S ^ 2 + 1) := by field_simp; ring
      rw [h1, h2]
      have h1A : (1 + A : ℝ) ≠ 0 := by linarith
      field_simp [hS1.ne', h1A]
    rw [hq, Real.sqrt_sq (by linarith : 0 ≤ S), Real.arsinh_sinh,
      mul_div_cancel_left₀ _ Real.pi_pos.ne']

lemma continuousOn_slitX {A : ℝ} (_hA : 0 < A) : ContinuousOn (slitX A) (Ico 0 1) := by
  unfold slitX
  refine ContinuousOn.div_const ?_ π
  refine Real.continuous_arsinh.comp_continuousOn ?_
  refine Real.continuous_sqrt.comp_continuousOn ?_
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv => ?_
  have : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  exact this.ne'

/-- Quadratic lower bound `|slitX A v - slitX A w| ≥ (v - w)² / (2 π)` for `v, w ∈ [0, 1)`. -/
theorem slitX_dist_ge {A : ℝ} (hA : 0 < A) {v w : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    (v - w) ^ 2 / (2 * π) ≤ |slitX A v - slitX A w| := by
  let h : ℝ → ℝ := fun t => slitX A t - t ^ 2 / (2 * π)
  have hmono : MonotoneOn h (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact (continuousOn_slitX hA).sub (by fun_prop)
    · rw [interior_Ico]
      intro t ht
      exact ((hasDerivAt_slitX hA ht.1 ht.2).sub
        ((hasDerivAt_pow 2 t).div_const (2 * π))).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      have hd : HasDerivAt h (slitXDeriv A t - t / π) t := by
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * π)) (t / π) t := by
          refine ((hasDerivAt_pow 2 t).div_const (2 * π)).congr_deriv ?_
          norm_num
          field_simp [Real.pi_pos.ne']
        exact (hasDerivAt_slitX hA ht.1 ht.2).sub h2
      rw [hd.deriv]
      linarith [slitXDeriv_ge hA ht.1.le ht.2]
  rcases le_total w v with hwv | hvw
  · have hle : h w ≤ h v := hmono ⟨hw0, hw1⟩ ⟨hv0, hv1⟩ hwv
    have h1 : (v ^ 2 - w ^ 2) / (2 * π) ≤ slitX A v - slitX A w := by
      dsimp only [h] at hle
      have heq : (v ^ 2 - w ^ 2) / (2 * π) = v ^ 2 / (2 * π) - w ^ 2 / (2 * π) := by ring
      linarith
    have h2 : (v - w) ^ 2 ≤ v ^ 2 - w ^ 2 := by nlinarith
    have h3 : (v - w) ^ 2 / (2 * π) ≤ (v ^ 2 - w ^ 2) / (2 * π) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    exact (h3.trans h1).trans (le_abs_self _)
  · have hle : h v ≤ h w := hmono ⟨hv0, hv1⟩ ⟨hw0, hw1⟩ hvw
    have h1 : (w ^ 2 - v ^ 2) / (2 * π) ≤ slitX A w - slitX A v := by
      dsimp only [h] at hle
      have heq : (w ^ 2 - v ^ 2) / (2 * π) = w ^ 2 / (2 * π) - v ^ 2 / (2 * π) := by ring
      linarith
    have h2 : (v - w) ^ 2 ≤ w ^ 2 - v ^ 2 := by nlinarith
    have h3 : (v - w) ^ 2 / (2 * π) ≤ (w ^ 2 - v ^ 2) / (2 * π) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    rw [abs_sub_comm]
    exact (h3.trans h1).trans (le_abs_self _)

/-- Logarithmic upper bound on `slitX A v` for `v ∈ [0, 1)`. -/
lemma slitX_le_log_sharp {A v : ℝ} (hA : 0 < A) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    slitX A v ≤ (Real.log (2 * √(1 + A)) + (1 / 2) * (-Real.log (1 - v))) / π := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have h1v1 : 0 < 1 - v := by linarith
  have hAv : 0 < A + v ^ 2 := by positivity
  have h1A : 0 < 1 + A := by linarith
  have hq : 0 < (A + v ^ 2) / (1 - v ^ 2) := div_pos hAv h1v
  have hR_eq : slitX A v = Real.log ((√(A + v ^ 2) + √(1 + A)) / √(1 - v ^ 2)) / π := by
    unfold slitX Real.arsinh
    congr 1; congr 1
    have h1 : √((A + v ^ 2) / (1 - v ^ 2)) = √(A + v ^ 2) / √(1 - v ^ 2) :=
      Real.sqrt_div hAv.le _
    have h2 : 1 + √((A + v ^ 2) / (1 - v ^ 2)) ^ 2 = (1 + A) / (1 - v ^ 2) := by
      rw [Real.sq_sqrt hq.le]; field_simp; ring
    have h3 : √(1 + √((A + v ^ 2) / (1 - v ^ 2)) ^ 2) = √(1 + A) / √(1 - v ^ 2) := by
      rw [h2, Real.sqrt_div h1A.le _]
    rw [h3, h1]; ring
  rw [hR_eq]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  have hnum_le : √(A + v ^ 2) + √(1 + A) ≤ 2 * √(1 + A) := by
    have : √(A + v ^ 2) ≤ √(1 + A) := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hden_ge : √(1 - v) ≤ √(1 - v ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hquot : (√(A + v ^ 2) + √(1 + A)) / √(1 - v ^ 2) ≤ 2 * √(1 + A) / √(1 - v) :=
    div_le_div₀ (by positivity) hnum_le (Real.sqrt_pos.mpr h1v1) hden_ge
  have hlog : Real.log ((√(A + v ^ 2) + √(1 + A)) / √(1 - v ^ 2)) ≤
      Real.log (2 * √(1 + A) / √(1 - v)) :=
    Real.log_le_log (by positivity) hquot
  refine hlog.trans_eq ?_
  rw [Real.log_div (by positivity) (Real.sqrt_pos.mpr h1v1).ne', Real.log_sqrt h1v1.le]
  ring

/-- Key density bound `d₀(u(v)) = P_0(ξ, v) / u'(v) ≤ 1 / v` for all `v ∈ (0, 1)` and `δ > 0`. -/
theorem poissonKernel_div_slitXDeriv_le {δ v : ℝ} (hδ : 0 < δ) (hv0 : 0 < v) (hv1 : v < 1) :
    poissonKernel 0 (Real.sinh (π * δ)) v / slitXDeriv (aOfBt δ) v ≤ 1 / v := by
  set A := aOfBt δ with hA_def
  set ξ := Real.sinh (π * δ) with hξ_def
  have hξ : 0 < ξ := Real.sinh_pos_iff.mpr (by positivity)
  have hA : 0 < A := aOfBt_pos hδ
  have hA_eq : A = ξ ^ 2 := rfl
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have hAv : 0 < A + v ^ 2 := by positivity
  have h1A : 0 < 1 + A := by linarith
  have hsimpl : poissonKernel 0 ξ v / slitXDeriv A v =
      ξ * (1 - v ^ 2) / (v * √(1 + A) * √(A + v ^ 2)) := by
    unfold poissonKernel slitXDeriv
    have hden1 : (v - 0) ^ 2 + ξ ^ 2 = A + v ^ 2 := by rw [hA_eq]; ring
    rw [hden1]
    have hsqAv : √(A + v ^ 2) ^ 2 = A + v ^ 2 := Real.sq_sqrt hAv.le
    field_simp [Real.pi_pos.ne', hv0.ne', h1v.ne', (Real.sqrt_pos.mpr h1A).ne',
      (Real.sqrt_pos.mpr hAv).ne', hAv.ne']
    nlinarith [hsqAv]
  rw [hsimpl, div_le_div_iff₀ (by positivity) hv0]
  have h1 : 1 - v ^ 2 ≤ 1 := by nlinarith
  have h2 : 1 ≤ √(1 + A) := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + A)
  have h3 : ξ ≤ √(A + v ^ 2) := by
    rw [← Real.sqrt_sq hξ.le, ← hA_eq]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
  have h4 : ξ * (1 - v ^ 2) ≤ √(1 + A) * √(A + v ^ 2) := by nlinarith
  nlinarith

/-! ### Section 2: Elementary log-integral bounds on `(0, 1)` -/

lemma integrableOn_neg_log_Ioo :
    IntegrableOn (fun v : ℝ => -Real.log v) (Ioo 0 1) ∧
    ∫ v in Ioo (0 : ℝ) 1, (-Real.log v) = 1 := by
  have hint : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hIoc : IntegrableOn (fun v : ℝ => -Real.log v) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint).neg
  refine ⟨hIoc.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_neg, integral_log]
  norm_num

lemma integrableOn_neg_log_one_sub_Ioo :
    IntegrableOn (fun v : ℝ => -Real.log (1 - v)) (Ioo 0 1) ∧
    ∫ v in Ioo (0 : ℝ) 1, (-Real.log (1 - v)) = 1 := by
  obtain ⟨hint, heq⟩ := integrableOn_neg_log_Ioo
  have himg : (fun t : ℝ => 1 - t) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext x; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · intro ⟨h0, h1⟩; exact ⟨1 - x, ⟨by linarith, by linarith⟩, by ring⟩
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => 1 - t) (-1) (Ioo 0 1) x :=
    fun x _ => ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).hasDerivWithinAt.congr_deriv (by ring)
  have hinj : InjOn (fun t : ℝ => 1 - t) (Ioo 0 1) := fun x _ y _ h => by linarith
  have h1 : IntegrableOn (fun v : ℝ => |(-1 : ℝ)| • (-Real.log (1 - v))) (Ioo 0 1) := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul (g := fun t => -Real.log t)
      measurableSet_Ioo hderiv hinj, himg]
    exact hint
  have h2 := integral_image_eq_integral_abs_deriv_smul (g := fun t => -Real.log t)
    measurableSet_Ioo hderiv hinj
  rw [himg] at h2
  simp only [abs_neg, abs_one, one_smul] at h1 h2
  exact ⟨h1, h2.symm.trans heq⟩

lemma integrableOn_neg_log_abs_sub_Ioo {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    IntegrableOn (fun v : ℝ => -Real.log |v - w|) (Ioo 0 1) ∧
    ∫ v in Ioo (0 : ℝ) 1, (-Real.log |v - w|) ≤ 2 := by
  have hint1 : IntervalIntegrable (fun v : ℝ => -Real.log (w - v)) volume 0 w := by
    have hcomp : IntervalIntegrable (fun v : ℝ => Real.log (w - v)) volume 0 w := by
      have h := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := w)).comp_sub_left w
      simpa using h.symm
    exact hcomp.neg
  have hint2 : IntervalIntegrable (fun v : ℝ => -Real.log (v - w)) volume w 1 := by
    have hcomp : IntervalIntegrable (fun v : ℝ => Real.log (v - w)) volume w 1 := by
      have h := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1 - w)).comp_sub_right w
      simpa [sub_self, add_sub_cancel] using h
    exact hcomp.neg
  have hcongr1 : IntervalIntegrable (fun v : ℝ => -Real.log |v - w|) volume 0 w := by
    refine hint1.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [Set.uIoc_of_le hw0] at hv
    rw [abs_of_nonpos (by linarith [hv.2]), neg_sub]
  have hcongr2 : IntervalIntegrable (fun v : ℝ => -Real.log |v - w|) volume w 1 := by
    refine hint2.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [Set.uIoc_of_le hw1] at hv
    rw [abs_of_nonneg (by linarith [hv.1])]
  have hint_all : IntervalIntegrable (fun v : ℝ => -Real.log |v - w|) volume 0 1 :=
    hcongr1.trans hcongr2
  have hIoo : IntegrableOn (fun v : ℝ => -Real.log |v - w|) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint_all).mono_set Ioo_subset_Ioc_self
  refine ⟨hIoo, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hcongr1 hcongr2]
  have hL : ∫ v in (0 : ℝ)..w, -Real.log |v - w| ≤ 1 := by
    have heq : ∫ v in (0 : ℝ)..w, -Real.log |v - w| = ∫ v in (0 : ℝ)..w, -Real.log (w - v) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with v hv
      rw [Set.uIoc_of_le hw0] at hv
      rw [abs_of_nonpos (by linarith [hv.2]), neg_sub]
    rw [heq, intervalIntegral.integral_comp_sub_left (fun t => -Real.log t) w, sub_self, sub_zero,
      intervalIntegral.integral_neg, integral_log]
    have hwlog : 0 ≤ w * Real.log w + (1 - w) := by
      rcases hw0.eq_or_lt with rfl | hwp
      · norm_num
      · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hwp)
        rw [Real.log_inv] at h1
        have h2 : w * (-Real.log w) ≤ w * (w⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hw0
        rw [mul_sub, mul_inv_cancel₀ hwp.ne', mul_one] at h2
        linarith
    simp only [Real.log_zero, mul_zero, sub_zero]
    linarith
  have hR : ∫ v in w..1, -Real.log |v - w| ≤ 1 := by
    have heq : ∫ v in w..1, -Real.log |v - w| = ∫ v in w..1, -Real.log (v - w) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with v hv
      rw [Set.uIoc_of_le hw1] at hv
      rw [abs_of_nonneg (by linarith [hv.1])]
    rw [heq, intervalIntegral.integral_comp_sub_right (fun t => -Real.log t) w, sub_self,
      intervalIntegral.integral_neg, integral_log]
    set u := 1 - w
    have hu0 : 0 ≤ u := by linarith
    have hulog : 0 ≤ u * Real.log u + (1 - u) := by
      rcases hu0.eq_or_lt with hu | hup
      · rw [← hu]; norm_num
      · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hup)
        rw [Real.log_inv] at h1
        have h2 : u * (-Real.log u) ≤ u * (u⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hu0
        rw [mul_sub, mul_inv_cancel₀ hup.ne', mul_one] at h2
        linarith
    simp only [Real.log_zero, mul_zero, sub_zero]
    linarith
  linarith

/-- For every `δ > 0` and `c ∈ ℝ`, there is `w ∈ [0, 1]` such that for all `v ∈ (0, 1)` with
`v ≠ w`, `-log(min 1 (c - slitX A v)²) ≤ 2 log(2 π) + 4 (-log |v - w|)`. -/
lemma exists_log_min_slitX_bound {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ ∀ v ∈ Ioo (0 : ℝ) 1, v ≠ w →
      -Real.log (min 1 ((c - slitX (aOfBt δ) v) ^ 2)) ≤
        2 * Real.log (2 * π) + 4 * (-Real.log |v - w|) := by
  have hA := aOfBt_pos hδ
  have h2pi_gt : 1 < 2 * π := by linarith [Real.pi_gt_three]
  by_cases hc : c ≤ δ
  · refine ⟨0, le_rfl, zero_le_one, fun v hv _ => ?_⟩
    have hsub : v ^ 2 / (2 * π) ≤ slitX (aOfBt δ) v - c := by
      have h1 := slitX_dist_ge hA hv.1.le hv.2 le_rfl zero_lt_one
      rw [slitX_zero hδ, sub_zero, abs_of_pos (by linarith [slitX_gt_delta hδ hv.1 hv.2])] at h1
      linarith
    have hlt1 : v ^ 2 / (2 * π) < 1 := by
      have hvsq : v ^ 2 < 1 := by nlinarith [hv.1, hv.2]
      rw [div_lt_one (by positivity)]; linarith
    have hmin_ge : (v ^ 2 / (2 * π)) ^ 2 ≤ min 1 ((c - slitX (aOfBt δ) v) ^ 2) := by
      refine le_min (by nlinarith [show 0 ≤ v ^ 2 / (2 * π) by positivity]) ?_
      have habs : |c - slitX (aOfBt δ) v| = slitX (aOfBt δ) v - c := by
        rw [abs_of_neg (by linarith [slitX_gt_delta hδ hv.1 hv.2])]; ring
      rw [← sq_abs (c - slitX (aOfBt δ) v), habs]
      exact pow_le_pow_left₀ (by positivity) hsub 2
    have hlog := Real.log_le_log (by positivity) hmin_ge
    rw [Real.log_pow, Real.log_div (pow_ne_zero 2 hv.1.ne') (by positivity),
      Real.log_pow] at hlog
    rw [sub_zero, abs_of_pos hv.1]
    push_cast at hlog
    linarith
  · push Not at hc
    have hmem : c ∈ slitX (aOfBt δ) '' Ioo 0 1 := by rw [slitX_image_Ioo hδ]; exact hc
    obtain ⟨w, hw, hwc⟩ := hmem
    refine ⟨w, hw.1.le, hw.2.le, fun v hv hvw => ?_⟩
    have hsub : (v - w) ^ 2 / (2 * π) ≤ |c - slitX (aOfBt δ) v| := by
      rw [← hwc, abs_sub_comm]
      exact slitX_dist_ge hA hv.1.le hv.2 hw.1.le hw.2
    have hvw_pos : 0 < |v - w| := abs_pos.mpr (sub_ne_zero.mpr hvw)
    have hvw_lt1 : |v - w| < 1 := abs_lt.mpr ⟨by linarith [hv.1, hw.2], by linarith [hv.2, hw.1]⟩
    have hlt1 : (v - w) ^ 2 / (2 * π) < 1 := by
      have : (v - w) ^ 2 < 1 := by rw [← sq_abs]; nlinarith
      rw [div_lt_one (by positivity)]; linarith
    have hmin_ge : ((v - w) ^ 2 / (2 * π)) ^ 2 ≤ min 1 ((c - slitX (aOfBt δ) v) ^ 2) := by
      refine le_min (by nlinarith [show 0 ≤ (v - w) ^ 2 / (2 * π) by positivity]) ?_
      rw [← sq_abs (c - slitX (aOfBt δ) v)]
      exact pow_le_pow_left₀ (by positivity) hsub 2
    have hlog := Real.log_le_log (by positivity) hmin_ge
    rw [Real.log_pow, Real.log_div (pow_ne_zero 2 (sub_ne_zero.mpr hvw)) (by positivity),
      ← sq_abs (v - w), Real.log_pow] at hlog
    push_cast at hlog
    linarith

/-! ### Section 3: Convexity `eq:L20` and numerical enclosure for `2 * slitMass (1 / 100)` -/

/-- Midpoint convexity of `x ↦ spinL Δ x = (π / 3) (√(x² + Δ) + |x|)` (`eq:L20`). -/
theorem spinL_midpoint_convex {Δ : ℝ} (hΔ : 0 ≤ Δ) (b' u : ℝ) :
    2 * spinL Δ b' ≤ spinL Δ (b' + u) + spinL Δ (b' - u) := by
  unfold spinL
  have habs : 2 * |b'| ≤ |b' + u| + |b' - u| := by
    have h := abs_add_le (b' + u) (b' - u)
    rw [show (b' + u) + (b' - u) = 2 * b' by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact h
  have hsqrt : 2 * √(b' ^ 2 + Δ) ≤ √((b' + u) ^ 2 + Δ) + √((b' - u) ^ 2 + Δ) := by
    have h1 : 0 ≤ (b' + u) ^ 2 + Δ := by positivity
    have h2 : 0 ≤ (b' - u) ^ 2 + Δ := by positivity
    have h0 : 0 ≤ b' ^ 2 + Δ := by positivity
    have hsq_le : (2 * √(b' ^ 2 + Δ)) ^ 2 ≤ (√((b' + u) ^ 2 + Δ) + √((b' - u) ^ 2 + Δ)) ^ 2 := by
      have hL : (2 * √(b' ^ 2 + Δ)) ^ 2 = 4 * (b' ^ 2 + Δ) := by
        rw [mul_pow, Real.sq_sqrt h0]; ring
      have hR : (√((b' + u) ^ 2 + Δ) + √((b' - u) ^ 2 + Δ)) ^ 2 =
          2 * b' ^ 2 + 2 * u ^ 2 + 2 * Δ +
            2 * √(((b' + u) ^ 2 + Δ) * ((b' - u) ^ 2 + Δ)) := by
        rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_assoc, ← Real.sqrt_mul h1]; ring
      rw [hL, hR]
      suffices b' ^ 2 + Δ - u ^ 2 ≤ √(((b' + u) ^ 2 + Δ) * ((b' - u) ^ 2 + Δ)) by linarith
      rcases le_or_gt (b' ^ 2 + Δ - u ^ 2) 0 with hneg | hpos
      · exact hneg.trans (Real.sqrt_nonneg _)
      · rw [← Real.sqrt_sq hpos.le]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u, hΔ])
    nlinarith [Real.sqrt_nonneg (b' ^ 2 + Δ), Real.sqrt_nonneg ((b' + u) ^ 2 + Δ),
      Real.sqrt_nonneg ((b' - u) ^ 2 + Δ)]
  have hpi : 0 < π / 3 := by positivity
  nlinarith

/-- **`eq:L20`** (`spinnotes:L3`(1)): convexity of `spinL Δ` and evenness of the slit harmonic
measure give `m(δ) * spinL Δ b' ≤ ∫_0^1 (spinL Δ (b' + u(v)) + spinL Δ (b' - u(v))) P_0(ξ, v) dv`. -/
theorem spinZ_eqL20 {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : 0 ≤ Δ) (b' : ℝ) :
    slitMass δ * spinL Δ b' ≤
      ∫ v in Ioo (0 : ℝ) 1,
        (spinL Δ (b' + slitX (aOfBt δ) v) + spinL Δ (b' - slitX (aOfBt δ) v)) *
          poissonKernel 0 (Real.sinh (π * δ)) v := by
  set A := aOfBt δ
  set ξ := Real.sinh (π * δ)
  have hA : 0 < A := aOfBt_pos hδ
  have hξ : 0 < ξ := Real.sinh_pos_iff.mpr (by positivity)
  have hP_bdd : ∀ v : ℝ, poissonKernel 0 ξ v ≤ 1 / (π * ξ) := by
    intro v
    unfold poissonKernel
    have hden : ξ ^ 2 ≤ (v - 0) ^ 2 + ξ ^ 2 := by nlinarith
    calc ξ / (π * ((v - 0) ^ 2 + ξ ^ 2))
        ≤ ξ / (π * ξ ^ 2) := div_le_div_of_nonneg_left hξ.le (by positivity) (by nlinarith [Real.pi_pos])
      _ = 1 / (π * ξ) := by field_simp [Real.pi_pos.ne', hξ.ne']
  have hInt_L : IntegrableOn (fun v : ℝ =>
      (spinL Δ (b' + slitX A v) + spinL Δ (b' - slitX A v)) * poissonKernel 0 ξ v) (Ioo 0 1) := by
    obtain ⟨hInt_log, _⟩ := integrableOn_neg_log_one_sub_Ioo
    have hcont : ContinuousOn (fun v : ℝ =>
        (spinL Δ (b' + slitX A v) + spinL Δ (b' - slitX A v)) * poissonKernel 0 ξ v) (Ioo 0 1) := by
      have hslit := (continuousOn_slitX hA).mono Ioo_subset_Ico_self
      have hL : Continuous (spinL Δ) := by unfold spinL; fun_prop
      exact ((hL.comp_continuousOn (continuousOn_const.add hslit)).add
        (hL.comp_continuousOn (continuousOn_const.sub hslit))).mul
        (continuous_poissonKernel 0 hξ).continuousOn
    set C0 : ℝ := (4 * π / 3) * (|b'| + √Δ + Real.log (2 * √(1 + A)) / π) / (π * ξ)
    set C1 : ℝ := (2 / (3 * π * ξ))
    have hdom : IntegrableOn (fun v : ℝ => C0 + C1 * (-Real.log (1 - v))) (Ioo 0 1) :=
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).add
        (hInt_log.const_mul C1)
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hspin_le : ∀ x : ℝ, spinL Δ x ≤ (2 * π / 3) * (|x| + √Δ) := by
      intro x
      unfold spinL
      have hsq : √(x ^ 2 + Δ) ≤ |x| + √Δ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ |x| + √Δ)]
        exact Real.sqrt_le_sqrt (by rw [add_sq, sq_abs, Real.sq_sqrt hΔ]; nlinarith [abs_nonneg x, Real.sqrt_nonneg Δ])
      nlinarith [Real.pi_pos, Real.sqrt_nonneg Δ]
    have hnn : 0 ≤ (spinL Δ (b' + slitX A v) + spinL Δ (b' - slitX A v)) * poissonKernel 0 ξ v :=
      mul_nonneg (add_nonneg (by unfold spinL; positivity) (by unfold spinL; positivity))
        (poissonKernel_nonneg hξ.le v)
    rw [Real.norm_of_nonneg hnn]
    have hu_nn : 0 ≤ slitX A v := by linarith [slitX_gt_delta hδ hv.1 hv.2]
    have hu_le := slitX_le_log_sharp hA hv.1.le hv.2
    have hsum_le : spinL Δ (b' + slitX A v) + spinL Δ (b' - slitX A v) ≤
        (4 * π / 3) * (|b'| + slitX A v + √Δ) := by
      have h1 := hspin_le (b' + slitX A v)
      have h2 := hspin_le (b' - slitX A v)
      have ha1 : |b' + slitX A v| ≤ |b'| + slitX A v :=
        (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hu_nn])
      have ha2 : |b' - slitX A v| ≤ |b'| + slitX A v :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hu_nn])
      nlinarith [Real.pi_pos, Real.sqrt_nonneg Δ]
    have hbd1 : (4 * π / 3) * (|b'| + slitX A v + √Δ) * (1 / (π * ξ)) ≤
        C0 + C1 * (-Real.log (1 - v)) := by
      have hpi : 0 < π := Real.pi_pos
      have hfac : 0 ≤ (4 * π / 3) * (1 / (π * ξ)) := by positivity
      have hstep : (4 * π / 3) * (|b'| + slitX A v + √Δ) * (1 / (π * ξ)) ≤
          (4 * π / 3) * (|b'| + (Real.log (2 * √(1 + A)) + 1 / 2 * -Real.log (1 - v)) / π + √Δ) *
            (1 / (π * ξ)) := by
        nlinarith [hu_le, hfac]
      refine hstep.trans_eq ?_
      dsimp only [C0, C1]
      field_simp [hpi.ne', hξ.ne']
      ring
    calc (spinL Δ (b' + slitX A v) + spinL Δ (b' - slitX A v)) * poissonKernel 0 ξ v
        ≤ (4 * π / 3) * (|b'| + slitX A v + √Δ) * (1 / (π * ξ)) :=
          mul_le_mul hsum_le (hP_bdd v) (poissonKernel_nonneg hξ.le v) (by positivity)
      _ ≤ C0 + C1 * (-Real.log (1 - v)) := hbd1
  have hInt_const : IntegrableOn (fun v : ℝ => (2 * spinL Δ b') * poissonKernel 0 ξ v) (Ioo 0 1) :=
    ((continuous_poissonKernel 0 hξ).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
  have hmono := setIntegral_mono_on hInt_const hInt_L measurableSet_Ioo fun v _ =>
    mul_le_mul_of_nonneg_right (spinL_midpoint_convex hΔ b' (slitX A v)) (poissonKernel_nonneg hξ.le v)
  rw [integral_const_mul, setIntegral_poissonKernel_Ioo_zero_one hδ] at hmono
  linarith

lemma arctan_le_self {y : ℝ} (hy : 0 ≤ y) : Real.arctan y ≤ y := by
  let g : ℝ → ℝ := fun t => t - Real.arctan t
  have hg : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ => ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)).differentiableAt.differentiableWithinAt) ?_
    intro t _
    have hd : HasDerivAt g (1 - 1 / (1 + t ^ 2)) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    rw [hd.deriv]
    have h1 : 1 / (1 + t ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith
  have h0 := hg (le_rfl : (0 : ℝ) ∈ Ici 0) hy hy
  simp only [g, Real.arctan_zero, sub_zero] at h0
  linarith

/-- Explicit numerical enclosure (`spinnotes:L3`(1)): `1.959 < 2 * slitMass (1 / 100)`,
hence `1.958 < 2 * slitMass (1 / 100)` with margin `> 0.001`. -/
theorem two_mul_slitMass_gt : (1.959 : ℝ) < 2 * slitMass (1 / 100) := by
  set x : ℝ := π * (1 / 100)
  have hx0 : 0 < x := by positivity
  have hx_lt : x < 0.0315 := by dsimp [x]; linarith [Real.pi_lt_d2]
  have h1mx : 0 < 1 - x := by linarith
  have hexp_neg : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x); linarith
  have hexp_pos : Real.exp x ≤ (1 - x)⁻¹ := by
    have hexp_inv : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hexp_inv]
    exact inv_anti₀ h1mx hexp_neg
  have hsinh_le : Real.sinh x ≤ ((1 - x)⁻¹ - (1 - x)) / 2 := by
    rw [Real.sinh_eq]; linarith
  have hsinh_lt : Real.sinh x < 0.0321 := by
    have h1 : (1 - x)⁻¹ ≤ (1 - 0.0315 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    linarith [hsinh_le, h1, show ((1 - 0.0315 : ℝ)⁻¹ - (1 - 0.0315)) / 2 < 0.0321 by norm_num]
  have harctan : Real.arctan (Real.sinh x) < 0.0321 :=
    (arctan_le_self (Real.sinh_nonneg_iff.mpr hx0.le)).trans_lt hsinh_lt
  have hpi_gt : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hterm : 2 / π * Real.arctan (Real.sinh x) < 0.0205 := by
    have h2pi : 2 / π < 2 / 3.14 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
    have harctan_nn : 0 ≤ Real.arctan (Real.sinh x) := by
      have hs := Real.sinh_nonneg_iff.mpr hx0.le
      simpa [Real.arctan_zero] using Real.arctan_strictMono.monotone hs
    calc 2 / π * Real.arctan (Real.sinh x)
        < (2 / 3.14) * 0.0321 := by nlinarith
      _ < 0.0205 := by norm_num
  unfold slitMass
  linarith

/-! ### Section 4: Translated-slit pointwise bound `eq:L21` -/

/-- Integrability and explicit upper bound for the error-term majorant on `(0, 1)`. -/
private lemma integral_R3_le {A ξ wp wm : ℝ} (hξ : 0 < ξ)
    (hwp0 : 0 ≤ wp) (hwp1 : wp ≤ 1) (hwm0 : 0 ≤ wm) (hwm1 : wm ≤ 1) :
    let R3 : ℝ → ℝ := fun v =>
      (2 * (-Real.log v) + 2 * (Real.log (2 * √(1 + A)) + 1 / 2 * (-Real.log (1 - v))) / π +
        4 * Real.log (2 * π) + 4 * (-Real.log |v - wp|) + 4 * (-Real.log |v - wm|)) * (1 / (π * ξ))
    IntegrableOn R3 (Ioo 0 1) ∧
    ∫ v in Ioo (0 : ℝ) 1, R3 v ≤
      (2 + 2 * (Real.log (2 * √(1 + A)) + 1 / 2) / π + 4 * Real.log (2 * π) + 16) / (π * ξ) := by
  intro R3
  have h1 := integrableOn_neg_log_Ioo
  have h2 := integrableOn_neg_log_one_sub_Ioo
  have h3 := integrableOn_neg_log_abs_sub_Ioo hwp0 hwp1
  have h4 := integrableOn_neg_log_abs_sub_Ioo hwm0 hwm1
  have hc1 : IntegrableOn (fun _ : ℝ => Real.log (2 * √(1 + A))) (Ioo 0 1) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hc2 : IntegrableOn (fun _ : ℝ => 4 * Real.log (2 * π)) (Ioo 0 1) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have ht1 : IntegrableOn (fun v : ℝ => 2 * (-Real.log v)) (Ioo 0 1) := h1.1.const_mul 2
  have ht2 : IntegrableOn (fun v : ℝ => 2 * (Real.log (2 * √(1 + A)) + 1 / 2 * (-Real.log (1 - v))) / π)
      (Ioo 0 1) := ((hc1.add (h2.1.const_mul (1 / 2 : ℝ))).const_mul 2).div_const π
  have ht4 : IntegrableOn (fun v : ℝ => 4 * (-Real.log |v - wp|)) (Ioo 0 1) := h3.1.const_mul 4
  have ht5 : IntegrableOn (fun v : ℝ => 4 * (-Real.log |v - wm|)) (Ioo 0 1) := h4.1.const_mul 4
  have hs12 : IntegrableOn (fun v : ℝ => 2 * (-Real.log v) +
      2 * (Real.log (2 * √(1 + A)) + 1 / 2 * (-Real.log (1 - v))) / π) (Ioo 0 1) := ht1.add ht2
  have hs123 : IntegrableOn (fun v : ℝ => 2 * (-Real.log v) +
      2 * (Real.log (2 * √(1 + A)) + 1 / 2 * (-Real.log (1 - v))) / π +
      4 * Real.log (2 * π)) (Ioo 0 1) := hs12.add hc2
  have hs1234 : IntegrableOn (fun v : ℝ => 2 * (-Real.log v) +
      2 * (Real.log (2 * √(1 + A)) + 1 / 2 * (-Real.log (1 - v))) / π +
      4 * Real.log (2 * π) + 4 * (-Real.log |v - wp|)) (Ioo 0 1) := hs123.add ht4
  have hsum_int : IntegrableOn (fun v : ℝ => 2 * (-Real.log v) +
      2 * (Real.log (2 * √(1 + A)) + 1 / 2 * (-Real.log (1 - v))) / π +
      4 * Real.log (2 * π) + 4 * (-Real.log |v - wp|) + 4 * (-Real.log |v - wm|)) (Ioo 0 1) :=
    hs1234.add ht5
  refine ⟨hsum_int.mul_const _, ?_⟩
  dsimp only [R3]
  rw [integral_mul_const,
    integral_add hs1234 ht5,
    integral_add hs123 ht4,
    integral_add hs12 hc2,
    integral_add ht1 ht2]
  have hi1 : ∫ v in Ioo (0 : ℝ) 1, 2 * (-Real.log v) = 2 := by
    rw [integral_const_mul, h1.2]; ring
  have hi2 : ∫ v in Ioo (0 : ℝ) 1,
      2 * (Real.log (2 * √(1 + A)) + 1 / 2 * (-Real.log (1 - v))) / π =
      2 * (Real.log (2 * √(1 + A)) + 1 / 2) / π := by
    rw [integral_div, integral_const_mul, integral_add hc1 (h2.1.const_mul (1 / 2 : ℝ)),
      setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, integral_const_mul, h2.2]
    simp only [sub_zero, smul_eq_mul, one_mul, mul_one]
  have hi3 : ∫ _ in Ioo (0 : ℝ) 1, 4 * Real.log (2 * π) = 4 * Real.log (2 * π) := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]
    simp only [sub_zero, smul_eq_mul, one_mul]
  have hi4 : ∫ v in Ioo (0 : ℝ) 1, 4 * (-Real.log |v - wp|) ≤ 8 := by
    rw [integral_const_mul]; linarith [h3.2]
  have hi5 : ∫ v in Ioo (0 : ℝ) 1, 4 * (-Real.log |v - wm|) ≤ 8 := by
    rw [integral_const_mul]; linarith [h4.2]
  rw [hi1, hi2, hi3, mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [hi4, hi5]

/-- **`eq:L21`** (`spinnotes:L3`(1), translated-slit pointwise bound):
for `a ≥ 100`, `6 ∣ N`, `1 ≤ N`, `1 ≤ M`, `N + M ≤ a`, `Φ ∈ SpinTestClass a`, `j' : ℕ`,
and `b' : ℝ`:
`‖h8F a Φ N M j' b'‖ ≤ C * N² * M * a² * (1 + |b'| + √(j'/(2a))) * exp(-12 a m(1/100) spinL (j'/(2a)) b') * M[Φ]`. -/
theorem spinZ_eqL21 : ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 100 ≤ a →
    ∀ {N M j' : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ M → (N + M : ℝ) ≤ a →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ b' : ℝ,
    ‖h8F a Φ N M j' (b' : ℂ)‖ ≤
      C * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * (1 + |b'| + Real.sqrt ((j' : ℝ) / (2 * a))) *
        Real.exp (-(12 * a * slitMass (1 / 100) * spinL ((j' : ℝ) / (2 * a)) b')) *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C19, hC19_pos, hL19⟩ := spinZ_eqL19
  set δ : ℝ := 1 / 100 with hδ_def
  have hδ : 0 < δ := by positivity
  set A : ℝ := aOfBt δ with hA_def
  have hA : 0 < A := aOfBt_pos hδ
  set ξ : ℝ := Real.sinh (π * δ) with hξ_def
  have hξ : 0 < ξ := Real.sinh_pos_iff.mpr (by positivity)
  set m : ℝ := slitMass δ with hm_def
  have hm_pos : 0 < m := slitMass_pos hδ
  have hm_lt1 : m < 1 := slitMass_lt_one hδ
  set Cmax : ℝ := max (C19 / m) (204800 * π ^ 2) with hCmax_def
  have hCmax_pos : 0 < Cmax := lt_max_of_lt_left (div_pos hC19_pos hm_pos)
  set Clog : ℝ := (2 + 2 * (Real.log (2 * √(1 + A)) + 1 / 2) / π +
      4 * Real.log (2 * π) + 16) / (π * ξ) with hClog_def
  refine ⟨Real.exp Clog * Cmax, by positivity, fun {a} ha {N M j'} hN6 hN1 hM1 hNM {Φ} hΦ b' => ?_⟩
  have ha0 : 0 < a := by linarith
  have ha2 : 2 ≤ a := by linarith
  set μM : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hμM_def
  have hμM_nn : 0 ≤ μM := integral_nonneg fun _ => abs_nonneg _
  set Δ' : ℝ := (j' : ℝ) / (2 * a) with hΔ'_def
  have hΔ'_nn : 0 ≤ Δ' := by positivity
  set H : ℂ → ℂ := h8F a Φ N M j' with hH_def
  by_cases hH0 : H (b' : ℂ) = 0
  · rw [hH0, norm_zero]; positivity
  -- Nonvanishing implies `M[Φ] > 0`
  set MH : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * μM with hMH_def
  have hstrip_bd : ∀ b : ℂ, |b.im| ≤ 1 / 2 → ‖H b‖ ≤ MH := by
    intro b hb
    exact norm_h8F_le_muPlus ha hN6 hN1 hM1 j' hb hΦ
  have hμM_pos : 0 < μM := by
    rcases hμM_nn.eq_or_lt with h0 | hpos
    · exfalso
      have hb0 := hstrip_bd (b' : ℂ) (by simp)
      rw [hMH_def, ← h0, mul_zero] at hb0
      exact hH0 (norm_eq_zero.mp (le_antisymm hb0 (norm_nonneg _)))
    · exact hpos
  have hMH_pos : 0 < MH := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
    have hM' : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hM1)
    dsimp [MH]; positivity
  -- Translated-slit Poisson--Jensen
  have hH_strip := spinZ_H8_strip ha2 hΦ hN1 M j'
  have hH_cont := h8F_continuousOn_strip ha2 hΦ hN1 M j'
  have hH_symm := h8F_conj a Φ N M j'
  obtain ⟨hInt_PJ, hPJ, hae_ne⟩ := translatedSlit_poissonJensen hδ hMH_pos b'
    hH_strip.1 hH_cont hstrip_bd hH_symm hH0
  -- `eq:L19` integrand and bound
  obtain ⟨hInt_L19, hBnd_L19⟩ := hL19 ha hNM (j' := j') hΦ
  let g : ℝ → ℝ := fun x => ‖H (x : ℂ)‖ * slitW Δ' x * Real.exp (12 * a * spinL Δ' x)
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (slitW_nonneg Δ' x)) (Real.exp_pos _).le
  have hg_int : Integrable g := hInt_L19
  set I : ℝ := C19 * a * μM with hI_def
  have hI_pos : 0 < I := by positivity
  have hg_le_I : ∫ x : ℝ, g x ≤ I := hBnd_L19
  set K : ℝ := I / m with hK_def
  have hK_pos : 0 < K := div_pos hI_pos hm_pos
  -- Change of variables for `g(b' ± slitX A v) * slitXDeriv A v`
  have hchg_plus : IntegrableOn (fun v : ℝ => g (b' + slitX A v) * slitXDeriv A v) (Ioo 0 1) ∧
      ∫ v in Ioo (0 : ℝ) 1, g (b' + slitX A v) * slitXDeriv A v = ∫ x in Ioi (b' + δ), g x := by
    have himg : (fun v : ℝ => b' + slitX A v) '' Ioo (0 : ℝ) 1 = Ioi (b' + δ) := by
      have h1 := slitX_image_Ioo hδ
      ext x; simp only [mem_image, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have : slitX A v ∈ Ioi δ := by rw [← h1]; exact ⟨v, hv, rfl⟩
        linarith [mem_Ioi.mp this]
      · intro hx
        have hmem : x - b' ∈ slitX A '' Ioo (0 : ℝ) 1 := by
          rw [h1]; exact mem_Ioi.mpr (by linarith)
        obtain ⟨v, hv, hveq⟩ := hmem
        exact ⟨v, hv, by linarith⟩
    have hd : ∀ v ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => b' + slitX A t) (slitXDeriv A v) (Ioo 0 1) v := fun v hv =>
      ((hasDerivAt_const v b').add (hasDerivAt_slitX hA hv.1 hv.2)).hasDerivWithinAt.congr_deriv (by ring)
    have hinj : InjOn (fun v : ℝ => b' + slitX A v) (Ioo 0 1) := fun v₁ hv₁ v₂ hv₂ h =>
      (strictMonoOn_slitX hA).injOn hv₁ hv₂ (add_left_cancel h)
    have hInt1 : IntegrableOn (fun v : ℝ => |slitXDeriv A v| • g (b' + slitX A v)) (Ioo 0 1) := by
      rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj, himg]
      exact hg_int.integrableOn
    have hEq1 : ∫ v in Ioo (0 : ℝ) 1, |slitXDeriv A v| • g (b' + slitX A v) =
        ∫ x in Ioi (b' + δ), g x := by
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
    have hcongr : EqOn (fun v : ℝ => |slitXDeriv A v| • g (b' + slitX A v))
        (fun v : ℝ => g (b' + slitX A v) * slitXDeriv A v) (Ioo 0 1) := by
      intro v hv
      simp only [smul_eq_mul, abs_of_pos (slitXDeriv_pos hA hv.1 hv.2), mul_comm]
    exact ⟨hInt1.congr_fun hcongr measurableSet_Ioo,
      (setIntegral_congr_fun measurableSet_Ioo fun v hv => (hcongr hv).symm).trans hEq1⟩
  have hchg_minus : IntegrableOn (fun v : ℝ => g (b' - slitX A v) * slitXDeriv A v) (Ioo 0 1) ∧
      ∫ v in Ioo (0 : ℝ) 1, g (b' - slitX A v) * slitXDeriv A v = ∫ x in Iio (b' - δ), g x := by
    have himg : (fun v : ℝ => b' - slitX A v) '' Ioo (0 : ℝ) 1 = Iio (b' - δ) := by
      have h1 := slitX_image_Ioo hδ
      ext x; simp only [mem_image, mem_Ioo, mem_Iio]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have : slitX A v ∈ Ioi δ := by rw [← h1]; exact ⟨v, hv, rfl⟩
        linarith [mem_Ioi.mp this]
      · intro hx
        have hmem : b' - x ∈ slitX A '' Ioo (0 : ℝ) 1 := by
          rw [h1]; exact mem_Ioi.mpr (by linarith)
        obtain ⟨v, hv, hveq⟩ := hmem
        exact ⟨v, hv, by linarith⟩
    have hd : ∀ v ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => b' - slitX A t) (-slitXDeriv A v) (Ioo 0 1) v := fun v hv =>
      ((hasDerivAt_const v b').sub (hasDerivAt_slitX hA hv.1 hv.2)).hasDerivWithinAt.congr_deriv (by ring)
    have hinj : InjOn (fun v : ℝ => b' - slitX A v) (Ioo 0 1) := fun v₁ hv₁ v₂ hv₂ h =>
      (strictMonoOn_slitX hA).injOn hv₁ hv₂ (by linarith)
    have hInt1 : IntegrableOn (fun v : ℝ => |-slitXDeriv A v| • g (b' - slitX A v)) (Ioo 0 1) := by
      rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj, himg]
      exact hg_int.integrableOn
    have hEq1 : ∫ v in Ioo (0 : ℝ) 1, |-slitXDeriv A v| • g (b' - slitX A v) =
        ∫ x in Iio (b' - δ), g x := by
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
    have hcongr : EqOn (fun v : ℝ => |-slitXDeriv A v| • g (b' - slitX A v))
        (fun v : ℝ => g (b' - slitX A v) * slitXDeriv A v) (Ioo 0 1) := by
      intro v hv
      simp only [smul_eq_mul, abs_neg, abs_of_pos (slitXDeriv_pos hA hv.1 hv.2), mul_comm]
    exact ⟨hInt1.congr_fun hcongr measurableSet_Ioo,
      (setIntegral_congr_fun measurableSet_Ioo fun v hv => (hcongr hv).symm).trans hEq1⟩
  have hsum_g_le : (∫ v in Ioo (0 : ℝ) 1, g (b' + slitX A v) * slitXDeriv A v) +
      (∫ v in Ioo (0 : ℝ) 1, g (b' - slitX A v) * slitXDeriv A v) ≤ I := by
    rw [hchg_plus.2, hchg_minus.2]
    have hdisj : Disjoint (Ioi (b' + δ)) (Iio (b' - δ)) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [mem_Ioi.mp h1, mem_Iio.mp h2]
    rw [← setIntegral_union hdisj measurableSet_Iio hg_int.integrableOn hg_int.integrableOn]
    exact (setIntegral_le_integral hg_int (Eventually.of_forall hg_nn)).trans hg_le_I
  -- Singular-point bounds for `min 1 ((b' ± slitX A v)²)`
  obtain ⟨wp, hwp0, hwp1, hwp_bd⟩ := exists_log_min_slitX_bound hδ (-b')
  obtain ⟨wm, hwm0, hwm1, hwm_bd⟩ := exists_log_min_slitX_bound hδ b'
  have hP_bdd : ∀ v : ℝ, poissonKernel 0 ξ v ≤ 1 / (π * ξ) := by
    intro v
    unfold poissonKernel
    have hden : ξ ^ 2 ≤ (v - 0) ^ 2 + ξ ^ 2 := by nlinarith
    calc ξ / (π * ((v - 0) ^ 2 + ξ ^ 2))
        ≤ ξ / (π * ξ ^ 2) := div_le_div_of_nonneg_left hξ.le (by positivity) (by nlinarith [Real.pi_pos])
      _ = 1 / (π * ξ) := by field_simp [Real.pi_pos.ne', hξ.ne']
  -- Build the integrable RHS majorant on `Ioo 0 1`
  let P : ℝ → ℝ := poissonKernel 0 ξ
  let R1 : ℝ → ℝ := fun v => (1 / K) * (g (b' + slitX A v) * slitXDeriv A v +
      g (b' - slitX A v) * slitXDeriv A v)
  let R2 : ℝ → ℝ := fun v =>
      (2 * Real.log K - 2 - 2 * Real.log MH + 2 * Real.log (1 + |b'| + √Δ') -
        24 * a * spinL Δ' b') * P v
  let R3 : ℝ → ℝ := fun v =>
      (2 * (-Real.log v) + 2 * (Real.log (2 * √(1 + A)) + 1 / 2 * (-Real.log (1 - v))) / π +
        4 * Real.log (2 * π) + 4 * (-Real.log |v - wp|) + 4 * (-Real.log |v - wm|)) * (1 / (π * ξ))
  have hR1_int : IntegrableOn R1 (Ioo 0 1) := (hchg_plus.1.add hchg_minus.1).const_mul (1 / K)
  have hP_int : IntegrableOn P (Ioo 0 1) :=
    (continuous_poissonKernel 0 hξ).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hR2_int : IntegrableOn R2 (Ioo 0 1) := hP_int.const_mul _
  have hR3_pack := integral_R3_le (A := A) hξ hwp0 hwp1 hwm0 hwm1
  have hR3_int : IntegrableOn R3 (Ioo 0 1) := hR3_pack.1
  -- Pointwise a.e. inequality on `Ioo 0 1`: LHS ≤ R1 + R2 + R3
  have hae_le : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Real.log (‖H ((b' + slitX A v : ℝ) : ℂ) * H ((b' - slitX A v : ℝ) : ℂ)‖ / MH ^ 2) * P v ≤
        R1 v + R2 v + R3 v := by
    have hne_wp : ∀ᵐ v : ℝ, v ≠ wp := by simp [ae_iff, measure_singleton]
    have hne_wm : ∀ᵐ v : ℝ, v ≠ wm := by simp [ae_iff, measure_singleton]
    have hne_z1 : ∀ᵐ v : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), b' + slitX A v ≠ 0 := by
      have hc : ({v ∈ Ioo (0 : ℝ) 1 | b' + slitX A v = 0}).Countable := by
        have hsub : {v ∈ Ioo (0 : ℝ) 1 | b' + slitX A v = 0} ⊆
            Subtype.val '' ((fun v : Ioo (0 : ℝ) 1 => b' + slitX A v.1) ⁻¹' {(0 : ℝ)}) := by
          intro v hv; exact ⟨⟨v, hv.1⟩, hv.2, rfl⟩
        refine Set.Countable.mono hsub ?_
        have hinj : Function.Injective (fun v : Ioo (0 : ℝ) 1 => b' + slitX A v.1) := fun v₁ v₂ h =>
          Subtype.ext ((strictMonoOn_slitX hA).injOn v₁.2 v₂.2 (add_left_cancel h))
        exact ((Set.countable_singleton (0 : ℝ)).preimage hinj).image Subtype.val
      have hae : ∀ᵐ v : ℝ, v ∉ {v ∈ Ioo (0 : ℝ) 1 | b' + slitX A v = 0} :=
        measure_eq_zero_iff_ae_notMem.mp (hc.measure_zero volume)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with v hv hnot h0
      exact hnot ⟨hv, h0⟩
    have hne_z2 : ∀ᵐ v : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), b' - slitX A v ≠ 0 := by
      have hc : ({v ∈ Ioo (0 : ℝ) 1 | b' - slitX A v = 0}).Countable := by
        have hsub : {v ∈ Ioo (0 : ℝ) 1 | b' - slitX A v = 0} ⊆
            Subtype.val '' ((fun v : Ioo (0 : ℝ) 1 => b' - slitX A v.1) ⁻¹' {(0 : ℝ)}) := by
          intro v hv; exact ⟨⟨v, hv.1⟩, hv.2, rfl⟩
        refine Set.Countable.mono hsub ?_
        have hinj : Function.Injective (fun v : Ioo (0 : ℝ) 1 => b' - slitX A v.1) := fun v₁ v₂ h =>
          Subtype.ext ((strictMonoOn_slitX hA).injOn v₁.2 v₂.2 (by linarith))
        exact ((Set.countable_singleton (0 : ℝ)).preimage hinj).image Subtype.val
      have hae : ∀ᵐ v : ℝ, v ∉ {v ∈ Ioo (0 : ℝ) 1 | b' - slitX A v = 0} :=
        measure_eq_zero_iff_ae_notMem.mp (hc.measure_zero volume)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with v hv hnot h0
      exact hnot ⟨hv, h0⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne, ae_restrict_of_ae hne_wp,
      ae_restrict_of_ae hne_wm, hne_z1, hne_z2] with v hv ⟨hHp, hHm⟩ hvp hvm hxp hxm
    set u := slitX A v
    set xp := b' + u
    set xm := b' - u
    have hHp_pos : 0 < ‖H (xp : ℂ)‖ := norm_pos_iff.mpr hHp
    have hHm_pos : 0 < ‖H (xm : ℂ)‖ := norm_pos_iff.mpr hHm
    have hP_pos : 0 < P v := by unfold P poissonKernel; positivity
    have hu'_pos : 0 < slitXDeriv A v := slitXDeriv_pos hA hv.1 hv.2
    set d0 : ℝ := P v / slitXDeriv A v
    have hd0_pos : 0 < d0 := div_pos hP_pos hu'_pos
    have hWp_pos : 0 < slitW Δ' xp := by
      unfold slitW
      exact div_pos (lt_min zero_lt_one (sq_pos_of_ne_zero hxp)) (by positivity)
    have hWm_pos : 0 < slitW Δ' xm := by
      unfold slitW
      exact div_pos (lt_min zero_lt_one (sq_pos_of_ne_zero hxm)) (by positivity)
    have hgp_pos : 0 < g xp := mul_pos (mul_pos hHp_pos hWp_pos) (Real.exp_pos _)
    have hgm_pos : 0 < g xm := mul_pos (mul_pos hHm_pos hWm_pos) (Real.exp_pos _)
    -- Exact algebraic splitting of `log(‖H(xp) * H(xm)‖ / MH²)`
    have hsplit : Real.log (‖H (xp : ℂ) * H (xm : ℂ)‖ / MH ^ 2) =
        Real.log (g xp / (K * d0)) + Real.log (g xm / (K * d0)) +
        (2 * Real.log K - 2 * Real.log MH) + 2 * Real.log d0 -
        Real.log (slitW Δ' xp) - Real.log (slitW Δ' xm) -
        12 * a * (spinL Δ' xp + spinL Δ' xm) := by
      rw [norm_mul, Real.log_div (mul_pos hHp_pos hHm_pos).ne' (sq_pos_of_pos hMH_pos).ne',
        Real.log_mul hHp_pos.ne' hHm_pos.ne', Real.log_pow]
      have h1 : Real.log (g xp / (K * d0)) = Real.log ‖H (xp : ℂ)‖ + Real.log (slitW Δ' xp) +
          12 * a * spinL Δ' xp - Real.log K - Real.log d0 := by
        dsimp [g]
        rw [Real.log_div hgp_pos.ne' (mul_pos hK_pos hd0_pos).ne',
          Real.log_mul (mul_pos hHp_pos hWp_pos).ne' (Real.exp_pos _).ne',
          Real.log_mul hHp_pos.ne' hWp_pos.ne', Real.log_exp,
          Real.log_mul hK_pos.ne' hd0_pos.ne']
        ring
      have h2 : Real.log (g xm / (K * d0)) = Real.log ‖H (xm : ℂ)‖ + Real.log (slitW Δ' xm) +
          12 * a * spinL Δ' xm - Real.log K - Real.log d0 := by
        dsimp [g]
        rw [Real.log_div hgm_pos.ne' (mul_pos hK_pos hd0_pos).ne',
          Real.log_mul (mul_pos hHm_pos hWm_pos).ne' (Real.exp_pos _).ne',
          Real.log_mul hHm_pos.ne' hWm_pos.ne', Real.log_exp,
          Real.log_mul hK_pos.ne' hd0_pos.ne']
        ring
      push_cast; linarith
    -- Piece A: `log(g / (K d0)) ≤ g / (K d0) - 1`
    have hA_p : Real.log (g xp / (K * d0)) ≤ g xp / (K * d0) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hgp_pos (mul_pos hK_pos hd0_pos))
    have hA_m : Real.log (g xm / (K * d0)) ≤ g xm / (K * d0) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hgm_pos (mul_pos hK_pos hd0_pos))
    have hA_mul : (g xp / (K * d0) + g xm / (K * d0)) * P v = R1 v := by
      dsimp only [R1, d0, xp, xm, u]
      field_simp [hK_pos.ne', hP_pos.ne', hu'_pos.ne']
    -- Piece B: `log d0 ≤ -log v`
    have hB : Real.log d0 ≤ -Real.log v := by
      have hd0_le : d0 ≤ 1 / v := poissonKernel_div_slitXDeriv_le hδ hv.1 hv.2
      calc Real.log d0 ≤ Real.log (1 / v) := Real.log_le_log hd0_pos hd0_le
        _ = -Real.log v := by rw [one_div, Real.log_inv]
    -- Piece C: `-log(slitW Δ' x_±)`
    have hu_nn : 0 ≤ u := by linarith only [slitX_gt_delta hδ hv.1 hv.2, hδ]
    have hC_denom : ∀ x : ℝ, |x| ≤ |b'| + u →
        Real.log (1 + |x| + √Δ') ≤ Real.log (1 + |b'| + √Δ') + u := by
      intro x hx
      have hprod : 1 + |x| + √Δ' ≤ (1 + |b'| + √Δ') * (1 + u) := by
        nlinarith only [hx, hu_nn, abs_nonneg b', Real.sqrt_nonneg Δ']
      have h1x : 0 < 1 + |x| + √Δ' := by linarith only [abs_nonneg x, Real.sqrt_nonneg Δ']
      have h1b : 0 < 1 + |b'| + √Δ' := by linarith only [abs_nonneg b', Real.sqrt_nonneg Δ']
      have h1u : 0 < 1 + u := by linarith only [hu_nn]
      have hlog1 := Real.log_le_log h1x hprod
      rw [Real.log_mul h1b.ne' h1u.ne'] at hlog1
      have hlogu : Real.log (1 + u) ≤ u := by
        have := Real.log_le_sub_one_of_pos h1u; linarith only [this]
      linarith only [hlog1, hlogu]
    have hCp : -Real.log (slitW Δ' xp) ≤ Real.log (1 + |b'| + √Δ') + u +
        (2 * Real.log (2 * π) + 4 * (-Real.log |v - wp|)) := by
      unfold slitW
      have hdenp : 0 < 1 + |xp| + √Δ' := by linarith only [abs_nonneg xp, Real.sqrt_nonneg Δ']
      rw [Real.log_div (lt_min zero_lt_one (sq_pos_of_ne_zero hxp)).ne' hdenp.ne']
      have h1 := hC_denom xp ((abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hu_nn]))
      have h2 := hwp_bd v hv hvp
      have hsq_eq : (-b' - u) ^ 2 = xp ^ 2 := by dsimp [xp]; ring
      rw [hsq_eq] at h2
      linarith only [h1, h2]
    have hCm : -Real.log (slitW Δ' xm) ≤ Real.log (1 + |b'| + √Δ') + u +
        (2 * Real.log (2 * π) + 4 * (-Real.log |v - wm|)) := by
      unfold slitW
      have hdenm : 0 < 1 + |xm| + √Δ' := by linarith only [abs_nonneg xm, Real.sqrt_nonneg Δ']
      rw [Real.log_div (lt_min zero_lt_one (sq_pos_of_ne_zero hxm)).ne' hdenm.ne']
      have h1 := hC_denom xm ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg hu_nn]))
      have h2 := hwm_bd v hv hvm
      linarith only [h1, h2]
    -- Piece D: convexity `-12 a (spinL xp + spinL xm) ≤ -24 a spinL b'`
    have hD : -(12 * a * (spinL Δ' xp + spinL Δ' xm)) ≤ -(24 * a * spinL Δ' b') := by
      have hc := spinL_midpoint_convex hΔ'_nn b' u
      nlinarith only [hc, ha0]
    -- Bound the nonnegative error terms by replacing `P v` with `1 / (π ξ)`
    have hE_nonneg : 0 ≤ 2 * (-Real.log v) +
        2 * (Real.log (2 * √(1 + A)) + 1 / 2 * (-Real.log (1 - v))) / π +
        4 * Real.log (2 * π) + 4 * (-Real.log |v - wp|) + 4 * (-Real.log |v - wm|) := by
      have h1 : 0 ≤ -Real.log v := neg_nonneg.mpr (Real.log_nonpos hv.1.le hv.2.le)
      have h2 : 0 ≤ -Real.log (1 - v) := neg_nonneg.mpr (Real.log_nonpos (by linarith only [hv.2]) (by linarith only [hv.1]))
      have h3 : 0 ≤ Real.log (2 * √(1 + A)) := Real.log_nonneg (by
        have hsq : 1 ≤ √(1 + A) := by simpa using Real.sqrt_le_sqrt (by linarith only [hA] : (1 : ℝ) ≤ 1 + A)
        linarith only [hsq])
      have h4 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith only [Real.pi_gt_three])
      have h5 : 0 ≤ -Real.log |v - wp| := neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _)
        (abs_le.mpr ⟨by linarith only [hv.1, hwp1], by linarith only [hv.2, hwp0]⟩))
      have h6 : 0 ≤ -Real.log |v - wm| := neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _)
        (abs_le.mpr ⟨by linarith only [hv.1, hwm1], by linarith only [hv.2, hwm0]⟩))
      have hdiv : 0 ≤ 2 * (Real.log (2 * √(1 + A)) + 1 / 2 * (-Real.log (1 - v))) / π :=
        div_nonneg (by linarith only [h2, h3]) Real.pi_pos.le
      linarith only [h1, hdiv, h4, h5, h6]
    have hu_bd := slitX_le_log_sharp hA hv.1.le hv.2
    have hmain : Real.log (‖H (xp : ℂ) * H (xm : ℂ)‖ / MH ^ 2) ≤
        (g xp / (K * d0) + g xm / (K * d0)) +
        (2 * Real.log K - 2 - 2 * Real.log MH + 2 * Real.log (1 + |b'| + √Δ') -
          24 * a * spinL Δ' b') +
        (2 * (-Real.log v) + 2 * (Real.log (2 * √(1 + A)) + 1 / 2 * (-Real.log (1 - v))) / π +
          4 * Real.log (2 * π) + 4 * (-Real.log |v - wp|) + 4 * (-Real.log |v - wm|)) := by
      have hu_bd' : 2 * u ≤ 2 * (Real.log (2 * √(1 + A)) + 1 / 2 * (-Real.log (1 - v))) / π := by
        have h2u := mul_le_mul_of_nonneg_left hu_bd (by norm_num : (0 : ℝ) ≤ 2)
        exact h2u.trans_eq (by ring)
      linarith only [hsplit, hA_p, hA_m, hB, hCp, hCm, hD, hu_bd']
    have hmul := mul_le_mul_of_nonneg_right hmain hP_pos.le
    have hE_mul : (2 * (-Real.log v) +
        2 * (Real.log (2 * √(1 + A)) + 1 / 2 * (-Real.log (1 - v))) / π +
        4 * Real.log (2 * π) + 4 * (-Real.log |v - wp|) + 4 * (-Real.log |v - wm|)) * P v ≤ R3 v :=
      mul_le_mul_of_nonneg_left (hP_bdd v) hE_nonneg
    dsimp only [R2] at *
    linarith only [hmul, hA_mul, hE_mul]
  -- Integrate the a.e. inequality on `Ioo 0 1`
  have hint_le : ∫ v in Ioo (0 : ℝ) 1,
      Real.log (‖H ((b' + slitX A v : ℝ) : ℂ) * H ((b' - slitX A v : ℝ) : ℂ)‖ / MH ^ 2) * P v ≤
      (∫ v in Ioo (0 : ℝ) 1, R1 v) + (∫ v in Ioo (0 : ℝ) 1, R2 v) + ∫ v in Ioo (0 : ℝ) 1, R3 v := by
    have hsum12 : IntegrableOn (fun v => R1 v + R2 v) (Ioo 0 1) := hR1_int.add hR2_int
    have hsum123 : IntegrableOn (fun v => R1 v + R2 v + R3 v) (Ioo 0 1) := hsum12.add hR3_int
    have h1 := setIntegral_mono_ae_restrict hInt_PJ hsum123 hae_le
    rw [integral_add hsum12 hR3_int, integral_add hR1_int hR2_int] at h1
    exact h1
  -- Evaluate each of the three RHS integrals
  have hR1_le : ∫ v in Ioo (0 : ℝ) 1, R1 v ≤ m := by
    dsimp only [R1]
    rw [integral_const_mul, integral_add hchg_plus.1 hchg_minus.1]
    calc (1 / K) * ((∫ v in Ioo (0 : ℝ) 1, g (b' + slitX A v) * slitXDeriv A v) +
            ∫ v in Ioo (0 : ℝ) 1, g (b' - slitX A v) * slitXDeriv A v)
        ≤ (1 / K) * I := mul_le_mul_of_nonneg_left hsum_g_le (div_nonneg zero_le_one hK_pos.le)
      _ = m := by rw [hK_def]; field_simp [hI_pos.ne', hm_pos.ne']
  have hR2_eq : ∫ v in Ioo (0 : ℝ) 1, R2 v =
      m * Real.log K - m - m * Real.log MH + m * Real.log (1 + |b'| + √Δ') -
        12 * a * m * spinL Δ' b' := by
    dsimp only [R2, P]
    rw [integral_const_mul, setIntegral_poissonKernel_Ioo_zero_one hδ]
    ring
  have hR3_le : ∫ v in Ioo (0 : ℝ) 1, R3 v ≤ Clog := hR3_pack.2
  -- Combine with `hPJ` and exponentiate
  have hlog_H : Real.log ‖H (b' : ℂ)‖ ≤
      m * Real.log K + (1 - m) * Real.log MH + Clog + m * Real.log (1 + |b'| + √Δ') -
        12 * a * m * spinL Δ' b' := by
    rw [Real.log_div (norm_pos_iff.mpr hH0).ne' hMH_pos.ne'] at hPJ
    linarith only [hPJ, hint_le, hR1_le, hR2_eq, hR3_le]
  set B : ℝ := Cmax * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * μM with hB_def
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hB_pos : 0 < B := by
    rw [hB_def]
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith only [hN1']
    have hM0 : (0 : ℝ) < (M : ℝ) := by linarith only [hM1']
    exact mul_pos (mul_pos (mul_pos (mul_pos hCmax_pos (sq_pos_of_pos hN0)) hM0) (sq_pos_of_pos ha0)) hμM_pos
  have hK_le_B : K ≤ B := by
    have hC1 : C19 / m ≤ Cmax := le_max_left _ _
    have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN1']
    have hNM_ge : (1 : ℝ) ≤ (N : ℝ) ^ 2 * (M : ℝ) := by nlinarith only [hNsq, hM1']
    have ha_le : a ≤ (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 := by nlinarith only [hNM_ge, ha]
    rw [hK_def, hI_def, hB_def]
    calc C19 * a * μM / m = (C19 / m) * a * μM := by ring
      _ ≤ Cmax * ((N : ℝ) ^ 2 * (M : ℝ) * a ^ 2) * μM :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hC1 ha_le ha0.le hCmax_pos.le) hμM_pos.le
      _ = Cmax * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * μM := by ring
  have hMH_le_B : MH ≤ B := by
    have hC2 : 204800 * π ^ 2 ≤ Cmax := le_max_right _ _
    rw [hMH_def, hB_def]
    have hfac : 0 ≤ (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * μM :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hM1'])) (sq_nonneg _)) hμM_pos.le
    calc 204800 * π ^ 2 * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * μM
        = (204800 * π ^ 2) * ((N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * μM) := by ring
      _ ≤ Cmax * ((N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * μM) :=
          mul_le_mul_of_nonneg_right hC2 hfac
      _ = Cmax * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * μM := by ring
  have hmix : m * Real.log K + (1 - m) * Real.log MH ≤ Real.log B := by
    have h1 := Real.log_le_log hK_pos hK_le_B
    have h2 := Real.log_le_log hMH_pos hMH_le_B
    nlinarith only [h1, h2, hm_pos, hm_lt1]
  have hpoly_log : m * Real.log (1 + |b'| + √Δ') ≤ Real.log (1 + |b'| + √Δ') := by
    have hge1 : 1 ≤ 1 + |b'| + √Δ' := by linarith only [abs_nonneg b', Real.sqrt_nonneg Δ']
    have hnn : 0 ≤ Real.log (1 + |b'| + √Δ') := Real.log_nonneg hge1
    nlinarith only [hnn, hm_lt1]
  have hlog_final : Real.log ‖H (b' : ℂ)‖ ≤
      Clog + Real.log B + Real.log (1 + |b'| + √Δ') - 12 * a * m * spinL Δ' b' := by
    linarith only [hlog_H, hmix, hpoly_log]
  have hpoly_pos : 0 < 1 + |b'| + √Δ' := by linarith only [abs_nonneg b', Real.sqrt_nonneg Δ']
  have hgoal : Real.exp (Clog + Real.log B + Real.log (1 + |b'| + √Δ') - 12 * a * m * spinL Δ' b') =
      Real.exp Clog * Cmax * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * (1 + |b'| + √Δ') *
        Real.exp (-(12 * a * m * spinL Δ' b')) * μM := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log hB_pos, Real.exp_log hpoly_pos, hB_def]
    ring
  calc ‖H (b' : ℂ)‖ = Real.exp (Real.log ‖H (b' : ℂ)‖) := (Real.exp_log (norm_pos_iff.mpr hH0)).symm
    _ ≤ Real.exp (Clog + Real.log B + Real.log (1 + |b'| + √Δ') - 12 * a * m * spinL Δ' b') :=
        Real.exp_le_exp.mpr hlog_final
    _ = Real.exp Clog * Cmax * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * (1 + |b'| + √Δ') *
          Real.exp (-(12 * a * m * spinL Δ' b')) * μM := hgoal

/-! ### Verification checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL20

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.two_mul_slitMass_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.two_mul_slitMass_gt

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL21

end FormalResearch.ModularBootstrap.Spin.SpinZ
