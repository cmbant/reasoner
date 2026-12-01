/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatSymRegSqrt
public import FormalResearch.SignUncertainty.UctCeBandFarRef

/-!
# The regularised branch factor against `t^{-1/2}` (`fct:hhat-mac`; component (D) of `main_ce`)

`hhatRgC c z = e^{iπ/4} z^{1/2} (c⁻¹ + i z)^{-1/2}` (principal powers, `Re z > 0`) is holomorphic, and
`hhatRgC c z = exp(-½ Log(1 + c⁻¹/(i z)))` (`hhatRgC_eq`: the principal logarithms add because `arg(iz) ∈ (0, π)` and `arg(1 + c⁻¹/(iz)) ∈ (-π/2, 0)`).
Hence `‖hhatRgC c z - 1‖ ≤ 3/(2 c ‖z‖)` for `c ‖z‖ ≥ 2` (`hhatRgC_sub_one`): the branch factor `e^{iπ/4}(c⁻¹ + iτ)^{-1/2}` equals
`τ^{-1/2}` up to the relative error `O(1/(cτ))`.  On the real axis, `hhatRg c t = e^{iπ/4} t^{1/2} regSqrt (1/c) t` (`hhatRgC_ofReal`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Real

namespace FormalResearch.SignUncertainty

/-- The complex extension `e^{iπ/4} z^{1/2} (c⁻¹ + iz)^{-1/2}` of the branch factor (relative to `t^{-1/2}`). -/
noncomputable def hhatRgC (c : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) * z ^ (1 / 2 : ℂ) * regSqrtC (1 / c) z

/-- The real-axis branch factor `e^{iπ/4} t^{1/2} (c⁻¹ + it)^{-1/2}`. -/
noncomputable def hhatRg (c t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) * ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * regSqrt (1 / c) t

lemma hhatRgC_ofReal (c : ℝ) {t : ℝ} (ht : 0 < t) : hhatRgC c (t : ℂ) = hhatRg c t := by
  unfold hhatRgC hhatRg
  rw [regSqrt_eq_regSqrtC, zero_add, one_mul]
  congr 2
  have := Complex.ofReal_cpow ht.le (1 / 2 : ℝ)
  simpa using this.symm

lemma hhatRgC_differentiableOn (c : ℝ) : DifferentiableOn ℂ (hhatRgC c) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w ^ (1 / 2 : ℂ)) z := by
    refine DifferentiableAt.cpow_const differentiableAt_id ?_
    rw [Complex.mem_slitPlane_iff]; left; simpa using hz'
  have h2 := (regSqrtC_differentiableOn (1 / c)).differentiableAt (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hz)
  exact (((differentiableAt_const _).mul h1).mul h2).differentiableWithinAt

/-- **The exponential form** `hhatRgC c z = exp(-½ Log(1 + c⁻¹/(iz)))` for `Re z > 0` and `c‖z‖ ≥ 2`. -/
lemma hhatRgC_eq {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) (hcz : 2 ≤ c * ‖z‖) :
    hhatRgC c z = Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 + ((1 / c : ℝ) : ℂ) / (z * Complex.I))) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set w : ℂ := z * Complex.I with hw
  have hw0 : w ≠ 0 := mul_ne_zero hz0 Complex.I_ne_zero
  have hwim : 0 < w.im := by simp [hw, hz]
  set x : ℂ := ((1 / c : ℝ) : ℂ) / w with hx
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hxn : ‖x‖ ≤ 1 / 2 := by
    rw [hx, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hw, norm_mul, Complex.norm_I, mul_one,
      div_le_iff₀ hznorm]
    have : c⁻¹ ≤ 1 / 2 * ‖z‖ := by
      rw [inv_le_iff_one_le_mul₀ hc]; nlinarith only [hcz]
    simpa [one_div] using this
  have hxim : x.im < 0 := by
    rw [hx, Complex.div_im]
    have h1 : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    have : 0 < 1 / c * w.im := by positivity
    have h2 : -(1 / c * w.im) / Complex.normSq w < 0 := div_neg_of_neg_of_pos (by linarith) h1
    simpa [neg_div, mul_comm] using h2
  have h1re : 0 < (1 + x).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm x).trans hxn)).1
    simp only [Complex.add_re, Complex.one_re]; linarith
  have h1ne : (1 + x) ≠ 0 := fun h => by simp [h] at h1re
  -- arguments
  have hargz : |Complex.arg z| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hc1 : Complex.arg z + Complex.arg Complex.I ∈ Ioc (-π) π := by
    rw [Complex.arg_I]
    have := abs_lt.mp hargz
    constructor <;> linarith [Real.pi_pos]
  have hlogw : Complex.log w = Complex.log z + Complex.log Complex.I := (Complex.log_mul hz0 Complex.I_ne_zero hc1).symm ▸ rfl
  have hargw : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr hwim.le
  have hargw' : Complex.arg w ≤ π := Complex.arg_le_pi w
  have harg1 : Complex.arg (1 + x) < 0 := Complex.arg_neg_iff.mpr (by simpa using hxim)
  have harg1' : -(π / 2) < Complex.arg (1 + x) := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1re))).1
  have hc2 : Complex.arg w + Complex.arg (1 + x) ∈ Ioc (-π) π := by
    constructor <;> linarith [Real.pi_pos]
  have hmul : (((1 / c : ℝ) : ℂ) + w) = w * (1 + x) := by
    rw [hx]; field_simp; ring
  have hlogsum : Complex.log (((1 / c : ℝ) : ℂ) + w) = Complex.log w + Complex.log (1 + x) := by
    rw [hmul]; exact Complex.log_mul hw0 h1ne hc2
  have hsum0 : (((1 / c : ℝ) : ℂ) + w) ≠ 0 := by rw [hmul]; exact mul_ne_zero hw0 h1ne
  have hlogI : Complex.log Complex.I = (π / 2 : ℝ) * Complex.I := by
    rw [Complex.log_I]; push_cast; ring
  unfold hhatRgC regSqrtC
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.cpow_def_of_ne_zero hsum0, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [hlogsum, hlogw, hlogI]
  push_cast
  ring

/-- **`‖e^{iπ/4} z^{1/2}(c⁻¹ + iz)^{-1/2} - 1‖ ≤ 3/(2c‖z‖)`** for `Re z > 0`, `c‖z‖ ≥ 2`. -/
lemma hhatRgC_sub_one {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) (hcz : 2 ≤ c * ‖z‖) :
    ‖hhatRgC c z - 1‖ ≤ 3 / (2 * (c * ‖z‖)) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hczpos : 0 < c * ‖z‖ := by positivity
  set x : ℂ := ((1 / c : ℝ) : ℂ) / (z * Complex.I) with hx
  have hxe : ‖x‖ = 1 / (c * ‖z‖) := by
    rw [hx, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), norm_mul, Complex.norm_I, mul_one]
    field_simp
  have hxn : ‖x‖ ≤ 1 / 2 := by
    rw [hxe, div_le_div_iff₀ hczpos (by norm_num)]; linarith only [hcz]
  rw [hhatRgC_eq hc hz hcz]
  have hlog := Complex.norm_log_one_add_half_le_self hxn
  have hy : ‖-(1 / 2 : ℂ) * Complex.log (1 + x)‖ ≤ 3 / 4 * ‖x‖ := by
    rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    nlinarith only [hlog, norm_nonneg (Complex.log (1 + x))]
  have hy1 : ‖-(1 / 2 : ℂ) * Complex.log (1 + x)‖ ≤ 1 := by linarith only [hy, hxn]
  have := Complex.norm_exp_sub_one_le hy1
  calc ‖Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 + x)) - 1‖ ≤ 2 * ‖-(1 / 2 : ℂ) * Complex.log (1 + x)‖ := this
    _ ≤ 2 * (3 / 4 * ‖x‖) := by linarith only [hy]
    _ = 3 / (2 * (c * ‖z‖)) := by rw [hxe]; field_simp; ring

end FormalResearch.SignUncertainty
