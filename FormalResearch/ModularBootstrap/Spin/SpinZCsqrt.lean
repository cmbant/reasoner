module

public import FormalResearch.ModularBootstrap.Spin.SpinZSlitChart

/-!
# SPIN-Z: principal square root `csqrt`, sign facts

Leaf lemmas about `csqrt z = z^(1/2)` used by the chart `zeta_{b_t}` (`isl:H0`):
`csqrt z ^ 2 = z`, `0 <= Re csqrt z`, `csqrt (u^2) = u` for `Re u > 0`, the quadrant of `csqrt z`
for `Im z < 0` and `Im z > 0`, and compatibility with complex conjugation off the cut.
-/

@[expose] public section

open Real Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

lemma csqrt_sq (z : ℂ) : csqrt z ^ 2 = z := by
  unfold csqrt
  simp

lemma csqrt_eq_exp {z : ℂ} (hz : z ≠ 0) :
    csqrt z = Complex.exp (Complex.log z * (1 / 2 : ℂ)) := by
  unfold csqrt
  rw [Complex.cpow_def_of_ne_zero hz]

lemma csqrt_re {z : ℂ} (hz : z ≠ 0) :
    (csqrt z).re = Real.exp (Real.log ‖z‖ / 2) * Real.cos (Complex.arg z / 2) := by
  rw [csqrt_eq_exp hz, Complex.exp_re]
  congr 2
  · simp [Complex.log_re]; ring
  · simp [Complex.log_im]; ring

lemma csqrt_im {z : ℂ} (hz : z ≠ 0) :
    (csqrt z).im = Real.exp (Real.log ‖z‖ / 2) * Real.sin (Complex.arg z / 2) := by
  rw [csqrt_eq_exp hz, Complex.exp_im]
  congr 2
  · simp [Complex.log_re]; ring
  · simp [Complex.log_im]; ring

lemma csqrt_re_nonneg (z : ℂ) : 0 ≤ (csqrt z).re := by
  by_cases hz : z = 0
  · subst hz; simp [csqrt]
  · rw [csqrt_re hz]
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, Real.pi_pos]

lemma csqrt_sq_of_re_pos {u : ℂ} (hu : 0 < u.re) : csqrt (u ^ 2) = u := by
  have h1 := csqrt_sq (u ^ 2)
  have h2 : (csqrt (u ^ 2) - u) * (csqrt (u ^ 2) + u) = 0 := by ring_nf; rw [h1]; ring
  rcases mul_eq_zero.mp h2 with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := csqrt_re_nonneg (u ^ 2)
    have h3 : (csqrt (u ^ 2) + u).re = 0 := by rw [h]; simp
    rw [Complex.add_re] at h3
    linarith

lemma csqrt_quadrant_of_im_neg {z : ℂ} (h : z.im < 0) : 0 < (csqrt z).re ∧ (csqrt z).im < 0 := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have ha : Complex.arg z < 0 := Complex.arg_neg_iff.mpr h
  have hb := Complex.neg_pi_lt_arg z
  have hexp := Real.exp_pos (Real.log ‖z‖ / 2)
  constructor
  · rw [csqrt_re hz]
    exact mul_pos hexp (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [csqrt_im hz]
    exact mul_neg_of_pos_of_neg hexp
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

lemma csqrt_quadrant_of_im_pos {z : ℂ} (h : 0 < z.im) : 0 < (csqrt z).re ∧ 0 < (csqrt z).im := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have ha : 0 < Complex.arg z := by
    rcases (Complex.arg_nonneg_iff.mpr h.le).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have := (Complex.arg_eq_zero_iff.mp h'.symm).2
      linarith
  have hb := Complex.arg_le_pi z
  have hexp := Real.exp_pos (Real.log ‖z‖ / 2)
  have hne : Complex.arg z ≠ π := by
    intro e
    have := Complex.arg_eq_pi_iff.mp e
    linarith [this.2]
  have hb' : Complex.arg z < π := lt_of_le_of_ne hb hne
  constructor
  · rw [csqrt_re hz]
    exact mul_pos hexp (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [csqrt_im hz]
    exact mul_pos hexp (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

lemma csqrt_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    csqrt (starRingEnd ℂ z) = starRingEnd ℂ (csqrt z) := by
  unfold csqrt
  have harg : z.arg ≠ π := Complex.mem_slitPlane_iff_arg.mp hz |>.1
  have := Complex.cpow_conj z (1 / 2 : ℂ) harg
  have h2 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one]; congr 1; exact Complex.conj_ofNat 2
  rw [h2] at this
  rw [this]
  simp

end FormalResearch.ModularBootstrap.Spin.SpinZ
