module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZUOrig
public import FormalResearch.ModularBootstrap.Spin.SpinZF3FarStrip

/-!
# SPIN-Z Part L (L3a, part 3b): Half-strip conformal map and interior negativity `isl:F3`(2)

Paper II, `spinning_integer_poincare.tex`, Section `isl:F3`(2), and `SPINZ_PARTL_PLAN.md`
Section 5 (Simplification 4).

When `b_t > 0`, `Δ ≥ 0`, and `szC1 bt Δ ≤ 0`, we prove that
`W(x) = (U_orig^{(b_t)} + L_Δ)'(x) > 0` for all `x ∈ (0, b_t)` and hence
`U_orig^{(b_t)}(x) + L_Δ(x) < 0` for all `x ∈ [0, b_t)`.

Route:
1. Map the right half-plane `{0 < Re w}` conformally into the right half-slit strip
   `halfSlitStrip bt = {0 < Re b, |Im b| < 1/2} \ [bt, ∞)` via
   `bwMap A w = log((csqrt(1 + A + w²) + √A) / csqrt(1 + w²)) / π`, with `A = sinh²(π b_t)`.
   Then `zetaB A (bwMap A w) = √A * w / csqrt(1 + A + w²)` and
   `deriv (zetaB A) (bwMap A w) = -π * (1 + ζ²) / w`.
2. Define the holomorphic function
   `spinHW bt Δ b = deriv (uOrigB bt Δ) b + (π/3) * (1 + b / csqrt(b² + Δ))`
   on `halfSlitStrip bt`, whose real part on `(0, b_t)` is `(U_orig^{(b_t)} + L_Δ)'`.
3. Use an integration-by-parts / Lipschitz-splitting formula for `deriv (uOrigHolo bt Δ) ζ` to
   establish:
   - a global lower bound `-M ≤ (spinHW bt Δ (bwMap A w)).re` on `{0 < Re w}` (combining the
     far-strip bound `deriv_uOrigB_far_strip_lower_bound`, the tip expansion `‖ζ‖ ≤ ρ` using
     `szC1 bt Δ ≤ 0`, the large-`ζ` decay `‖ζ‖ ≥ 2`, and the remaining strip-bounded region);
   - exact boundary limits of `Re (spinHW bt Δ (bwMap A w))` as `w → -i t` (`0` on the slit
     `0 < |t| < 1`, and `≥ π/3` on the strip edges `1 < |t| < √(1+A)` and imaginary axis
     `|t| > √(1+A)` away from at most two points where `y² = Δ`).
4. Apply `halfPlane_re_poissonJensen` to `z ↦ -spinHW bt Δ (bwMap A (-i z))` on `{0 < Im z}` to
   obtain `0 < (spinHW bt Δ x).re` on `(0, b_t)`, and integrate up to `b_t` via `uOrig_tendsto_tip`.
-/

@[expose] public section

open Real Complex Metric MeasureTheory Set Filter Topology
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

/-! ### Section 1: Half-slit strip and conformal map `bwMap` -/

/-- Right half of the slit strip: `H_{b_t} = {0 < Re b, |Im b| < 1/2} \ [b_t, ∞)`. -/
def halfSlitStrip (bt : ℝ) : Set ℂ :=
  {b : ℂ | 0 < b.re ∧ |b.im| < 1 / 2 ∧ ¬(b.im = 0 ∧ bt ≤ b.re)}

/-- Conformal map `{0 < Re w} → halfSlitStrip bt` inverse to `w(b) = √(A / sinh²(π b) - 1)`:
`bwMap A w = log((csqrt(1 + A + w²) + √A) / csqrt(1 + w²)) / π`. -/
noncomputable def bwMap (A : ℝ) (w : ℂ) : ℂ :=
  Complex.log ((csqrt (1 + (A : ℂ) + w ^ 2) + (Real.sqrt A : ℂ)) / csqrt (1 + w ^ 2)) / (π : ℂ)

/-- Holomorphic derivative function `H_W(b) = (U_orig^{(b_t)})'(b) + (π/3)(1 + b / √(b² + Δ))`
on `halfSlitStrip bt` (`isl:F3`(2)). -/
noncomputable def spinHW (bt Δ : ℝ) (b : ℂ) : ℂ :=
  deriv (uOrigB bt Δ) b + ((π / 3 : ℝ) : ℂ) * (1 + b / csqrt (b ^ 2 + (Δ : ℂ)))

lemma halfSlitStrip_subset_slitStrip {bt : ℝ} : halfSlitStrip bt ⊆ slitStrip bt := by
  intro b hb
  refine ⟨hb.2.1, ?_⟩
  rintro ⟨him, habs⟩
  rw [abs_of_pos hb.1] at habs
  exact hb.2.2 ⟨him, habs⟩

lemma csqrt_of_im_pos {z : ℂ} (h : 0 < z.im) : csqrt z = Complex.I * csqrt (-z) := by
  have hneg : (starRingEnd ℂ z).im < 0 := by simp [h]
  have hslit : z ∈ Complex.slitPlane := Or.inr h.ne'
  have hslit_neg : -z ∈ Complex.slitPlane := Or.inr (by simp [h.ne'])
  have h1 := csqrt_of_im_neg hneg
  have h2 := csqrt_conj hslit
  have h3 := csqrt_conj hslit_neg
  have h4 : -starRingEnd ℂ z = starRingEnd ℂ (-z) := by simp
  rw [h4, h2, h3] at h1
  have h5 := congrArg (starRingEnd ℂ) h1
  simp only [Complex.conj_conj, map_mul, map_neg, Complex.conj_I, neg_neg] at h5
  exact h5

lemma csqrt_re_pos_of_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (csqrt z).re := by
  rcases hz with hre | him
  · have hne : z ≠ 0 := by intro h; rw [h] at hre; simp at hre
    have hnn := csqrt_re_nonneg z
    rcases hnn.lt_or_eq with hpos | heq
    · exact hpos
    · exfalso
      have hsq := csqrt_sq z
      have hre_sq := congrArg Complex.re hsq
      simp only [sq, Complex.mul_re, ← heq, mul_zero, zero_sub] at hre_sq
      nlinarith [sq_nonneg (csqrt z).im]
  · rcases lt_or_gt_of_ne him with hneg | hpos
    · exact (csqrt_quadrant_of_im_neg hneg).1
    · exact (csqrt_quadrant_of_im_pos hpos).1

lemma csqrt_ne_zero_of_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) : csqrt z ≠ 0 := by
  intro h; have := csqrt_re_pos_of_slitPlane hz; rw [h] at this; simp at this

lemma add_sq_mem_slitPlane {c : ℝ} (hc : 0 ≤ c) {w : ℂ} (hw : 0 < w.re) :
    (c : ℂ) + w ^ 2 ∈ Complex.slitPlane := by
  by_cases him : w.im = 0
  · left
    simp only [Complex.add_re, Complex.ofReal_re, sq, Complex.mul_re, him, mul_zero, sub_zero]
    positivity
  · right
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, sq, Complex.mul_im]
    intro h
    have : 2 * w.re * w.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · exact him h2

/-- Core positivity lemma: for `c ≥ 0` and `Re w > 0`, `Re (w / csqrt (c + w²)) > 0`. -/
lemma re_div_csqrt_add_sq_pos {c : ℝ} (hc : 0 ≤ c) {w : ℂ} (hw : 0 < w.re) :
    0 < (w / csqrt ((c : ℂ) + w ^ 2)).re := by
  set z := csqrt ((c : ℂ) + w ^ 2)
  have hslit : (c : ℂ) + w ^ 2 ∈ Complex.slitPlane := add_sq_mem_slitPlane hc hw
  have hz_re : 0 < z.re := csqrt_re_pos_of_slitPlane hslit
  have hz_ne : z ≠ 0 := csqrt_ne_zero_of_slitPlane hslit
  have hz_sq : z ^ 2 = (c : ℂ) + w ^ 2 := csqrt_sq _
  have him_eq : z.re * z.im = w.re * w.im := by
    have h := congrArg Complex.im hz_sq
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.ofReal_im, zero_add] at h
    linarith
  have hnum_pos : 0 < w.re * z.re + w.im * z.im := by
    have hmul : z.re * (w.re * z.re + w.im * z.im) = w.re * (z.re ^ 2 + w.im ^ 2) := by
      calc z.re * (w.re * z.re + w.im * z.im)
          = w.re * z.re ^ 2 + w.im * (z.re * z.im) := by ring
        _ = w.re * z.re ^ 2 + w.im * (w.re * w.im) := by rw [him_eq]
        _ = w.re * (z.re ^ 2 + w.im ^ 2) := by ring
    have hrhs : 0 < w.re * (z.re ^ 2 + w.im ^ 2) := by positivity
    nlinarith
  rw [Complex.div_re]
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
  rw [← add_div]
  exact div_pos hnum_pos hns

lemma bwMap_ratio_re_pos {A : ℝ} (hA : 0 < A) {w : ℂ} (hw : 0 < w.re) :
    0 < ((csqrt (1 + (A : ℂ) + w ^ 2) + (Real.sqrt A : ℂ)) / csqrt (1 + w ^ 2)).re := by
  set p := csqrt (1 + w ^ 2)
  set q := csqrt (1 + (A : ℂ) + w ^ 2)
  have hp_slit : (1 : ℂ) + w ^ 2 ∈ Complex.slitPlane := by
    simpa using add_sq_mem_slitPlane (c := 1) zero_le_one hw
  have hq_slit : 1 + (A : ℂ) + w ^ 2 ∈ Complex.slitPlane := by
    have := add_sq_mem_slitPlane (c := 1 + A) (by linarith) hw
    push_cast at this; exact this
  have hp_re : 0 < p.re := csqrt_re_pos_of_slitPlane hp_slit
  have hq_re : 0 < q.re := csqrt_re_pos_of_slitPlane hq_slit
  have hp_ne : p ≠ 0 := csqrt_ne_zero_of_slitPlane hp_slit
  have hp_im : p.re * p.im = w.re * w.im := by
    have hp2 : p ^ 2 = 1 + w ^ 2 := csqrt_sq _
    have h := congrArg Complex.im hp2
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.one_im, zero_add] at h
    linarith
  have hq_im : q.re * q.im = w.re * w.im := by
    have hq2 : q ^ 2 = 1 + (A : ℂ) + w ^ 2 := csqrt_sq _
    have h := congrArg Complex.im hq2
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, zero_add] at h
    linarith
  have hpq_im : 0 ≤ q.im * p.im := by
    have h1 : (p.re * q.re) * (q.im * p.im) = (w.re * w.im) ^ 2 := by
      calc (p.re * q.re) * (q.im * p.im) = (q.re * q.im) * (p.re * p.im) := by ring
        _ = (w.re * w.im) ^ 2 := by rw [hq_im, hp_im]; ring
    nlinarith [sq_nonneg (w.re * w.im), mul_pos hp_re hq_re]
  rw [Complex.div_re, ← add_div]
  have hns : 0 < Complex.normSq p := Complex.normSq_pos.mpr hp_ne
  refine div_pos ?_ hns
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  nlinarith

lemma bwMap_mem_halfSlitStrip {bt : ℝ} (hbt : 0 < bt) {w : ℂ} (hw : 0 < w.re) :
    bwMap (aOfBt bt) w ∈ halfSlitStrip bt := by
  set A := aOfBt bt
  have hA : 0 < A := aOfBt_pos hbt
  set p := csqrt (1 + w ^ 2)
  set q := csqrt (1 + (A : ℂ) + w ^ 2)
  set R := (q + (Real.sqrt A : ℂ)) / p
  have hp_slit : (1 : ℂ) + w ^ 2 ∈ Complex.slitPlane := by
    simpa using add_sq_mem_slitPlane (c := 1) zero_le_one hw
  have hq_slit : 1 + (A : ℂ) + w ^ 2 ∈ Complex.slitPlane := by
    have := add_sq_mem_slitPlane (c := 1 + A) (by linarith) hw
    push_cast at this; exact this
  have hp_re : 0 < p.re := csqrt_re_pos_of_slitPlane hp_slit
  have hq_re : 0 < q.re := csqrt_re_pos_of_slitPlane hq_slit
  have hp_ne : p ≠ 0 := csqrt_ne_zero_of_slitPlane hp_slit
  have hR_re : 0 < R.re := bwMap_ratio_re_pos hA hw
  have hR_ne : R ≠ 0 := by intro h; rw [h] at hR_re; simp at hR_re
  -- 1. `0 < (bwMap A w).re` via `1 < ‖R‖`
  have hprod_p2 : (q + (Real.sqrt A : ℂ)) * (q - (Real.sqrt A : ℂ)) = p ^ 2 := by
    have hq2 : q ^ 2 = 1 + (A : ℂ) + w ^ 2 := csqrt_sq _
    have hp2 : p ^ 2 = 1 + w ^ 2 := csqrt_sq _
    have hsA2 : ((Real.sqrt A : ℝ) : ℂ) ^ 2 = (A : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hA.le]
    calc (q + (Real.sqrt A : ℂ)) * (q - (Real.sqrt A : ℂ))
        = q ^ 2 - ((Real.sqrt A : ℝ) : ℂ) ^ 2 := by ring
      _ = (1 + (A : ℂ) + w ^ 2) - (A : ℂ) := by rw [hq2, hsA2]
      _ = p ^ 2 := by rw [hp2]; ring
  have hnorm_gt : 1 < ‖R‖ := by
    have hns_prod : Complex.normSq (q + (Real.sqrt A : ℂ)) * Complex.normSq (q - (Real.sqrt A : ℂ)) =
        Complex.normSq p ^ 2 := by
      have h := congrArg Complex.normSq hprod_p2
      simpa [map_mul, map_pow] using h
    have hns_diff : Complex.normSq (q - (Real.sqrt A : ℂ)) < Complex.normSq (q + (Real.sqrt A : ℂ)) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.add_im, Complex.sub_im, Complex.ofReal_im, add_zero, sub_zero]
      have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
      nlinarith
    have hns_p_lt : Complex.normSq p < Complex.normSq (q + (Real.sqrt A : ℂ)) := by
      have hpos1 : 0 < Complex.normSq p := Complex.normSq_pos.mpr hp_ne
      have hqA_ne : q + (Real.sqrt A : ℂ) ≠ 0 := by
        intro h; dsimp [R] at hR_ne; rw [h, zero_div] at hR_ne; exact hR_ne rfl
      have hpos2 : 0 < Complex.normSq (q + (Real.sqrt A : ℂ)) := Complex.normSq_pos.mpr hqA_ne
      nlinarith [mul_lt_mul_of_pos_left hns_diff hpos2]
    have hnorm_lt : ‖p‖ < ‖q + (Real.sqrt A : ℂ)‖ := by
      have h1 : ‖p‖ ^ 2 < ‖q + (Real.sqrt A : ℂ)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; exact hns_p_lt
      have := Real.sqrt_lt_sqrt (sq_nonneg _) h1
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    dsimp [R]
    rw [norm_div, one_lt_div (norm_pos_iff.mpr hp_ne)]
    exact hnorm_lt
  have hre_pos : 0 < (bwMap A w).re := by
    unfold bwMap
    rw [Complex.div_ofReal_re, Complex.log_re]
    exact div_pos (Real.log_pos hnorm_gt) Real.pi_pos
  -- 2. `|(bwMap A w).im| < 1/2`
  have him_lt : |(bwMap A w).im| < 1 / 2 := by
    unfold bwMap
    rw [Complex.div_ofReal_im, Complex.log_im, abs_div, abs_of_pos Real.pi_pos,
      div_lt_iff₀ Real.pi_pos]
    have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hR_re)
    linarith
  -- 3. Not on the slit `[bt, ∞)`
  refine ⟨hre_pos, him_lt, ?_⟩
  rintro ⟨him0, hge⟩
  have harg0 : Complex.arg R = 0 := by
    unfold bwMap at him0
    rw [Complex.div_ofReal_im, Complex.log_im] at him0
    exact (div_eq_zero_iff.mp him0).resolve_right Real.pi_pos.ne'
  have hRim0 : R.im = 0 := (Complex.arg_eq_zero_iff.mp harg0).2
  have hp_im : p.re * p.im = w.re * w.im := by
    have hp2 : p ^ 2 = 1 + w ^ 2 := csqrt_sq _
    have h := congrArg Complex.im hp2
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.one_im, zero_add] at h
    linarith
  have hq_im : q.re * q.im = w.re * w.im := by
    have hq2 : q ^ 2 = 1 + (A : ℂ) + w ^ 2 := csqrt_sq _
    have h := congrArg Complex.im hq2
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, zero_add] at h
    linarith
  -- Show `p.re < q.re`
  have hp_lt_q : p.re < q.re := by
    have hre_diff : (q.re ^ 2 - q.im ^ 2) - (p.re ^ 2 - p.im ^ 2) = A := by
      have hq2 : q ^ 2 = 1 + (A : ℂ) + w ^ 2 := csqrt_sq _
      have hp2 : p ^ 2 = 1 + w ^ 2 := csqrt_sq _
      have h1 := congrArg Complex.re hq2
      have h2 := congrArg Complex.re hp2
      simp only [sq, Complex.mul_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at h1 h2
      linarith
    have hmul : (q.re ^ 2 - p.re ^ 2) * (p.re ^ 2 * q.re ^ 2 + (w.re * w.im) ^ 2) =
        A * (p.re ^ 2 * q.re ^ 2) := by
      have hqim2 : q.re ^ 2 * q.im ^ 2 = (w.re * w.im) ^ 2 := by
        calc q.re ^ 2 * q.im ^ 2 = (q.re * q.im) ^ 2 := by ring
          _ = (w.re * w.im) ^ 2 := by rw [hq_im]
      have hpim2 : p.re ^ 2 * p.im ^ 2 = (w.re * w.im) ^ 2 := by
        calc p.re ^ 2 * p.im ^ 2 = (p.re * p.im) ^ 2 := by ring
          _ = (w.re * w.im) ^ 2 := by rw [hp_im]
      linear_combination p.re ^ 2 * q.re ^ 2 * hre_diff - q.re ^ 2 * hpim2 + p.re ^ 2 * hqim2
    have hpos_rhs : 0 < A * (p.re ^ 2 * q.re ^ 2) := by positivity
    have hpos_fac : 0 < p.re ^ 2 * q.re ^ 2 + (w.re * w.im) ^ 2 := by positivity
    have hsq_lt : p.re ^ 2 < q.re ^ 2 := by nlinarith
    nlinarith
  have hwim0 : w.im = 0 := by
    dsimp [R] at hRim0
    rw [Complex.div_im, ← sub_div] at hRim0
    have hnum0 : (q + (Real.sqrt A : ℂ)).im * p.re - (q + (Real.sqrt A : ℂ)).re * p.im = 0 :=
      (div_eq_zero_iff.mp hRim0).resolve_right (Complex.normSq_pos.mpr hp_ne).ne'
    simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_re, Complex.ofReal_re] at hnum0
    have hmul : p.re * q.re * (q.im * p.re - (q.re + Real.sqrt A) * p.im) =
        w.re * w.im * (p.re ^ 2 - q.re * (q.re + Real.sqrt A)) := by
      calc p.re * q.re * (q.im * p.re - (q.re + Real.sqrt A) * p.im)
          = (q.re * q.im) * p.re ^ 2 - q.re * (q.re + Real.sqrt A) * (p.re * p.im) := by ring
        _ = (w.re * w.im) * p.re ^ 2 - q.re * (q.re + Real.sqrt A) * (w.re * w.im) := by rw [hq_im, hp_im]
        _ = w.re * w.im * (p.re ^ 2 - q.re * (q.re + Real.sqrt A)) := by ring
    rw [hnum0, mul_zero] at hmul
    have hneg_fac : p.re ^ 2 - q.re * (q.re + Real.sqrt A) < 0 := by
      have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
      nlinarith
    rcases mul_eq_zero.mp hmul.symm with h1 | h2
    · exact (mul_eq_zero.mp h1).resolve_left hw.ne'
    · linarith
  -- Now `w` is positive real, so `sinh(π * (bwMap A w).re) = √A / √(1 + w.re^2) < √A = sinh(π bt)`
  set xw := w.re
  have hw_eq : w = (xw : ℂ) := Complex.ext rfl (by simp [hwim0])
  have hp_real : p = ((Real.sqrt (1 + xw ^ 2) : ℝ) : ℂ) := by
    dsimp [p]; rw [hw_eq]
    have : (1 : ℂ) + (xw : ℂ) ^ 2 = ((1 + xw ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, csqrt_ofReal (by positivity)]
  have hq_real : q = ((Real.sqrt (1 + A + xw ^ 2) : ℝ) : ℂ) := by
    dsimp [q]; rw [hw_eq]
    have : (1 : ℂ) + (A : ℂ) + (xw : ℂ) ^ 2 = ((1 + A + xw ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, csqrt_ofReal (by positivity)]
  set P := Real.sqrt (1 + xw ^ 2)
  set Q := Real.sqrt (1 + A + xw ^ 2)
  have hP_gt : 1 < P := by
    have : 1 < 1 + xw ^ 2 := by nlinarith
    simpa using Real.sqrt_lt_sqrt zero_le_one this
  have hQ_pos : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hR_val : ‖R‖ = (Q + Real.sqrt A) / P := by
    dsimp [R]; rw [hp_real, hq_real]
    have h1 : (((Q : ℝ) : ℂ) + ((Real.sqrt A : ℝ) : ℂ)) / ((P : ℝ) : ℂ) =
        (((Q + Real.sqrt A) / P : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsinh_lt : Real.sinh (π * (bwMap A w).re) < Real.sinh (π * bt) := by
    have hre_eq : π * (bwMap A w).re = Real.log ((Q + Real.sqrt A) / P) := by
      unfold bwMap
      rw [Complex.div_ofReal_re, Complex.log_re, hR_val]
      field_simp [Real.pi_pos.ne']
    rw [hre_eq, Real.sinh_eq, Real.exp_log (by positivity), Real.exp_neg, Real.exp_log (by positivity)]
    have hinv : ((Q + Real.sqrt A) / P)⁻¹ = (Q - Real.sqrt A) / P := by
      have hdiff : (Q + Real.sqrt A) * (Q - Real.sqrt A) = P ^ 2 := by
        have hQ2 : Q ^ 2 = 1 + A + xw ^ 2 := Real.sq_sqrt (by positivity)
        have hP2 : P ^ 2 = 1 + xw ^ 2 := Real.sq_sqrt (by positivity)
        have hA2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
        nlinarith
      have hpos_sum : 0 < Q + Real.sqrt A := by positivity
      field_simp [hpos_sum.ne', (by linarith : (0 : ℝ) < P).ne']
      linarith
    rw [hinv]
    have hval : ((Q + Real.sqrt A) / P - (Q - Real.sqrt A) / P) / 2 = Real.sqrt A / P := by ring
    rw [hval]
    have hS : Real.sinh (π * bt) = Real.sqrt A := by
      dsimp [A]; unfold aOfBt
      exact (Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (by positivity))).symm
    rw [hS, div_lt_iff₀ (by linarith : 0 < P)]
    nlinarith [Real.sqrt_pos.mpr hA]
  have hsinh_ge : Real.sinh (π * bt) ≤ Real.sinh (π * (bwMap A w).re) :=
    Real.sinh_strictMono.monotone (mul_le_mul_of_nonneg_left hge Real.pi_pos.le)
  linarith

lemma sinh_cosh_bwMap {A : ℝ} (hA : 0 < A) {w : ℂ} (hw : 0 < w.re) :
    Complex.sinh (π * bwMap A w) = (Real.sqrt A : ℂ) / csqrt (1 + w ^ 2) ∧
    Complex.cosh (π * bwMap A w) = csqrt (1 + (A : ℂ) + w ^ 2) / csqrt (1 + w ^ 2) := by
  set p := csqrt (1 + w ^ 2)
  set q := csqrt (1 + (A : ℂ) + w ^ 2)
  have hp_slit : (1 : ℂ) + w ^ 2 ∈ Complex.slitPlane := by
    simpa using add_sq_mem_slitPlane (c := 1) zero_le_one hw
  have hp_ne : p ≠ 0 := csqrt_ne_zero_of_slitPlane hp_slit
  have hR_re : 0 < ((q + (Real.sqrt A : ℂ)) / p).re := bwMap_ratio_re_pos hA hw
  have hR_ne : (q + (Real.sqrt A : ℂ)) / p ≠ 0 := by intro h; rw [h] at hR_re; simp at hR_re
  have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hexp : Complex.exp (π * bwMap A w) = (q + (Real.sqrt A : ℂ)) / p := by
    unfold bwMap
    rw [mul_div_cancel₀ _ hpiC, Complex.exp_log hR_ne]
  have hprod : (q + (Real.sqrt A : ℂ)) * (q - (Real.sqrt A : ℂ)) = p ^ 2 := by
    have hq2 : q ^ 2 = 1 + (A : ℂ) + w ^ 2 := csqrt_sq _
    have hp2 : p ^ 2 = 1 + w ^ 2 := csqrt_sq _
    have hsA2 : ((Real.sqrt A : ℝ) : ℂ) ^ 2 = (A : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hA.le]
    calc (q + (Real.sqrt A : ℂ)) * (q - (Real.sqrt A : ℂ))
        = q ^ 2 - ((Real.sqrt A : ℝ) : ℂ) ^ 2 := by ring
      _ = (1 + (A : ℂ) + w ^ 2) - (A : ℂ) := by rw [hq2, hsA2]
      _ = p ^ 2 := by rw [hp2]; ring
  have hqA_ne : q + (Real.sqrt A : ℂ) ≠ 0 := by
    intro h; rw [h, zero_div] at hR_ne; exact hR_ne rfl
  have hexp_neg : Complex.exp (-(π * bwMap A w)) = (q - (Real.sqrt A : ℂ)) / p := by
    rw [Complex.exp_neg, hexp, inv_div]
    field_simp [hp_ne, hqA_ne]
    linear_combination -hprod
  constructor
  · rw [Complex.sinh, hexp, hexp_neg]; field_simp [hp_ne]; ring
  · rw [Complex.cosh, hexp, hexp_neg]; field_simp [hp_ne]; ring

lemma zetaB_bwMap {A : ℝ} (hA : 0 < A) {w : ℂ} (hw : 0 < w.re) :
    zetaB A (bwMap A w) = (Real.sqrt A : ℂ) * w / csqrt (1 + (A : ℂ) + w ^ 2) := by
  obtain ⟨hsh, hch⟩ := sinh_cosh_bwMap hA hw
  set p := csqrt (1 + w ^ 2)
  set q := csqrt (1 + (A : ℂ) + w ^ 2)
  have hp_slit : (1 : ℂ) + w ^ 2 ∈ Complex.slitPlane := by
    simpa using add_sq_mem_slitPlane (c := 1) zero_le_one hw
  have hq_slit : 1 + (A : ℂ) + w ^ 2 ∈ Complex.slitPlane := by
    have := add_sq_mem_slitPlane (c := 1 + A) (by linarith) hw
    push_cast at this; exact this
  have hp_ne : p ≠ 0 := csqrt_ne_zero_of_slitPlane hp_slit
  have hq_ne : q ≠ 0 := csqrt_ne_zero_of_slitPlane hq_slit
  have hsq_eq : (A : ℂ) - Complex.sinh (π * bwMap A w) ^ 2 = ((Real.sqrt A : ℂ) * w / p) ^ 2 := by
    rw [hsh]
    have hp2 : p ^ 2 = 1 + w ^ 2 := csqrt_sq _
    have hsA2 : ((Real.sqrt A : ℝ) : ℂ) ^ 2 = (A : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hA.le]
    rw [div_pow, div_pow, mul_pow, hsA2]
    field_simp [hp_ne]
    rw [hp2]; ring
  have hu_re : 0 < ((Real.sqrt A : ℂ) * w / p).re := by
    have h1 : (Real.sqrt A : ℂ) * w / p = ((Real.sqrt A : ℝ) : ℂ) * (w / p) := by ring
    rw [h1, Complex.re_ofReal_mul]
    have := re_div_csqrt_add_sq_pos (c := 1) zero_le_one hw
    simpa [p] using mul_pos (Real.sqrt_pos.mpr hA) this
  have hcsqrt : csqrt ((A : ℂ) - Complex.sinh (π * bwMap A w) ^ 2) = (Real.sqrt A : ℂ) * w / p := by
    rw [hsq_eq, csqrt_sq_of_re_pos hu_re]
  unfold zetaB
  rw [hcsqrt, hch]
  field_simp [hp_ne, hq_ne]

lemma bwMap_differentiableOn {A : ℝ} (hA : 0 < A) :
    DifferentiableOn ℂ (bwMap A) {w : ℂ | 0 < w.re} := by
  intro w hw
  have hp_slit : (1 : ℂ) + w ^ 2 ∈ Complex.slitPlane := by
    simpa using add_sq_mem_slitPlane (c := 1) zero_le_one hw
  have hq_slit : 1 + (A : ℂ) + w ^ 2 ∈ Complex.slitPlane := by
    have := add_sq_mem_slitPlane (c := 1 + A) (by linarith) hw
    push_cast at this; exact this
  have hp_d : DifferentiableAt ℂ (fun z : ℂ => csqrt (1 + z ^ 2)) w :=
    csqrt_differentiableAt (by fun_prop) hp_slit
  have hq_d : DifferentiableAt ℂ (fun z : ℂ => csqrt (1 + (A : ℂ) + z ^ 2)) w :=
    csqrt_differentiableAt (by fun_prop) hq_slit
  have hp_ne : csqrt (1 + w ^ 2) ≠ 0 := csqrt_ne_zero_of_slitPlane hp_slit
  have hR_d : DifferentiableAt ℂ
      (fun z : ℂ => (csqrt (1 + (A : ℂ) + z ^ 2) + (Real.sqrt A : ℂ)) / csqrt (1 + z ^ 2)) w :=
    (hq_d.add (differentiableAt_const _)).div hp_d hp_ne
  have hR_slit : (csqrt (1 + (A : ℂ) + w ^ 2) + (Real.sqrt A : ℂ)) / csqrt (1 + w ^ 2) ∈
      Complex.slitPlane := Or.inl (bwMap_ratio_re_pos hA hw)
  exact ((hR_d.clog hR_slit).div_const (π : ℂ)).differentiableWithinAt

lemma hasDerivAt_zetaB {bt : ℝ} (hbt : 0 < bt) {b : ℂ} (hb : b ∈ slitStrip bt) :
    HasDerivAt (zetaB (aOfBt bt))
      (-(π : ℂ) * (1 + (aOfBt bt : ℂ)) * Complex.sinh (π * b) /
        (Complex.cosh (π * b) ^ 2 * csqrt ((aOfBt bt : ℂ) - Complex.sinh (π * b) ^ 2))) b := by
  set A := aOfBt bt
  have hslit : (A : ℂ) - Complex.sinh (π * b) ^ 2 ∈ Complex.slitPlane :=
    sub_sinh_sq_mem_slitPlane hbt hb
  have hc_ne : Complex.cosh (π * b) ≠ 0 := cosh_ne_zero hb.1
  have hcs_ne : csqrt ((A : ℂ) - Complex.sinh (π * b) ^ 2) ≠ 0 :=
    csqrt_ne_zero_of_slitPlane hslit
  have harg : HasDerivAt (fun z : ℂ => (π : ℂ) * z) (π : ℂ) b := by
    simpa using (hasDerivAt_id b).const_mul (π : ℂ)
  have hsh : HasDerivAt (fun z : ℂ => Complex.sinh (π * z)) (Complex.cosh (π * b) * π) b := harg.csinh
  have hch : HasDerivAt (fun z : ℂ => Complex.cosh (π * z)) (Complex.sinh (π * b) * π) b := harg.ccosh
  have hsub : HasDerivAt (fun z : ℂ => (A : ℂ) - Complex.sinh (π * z) ^ 2)
      (-(2 * Complex.sinh (π * b) * (Complex.cosh (π * b) * π))) b := by
    have h1 := ((hsh.pow 2).const_sub (A : ℂ))
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hcs_deriv : HasDerivAt (fun z : ℂ => csqrt ((A : ℂ) - Complex.sinh (π * z) ^ 2))
      (-(Complex.sinh (π * b) * Complex.cosh (π * b) * π) /
        csqrt ((A : ℂ) - Complex.sinh (π * b) ^ 2)) b := by
    have hpow : HasDerivAt (fun z : ℂ => csqrt ((A : ℂ) - Complex.sinh (π * z) ^ 2))
        ((1 / 2 : ℂ) * ((A : ℂ) - Complex.sinh (π * b) ^ 2) ^ ((1 / 2 : ℂ) - 1) *
          (-(2 * Complex.sinh (π * b) * (Complex.cosh (π * b) * π)))) b := by
      simpa [csqrt] using hsub.cpow_const (c := (1 / 2 : ℂ)) hslit
    refine hpow.congr_deriv ?_
    have hexp : ((A : ℂ) - Complex.sinh (π * b) ^ 2) ^ ((1 / 2 : ℂ) - 1) =
        (csqrt ((A : ℂ) - Complex.sinh (π * b) ^ 2))⁻¹ := by
      unfold csqrt
      rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring, Complex.cpow_neg]
    rw [hexp]
    field_simp [hcs_ne]
  have hdiv := hcs_deriv.div hch hc_ne
  refine hdiv.congr_deriv ?_
  have hcsq : csqrt ((A : ℂ) - Complex.sinh (π * b) ^ 2) ^ 2 = (A : ℂ) - Complex.sinh (π * b) ^ 2 :=
    csqrt_sq _
  have hchsq := cosh_sq_eq (π * b)
  field_simp [hc_ne, hcs_ne]
  rw [hcsq, hchsq]
  ring

lemma deriv_zetaB_bwMap {bt : ℝ} (hbt : 0 < bt) {w : ℂ} (hw : 0 < w.re) :
    deriv (zetaB (aOfBt bt)) (bwMap (aOfBt bt) w) =
      -(π : ℂ) * (1 + zetaB (aOfBt bt) (bwMap (aOfBt bt) w) ^ 2) / w := by
  set A := aOfBt bt
  have hA : 0 < A := aOfBt_pos hbt
  have hb_half := bwMap_mem_halfSlitStrip hbt hw
  have hb_slit := halfSlitStrip_subset_slitStrip hb_half
  rw [(hasDerivAt_zetaB hbt hb_slit).deriv]
  obtain ⟨hsh, hch⟩ := sinh_cosh_bwMap hA hw
  have hζ := zetaB_bwMap hA hw
  set p := csqrt (1 + w ^ 2)
  set q := csqrt (1 + (A : ℂ) + w ^ 2)
  have hp_slit : (1 : ℂ) + w ^ 2 ∈ Complex.slitPlane := by
    simpa using add_sq_mem_slitPlane (c := 1) zero_le_one hw
  have hq_slit : 1 + (A : ℂ) + w ^ 2 ∈ Complex.slitPlane := by
    have := add_sq_mem_slitPlane (c := 1 + A) (by linarith) hw
    push_cast at this; exact this
  have hp_ne : p ≠ 0 := csqrt_ne_zero_of_slitPlane hp_slit
  have hq_ne : q ≠ 0 := csqrt_ne_zero_of_slitPlane hq_slit
  have hw_ne : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  have hsA_ne : ((Real.sqrt A : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA).ne'
  have hcsqrt : csqrt ((A : ℂ) - Complex.sinh (π * bwMap A w) ^ 2) = (Real.sqrt A : ℂ) * w / p := by
    have h1 := zetaB_bwMap hA hw
    unfold zetaB at h1
    rw [hch] at h1
    have hch_ne : q / p ≠ 0 := div_ne_zero hq_ne hp_ne
    have h2 : csqrt ((A : ℂ) - Complex.sinh (π * bwMap A w) ^ 2) =
        ((Real.sqrt A : ℂ) * w / q) * (q / p) := by
      rw [← h1]; field_simp [hch_ne]
    rw [h2]; field_simp [hp_ne, hq_ne]
  rw [hcsqrt, hsh, hch, hζ]
  have hp2 : p ^ 2 = 1 + w ^ 2 := csqrt_sq _
  have hq2 : q ^ 2 = 1 + (A : ℂ) + w ^ 2 := csqrt_sq _
  have hsA2 : ((Real.sqrt A : ℝ) : ℂ) ^ 2 = (A : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hA.le]
  field_simp [hp_ne, hq_ne, hw_ne, hsA_ne]
  rw [hp2, hq2, hsA2]
  ring

lemma deriv_uOrigB_eq_chain {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    {b : ℂ} (hb : b ∈ slitStrip bt) :
    deriv (uOrigB bt Δ) b =
      deriv (uOrigHolo bt Δ) (zetaB (aOfBt bt) b) * deriv (zetaB (aOfBt bt)) b := by
  have hζ_re : 0 < (zetaB (aOfBt bt) b).re := zetaB_re_pos hbt hb
  have hd1 : HasDerivAt (uOrigHolo bt Δ) (deriv (uOrigHolo bt Δ) (zetaB (aOfBt bt) b)) (zetaB (aOfBt bt) b) :=
    ((uOrigHolo_differentiableOn hΔ).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hζ_re)).hasDerivAt
  have hd2 : HasDerivAt (zetaB (aOfBt bt)) (deriv (zetaB (aOfBt bt)) b) b :=
    (hasDerivAt_zetaB hbt hb).congr_deriv (hasDerivAt_zetaB hbt hb).deriv.symm
  exact (hd1.comp b hd2).deriv

lemma bwMap_pos_real_surj {bt x : ℝ} (hbt : 0 < bt) (hx0 : 0 < x) (hx1 : x < bt) :
    ∃ w : ℝ, 0 < w ∧ bwMap (aOfBt bt) (w : ℂ) = (x : ℂ) := by
  set A := aOfBt bt
  have hA : 0 < A := aOfBt_pos hbt
  have hS_pos : 0 < Real.sinh (π * x) := Real.sinh_pos_iff.mpr (by positivity)
  have hS_lt : Real.sinh (π * x) < Real.sinh (π * bt) :=
    Real.sinh_strictMono (mul_lt_mul_of_pos_left hx1 Real.pi_pos)
  have hS2_lt : Real.sinh (π * x) ^ 2 < A := by
    dsimp [A]; unfold aOfBt; nlinarith
  set w : ℝ := Real.sqrt (A / Real.sinh (π * x) ^ 2 - 1)
  have hw2 : w ^ 2 = A / Real.sinh (π * x) ^ 2 - 1 := by
    refine Real.sq_sqrt ?_
    have : 1 < A / Real.sinh (π * x) ^ 2 := by rw [one_lt_div (sq_pos_of_pos hS_pos)]; exact hS2_lt
    linarith
  have hw_pos : 0 < w := by
    refine Real.sqrt_pos.mpr ?_
    have : 1 < A / Real.sinh (π * x) ^ 2 := by rw [one_lt_div (sq_pos_of_pos hS_pos)]; exact hS2_lt
    linarith
  refine ⟨w, hw_pos, ?_⟩
  have h1w2 : 1 + w ^ 2 = A / Real.sinh (π * x) ^ 2 := by linarith
  have h1Aw2 : 1 + A + w ^ 2 = A * Real.cosh (π * x) ^ 2 / Real.sinh (π * x) ^ 2 := by
    have h1 : 1 + A + w ^ 2 = A + (1 + w ^ 2) := by ring
    rw [h1, h1w2, Real.cosh_sq]
    field_simp [hS_pos.ne']
  have hp : csqrt (1 + (w : ℂ) ^ 2) = ((Real.sqrt A / Real.sinh (π * x) : ℝ) : ℂ) := by
    have h1 : (1 : ℂ) + (w : ℂ) ^ 2 = ((1 + w ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, csqrt_ofReal (by positivity), h1w2, Real.sqrt_div hA.le, Real.sqrt_sq hS_pos.le]
  have hq : csqrt (1 + (A : ℂ) + (w : ℂ) ^ 2) =
      ((Real.sqrt A * Real.cosh (π * x) / Real.sinh (π * x) : ℝ) : ℂ) := by
    have h1 : (1 : ℂ) + (A : ℂ) + (w : ℂ) ^ 2 = ((1 + A + w ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, csqrt_ofReal (by positivity), h1Aw2, Real.sqrt_div (by positivity),
      Real.sqrt_mul hA.le, Real.sqrt_sq (Real.cosh_pos _).le, Real.sqrt_sq hS_pos.le]
  unfold bwMap
  rw [hp, hq]
  have hratio : (((Real.sqrt A * Real.cosh (π * x) / Real.sinh (π * x) : ℝ) : ℂ) + (Real.sqrt A : ℂ)) /
      ((Real.sqrt A / Real.sinh (π * x) : ℝ) : ℂ) = ((Real.exp (π * x) : ℝ) : ℂ) := by
    have hreal : (Real.sqrt A * Real.cosh (π * x) / Real.sinh (π * x) + Real.sqrt A) /
        (Real.sqrt A / Real.sinh (π * x)) = Real.exp (π * x) := by
      have hsA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
      have hexp_eq : Real.cosh (π * x) + Real.sinh (π * x) = Real.exp (π * x) := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      field_simp [hsA_ne, hS_pos.ne']
      exact hexp_eq
    exact_mod_cast hreal
  rw [hratio, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast; field_simp [hpiC]

lemma spinHW_differentiableOn {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    DifferentiableOn ℂ (spinHW bt Δ) (halfSlitStrip bt) := by
  have isOpen_slit : IsOpen (slitStrip bt) := by
    have hstrip : IsOpen {b : ℂ | |b.im| < 1 / 2} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hslit : IsClosed {b : ℂ | b.im = 0 ∧ bt ≤ |b.re|} :=
      (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_re))
    exact hstrip.inter hslit.isOpen_compl
  have hd_u : DifferentiableOn ℂ (deriv (uOrigB bt Δ)) (halfSlitStrip bt) :=
    ((uOrigB_differentiableOn hbt hΔ).deriv isOpen_slit).mono halfSlitStrip_subset_slitStrip
  intro b hb
  have hslit : b ^ 2 + (Δ : ℂ) ∈ Complex.slitPlane := by
    simpa [add_comm] using add_sq_mem_slitPlane hΔ hb.1
  have hcs_d : DifferentiableAt ℂ (fun z : ℂ => csqrt (z ^ 2 + (Δ : ℂ))) b :=
    csqrt_differentiableAt (by fun_prop) hslit
  have hcs_ne : csqrt (b ^ 2 + (Δ : ℂ)) ≠ 0 := csqrt_ne_zero_of_slitPlane hslit
  have h2 : DifferentiableAt ℂ (fun z : ℂ => ((π / 3 : ℝ) : ℂ) * (1 + z / csqrt (z ^ 2 + (Δ : ℂ)))) b :=
    ((differentiableAt_const _).add (differentiableAt_id.div hcs_d hcs_ne)).const_mul _
  exact (hd_u b hb).add h2.differentiableWithinAt

/-! ### Section 2: `slitPsi`, integration by parts, and derivative bounds/limits for `uOrigHolo` -/

/-- Smooth factor `ψ(v)` such that `d/dv (spinL Δ (slitX (aOfBt bt) v)) = v * slitPsi bt Δ v`
on `(-1, 1)`. -/
noncomputable def slitPsi (bt Δ v : ℝ) : ℝ :=
  (1 / 3) * (1 + slitX (aOfBt bt) v / Real.sqrt (slitX (aOfBt bt) v ^ 2 + Δ)) *
    Real.sqrt (1 + aOfBt bt) / ((1 - v ^ 2) * Real.sqrt (aOfBt bt + v ^ 2))

lemma slitPsi_neg (bt Δ v : ℝ) : slitPsi bt Δ (-v) = slitPsi bt Δ v := by
  unfold slitPsi; rw [slitX_neg_v, neg_sq]

lemma slitX_ge_bt {bt v : ℝ} (hbt : 0 < bt) (hv : |v| < 1) : bt ≤ slitX (aOfBt bt) v := by
  have hv2 : v ^ 2 < 1 := by rw [← sq_abs v]; nlinarith [abs_nonneg v]
  have h0 : slitX (aOfBt bt) 0 = bt := slitX_zero_eq hbt.le
  conv_lhs => rw [← h0]
  unfold slitX
  refine div_le_div_of_nonneg_right (Real.arsinh_le_arsinh.mpr (Real.sqrt_le_sqrt ?_)) Real.pi_pos.le
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero, div_one]
  rw [le_div_iff₀ (by linarith)]
  nlinarith [aOfBt_nonneg bt, sq_nonneg v]

private lemma hasDerivAt_slitX_Ioo {bt v : ℝ} (hbt : 0 < bt) (hv : |v| < 1) :
    HasDerivAt (slitX (aOfBt bt))
      (v * Real.sqrt (1 + aOfBt bt) / (π * (1 - v ^ 2) * Real.sqrt (aOfBt bt + v ^ 2))) v := by
  set A := aOfBt bt
  have hA : 0 < A := aOfBt_pos hbt
  have hv2 : v ^ 2 < 1 := by rw [← sq_abs v]; nlinarith [abs_nonneg v]
  have h1v : 0 < 1 - v ^ 2 := by linarith
  have hAv : 0 < A + v ^ 2 := by positivity
  have hq_pos : 0 < (A + v ^ 2) / (1 - v ^ 2) := div_pos hAv h1v
  have hnum : HasDerivAt (fun t : ℝ => A + t ^ 2) (2 * v) v := by
    have h1 := (hasDerivAt_pow 2 v).const_add A
    refine h1.congr_deriv ?_; simp
  have hden : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * v)) v := by
    have h1 := (hasDerivAt_pow 2 v).const_sub (1 : ℝ)
    refine h1.congr_deriv ?_; simp
  have hq : HasDerivAt (fun t : ℝ => (A + t ^ 2) / (1 - t ^ 2))
      (2 * v * (1 + A) / (1 - v ^ 2) ^ 2) v := by
    refine (hnum.div hden h1v.ne').congr_deriv ?_
    field_simp [h1v.ne']; ring
  have hsr : HasDerivAt (fun t : ℝ => Real.sqrt ((A + t ^ 2) / (1 - t ^ 2)))
      (v * (1 + A) / ((1 - v ^ 2) ^ 2 * Real.sqrt ((A + v ^ 2) / (1 - v ^ 2)))) v := by
    refine (hq.sqrt hq_pos.ne').congr_deriv ?_
    field_simp [h1v.ne', (Real.sqrt_pos.mpr hq_pos).ne']
  have hars := ((Real.hasDerivAt_arsinh _).comp v hsr).div_const π
  refine hars.congr_deriv ?_
  have h1plus : 1 + Real.sqrt ((A + v ^ 2) / (1 - v ^ 2)) ^ 2 = (1 + A) / (1 - v ^ 2) := by
    rw [Real.sq_sqrt hq_pos.le]; field_simp [h1v.ne']; ring
  rw [h1plus, Real.sqrt_div (by positivity), Real.sqrt_div hAv.le]
  have hs1v : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr h1v
  have hsAv : 0 < Real.sqrt (A + v ^ 2) := Real.sqrt_pos.mpr hAv
  have hs1A : 0 < Real.sqrt (1 + A) := Real.sqrt_pos.mpr (by linarith)
  have hsq1v : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt h1v.le
  have hsq1A : Real.sqrt (1 + A) ^ 2 = 1 + A := Real.sq_sqrt (by linarith)
  field_simp [Real.pi_pos.ne', h1v.ne', hs1v.ne', hsAv.ne', hs1A.ne']
  rw [hsq1v, hsq1A]

lemma hasDerivAt_spinL_slitX {bt Δ v : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (hv : |v| < 1) :
    HasDerivAt (fun t : ℝ => spinL Δ (slitX (aOfBt bt) t)) (v * slitPsi bt Δ v) v := by
  have hx_pos : 0 < slitX (aOfBt bt) v := lt_of_lt_of_le hbt (slitX_ge_bt hbt hv)
  have hd1 := hasDerivAt_spinL_pos hx_pos hΔ
  have hd2 := hasDerivAt_slitX_Ioo hbt hv
  refine (hd1.comp v hd2).congr_deriv ?_
  unfold slitPsi
  field_simp [Real.pi_pos.ne']
  ring

private lemma lipschitz_Icc_of_hasDerivAt_le {f : ℝ → ℝ} {a b M : ℝ}
    (_hM : 0 ≤ M) (hd : ∀ x ∈ Icc a b, ∃ d, HasDerivAt f d x ∧ |d| ≤ M) :
    ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ M * |u - v| := by
  have hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → |f y - f x| ≤ M * (y - x) := by
    intro x hx y hy hxy
    have hcont : ContinuousOn f (Icc x y) := fun z hz =>
      let ⟨_, hdz, _⟩ := hd z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
      hdz.continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Ioo x y, HasDerivAt f (deriv f z) z := fun z hz => by
      obtain ⟨d, hdz, _⟩ := hd z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
      rw [hdz.deriv]; exact hdz
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxy hcont hdiff
    obtain ⟨d, hdc, hbd⟩ := hd c ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
    rw [hdc.deriv] at hslope
    have hsub : f y - f x = d * (y - x) := by
      have hne : y - x ≠ 0 := by linarith
      field_simp [hne] at hslope
      linarith
    rw [hsub, abs_mul, abs_of_pos (by linarith : 0 < y - x)]
    exact mul_le_mul_of_nonneg_right hbd (by linarith)
  intro u hu v hv
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · rw [abs_sub_comm (f u), abs_sub_comm u, abs_of_pos (by linarith : 0 < v - u)]
    exact hle u hu v hv hlt
  · simp
  · rw [abs_of_pos (by linarith : 0 < u - v)]
    exact hle v hv u hu hgt

lemma slitPsi_lipschitzOn {bt Δ r : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ u ∈ Icc (-r) r, ∀ v ∈ Icc (-r) r,
      |slitPsi bt Δ u - slitPsi bt Δ v| ≤ L * |u - v| := by
  set A := aOfBt bt
  have hA : 0 < A := aOfBt_pos hbt
  let f1 : ℝ → ℝ := fun v => slitX A v / Real.sqrt (slitX A v ^ 2 + Δ)
  let f2 : ℝ → ℝ := fun v => ((1 - v ^ 2) * Real.sqrt (A + v ^ 2))⁻¹
  have hf1_lip : ∃ L1 : ℝ, 0 ≤ L1 ∧ ∀ u ∈ Icc (-r) r, ∀ v ∈ Icc (-r) r, |f1 u - f1 v| ≤ L1 * |u - v| := by
    have h1r : 0 < 1 - r ^ 2 := by nlinarith
    have hC1 : ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ v ∈ Icc (-r) r,
        ∃ d, HasDerivAt f1 d v ∧ |d| ≤ M1 := by
      set M1 : ℝ := Real.sqrt (1 + A) / (π * (1 - r ^ 2) * Real.sqrt A) * (2 / bt)
      refine ⟨M1, by dsimp [M1]; positivity, fun v hv => ?_⟩
      have habs : |v| < 1 := by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2]
      have hx_ge : bt ≤ slitX A v := slitX_ge_bt hbt habs
      have hx_pos : 0 < slitX A v := lt_of_lt_of_le hbt hx_ge
      have hsq_pos : 0 < slitX A v ^ 2 + Δ := by positivity
      have hsr_pos : 0 < Real.sqrt (slitX A v ^ 2 + Δ) := Real.sqrt_pos.mpr hsq_pos
      have hxd := hasDerivAt_slitX_Ioo hbt habs
      have hsr_d : HasDerivAt (fun t => Real.sqrt (slitX A t ^ 2 + Δ))
          (slitX A v * (v * Real.sqrt (1 + A) / (π * (1 - v ^ 2) * Real.sqrt (A + v ^ 2))) /
            Real.sqrt (slitX A v ^ 2 + Δ)) v := by
        have h1 := ((hxd.pow 2).add_const Δ).sqrt hsq_pos.ne'
        refine h1.congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]; dsimp [A]; ring
      have hq := hxd.div hsr_d hsr_pos.ne'
      refine ⟨_, hq, ?_⟩
      have hsimp : (v * Real.sqrt (1 + A) / (π * (1 - v ^ 2) * Real.sqrt (A + v ^ 2)) *
          Real.sqrt (slitX A v ^ 2 + Δ) -
          slitX A v * (slitX A v * (v * Real.sqrt (1 + A) / (π * (1 - v ^ 2) * Real.sqrt (A + v ^ 2))) /
            Real.sqrt (slitX A v ^ 2 + Δ))) / Real.sqrt (slitX A v ^ 2 + Δ) ^ 2 =
          (v * Real.sqrt (1 + A) / (π * (1 - v ^ 2) * Real.sqrt (A + v ^ 2))) *
            (Δ / (Real.sqrt (slitX A v ^ 2 + Δ) ^ 3)) := by
        have hsq : Real.sqrt (slitX A v ^ 2 + Δ) ^ 2 = slitX A v ^ 2 + Δ := Real.sq_sqrt hsq_pos.le
        field_simp [hsr_pos.ne']
        rw [hsq]; ring
      rw [hsimp, abs_mul]
      have h1v_ge : 1 - r ^ 2 ≤ 1 - v ^ 2 := by
        have : v ^ 2 ≤ r ^ 2 := by rw [← sq_abs v]; nlinarith [abs_le.mpr hv, abs_nonneg v]
        linarith
      have h1v_pos : 0 < 1 - v ^ 2 := lt_of_lt_of_le h1r h1v_ge
      have hAv_ge : Real.sqrt A ≤ Real.sqrt (A + v ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hb1 : |v * Real.sqrt (1 + A) / (π * (1 - v ^ 2) * Real.sqrt (A + v ^ 2))| ≤
          Real.sqrt (1 + A) / (π * (1 - r ^ 2) * Real.sqrt A) := by
        have hden_pos : 0 < π * (1 - v ^ 2) * Real.sqrt (A + v ^ 2) := by
          have := Real.sqrt_pos.mpr (by positivity : 0 < A + v ^ 2); positivity
        rw [abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by linarith)), abs_of_pos hden_pos]
        have hv_le : |v| ≤ 1 := habs.le
        calc |v| * Real.sqrt (1 + A) / (π * (1 - v ^ 2) * Real.sqrt (A + v ^ 2))
            ≤ 1 * Real.sqrt (1 + A) / (π * (1 - r ^ 2) * Real.sqrt A) := by
              refine div_le_div₀ (by positivity) (by nlinarith [Real.sqrt_nonneg (1 + A)])
                (by positivity) ?_
              have h1 := mul_le_mul_of_nonneg_left h1v_ge Real.pi_pos.le
              exact mul_le_mul h1 hAv_ge (Real.sqrt_nonneg _) (by positivity)
          _ = Real.sqrt (1 + A) / (π * (1 - r ^ 2) * Real.sqrt A) := by ring
      have hb2 : |Δ / Real.sqrt (slitX A v ^ 2 + Δ) ^ 3| ≤ 2 / bt := by
        rw [abs_of_nonneg (by positivity)]
        have hsq : Real.sqrt (slitX A v ^ 2 + Δ) ^ 2 = slitX A v ^ 2 + Δ := Real.sq_sqrt hsq_pos.le
        have hsr_ge : bt ≤ Real.sqrt (slitX A v ^ 2 + Δ) := by
          exact hx_ge.trans (Real.le_sqrt_of_sq_le (by linarith))
        calc Δ / Real.sqrt (slitX A v ^ 2 + Δ) ^ 3
            = (Δ / (slitX A v ^ 2 + Δ)) / Real.sqrt (slitX A v ^ 2 + Δ) := by
              rw [pow_succ, hsq]; field_simp [hsr_pos.ne', hsq_pos.ne']
          _ ≤ 1 / bt := by
              refine div_le_div₀ zero_le_one ((div_le_one hsq_pos).mpr (by nlinarith)) hbt hsr_ge
          _ ≤ 2 / bt := by gcongr; norm_num
      exact mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
    obtain ⟨M1, hM1, hd1⟩ := hC1
    exact ⟨M1, hM1, lipschitz_Icc_of_hasDerivAt_le hM1 hd1⟩
  have hf2_lip : ∃ L2 : ℝ, 0 ≤ L2 ∧ ∀ u ∈ Icc (-r) r, ∀ v ∈ Icc (-r) r, |f2 u - f2 v| ≤ L2 * |u - v| := by
    have h1r : 0 < 1 - r ^ 2 := by nlinarith
    set M2 : ℝ := (2 * Real.sqrt (A + 1) + 1 / Real.sqrt A) / ((1 - r ^ 2) ^ 2 * A)
    have hC2 : ∀ v ∈ Icc (-r) r, ∃ d, HasDerivAt f2 d v ∧ |d| ≤ M2 := by
      intro v hv
      have habs : |v| < 1 := by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2]
      have h1v_ge : 1 - r ^ 2 ≤ 1 - v ^ 2 := by
        have : v ^ 2 ≤ r ^ 2 := by rw [← sq_abs v]; nlinarith [abs_le.mpr hv, abs_nonneg v]
        linarith
      have h1v : 0 < 1 - v ^ 2 := lt_of_lt_of_le h1r h1v_ge
      have hAv : 0 < A + v ^ 2 := by positivity
      have hsAv : 0 < Real.sqrt (A + v ^ 2) := Real.sqrt_pos.mpr hAv
      have hden_ne : (1 - v ^ 2) * Real.sqrt (A + v ^ 2) ≠ 0 := mul_ne_zero h1v.ne' hsAv.ne'
      have hd1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * v)) v := by
        simpa using (hasDerivAt_pow 2 v).const_sub (1 : ℝ)
      have hd2 : HasDerivAt (fun t : ℝ => Real.sqrt (A + t ^ 2)) (v / Real.sqrt (A + v ^ 2)) v := by
        have h1 := ((hasDerivAt_pow 2 v).const_add A).sqrt hAv.ne'
        refine h1.congr_deriv ?_; simp; ring
      have hprod := hd1.mul hd2
      have hinv := hprod.inv hden_ne
      refine ⟨_, hinv, ?_⟩
      dsimp only [Pi.mul_apply]
      rw [neg_div, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos (mul_pos h1v hsAv))]
      have hnum_le : |-(2 * v) * Real.sqrt (A + v ^ 2) + (1 - v ^ 2) * (v / Real.sqrt (A + v ^ 2))| ≤
          2 * Real.sqrt (A + 1) + 1 / Real.sqrt A := by
        have hv1 : |v| ≤ 1 := habs.le
        have hsq1 : Real.sqrt (A + v ^ 2) ≤ Real.sqrt (A + 1) :=
          Real.sqrt_le_sqrt (by rw [← sq_abs v]; nlinarith [abs_nonneg v])
        have hsq2 : Real.sqrt A ≤ Real.sqrt (A + v ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        calc |-(2 * v) * Real.sqrt (A + v ^ 2) + (1 - v ^ 2) * (v / Real.sqrt (A + v ^ 2))|
            ≤ |-(2 * v) * Real.sqrt (A + v ^ 2)| + |(1 - v ^ 2) * (v / Real.sqrt (A + v ^ 2))| :=
              abs_add_le _ _
          _ = 2 * |v| * Real.sqrt (A + v ^ 2) + (1 - v ^ 2) * (|v| / Real.sqrt (A + v ^ 2)) := by
              rw [abs_mul, abs_neg, abs_mul, abs_of_pos two_pos, abs_of_pos hsAv,
                abs_mul, abs_of_pos h1v, abs_div, abs_of_pos hsAv]
          _ ≤ 2 * 1 * Real.sqrt (A + 1) + 1 * (1 / Real.sqrt A) := by
              have h1 : 2 * |v| * Real.sqrt (A + v ^ 2) ≤ 2 * 1 * Real.sqrt (A + 1) := by
                have := mul_le_mul hv1 hsq1 (Real.sqrt_nonneg _) zero_le_one
                nlinarith
              have h2 : (1 - v ^ 2) * (|v| / Real.sqrt (A + v ^ 2)) ≤ 1 * (1 / Real.sqrt A) := by
                refine mul_le_mul (by nlinarith) ?_ (by positivity) zero_le_one
                exact div_le_div₀ zero_le_one hv1 (Real.sqrt_pos.mpr hA) hsq2
              linarith
          _ = 2 * Real.sqrt (A + 1) + 1 / Real.sqrt A := by ring
      have hden_ge : (1 - r ^ 2) ^ 2 * A ≤ ((1 - v ^ 2) * Real.sqrt (A + v ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hAv.le]
        exact mul_le_mul (pow_le_pow_left₀ h1r.le h1v_ge 2) (by nlinarith) hA.le (by positivity)
      exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    have hM2_nn : 0 ≤ M2 := by dsimp [M2]; positivity
    exact ⟨M2, hM2_nn, lipschitz_Icc_of_hasDerivAt_le hM2_nn hC2⟩
  obtain ⟨L1, hL1, hlip1⟩ := hf1_lip
  obtain ⟨L2, hL2, hlip2⟩ := hf2_lip
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  set B2 : ℝ := ((1 - r ^ 2) * Real.sqrt A)⁻¹
  set c0 : ℝ := (1 / 3) * Real.sqrt (1 + A)
  set L : ℝ := c0 * (B2 * L1 + 2 * L2) + 1
  refine ⟨L, by positivity, fun u hu v hv => ?_⟩
  have hpsi_eq : ∀ t, slitPsi bt Δ t = c0 * (1 + f1 t) * f2 t := fun t => by
    unfold slitPsi; dsimp [c0, f1, f2]; ring
  have hf1_bd : ∀ t ∈ Icc (-r) r, |1 + f1 t| ≤ 2 := fun t ht => by
    have habs : |t| < 1 := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hx_nn : 0 ≤ slitX A t := slitX_nonneg_of_mem
    have hsq_pos : 0 < slitX A t ^ 2 + Δ := by
      have hx_pos : 0 < slitX A t := lt_of_lt_of_le hbt (slitX_ge_bt hbt habs)
      positivity
    have hle1 : f1 t ≤ 1 := by
      dsimp [f1]; rw [div_le_one (Real.sqrt_pos.mpr hsq_pos)]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hnn : 0 ≤ f1 t := div_nonneg hx_nn (Real.sqrt_nonneg _)
    rw [abs_of_nonneg (by linarith)]; linarith
  have hf2_bd : ∀ t ∈ Icc (-r) r, |f2 t| ≤ B2 := fun t ht => by
    have h1v_ge : 1 - r ^ 2 ≤ 1 - t ^ 2 := by
      have : t ^ 2 ≤ r ^ 2 := by rw [← sq_abs t]; nlinarith [abs_le.mpr ht, abs_nonneg t]
      linarith
    have h1v : 0 < 1 - t ^ 2 := lt_of_lt_of_le h1r h1v_ge
    have hAv_ge : Real.sqrt A ≤ Real.sqrt (A + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    dsimp [f2, B2]
    rw [abs_of_pos (inv_pos.mpr (mul_pos h1v (Real.sqrt_pos.mpr (by positivity)))),
      inv_le_inv₀ (mul_pos h1v (Real.sqrt_pos.mpr (by positivity))) (mul_pos h1r (Real.sqrt_pos.mpr hA))]
    exact mul_le_mul h1v_ge hAv_ge (Real.sqrt_nonneg _) h1v.le
  rw [hpsi_eq u, hpsi_eq v]
  have hdecomp : c0 * (1 + f1 u) * f2 u - c0 * (1 + f1 v) * f2 v =
      c0 * ((f1 u - f1 v) * f2 u + (1 + f1 v) * (f2 u - f2 v)) := by ring
  rw [hdecomp, abs_mul, abs_of_pos (by dsimp [c0]; positivity)]
  calc c0 * |(f1 u - f1 v) * f2 u + (1 + f1 v) * (f2 u - f2 v)|
      ≤ c0 * (|(f1 u - f1 v) * f2 u| + |(1 + f1 v) * (f2 u - f2 v)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by dsimp [c0]; positivity)
    _ = c0 * (|f1 u - f1 v| * |f2 u| + |1 + f1 v| * |f2 u - f2 v|) := by rw [abs_mul, abs_mul]
    _ ≤ c0 * (L1 * |u - v| * B2 + 2 * (L2 * |u - v|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by dsimp [c0]; positivity)
        have h1 := mul_le_mul (hlip1 u hu v hv) (hf2_bd u hu) (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul (hf1_bd v hv) (hlip2 u hu v hv) (abs_nonneg _) (by norm_num)
        linarith
    _ = c0 * (B2 * L1 + 2 * L2) * |u - v| := by ring
    _ ≤ L * |u - v| := by dsimp [L]; nlinarith [abs_nonneg (u - v)]

lemma continuousOn_slitPsi {bt Δ r : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (slitPsi bt Δ) (Icc (-r) r) := by
  obtain ⟨L, hL, hlip⟩ := slitPsi_lipschitzOn hbt hΔ hr0 hr1
  intro v hv
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / L, div_pos hε hL, fun u hu hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |slitPsi bt Δ u - slitPsi bt Δ v|
      ≤ L * |u - v| := hlip u hu v hv
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Exact antiderivative of `1 / (ζ - i v)` on `[-r, r]` for `Re ζ > 0`. -/
lemma integral_inv_sub_I_mul {ζ : ℂ} (hζ : 0 < ζ.re) (r : ℝ) :
    ∫ v in (-r : ℝ)..r, (1 : ℂ) / (ζ - Complex.I * (v : ℂ)) =
      Complex.I * (Complex.log (ζ - Complex.I * (r : ℂ)) - Complex.log (ζ + Complex.I * (r : ℂ))) := by
  have hderiv : ∀ v ∈ uIcc (-r) r,
      HasDerivAt (fun t : ℝ => Complex.I * Complex.log (ζ - Complex.I * (t : ℂ)))
        ((1 : ℂ) / (ζ - Complex.I * (v : ℂ))) v := by
    intro v _
    have hre : 0 < (ζ - Complex.I * (v : ℂ)).re := by simp [hζ]
    have hslit : ζ - Complex.I * (v : ℂ) ∈ Complex.slitPlane := Or.inl hre
    have hne : ζ - Complex.I * (v : ℂ) ≠ 0 := by intro h; rw [h] at hre; simp at hre
    have harg : HasDerivAt (fun t : ℝ => ζ - Complex.I * (t : ℂ)) (-Complex.I) v := by
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I v := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul Complex.I
      exact h1.const_sub ζ
    have hlog := (Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt v harg
    have hmul := hlog.const_mul Complex.I
    refine hmul.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    field_simp [hne]
    simp [Complex.I_sq]
  have hint : IntervalIntegrable (fun v : ℝ => (1 : ℂ) / (ζ - Complex.I * (v : ℂ))) volume (-r) r := by
    refine ContinuousOn.intervalIntegrable fun v _ => ?_
    have hne : ζ - Complex.I * (v : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h1 : ContinuousAt (fun t : ℝ => (1 : ℂ) / (ζ - Complex.I * (t : ℂ))) v := by
      refine continuousAt_const.div ?_ hne
      fun_prop
    exact h1.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add]
  ring

/-- Integration-by-parts decomposition of `deriv (uOrigHolo bt Δ) ζ` for any cutoff `r ∈ (0, 1)`
and any `ζ` with `Re ζ > 0`. -/
lemma deriv_uOrigHolo_ibp {bt Δ r : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (hr0 : 0 < r) (hr1 : r < 1)
    {ζ : ℂ} (hζ : 0 < ζ.re) :
    deriv (uOrigHolo bt Δ) ζ =
      (2 / (π : ℂ)) * ((spinL Δ (slitX (aOfBt bt) r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2)) -
      (2 / (π : ℂ)) * (∫ v in Ioo r 1,
        ((spinL Δ (slitX (aOfBt bt) v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)) -
      (2 / (π : ℂ)) * ((∫ v in (0 : ℝ)..r, slitPsi bt Δ v : ℝ) : ℂ) +
      (ζ / (π : ℂ)) * (∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))) := by
  set A := aOfBt bt
  set φ : ℝ → ℝ := fun v => spinL Δ (slitX A v)
  have hd_eq := (hasDerivAt_uOrigHolo (bt := bt) hΔ hζ).deriv
  -- Integrability of the full derivative integrand on `Ioo 0 1`
  have hf_int : IntegrableOn (fun v : ℝ =>
      (φ v : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)) (Ioo (0 : ℝ) 1) := by
    have hL_int : IntegrableOn φ (Ioo (0 : ℝ) 1) := spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ
    have hmeas : Measurable (fun v : ℝ =>
        (φ v : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)) := by
      have hm1 : Measurable (fun v : ℝ => (φ v : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_spinL_slitX A Δ)
      have hc2 : Continuous (fun v : ℝ => ((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) := by
        refine continuous_iff_continuousAt.mpr fun v => ?_
        have hne : (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sq_add_real_sq_ne_zero hζ v)
        exact ContinuousAt.div (by fun_prop) (by fun_prop) hne
      exact hm1.mul hc2.measurable
    refine (hL_int.norm.mul_const ((1 + ‖ζ‖ ^ 2) / ζ.re ^ 4)).mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_)
    have hden : ζ.re ^ 4 ≤ ‖(ζ ^ 2 + (v : ℂ) ^ 2) ^ 2‖ := by
      rw [norm_pow]
      have h1 := norm_sq_add_real_sq_ge hζ v
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith [show (ζ.re ^ 2) ^ 2 = ζ.re ^ 4 by ring]
    have hnum : ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ 1 + ‖ζ‖ ^ 2 := by
      calc ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ ‖(v : ℂ) ^ 2‖ + ‖ζ ^ 2‖ := norm_sub_le _ _
        _ = |v| ^ 2 + ‖ζ‖ ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        _ ≤ 1 + ‖ζ‖ ^ 2 := by
            have : |v| ≤ 1 := by rw [abs_of_pos hv.1]; exact hv.2.le
            nlinarith [abs_nonneg v]
    rw [norm_mul, Complex.norm_real, norm_div]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity) hden) (norm_nonneg _)
  -- Split `Ioo 0 1 = Ioc 0 r ∪ Ioo r 1`
  have hsplit : Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) r ∪ Ioo r 1 := by
    ext v; simp only [mem_Ioo, mem_union, mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩; rcases le_or_gt v r with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hdisj : Disjoint (Ioc (0 : ℝ) r) (Ioo r 1) := by
    rw [Set.disjoint_left]; intro v h1 h2; linarith [h1.2, h2.1]
  have hint_union : ∫ v in Ioo (0 : ℝ) 1,
      (φ v : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) =
      (∫ v in (0 : ℝ)..r, (φ v : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)) +
      ∫ v in Ioo r 1, (φ v : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) := by
    have h1 := hf_int.mono_set (show Ioc (0 : ℝ) r ⊆ Ioo 0 1 from fun v hv => ⟨hv.1, hv.2.trans_lt hr1⟩)
    have h2 := hf_int.mono_set (show Ioo r 1 ⊆ Ioo 0 1 from fun v hv => ⟨hr0.trans hv.1, hv.2⟩)
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioo h1 h2,
      intervalIntegral.integral_of_le hr0.le]
  -- IBP on `[0, r]` with `G(v) = φ(v) * (v / (ζ² + v²))`
  let G : ℝ → ℂ := fun v => (φ v : ℂ) * ((v : ℂ) / (ζ ^ 2 + (v : ℂ) ^ 2))
  have hG_deriv : ∀ v ∈ uIcc (0 : ℝ) r,
      HasDerivAt G
        (((v * slitPsi bt Δ v : ℝ) : ℂ) * ((v : ℂ) / (ζ ^ 2 + (v : ℂ) ^ 2)) -
          (φ v : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)) v := by
    intro v hv
    rw [uIcc_of_le hr0.le] at hv
    have habs : |v| < 1 := by rw [abs_of_nonneg hv.1]; exact hv.2.trans_lt hr1
    have hφ_d : HasDerivAt (fun t : ℝ => (φ t : ℂ)) (((v * slitPsi bt Δ v : ℝ) : ℂ)) v :=
      (hasDerivAt_spinL_slitX hbt hΔ habs).ofReal_comp
    have hden_ne : ζ ^ 2 + (v : ℂ) ^ 2 ≠ 0 := sq_add_real_sq_ne_zero hζ v
    have harg_d : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
    have hden_d : HasDerivAt (fun t : ℝ => ζ ^ 2 + (t : ℂ) ^ 2) (2 * (v : ℂ)) v := by
      have h1 := (harg_d.pow 2).const_add (ζ ^ 2)
      refine h1.congr_deriv ?_; simp
    have hq_d : HasDerivAt (fun t : ℝ => (t : ℂ) / (ζ ^ 2 + (t : ℂ) ^ 2))
        ((ζ ^ 2 - (v : ℂ) ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) v := by
      refine (harg_d.div hden_d hden_ne).congr_deriv ?_
      field_simp [hden_ne]; ring
    refine (hφ_d.mul hq_d).congr_deriv ?_
    ring
  have hpsi_cont := continuousOn_slitPsi hbt hΔ hr0 hr1
  have hterm1_int : IntervalIntegrable (fun v : ℝ =>
      ((v * slitPsi bt Δ v : ℝ) : ℂ) * ((v : ℂ) / (ζ ^ 2 + (v : ℂ) ^ 2))) volume 0 r := by
    refine ContinuousOn.intervalIntegrable fun v hv => ?_
    rw [uIcc_of_le hr0.le] at hv
    have hv_Icc : v ∈ Icc (-r) r := ⟨by linarith [hv.1], hv.2⟩
    have hne : ζ ^ 2 + (v : ℂ) ^ 2 ≠ 0 := sq_add_real_sq_ne_zero hζ v
    have hc1 : ContinuousWithinAt (fun t : ℝ => ((t * slitPsi bt Δ t : ℝ) : ℂ)) (Icc 0 r) v := by
      have hmul : ContinuousWithinAt (fun t : ℝ => t * slitPsi bt Δ t) (Icc 0 r) v :=
        continuousWithinAt_id.mul ((hpsi_cont v hv_Icc).mono fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hmul
    have hc2 : ContinuousWithinAt (fun t : ℝ => (t : ℂ) / (ζ ^ 2 + (t : ℂ) ^ 2)) (Icc 0 r) v := by
      have ha : ContinuousAt (fun t : ℝ => (t : ℂ) / (ζ ^ 2 + (t : ℂ) ^ 2)) v :=
        ContinuousAt.div Complex.continuous_ofReal.continuousAt (by fun_prop) hne
      exact ha.continuousWithinAt
    rw [uIcc_of_le hr0.le]
    exact hc1.mul hc2
  have hterm2_int : IntervalIntegrable (fun v : ℝ =>
      (φ v : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le]
    exact hf_int.mono_set (fun v hv => ⟨hv.1, hv.2.trans_lt hr1⟩)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hterm1_int.sub hterm2_int)
  rw [intervalIntegral.integral_sub hterm1_int hterm2_int] at hftc
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_zero] at hftc
  -- Rewrite `∫_0^r (v * ψ(v)) * (v / (ζ² + v²))` using `v² / (ζ² + v²) = 1 - (ζ/2)(1/(ζ - i v) + 1/(ζ + i v))`
  have hpsi_int_0r : IntervalIntegrable (fun v : ℝ => (slitPsi bt Δ v : ℂ)) volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr0.le]
    exact Complex.continuous_ofReal.comp_continuousOn (hpsi_cont.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩)
  have hcauchy_int : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      IntervalIntegrable (fun v : ℝ => (slitPsi bt Δ v : ℂ) / (ζ + (s : ℂ) * Complex.I * (v : ℂ))) volume 0 r := by
    intro s _
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr0.le]
    intro v hv
    have hv_Icc : v ∈ Icc (-r) r := ⟨by linarith [hv.1], hv.2⟩
    have hne : ζ + (s : ℂ) * Complex.I * (v : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hc1 : ContinuousWithinAt (fun t : ℝ => (slitPsi bt Δ t : ℂ)) (Icc 0 r) v :=
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        ((hpsi_cont v hv_Icc).mono fun t ht => ⟨by linarith [ht.1], ht.2⟩)
    have hc2 : ContinuousAt (fun t : ℝ => ζ + (s : ℂ) * Complex.I * (t : ℂ)) v := by fun_prop
    exact hc1.div hc2.continuousWithinAt hne
  have hcm := hcauchy_int (-1) (Or.inr rfl)
  have hcp := hcauchy_int 1 (Or.inl rfl)
  have hcm' : IntervalIntegrable (fun v : ℝ => (slitPsi bt Δ v : ℂ) / (ζ - Complex.I * (v : ℂ))) volume 0 r := by
    refine hcm.congr fun v _ => by simp [sub_eq_add_neg]
  have hcp' : IntervalIntegrable (fun v : ℝ => (slitPsi bt Δ v : ℂ) / (ζ + Complex.I * (v : ℂ))) volume 0 r := by
    refine hcp.congr fun v _ => by simp
  have hsplit_psi : ∫ v in (0 : ℝ)..r,
      ((v * slitPsi bt Δ v : ℝ) : ℂ) * ((v : ℂ) / (ζ ^ 2 + (v : ℂ) ^ 2)) =
      ((∫ v in (0 : ℝ)..r, slitPsi bt Δ v : ℝ) : ℂ) -
        (ζ / 2) * (∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))) := by
    have hpt : ∀ v ∈ uIcc (0 : ℝ) r,
        ((v * slitPsi bt Δ v : ℝ) : ℂ) * ((v : ℂ) / (ζ ^ 2 + (v : ℂ) ^ 2)) =
          (slitPsi bt Δ v : ℂ) -
          (ζ / 2) * ((slitPsi bt Δ v : ℂ) / (ζ - Complex.I * (v : ℂ)) +
            (slitPsi bt Δ v : ℂ) / (ζ + Complex.I * (v : ℂ))) := by
      intro v _
      have hm : ζ - Complex.I * (v : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hp : ζ + Complex.I * (v : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hden : ζ ^ 2 + (v : ℂ) ^ 2 = (ζ - Complex.I * (v : ℂ)) * (ζ + Complex.I * (v : ℂ)) := by
        ring_nf; simp [Complex.I_sq]
      have hm' : ζ - (v : ℂ) * Complex.I ≠ 0 := by rwa [mul_comm]
      have hp' : ζ + (v : ℂ) * Complex.I ≠ 0 := by rwa [mul_comm]
      rw [hden]
      push_cast
      field_simp [hm, hp, hm', hp']
      ring_nf; rw [Complex.I_sq]; ring
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_sub hpsi_int_0r ((hcm'.add hcp').const_mul (ζ / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hcm' hcp']
    have hofR : ∫ v in (0 : ℝ)..r, ((slitPsi bt Δ v : ℝ) : ℂ) = ((∫ v in (0 : ℝ)..r, slitPsi bt Δ v : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hofR]
    congr 2
    -- Fold `∫_0^r ψ/(ζ - i v) + ∫_0^r ψ/(ζ + i v) = ∫_{-r}^r ψ/(ζ - i v)`
    have hneg_side : ∫ v in (0 : ℝ)..r, (slitPsi bt Δ v : ℂ) / (ζ + Complex.I * (v : ℂ)) =
        ∫ v in (-r : ℝ)..0, (slitPsi bt Δ v : ℂ) / (ζ - Complex.I * (v : ℂ)) := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := r)
        (fun u : ℝ => (slitPsi bt Δ u : ℂ) / (ζ - Complex.I * (u : ℂ)))
      simp only [neg_zero] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [slitPsi_neg]
      simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add]
    have hcm_neg : IntervalIntegrable (fun v : ℝ => (slitPsi bt Δ v : ℂ) / (ζ - Complex.I * (v : ℂ)))
        volume (-r) 0 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith : -r ≤ 0)]
      intro v hv
      have hv_Icc : v ∈ Icc (-r) r := ⟨hv.1, by linarith [hv.2]⟩
      have hne : ζ - Complex.I * (v : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hc1 : ContinuousWithinAt (fun t : ℝ => (slitPsi bt Δ t : ℂ)) (Icc (-r) 0) v :=
        Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          ((hpsi_cont v hv_Icc).mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
      have hc2 : ContinuousAt (fun t : ℝ => ζ - Complex.I * (t : ℂ)) v := by fun_prop
      exact hc1.div hc2.continuousWithinAt hne
    rw [hneg_side, add_comm, intervalIntegral.integral_add_adjacent_intervals hcm_neg hcm']
  rw [hd_eq, hint_union]
  have h0r_val : ∫ v in (0 : ℝ)..r, (φ v : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) =
      ((∫ v in (0 : ℝ)..r, slitPsi bt Δ v : ℝ) : ℂ) -
        (ζ / 2) * (∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))) - G r := by
    linear_combination -hftc + hsplit_psi
  rw [h0r_val]
  dsimp [G]
  ring

/-- Same integration-by-parts identity at `ζ = 0` for `szC1 bt Δ`. -/
lemma szC1_eq_ibp {bt Δ r : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (hr0 : 0 < r) (hr1 : r < 1) :
    szC1 bt Δ =
      (2 / π) * spinL Δ (slitX (aOfBt bt) r) / r -
      (2 / π) * (∫ v in Ioo r 1, spinL Δ (slitX (aOfBt bt) v) / v ^ 2) -
      (2 / π) * (∫ v in (0 : ℝ)..r, slitPsi bt Δ v) := by
  set A := aOfBt bt
  set φ : ℝ → ℝ := fun v => spinL Δ (slitX A v)
  have hbase := integral_spinL_slitX_sub_div_sq_eq hbt hΔ
  have hint_all := spinL_slitX_sub_div_sq_integrableOn hbt hΔ
  have hsplit : Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) r ∪ Ioo r 1 := by
    ext v; simp only [mem_Ioo, mem_union, mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩; rcases le_or_gt v r with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hdisj : Disjoint (Ioc (0 : ℝ) r) (Ioo r 1) := by
    rw [Set.disjoint_left]; intro v h1 h2; linarith [h1.2, h2.1]
  have hI1 : IntegrableOn (fun v : ℝ => (φ v - spinL Δ bt) / v ^ 2) (Ioc 0 r) :=
    hint_all.mono_set (fun v hv => ⟨hv.1, hv.2.trans_lt hr1⟩)
  have hI2 : IntegrableOn (fun v : ℝ => (φ v - spinL Δ bt) / v ^ 2) (Ioo r 1) :=
    hint_all.mono_set (fun v hv => ⟨hr0.trans hv.1, hv.2⟩)
  have hsplit_int : ∫ v in Ioo (0 : ℝ) 1, (φ v - spinL Δ bt) / v ^ 2 =
      (∫ v in (0 : ℝ)..r, (φ v - spinL Δ bt) / v ^ 2) +
      ∫ v in Ioo r 1, (φ v - spinL Δ bt) / v ^ 2 := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioo hI1 hI2,
      intervalIntegral.integral_of_le hr0.le]
  -- Evaluate `∫_r^1 (φ(v) - φ(0)) / v²`
  have hφ_r1_int : IntegrableOn (fun v : ℝ => φ v / v ^ 2) (Ioo r 1) := by
    have hL := (spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ).mono_set
      (show Ioo r 1 ⊆ Ioo 0 1 from fun v hv => ⟨hr0.trans hv.1, hv.2⟩)
    refine (hL.div_const (r ^ 2)).mono'
      ((measurable_spinL_slitX A Δ).div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_of_nonneg (div_nonneg spinL_nonneg (sq_nonneg v))]
    exact div_le_div_of_nonneg_left spinL_nonneg (sq_pos_of_pos hr0) (pow_le_pow_left₀ hr0.le hv.1.le 2)
  have hinv2_int : IntegrableOn (fun v : ℝ => spinL Δ bt / v ^ 2) (Ioo r 1) := by
    have h1 : ContinuousOn (fun v : ℝ => spinL Δ bt / v ^ 2) (Icc r 1) := fun v hv => by
      have hv_pos : 0 < v := hr0.trans_le hv.1
      exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hv_pos.ne')).continuousWithinAt
    exact h1.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hinv2_eval : ∫ v in Ioo r 1, spinL Δ bt / v ^ 2 = spinL Δ bt * (1 / r - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr1.le]
    have hd : ∀ v ∈ uIcc r 1, HasDerivAt (fun t : ℝ => -(spinL Δ bt / t)) (spinL Δ bt / v ^ 2) v := by
      intro v hv
      rw [uIcc_of_le hr1.le] at hv
      have hv_pos : 0 < v := hr0.trans_le hv.1
      have h1 := ((hasDerivAt_id v).inv hv_pos.ne').const_mul (spinL Δ bt) |>.neg
      refine h1.congr_deriv ?_; simp only [id_eq]; field_simp [hv_pos.ne']
    have hint : IntervalIntegrable (fun v : ℝ => spinL Δ bt / v ^ 2) volume r 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr1.le]
      rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  have hR_eval : ∫ v in Ioo r 1, (φ v - spinL Δ bt) / v ^ 2 =
      (∫ v in Ioo r 1, φ v / v ^ 2) - spinL Δ bt * (1 / r - 1) := by
    have hsub : (fun v : ℝ => (φ v - spinL Δ bt) / v ^ 2) = fun v => φ v / v ^ 2 - spinL Δ bt / v ^ 2 := by
      ext v; ring
    rw [hsub, integral_sub hφ_r1_int hinv2_int, hinv2_eval]
  -- Evaluate `∫_0^r (φ(v) - φ(0)) / v²` via IBP on `[ε, r]` and `ε ↓ 0`
  have hL_eval : ∫ v in (0 : ℝ)..r, (φ v - spinL Δ bt) / v ^ 2 =
      -(φ r - spinL Δ bt) / r + ∫ v in (0 : ℝ)..r, slitPsi bt Δ v := by
    have hpsi_int : IntervalIntegrable (slitPsi bt Δ) volume 0 r :=
      ((continuousOn_slitPsi hbt hΔ hr0 hr1).mono (by rw [uIcc_of_le hr0.le]; intro v hv; exact ⟨by linarith [hv.1], hv.2⟩)).intervalIntegrable
    have hL_int : IntervalIntegrable (fun v : ℝ => (φ v - spinL Δ bt) / v ^ 2) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le).mpr hI1
    have hlim_L : Tendsto (fun ε : ℝ => ∫ v in ε..r, (φ v - spinL Δ bt) / v ^ 2) (𝓝[>] 0)
        (𝓝 (∫ v in (0 : ℝ)..r, (φ v - spinL Δ bt) / v ^ 2)) := by
      have hc := intervalIntegral.continuousOn_primitive_interval' hL_int
        (by rw [uIcc_of_le hr0.le]; exact ⟨le_rfl, hr0.le⟩)
      have h0' : Tendsto (fun ε : ℝ => ∫ v in (0 : ℝ)..ε, (φ v - spinL Δ bt) / v ^ 2) (𝓝[Icc 0 r] 0) (𝓝 0) := by
        have := (hc 0 (by rw [uIcc_of_le hr0.le]; exact ⟨le_rfl, hr0.le⟩)).tendsto
        rw [uIcc_of_le hr0.le] at this
        simpa using this
      have h1 : Tendsto (fun ε : ℝ => ∫ v in (0 : ℝ)..ε, (φ v - spinL Δ bt) / v ^ 2) (𝓝[>] 0) (𝓝 0) := by
        refine h0'.mono_left (nhdsWithin_le_iff.mpr ?_)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr0)] with ε hε1 hε2
        exact ⟨hε1.le, hε2.le⟩
      have h2 := tendsto_const_nhds (x := ∫ v in (0 : ℝ)..r, (φ v - spinL Δ bt) / v ^ 2) |>.sub h1
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr0)] with ε hε1 hε2
      have hsub := intervalIntegral.integral_add_adjacent_intervals
        (hL_int.mono_set (by rw [uIcc_of_le hε1.le, uIcc_of_le hr0.le]; exact Icc_subset_Icc_right hε2.le))
        (hL_int.mono_set (by rw [uIcc_of_le hε2.le, uIcc_of_le hr0.le]; exact Icc_subset_Icc_left hε1.le))
      linarith
    have hlim_R : Tendsto (fun ε : ℝ =>
        -((φ r - spinL Δ bt) / r) + (φ ε - spinL Δ bt) / ε + ∫ v in ε..r, slitPsi bt Δ v)
        (𝓝[>] 0) (𝓝 (-(φ r - spinL Δ bt) / r + ∫ v in (0 : ℝ)..r, slitPsi bt Δ v)) := by
      have hslope : Tendsto (fun ε : ℝ => (φ ε - spinL Δ bt) / ε) (𝓝[>] 0) (𝓝 0) := by
        have hd0 := hasDerivAt_spinL_slitX hbt hΔ (by simp : |(0 : ℝ)| < 1)
        have hφ0 : φ 0 = spinL Δ bt := by dsimp [φ]; rw [slitX_zero_eq hbt.le]
        have h1 := hd0.tendsto_slope_zero_right
        simp only [zero_add, zero_mul, smul_eq_mul, inv_mul_eq_div] at h1
        exact h1.congr fun ε => by dsimp [φ, A]; rw [slitX_zero_eq hbt.le]
      have hpsi_lim : Tendsto (fun ε : ℝ => ∫ v in ε..r, slitPsi bt Δ v) (𝓝[>] 0)
          (𝓝 (∫ v in (0 : ℝ)..r, slitPsi bt Δ v)) := by
        have hc := intervalIntegral.continuousOn_primitive_interval' hpsi_int
          (by rw [uIcc_of_le hr0.le]; exact ⟨le_rfl, hr0.le⟩)
        have h0' : Tendsto (fun ε : ℝ => ∫ v in (0 : ℝ)..ε, slitPsi bt Δ v) (𝓝[Icc 0 r] 0) (𝓝 0) := by
          have := (hc 0 (by rw [uIcc_of_le hr0.le]; exact ⟨le_rfl, hr0.le⟩)).tendsto
          rw [uIcc_of_le hr0.le] at this
          simpa using this
        have h1 : Tendsto (fun ε : ℝ => ∫ v in (0 : ℝ)..ε, slitPsi bt Δ v) (𝓝[>] 0) (𝓝 0) := by
          refine h0'.mono_left (nhdsWithin_le_iff.mpr ?_)
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr0)] with ε hε1 hε2
          exact ⟨hε1.le, hε2.le⟩
        have h2 := tendsto_const_nhds (x := ∫ v in (0 : ℝ)..r, slitPsi bt Δ v) |>.sub h1
        rw [sub_zero] at h2
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr0)] with ε hε1 hε2
        have hsub := intervalIntegral.integral_add_adjacent_intervals
          (hpsi_int.mono_set (by rw [uIcc_of_le hε1.le, uIcc_of_le hr0.le]; exact Icc_subset_Icc_right hε2.le))
          (hpsi_int.mono_set (by rw [uIcc_of_le hε2.le, uIcc_of_le hr0.le]; exact Icc_subset_Icc_left hε1.le))
        linarith
      have hsum := (tendsto_const_nhds (x := -((φ r - spinL Δ bt) / r)) |>.add hslope).add hpsi_lim
      rw [add_zero] at hsum
      have hlim_eq : -((φ r - spinL Δ bt) / r) + ∫ v in (0 : ℝ)..r, slitPsi bt Δ v =
          -(φ r - spinL Δ bt) / r + ∫ v in (0 : ℝ)..r, slitPsi bt Δ v := by ring
      rwa [hlim_eq] at hsum
    have hev_eq : (fun ε : ℝ => ∫ v in ε..r, (φ v - spinL Δ bt) / v ^ 2) =ᶠ[𝓝[>] 0]
        fun ε : ℝ => -((φ r - spinL Δ bt) / r) + (φ ε - spinL Δ bt) / ε + ∫ v in ε..r, slitPsi bt Δ v := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr0)] with ε hε1 hε2
      have hd : ∀ v ∈ uIcc ε r,
          HasDerivAt (fun t : ℝ => (φ t - spinL Δ bt) / t)
            (slitPsi bt Δ v - (φ v - spinL Δ bt) / v ^ 2) v := by
        intro v hv
        rw [uIcc_of_le hε2.le] at hv
        have hv_pos : 0 < v := hε1.trans_le hv.1
        have habs : |v| < 1 := by rw [abs_of_pos hv_pos]; exact hv.2.trans_lt hr1
        have h1 := ((hasDerivAt_spinL_slitX hbt hΔ habs).sub_const (spinL Δ bt)).div (hasDerivAt_id v) hv_pos.ne'
        refine h1.congr_deriv ?_; simp only [id_eq]; dsimp [φ, A]; field_simp [hv_pos.ne']
      have hpi_ε : IntervalIntegrable (slitPsi bt Δ) volume ε r :=
        hpsi_int.mono_set (by rw [uIcc_of_le hε2.le, uIcc_of_le hr0.le]; exact Icc_subset_Icc_left hε1.le)
      have hL_ε : IntervalIntegrable (fun v : ℝ => (φ v - spinL Δ bt) / v ^ 2) volume ε r :=
        hL_int.mono_set (by rw [uIcc_of_le hε2.le, uIcc_of_le hr0.le]; exact Icc_subset_Icc_left hε1.le)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hpi_ε.sub hL_ε)
      rw [intervalIntegral.integral_sub hpi_ε hL_ε] at hftc
      linarith
    exact tendsto_nhds_unique hlim_L (hlim_R.congr' (hev_eq.mono fun _ h => h.symm))
  rw [hsplit_int, hL_eval, hR_eval] at hbase
  have hpi := Real.pi_pos
  have h1 : π / 2 * szC1 bt Δ =
      φ r / r - (∫ v in Ioo r 1, φ v / v ^ 2) - ∫ v in (0 : ℝ)..r, slitPsi bt Δ v := by
    have hmul : spinL Δ bt * (1 / r - 1) = spinL Δ bt / r - spinL Δ bt := by ring
    have hneg : -(φ r - spinL Δ bt) / r = -(φ r / r) + spinL Δ bt / r := by ring
    linarith [hbase, hmul, hneg]
  calc szC1 bt Δ = (2 / π) * (π / 2 * szC1 bt Δ) := by field_simp [hpi.ne']
    _ = (2 / π) * (φ r / r - (∫ v in Ioo r 1, φ v / v ^ 2) - ∫ v in (0 : ℝ)..r, slitPsi bt Δ v) := by rw [h1]
    _ = (2 / π) * φ r / r - (2 / π) * (∫ v in Ioo r 1, φ v / v ^ 2) -
        (2 / π) * (∫ v in (0 : ℝ)..r, slitPsi bt Δ v) := by ring

/-- Tip Lipschitz bound for `deriv (uOrigHolo bt Δ) ζ`:
`‖deriv (uOrigHolo bt Δ) ζ - szC1 bt Δ‖ ≤ C * ‖ζ‖` for `0 < ζ.re` and `‖ζ‖ ≤ 1/4`. -/
lemma deriv_uOrigHolo_tip_lip {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, 0 < ζ.re → ‖ζ‖ ≤ 1 / 4 →
      ‖deriv (uOrigHolo bt Δ) ζ - (szC1 bt Δ : ℂ)‖ ≤ C * ‖ζ‖ := by
  set A := aOfBt bt
  set r : ℝ := 1 / 2
  have hr0 : 0 < r := by norm_num
  have hr1 : r < 1 := by norm_num
  obtain ⟨L, hL, hlip⟩ := slitPsi_lipschitzOn hbt hΔ hr0 hr1
  have hpsi_cont := continuousOn_slitPsi hbt hΔ hr0 hr1
  obtain ⟨v_max, hv_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hpsi_cont.abs
  set B_psi : ℝ := |slitPsi bt Δ v_max|
  have hBpsi_nn : 0 ≤ B_psi := abs_nonneg _
  have hpsi_bd : ∀ v ∈ Icc (-r) r, |slitPsi bt Δ v| ≤ B_psi := fun v hv => hmax hv
  have hL_int : IntegrableOn (fun v : ℝ => spinL Δ (slitX A v)) (Ioo r 1) :=
    (spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ).mono_set (fun v hv => ⟨hr0.trans hv.1, hv.2⟩)
  set I_tail : ℝ := ∫ v in Ioo r 1, spinL Δ (slitX A v)
  have hItail_nn : 0 ≤ I_tail := setIntegral_nonneg measurableSet_Ioo fun _ _ => spinL_nonneg
  set C1 : ℝ := (2 / π) * spinL Δ (slitX A r) * (1 / 4) / (r * (3 / 16))
  set C2 : ℝ := (2 / π) * I_tail * ((1 / 4) * (3 + 1 / 16) / ((1 / 4) * (3 / 16) ^ 2))
  set C3 : ℝ := (1 / π) * (2 * r * L + B_psi * 2 * (Real.log 4 + π))
  set C : ℝ := C1 + C2 + C3 + 1
  have hC1_nn : 0 ≤ C1 := by
    have hS : 0 ≤ spinL Δ (slitX A r) := spinL_nonneg
    dsimp [C1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp [C2]; positivity
  have hC3_nn : 0 ≤ C3 := by
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp [C3]; positivity
  refine ⟨C, by dsimp [C]; linarith, fun ζ hζ hζ_le => ?_⟩
  rw [deriv_uOrigHolo_ibp hbt hΔ hr0 hr1 hζ, szC1_eq_ibp hbt hΔ hr0 hr1]
  have hφ_r_cast : (((2 / π) * spinL Δ (slitX A r) / r -
      (2 / π) * (∫ v in Ioo r 1, spinL Δ (slitX A v) / v ^ 2) -
      (2 / π) * (∫ v in (0 : ℝ)..r, slitPsi bt Δ v) : ℝ) : ℂ) =
      (2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) / (r : ℂ) -
      (2 / (π : ℂ)) * (∫ v in Ioo r 1, ((spinL Δ (slitX A v) : ℝ) : ℂ) / (v : ℂ) ^ 2) -
      (2 / (π : ℂ)) * ((∫ v in (0 : ℝ)..r, slitPsi bt Δ v : ℝ) : ℂ) := by
    push_cast
    have hint_ofR : ((∫ v in Ioo r 1, spinL Δ (slitX A v) / v ^ 2 : ℝ) : ℂ) =
        ∫ v in Ioo r 1, ((spinL Δ (slitX A v) : ℝ) : ℂ) / (v : ℂ) ^ 2 := by
      symm
      trans (∫ v in Ioo r 1, ((spinL Δ (slitX A v) / v ^ 2 : ℝ) : ℂ))
      · refine setIntegral_congr_fun measurableSet_Ioo fun v _ => by push_cast; rfl
      · exact integral_ofReal
    rw [hint_ofR]
  rw [hφ_r_cast]
  -- Cancel the `- (2/π) ∫_0^r slitPsi` term!
  set J1 : ℂ := ∫ v in Ioo r 1,
      ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)
  set J2 : ℂ := ∫ v in Ioo r 1, ((spinL Δ (slitX A v) : ℝ) : ℂ) / (v : ℂ) ^ 2
  set J3 : ℂ := ((∫ v in (0 : ℝ)..r, slitPsi bt Δ v : ℝ) : ℂ)
  set J4 : ℂ := ∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))
  have hdiff_eq :
      (2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2)) -
      (2 / (π : ℂ)) * J1 - (2 / (π : ℂ)) * J3 + (ζ / (π : ℂ)) * J4 -
      ((2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) / (r : ℂ) -
        (2 / (π : ℂ)) * J2 - (2 / (π : ℂ)) * J3) =
      (2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2) - 1 / (r : ℂ)) -
      (2 / (π : ℂ)) * (J1 - J2) + (ζ / (π : ℂ)) * J4 := by
    ring
  rw [hdiff_eq]
  -- Bound Term 1
  have hT1 : ‖(2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2) - 1 / (r : ℂ))‖ ≤
      C1 * ‖ζ‖ := by
    have hden_ge : 3 / 16 ≤ ‖ζ ^ 2 + (r : ℂ) ^ 2‖ := by
      have htri := norm_sub_norm_le ((r : ℂ) ^ 2) (-ζ ^ 2)
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le] at htri
      dsimp [r] at htri ⊢; nlinarith [norm_nonneg ζ]
    have hden_ne : ζ ^ 2 + (r : ℂ) ^ 2 ≠ 0 := by intro h; rw [h, norm_zero] at hden_ge; linarith
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have hsub : (r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2) - 1 / (r : ℂ) = -ζ ^ 2 / ((r : ℂ) * (ζ ^ 2 + (r : ℂ) ^ 2)) := by
      field_simp [hden_ne, hrC]; ring
    rw [hsub, norm_mul, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_of_nonneg spinL_nonneg,
      norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hsq_le : ‖ζ‖ ^ 2 ≤ (1 / 4) * ‖ζ‖ := by nlinarith [norm_nonneg ζ]
    have hdiv_le : ‖ζ‖ ^ 2 / (r * ‖ζ ^ 2 + (r : ℂ) ^ 2‖) ≤ (1 / 4) * ‖ζ‖ / (r * (3 / 16)) :=
      div_le_div₀ (by positivity) hsq_le (by positivity) (mul_le_mul_of_nonneg_left hden_ge hr0.le)
    have hSr : 0 ≤ spinL Δ (slitX A r) := spinL_nonneg
    calc 2 / π * spinL Δ (slitX A r) * (‖ζ‖ ^ 2 / (r * ‖ζ ^ 2 + (r : ℂ) ^ 2‖))
        ≤ 2 / π * spinL Δ (slitX A r) * ((1 / 4) * ‖ζ‖ / (r * (3 / 16))) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = C1 * ‖ζ‖ := by dsimp [C1]; ring
  -- Bound Term 2
  have hT2 : ‖(2 / (π : ℂ)) * ((∫ v in Ioo r 1,
        ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)) -
        ∫ v in Ioo r 1, ((spinL Δ (slitX A v) : ℝ) : ℂ) / (v : ℂ) ^ 2)‖ ≤ C2 * ‖ζ‖ := by
    have hI1 : IntegrableOn (fun v : ℝ =>
        ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)) (Ioo r 1) := by
      have hm1 : Measurable (fun v : ℝ => ((spinL Δ (slitX A v) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_spinL_slitX A Δ)
      have hc2 : Continuous (fun v : ℝ => ((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) :=
        continuous_iff_continuousAt.mpr fun v => ContinuousAt.div (by fun_prop) (by fun_prop)
          (pow_ne_zero 2 (sq_add_real_sq_ne_zero hζ v))
      refine (hL_int.mul_const ((1 + ‖ζ‖ ^ 2) / ζ.re ^ 4)).mono' (hm1.mul hc2.measurable).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_)
      have hden : ζ.re ^ 4 ≤ ‖(ζ ^ 2 + (v : ℂ) ^ 2) ^ 2‖ := by
        rw [norm_pow]; have := pow_le_pow_left₀ (by positivity) (norm_sq_add_real_sq_ge hζ v) 2; linarith
      have hnum : ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ 1 + ‖ζ‖ ^ 2 := by
        calc ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ ‖(v : ℂ) ^ 2‖ + ‖ζ ^ 2‖ := norm_sub_le _ _
          _ = v ^ 2 + ‖ζ‖ ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hr0.trans hv.1).le, norm_pow]
          _ ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [hr0.trans hv.1, hv.2]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg spinL_nonneg, norm_div]
      exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity) hden) spinL_nonneg
    have hI2 : IntegrableOn (fun v : ℝ => ((spinL Δ (slitX A v) : ℝ) : ℂ) / (v : ℂ) ^ 2) (Ioo r 1) := by
      have hm1 : Measurable (fun v : ℝ => ((spinL Δ (slitX A v) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_spinL_slitX A Δ)
      have hm2 : Measurable (fun v : ℝ => (v : ℂ) ^ 2) := (Complex.continuous_ofReal.pow 2).measurable
      refine (hL_int.div_const (r ^ 2)).mono' (hm1.div hm2).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg spinL_nonneg, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (hr0.trans hv.1).le]
      exact div_le_div_of_nonneg_left spinL_nonneg (sq_pos_of_pos hr0) (pow_le_pow_left₀ hr0.le hv.1.le 2)
    rw [← integral_sub hI1 hI2, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    set K2 : ℝ := (1 / 4) * (3 + 1 / 16) / ((1 / 4) * (3 / 16) ^ 2)
    have hint_le : ‖∫ v in Ioo r 1,
        (((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) -
          ((spinL Δ (slitX A v) : ℝ) : ℂ) / (v : ℂ) ^ 2)‖ ≤ K2 * ‖ζ‖ * I_tail := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom : IntegrableOn (fun v : ℝ => (K2 * ‖ζ‖) * spinL Δ (slitX A v)) (Ioo r 1) :=
        hL_int.const_mul (K2 * ‖ζ‖)
      have hpt : ∀ v ∈ Ioo r 1,
          ‖((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) -
            ((spinL Δ (slitX A v) : ℝ) : ℂ) / (v : ℂ) ^ 2‖ ≤
            (K2 * ‖ζ‖) * spinL Δ (slitX A v) := by
        intro v hv
        have hv_pos : 0 < v := hr0.trans hv.1
        have hden_ge : 3 / 16 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ := by
          have htri := norm_sub_norm_le ((v : ℂ) ^ 2) (-ζ ^ 2)
          rw [sub_neg_eq_add, add_comm, norm_neg, norm_pow, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hv_pos.le] at htri
          have : 1 / 4 ≤ v ^ 2 := by dsimp [r] at hv; nlinarith [hv.1]
          nlinarith [norm_nonneg ζ]
        have hden_ne : ζ ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by intro h; rw [h, norm_zero] at hden_ge; linarith
        have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
        have halg : ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) -
            ((spinL Δ (slitX A v) : ℝ) : ℂ) / (v : ℂ) ^ 2 =
            ((spinL Δ (slitX A v) : ℝ) : ℂ) *
              (-ζ ^ 2 * (3 * (v : ℂ) ^ 2 + ζ ^ 2) / ((v : ℂ) ^ 2 * (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)) := by
          field_simp [hden_ne, hvC]; ring
        rw [halg, norm_mul, Complex.norm_real, Real.norm_of_nonneg spinL_nonneg, norm_div, norm_mul,
          norm_neg, norm_pow, norm_mul, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hv_pos.le]
        have hnum1 : ‖ζ‖ ^ 2 ≤ (1 / 4) * ‖ζ‖ := by nlinarith [norm_nonneg ζ]
        have hnum2 : ‖3 * (v : ℂ) ^ 2 + ζ ^ 2‖ ≤ 3 + 1 / 16 := by
          calc ‖3 * (v : ℂ) ^ 2 + ζ ^ 2‖ ≤ ‖3 * (v : ℂ) ^ 2‖ + ‖ζ ^ 2‖ := norm_add_le _ _
            _ = 3 * v ^ 2 + ‖ζ‖ ^ 2 := by
                rw [norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
                  Real.norm_of_nonneg hv_pos.le, norm_pow]
            _ ≤ 3 + 1 / 16 := by nlinarith [hv.2, norm_nonneg ζ]
        have hden2 : (1 / 4) * (3 / 16) ^ 2 ≤ v ^ 2 * ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2 := by
          have h1 : 1 / 4 ≤ v ^ 2 := by dsimp [r] at hv; nlinarith [hv.1]
          have h2 : (3 / 16) ^ 2 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hden_ge 2
          exact mul_le_mul h1 h2 (by norm_num) (by positivity)
        have hfrac : ‖ζ‖ ^ 2 * ‖3 * (v : ℂ) ^ 2 + ζ ^ 2‖ / (v ^ 2 * ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2) ≤
            K2 * ‖ζ‖ := by
          dsimp [K2]
          calc ‖ζ‖ ^ 2 * ‖3 * (v : ℂ) ^ 2 + ζ ^ 2‖ / (v ^ 2 * ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2)
              ≤ ((1 / 4) * ‖ζ‖ * (3 + 1 / 16)) / ((1 / 4) * (3 / 16) ^ 2) :=
                div_le_div₀ (by positivity) (mul_le_mul hnum1 hnum2 (norm_nonneg _) (by positivity))
                  (by positivity) hden2
            _ = (1 / 4) * (3 + 1 / 16) / ((1 / 4) * (3 / 16) ^ 2) * ‖ζ‖ := by ring
        calc spinL Δ (slitX A v) *
              (‖ζ‖ ^ 2 * ‖3 * (v : ℂ) ^ 2 + ζ ^ 2‖ / (v ^ 2 * ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2))
            ≤ spinL Δ (slitX A v) * (K2 * ‖ζ‖) := mul_le_mul_of_nonneg_left hfrac spinL_nonneg
          _ = K2 * ‖ζ‖ * spinL Δ (slitX A v) := by ring
      have hIsub : IntegrableOn (fun v : ℝ =>
          ‖((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) -
            ((spinL Δ (slitX A v) : ℝ) : ℂ) / (v : ℂ) ^ 2‖) (Ioo r 1) :=
        hdom.mono' (hI1.sub hI2).aestronglyMeasurable.norm
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt v hv))
      calc ∫ v in Ioo r 1,
            ‖((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) -
              ((spinL Δ (slitX A v) : ℝ) : ℂ) / (v : ℂ) ^ 2‖
          ≤ ∫ v in Ioo r 1, (K2 * ‖ζ‖) * spinL Δ (slitX A v) :=
            setIntegral_mono_on hIsub hdom measurableSet_Ioo hpt
        _ = K2 * ‖ζ‖ * I_tail := integral_const_mul _ _
    calc 2 / π * ‖∫ v in Ioo r 1,
          (((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) -
            ((spinL Δ (slitX A v) : ℝ) : ℂ) / (v : ℂ) ^ 2)‖
        ≤ 2 / π * (K2 * ‖ζ‖ * I_tail) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = C2 * ‖ζ‖ := by dsimp [C2, K2]; ring
  -- Bound Term 3: split `ψ(v) = ψ(ζ.im) + (ψ(v) - ψ(ζ.im))`
  have hT3 : ‖(ζ / (π : ℂ)) * ∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))‖ ≤
      C3 * ‖ζ‖ := by
    have hzim_mem : ζ.im ∈ Icc (-r) r := by
      have habs : |ζ.im| ≤ 1 / 4 := (Complex.abs_im_le_norm ζ).trans hζ_le
      have := abs_le.mp habs
      dsimp [r]; constructor <;> linarith
    have hsplit_int : ∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ)) =
        (∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))) +
        ((slitPsi bt Δ ζ.im : ℝ) : ℂ) * ∫ v in (-r : ℝ)..r, (1 : ℂ) / (ζ - Complex.I * (v : ℂ)) := by
      have hc1 : IntervalIntegrable (fun v : ℝ =>
          ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))) volume (-r) r := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by linarith : -r ≤ r)]
        intro v hv
        have hne : ζ - Complex.I * (v : ℂ) ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith
        have ha : ContinuousWithinAt (fun t : ℝ => ((slitPsi bt Δ t - slitPsi bt Δ ζ.im : ℝ) : ℂ)) (Icc (-r) r) v :=
          Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt ((hpsi_cont v hv).sub continuousWithinAt_const)
        have hb : ContinuousAt (fun t : ℝ => ζ - Complex.I * (t : ℂ)) v := by fun_prop
        exact ha.div hb.continuousWithinAt hne
      have hc2 : IntervalIntegrable (fun v : ℝ => (1 : ℂ) / (ζ - Complex.I * (v : ℂ))) volume (-r) r := by
        refine ContinuousOn.intervalIntegrable fun v _ => ?_
        have hne : ζ - Complex.I * (v : ℂ) ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith
        exact (ContinuousAt.div continuousAt_const
          (by fun_prop : ContinuousAt (fun t : ℝ => ζ - Complex.I * (t : ℂ)) v) hne).continuousWithinAt
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hc1 (hc2.const_mul _)]
      refine intervalIntegral.integral_congr fun v _ => ?_
      push_cast; ring
    rw [hsplit_int, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    -- Bound Lipschitz remainder by `2 * r * L`
    have hrem : ‖∫ v in (-r : ℝ)..r,
        ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))‖ ≤ 2 * r * L := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := L) (a := -r) (b := r)
        (f := fun v : ℝ => ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ)))
        (fun v hv => by
          rw [uIoc_of_le (by linarith : -r ≤ r)] at hv
          have hv_mem : v ∈ Icc (-r) r := ⟨hv.1.le, hv.2⟩
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
          have hden_ge : |v - ζ.im| ≤ ‖ζ - Complex.I * (v : ℂ)‖ := by
            have him : (ζ - Complex.I * (v : ℂ)).im = ζ.im - v := by simp
            calc |v - ζ.im| = |ζ.im - v| := abs_sub_comm _ _
              _ = |(ζ - Complex.I * (v : ℂ)).im| := by rw [him]
              _ ≤ ‖ζ - Complex.I * (v : ℂ)‖ := Complex.abs_im_le_norm _
          have hden_pos : 0 < ‖ζ - Complex.I * (v : ℂ)‖ := by
            rw [norm_pos_iff]; intro h; have := congrArg Complex.re h; simp at this; linarith
          calc |slitPsi bt Δ v - slitPsi bt Δ ζ.im| / ‖ζ - Complex.I * (v : ℂ)‖
              ≤ (L * |v - ζ.im|) / ‖ζ - Complex.I * (v : ℂ)‖ :=
                div_le_div_of_nonneg_right (hlip v hv_mem ζ.im hzim_mem) hden_pos.le
            _ ≤ (L * ‖ζ - Complex.I * (v : ℂ)‖) / ‖ζ - Complex.I * (v : ℂ)‖ :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hden_ge hL.le) hden_pos.le
            _ = L := mul_div_cancel_right₀ L hden_pos.ne')
      rw [show |r - -r| = 2 * r by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at h1
      linarith
    -- Bound log term by `B_psi * 2 * (log 4 + π)`
    have hlog_bd : ‖((slitPsi bt Δ ζ.im : ℝ) : ℂ) *
        ∫ v in (-r : ℝ)..r, (1 : ℂ) / (ζ - Complex.I * (v : ℂ))‖ ≤ B_psi * 2 * (Real.log 4 + π) := by
      rw [integral_inv_sub_I_mul hζ r, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, one_mul]
      have hlog_each : ∀ s : ℝ, |s| = r → ‖Complex.log (ζ + Complex.I * (s : ℂ))‖ ≤ Real.log 4 + π := by
        intro s hs
        have hlo : 1 / 4 ≤ ‖ζ + Complex.I * (s : ℂ)‖ := by
          have htri := norm_sub_norm_le (Complex.I * (s : ℂ)) (-ζ)
          rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, hs] at htri
          dsimp [r] at htri; linarith
        have hhi : ‖ζ + Complex.I * (s : ℂ)‖ ≤ 1 := by
          calc ‖ζ + Complex.I * (s : ℂ)‖ ≤ ‖ζ‖ + ‖Complex.I * (s : ℂ)‖ := norm_add_le _ _
            _ = ‖ζ‖ + |s| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 1 := by rw [hs]; dsimp [r]; linarith
        have habs_log : |Real.log ‖ζ + Complex.I * (s : ℂ)‖| ≤ Real.log 4 := by
          rw [abs_of_nonpos (Real.log_nonpos (by linarith) hhi)]
          have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log ‖ζ + Complex.I * (s : ℂ)‖ :=
            Real.log_le_log (by norm_num) hlo
          rw [one_div, Real.log_inv] at h1
          linarith
        have harg : |Complex.arg (ζ + Complex.I * (s : ℂ))| ≤ π := Complex.abs_arg_le_pi _
        calc ‖Complex.log (ζ + Complex.I * (s : ℂ))‖
            ≤ |(Complex.log (ζ + Complex.I * (s : ℂ))).re| + |(Complex.log (ζ + Complex.I * (s : ℂ))).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ = |Real.log ‖ζ + Complex.I * (s : ℂ)‖| + |Complex.arg (ζ + Complex.I * (s : ℂ))| := by
              rw [Complex.log_re, Complex.log_im]
          _ ≤ Real.log 4 + π := by linarith
      have hl1 : ‖Complex.log (ζ - Complex.I * (r : ℂ))‖ ≤ Real.log 4 + π := by
        have h1 := hlog_each (-r) (by rw [abs_neg, abs_of_pos hr0])
        simpa [Complex.ofReal_neg, mul_neg, sub_eq_add_neg] using h1
      have hl2 : ‖Complex.log (ζ + Complex.I * (r : ℂ))‖ ≤ Real.log 4 + π :=
        hlog_each r (abs_of_pos hr0)
      have hdiff_l : ‖Complex.log (ζ - Complex.I * (r : ℂ)) - Complex.log (ζ + Complex.I * (r : ℂ))‖ ≤
          2 * (Real.log 4 + π) := by
        calc ‖Complex.log (ζ - Complex.I * (r : ℂ)) - Complex.log (ζ + Complex.I * (r : ℂ))‖
            ≤ ‖Complex.log (ζ - Complex.I * (r : ℂ))‖ + ‖Complex.log (ζ + Complex.I * (r : ℂ))‖ :=
              norm_sub_le _ _
          _ ≤ 2 * (Real.log 4 + π) := by linarith
      have h1 := mul_le_mul (hpsi_bd ζ.im hzim_mem) hdiff_l (norm_nonneg _) hBpsi_nn
      linarith
    have hsum_bd : ‖(∫ v in (-r : ℝ)..r,
          ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))) +
        ((slitPsi bt Δ ζ.im : ℝ) : ℂ) *
          ∫ v in (-r : ℝ)..r, (1 : ℂ) / (ζ - Complex.I * (v : ℂ))‖ ≤
        2 * r * L + B_psi * 2 * (Real.log 4 + π) :=
      (norm_add_le _ _).trans (add_le_add hrem hlog_bd)
    calc ‖ζ‖ / π * _ ≤ ‖ζ‖ / π * (2 * r * L + B_psi * 2 * (Real.log 4 + π)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = C3 * ‖ζ‖ := by dsimp [C3]; ring
  -- Combine T1, T2, T3
  calc ‖(2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2) - 1 / (r : ℂ)) -
        (2 / (π : ℂ)) * (J1 - J2) + (ζ / (π : ℂ)) * J4‖
      ≤ ‖(2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2) - 1 / (r : ℂ)) -
          (2 / (π : ℂ)) * (J1 - J2)‖ + ‖(ζ / (π : ℂ)) * J4‖ :=
        norm_add_le _ _
    _ ≤ (‖(2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2) - 1 / (r : ℂ))‖ +
          ‖(2 / (π : ℂ)) * (J1 - J2)‖) + ‖(ζ / (π : ℂ)) * J4‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ C1 * ‖ζ‖ + C2 * ‖ζ‖ + C3 * ‖ζ‖ := by linarith
    _ ≤ C * ‖ζ‖ := by dsimp [C]; nlinarith [norm_nonneg ζ]

/-- Uniform bound on `deriv (uOrigHolo bt Δ) ζ` in `{0 < ζ.re, ‖ζ‖ ≤ 2, ‖ζ² + 1‖ ≥ δ₀}`. -/
lemma deriv_uOrigHolo_bounded_away_from_corners {bt Δ δ₀ : ℝ}
    (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (hδ₀ : 0 < δ₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ ζ : ℂ, 0 < ζ.re → ‖ζ‖ ≤ 2 → δ₀ ≤ ‖ζ ^ 2 + 1‖ →
      ‖deriv (uOrigHolo bt Δ) ζ‖ ≤ B := by
  set A := aOfBt bt
  set δ : ℝ := min (1 / 2) (δ₀ / 6)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ δ₀ / 6 := min_le_right _ _
  set r : ℝ := 1 - δ / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨L, hL, hlip⟩ := slitPsi_lipschitzOn hbt hΔ hr0 hr1
  have hpsi_cont := continuousOn_slitPsi hbt hΔ hr0 hr1
  obtain ⟨v_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by constructor <;> linarith⟩ hpsi_cont.abs
  set B_psi : ℝ := |slitPsi bt Δ v_max|
  have hBpsi_nn : 0 ≤ B_psi := abs_nonneg _
  have hpsi_bd : ∀ v ∈ Icc (-r) r, |slitPsi bt Δ v| ≤ B_psi := fun v hv => hmax hv
  have hL_int : IntegrableOn (fun v : ℝ => spinL Δ (slitX A v)) (Ioo (0 : ℝ) 1) :=
    spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ
  set I0 : ℝ := ∫ v in Ioo (0 : ℝ) 1, spinL Δ (slitX A v)
  have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioo fun _ _ => spinL_nonneg
  set B_a : ℝ :=
    (2 / π) * spinL Δ (slitX A r) * r / (δ / 2) ^ 2 +
    (2 / π) * I0 * (5 / (δ / 2) ^ 4) +
    (2 / π) * (r * B_psi) +
    (2 / π) * (2 * r * L + B_psi * 2 * (|Real.log (δ / 2)| + Real.log 3 + π))
  set B_b : ℝ := (2 / π) * I0 * (5 / δ ^ 4)
  set B : ℝ := max B_a B_b + 1
  refine ⟨B, by positivity, fun ζ hζ hζ2 hcorn => ?_⟩
  by_cases him : |ζ.im| ≤ 1 - δ
  · -- Case A: `|ζ.im| ≤ 1 - δ`, use IBP at `r = 1 - δ / 2`
    rw [deriv_uOrigHolo_ibp hbt hΔ hr0 hr1 hζ]
    have hden_v : ∀ v : ℝ, r ≤ v → (δ / 2) ^ 2 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ := by
      intro v hv
      have hfac : ζ ^ 2 + (v : ℂ) ^ 2 = (ζ - Complex.I * (v : ℂ)) * (ζ + Complex.I * (v : ℂ)) := by
        ring_nf; simp [Complex.I_sq]
      rw [hfac, norm_mul]
      have h1 : δ / 2 ≤ ‖ζ - Complex.I * (v : ℂ)‖ := by
        have him1 : (ζ - Complex.I * (v : ℂ)).im = ζ.im - v := by simp
        have hle := Complex.abs_im_le_norm (ζ - Complex.I * (v : ℂ))
        rw [him1] at hle
        have hlt := (abs_le.mp him).2
        have hneg : -(ζ.im - v) ≤ |ζ.im - v| := neg_le_abs _
        dsimp [r] at hv; linarith
      have h2 : δ / 2 ≤ ‖ζ + Complex.I * (v : ℂ)‖ := by
        have him2 : (ζ + Complex.I * (v : ℂ)).im = ζ.im + v := by simp
        have hle := Complex.abs_im_le_norm (ζ + Complex.I * (v : ℂ))
        rw [him2] at hle
        have hlt := (abs_le.mp him).1
        have hpos : ζ.im + v ≤ |ζ.im + v| := le_abs_self _
        dsimp [r] at hv; linarith
      calc (δ / 2) ^ 2 = (δ / 2) * (δ / 2) := sq _
        _ ≤ ‖ζ - Complex.I * (v : ℂ)‖ * ‖ζ + Complex.I * (v : ℂ)‖ :=
            mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
    have hT1 : ‖(2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2))‖ ≤
        (2 / π) * spinL Δ (slitX A r) * r / (δ / 2) ^ 2 := by
      rw [norm_mul, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_of_nonneg spinL_nonneg,
        norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hsr : 0 ≤ spinL Δ (slitX A r) := spinL_nonneg
      calc 2 / π * spinL Δ (slitX A r) * (r / ‖ζ ^ 2 + (r : ℂ) ^ 2‖)
          ≤ 2 / π * spinL Δ (slitX A r) * (r / (δ / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr0.le (by positivity) (hden_v r le_rfl))
              (by positivity)
        _ = 2 / π * spinL Δ (slitX A r) * r / (δ / 2) ^ 2 := by ring
    have hT2 : ‖(2 / (π : ℂ)) * ∫ v in Ioo r 1,
        ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖ ≤
        (2 / π) * I0 * (5 / (δ / 2) ^ 4) := by
      rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hI_le : ‖∫ v in Ioo r 1,
          ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖ ≤
          (5 / (δ / 2) ^ 4) * I0 := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom_r1 : IntegrableOn (fun v : ℝ => (5 / (δ / 2) ^ 4) * spinL Δ (slitX A v)) (Ioo r 1) :=
          (hL_int.mono_set (fun v (hv : v ∈ Ioo r 1) => ⟨hr0.trans hv.1, hv.2⟩)).const_mul _
        have hmeas : Measurable (fun v : ℝ =>
            ‖((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖) := by
          have hm1 : Measurable (fun v : ℝ => ((spinL Δ (slitX A v) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp (measurable_spinL_slitX A Δ)
          have hc2 : Continuous (fun v : ℝ => ((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) :=
            continuous_iff_continuousAt.mpr fun v => ContinuousAt.div (by fun_prop) (by fun_prop)
              (pow_ne_zero 2 (sq_add_real_sq_ne_zero hζ v))
          exact (hm1.mul hc2.measurable).norm
        have hpt : ∀ v ∈ Ioo r 1,
            ‖((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖ ≤
              (5 / (δ / 2) ^ 4) * spinL Δ (slitX A v) := by
          intro v hv
          have hv_pos : 0 < v := hr0.trans hv.1
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg spinL_nonneg, norm_div, norm_pow]
          have hnum : ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ 5 := by
            calc ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ ‖(v : ℂ) ^ 2‖ + ‖ζ ^ 2‖ := norm_sub_le _ _
              _ = v ^ 2 + ‖ζ‖ ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hv_pos.le, norm_pow]
              _ ≤ 5 := by nlinarith [hv.2, norm_nonneg ζ]
          have hden2 : (δ / 2) ^ 4 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) (hden_v v hv.1.le) 2
            linarith [show ((δ / 2) ^ 2) ^ 2 = (δ / 2) ^ 4 by ring]
          calc spinL Δ (slitX A v) * (‖(v : ℂ) ^ 2 - ζ ^ 2‖ / ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2)
              ≤ spinL Δ (slitX A v) * (5 / (δ / 2) ^ 4) :=
                mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hnum (by positivity) hden2) spinL_nonneg
            _ = (5 / (δ / 2) ^ 4) * spinL Δ (slitX A v) := by ring
        have hmono := setIntegral_mono_on
          (hdom_r1.mono' hmeas.aestronglyMeasurable
            ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => by
              rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt v hv)))
          hdom_r1 measurableSet_Ioo hpt
        have hsub_le : ∫ v in Ioo r 1, spinL Δ (slitX A v) ≤ I0 :=
          setIntegral_mono_set hL_int (Eventually.of_forall fun _ => spinL_nonneg)
            (Eventually.of_forall fun v hv => ⟨hr0.trans hv.1, hv.2⟩)
        calc ∫ v in Ioo r 1,
              ‖((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖
            ≤ ∫ v in Ioo r 1, (5 / (δ / 2) ^ 4) * spinL Δ (slitX A v) := hmono
          _ = (5 / (δ / 2) ^ 4) * ∫ v in Ioo r 1, spinL Δ (slitX A v) := integral_const_mul _ _
          _ ≤ (5 / (δ / 2) ^ 4) * I0 := mul_le_mul_of_nonneg_left hsub_le (by positivity)
      calc 2 / π * _ ≤ 2 / π * ((5 / (δ / 2) ^ 4) * I0) := mul_le_mul_of_nonneg_left hI_le (by positivity)
        _ = 2 / π * I0 * (5 / (δ / 2) ^ 4) := by ring
    have hT3 : ‖(2 / (π : ℂ)) * ((∫ v in (0 : ℝ)..r, slitPsi bt Δ v : ℝ) : ℂ)‖ ≤ (2 / π) * (r * B_psi) := by
      rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_real]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := B_psi) (a := (0 : ℝ)) (b := r)
        (f := slitPsi bt Δ) (fun v hv => by
          rw [uIoc_of_le hr0.le] at hv
          rw [Real.norm_eq_abs]; exact hpsi_bd v ⟨by linarith [hv.1], hv.2⟩)
      rw [sub_zero, abs_of_pos hr0] at h1
      calc 2 / π * ‖∫ v in (0 : ℝ)..r, slitPsi bt Δ v‖ ≤ 2 / π * (B_psi * r) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 / π * (r * B_psi) := by ring
    have hT4 : ‖(ζ / (π : ℂ)) * ∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))‖ ≤
        (2 / π) * (2 * r * L + B_psi * 2 * (|Real.log (δ / 2)| + Real.log 3 + π)) := by
      have hzim_mem : ζ.im ∈ Icc (-r) r := by
        have h := abs_le.mp him
        dsimp [r]; constructor <;> linarith
      have hsplit_int : ∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ)) =
          (∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))) +
          ((slitPsi bt Δ ζ.im : ℝ) : ℂ) * ∫ v in (-r : ℝ)..r, (1 : ℂ) / (ζ - Complex.I * (v : ℂ)) := by
        have hc1 : IntervalIntegrable (fun v : ℝ =>
            ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))) volume (-r) r := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le (by linarith : -r ≤ r)]
          intro v hv
          have hne : ζ - Complex.I * (v : ℂ) ≠ 0 := by
            intro h; have := congrArg Complex.re h; simp at this; linarith
          exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            ((hpsi_cont v hv).sub continuousWithinAt_const)).div
            ((by fun_prop : ContinuousAt (fun t : ℝ => ζ - Complex.I * (t : ℂ)) v).continuousWithinAt) hne
        have hc2 : IntervalIntegrable (fun v : ℝ => (1 : ℂ) / (ζ - Complex.I * (v : ℂ))) volume (-r) r := by
          refine ContinuousOn.intervalIntegrable fun v _ => ?_
          have hne : ζ - Complex.I * (v : ℂ) ≠ 0 := by
            intro h; have := congrArg Complex.re h; simp at this; linarith
          exact (ContinuousAt.div continuousAt_const
            (by fun_prop : ContinuousAt (fun t : ℝ => ζ - Complex.I * (t : ℂ)) v) hne).continuousWithinAt
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hc1 (hc2.const_mul _)]
        refine intervalIntegral.integral_congr fun v _ => by push_cast; ring
      rw [hsplit_int, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hrem : ‖∫ v in (-r : ℝ)..r,
          ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))‖ ≤ 2 * r * L := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := L) (a := -r) (b := r)
          (f := fun v : ℝ => ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ)))
          (fun v hv => by
            rw [uIoc_of_le (by linarith : -r ≤ r)] at hv
            have hv_mem : v ∈ Icc (-r) r := ⟨hv.1.le, hv.2⟩
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
            have hden_ge : |v - ζ.im| ≤ ‖ζ - Complex.I * (v : ℂ)‖ := by
              have him1 : (ζ - Complex.I * (v : ℂ)).im = ζ.im - v := by simp
              calc |v - ζ.im| = |ζ.im - v| := abs_sub_comm _ _
                _ = |(ζ - Complex.I * (v : ℂ)).im| := by rw [him1]
                _ ≤ ‖ζ - Complex.I * (v : ℂ)‖ := Complex.abs_im_le_norm _
            have hden_pos : 0 < ‖ζ - Complex.I * (v : ℂ)‖ := by
              rw [norm_pos_iff]; intro h; have := congrArg Complex.re h; simp at this; linarith
            calc |slitPsi bt Δ v - slitPsi bt Δ ζ.im| / ‖ζ - Complex.I * (v : ℂ)‖
                ≤ (L * |v - ζ.im|) / ‖ζ - Complex.I * (v : ℂ)‖ :=
                  div_le_div_of_nonneg_right (hlip v hv_mem ζ.im hzim_mem) hden_pos.le
              _ ≤ (L * ‖ζ - Complex.I * (v : ℂ)‖) / ‖ζ - Complex.I * (v : ℂ)‖ :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hden_ge hL.le) hden_pos.le
              _ = L := mul_div_cancel_right₀ L hden_pos.ne')
        rw [show |r - -r| = 2 * r by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at h1
        linarith
      have hlog_bd : ‖((slitPsi bt Δ ζ.im : ℝ) : ℂ) *
          ∫ v in (-r : ℝ)..r, (1 : ℂ) / (ζ - Complex.I * (v : ℂ))‖ ≤
          B_psi * 2 * (|Real.log (δ / 2)| + Real.log 3 + π) := by
        rw [integral_inv_sub_I_mul hζ r, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, one_mul]
        have hlog_each : ∀ s : ℝ, |s| = r →
            ‖Complex.log (ζ + Complex.I * (s : ℂ))‖ ≤ |Real.log (δ / 2)| + Real.log 3 + π := by
          intro s hs
          have hlo : δ / 2 ≤ ‖ζ + Complex.I * (s : ℂ)‖ := by
            have him_s : (ζ + Complex.I * (s : ℂ)).im = ζ.im + s := by simp
            have hle := Complex.abs_im_le_norm (ζ + Complex.I * (s : ℂ))
            rw [him_s] at hle
            have h := abs_le.mp him
            rcases eq_or_eq_neg_of_abs_eq hs with rfl | hneg
            · have : ζ.im + r ≤ |ζ.im + r| := le_abs_self _
              dsimp [r] at this hle ⊢; linarith
            · have : -(ζ.im + s) ≤ |ζ.im + s| := neg_le_abs _
              dsimp [r] at hneg; linarith
          have hhi : ‖ζ + Complex.I * (s : ℂ)‖ ≤ 3 := by
            calc ‖ζ + Complex.I * (s : ℂ)‖ ≤ ‖ζ‖ + ‖Complex.I * (s : ℂ)‖ := norm_add_le _ _
              _ = ‖ζ‖ + |s| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ 3 := by rw [hs]; linarith
          have habs_log : |Real.log ‖ζ + Complex.I * (s : ℂ)‖| ≤ |Real.log (δ / 2)| + Real.log 3 := by
            have h1 : Real.log (δ / 2) ≤ Real.log ‖ζ + Complex.I * (s : ℂ)‖ :=
              Real.log_le_log (by positivity) hlo
            have h2 : Real.log ‖ζ + Complex.I * (s : ℂ)‖ ≤ Real.log 3 :=
              Real.log_le_log (by linarith) hhi
            rw [abs_le]
            constructor
            · linarith [neg_abs_le (Real.log (δ / 2)), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
            · linarith [abs_nonneg (Real.log (δ / 2))]
          calc ‖Complex.log (ζ + Complex.I * (s : ℂ))‖
              ≤ |Real.log ‖ζ + Complex.I * (s : ℂ)‖| + |Complex.arg (ζ + Complex.I * (s : ℂ))| := by
                simpa [Complex.log_re, Complex.log_im] using
                  Complex.norm_le_abs_re_add_abs_im (Complex.log (ζ + Complex.I * (s : ℂ)))
            _ ≤ |Real.log (δ / 2)| + Real.log 3 + π := by linarith [Complex.abs_arg_le_pi (ζ + Complex.I * (s : ℂ))]
        have hl1 : ‖Complex.log (ζ - Complex.I * (r : ℂ))‖ ≤ |Real.log (δ / 2)| + Real.log 3 + π := by
          have h1 := hlog_each (-r) (by rw [abs_neg, abs_of_pos hr0])
          simpa [Complex.ofReal_neg, mul_neg, sub_eq_add_neg] using h1
        have hl2 : ‖Complex.log (ζ + Complex.I * (r : ℂ))‖ ≤ |Real.log (δ / 2)| + Real.log 3 + π :=
          hlog_each r (abs_of_pos hr0)
        have hdiff_l : ‖Complex.log (ζ - Complex.I * (r : ℂ)) - Complex.log (ζ + Complex.I * (r : ℂ))‖ ≤
            2 * (|Real.log (δ / 2)| + Real.log 3 + π) :=
          (norm_sub_le _ _).trans (by linarith)
        have h1 := mul_le_mul (hpsi_bd ζ.im hzim_mem) hdiff_l (norm_nonneg _) hBpsi_nn
        linarith
      have hsum_bd := (norm_add_le _ _).trans (add_le_add hrem hlog_bd)
      have hζ_div : ‖ζ‖ / π ≤ 2 / π := div_le_div_of_nonneg_right hζ2 Real.pi_pos.le
      exact mul_le_mul hζ_div hsum_bd (norm_nonneg _) (by positivity)
    have htri : ‖(2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2)) -
        (2 / (π : ℂ)) * (∫ v in Ioo r 1,
          ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)) -
        (2 / (π : ℂ)) * ((∫ v in (0 : ℝ)..r, slitPsi bt Δ v : ℝ) : ℂ) +
        (ζ / (π : ℂ)) * (∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ)))‖ ≤ B_a := by
      have h1 := norm_add_le
        ((2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2)) -
          (2 / (π : ℂ)) * (∫ v in Ioo r 1,
            ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)) -
          (2 / (π : ℂ)) * ((∫ v in (0 : ℝ)..r, slitPsi bt Δ v : ℝ) : ℂ))
        ((ζ / (π : ℂ)) * (∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))))
      have h2 := norm_sub_le
        ((2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2)) -
          (2 / (π : ℂ)) * (∫ v in Ioo r 1,
            ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)))
        ((2 / (π : ℂ)) * ((∫ v in (0 : ℝ)..r, slitPsi bt Δ v : ℝ) : ℂ))
      have h3 := norm_sub_le
        ((2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2)))
        ((2 / (π : ℂ)) * (∫ v in Ioo r 1,
          ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)))
      dsimp [B_a]; linarith
    have : B_a ≤ B := by dsimp [B]; linarith [le_max_left B_a B_b]
    linarith
  · -- Case B: `1 - δ < |ζ.im|`, show `δ² ≤ ‖ζ² + v²‖` for all `v ∈ (0, 1)`
    push Not at him
    have hden_all : ∀ v ∈ Ioo (0 : ℝ) 1, δ ^ 2 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ := by
      intro v hv
      by_cases him_big : 1 + δ ≤ |ζ.im|
      · have hfac : ζ ^ 2 + (v : ℂ) ^ 2 = (ζ - Complex.I * (v : ℂ)) * (ζ + Complex.I * (v : ℂ)) := by
          ring_nf; simp [Complex.I_sq]
        rw [hfac, norm_mul]
        have h1 : δ ≤ ‖ζ - Complex.I * (v : ℂ)‖ := by
          have hle := Complex.abs_im_le_norm (ζ - Complex.I * (v : ℂ))
          simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, one_mul, zero_add] at hle
          have htri := abs_sub_abs_le_abs_sub ζ.im v
          rw [abs_of_pos hv.1] at htri; linarith [hv.2, him_big]
        have h2 : δ ≤ ‖ζ + Complex.I * (v : ℂ)‖ := by
          have hle := Complex.abs_im_le_norm (ζ + Complex.I * (v : ℂ))
          simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, one_mul, zero_add] at hle
          have htri := abs_sub_abs_le_abs_sub ζ.im (-v)
          rw [sub_neg_eq_add, abs_neg, abs_of_pos hv.1] at htri; linarith [hv.2, him_big]
        calc δ ^ 2 = δ * δ := sq δ
          _ ≤ ‖ζ - Complex.I * (v : ℂ)‖ * ‖ζ + Complex.I * (v : ℂ)‖ :=
              mul_le_mul h1 h2 hδ_pos.le (norm_nonneg _)
      · push Not at him_big
        -- `1 - δ < |ζ.im| < 1 + δ` and `‖ζ ± I‖ ≥ 2 δ` implies `δ ≤ ζ.re`
        have hcorn_each : 2 * δ ≤ ‖ζ - Complex.I‖ ∧ 2 * δ ≤ ‖ζ + Complex.I‖ := by
          have hfac : ζ ^ 2 + 1 = (ζ - Complex.I) * (ζ + Complex.I) := by ring_nf; simp [Complex.I_sq]; ring
          rw [hfac, norm_mul] at hcorn
          have hm3 : ‖ζ - Complex.I‖ ≤ 3 := by
            calc ‖ζ - Complex.I‖ ≤ ‖ζ‖ + ‖Complex.I‖ := norm_sub_le _ _
              _ = ‖ζ‖ + 1 := by simp
              _ ≤ 3 := by linarith
          have hp3 : ‖ζ + Complex.I‖ ≤ 3 := by
            calc ‖ζ + Complex.I‖ ≤ ‖ζ‖ + ‖Complex.I‖ := norm_add_le _ _
              _ = ‖ζ‖ + 1 := by simp
              _ ≤ 3 := by linarith
          constructor <;> nlinarith [norm_nonneg (ζ - Complex.I), norm_nonneg (ζ + Complex.I)]
        have hre_ge : δ ≤ ζ.re := by
          rcases le_total 0 ζ.im with h0 | h0
          · rw [abs_of_nonneg h0] at him him_big
            have htri := Complex.norm_le_abs_re_add_abs_im (ζ - Complex.I)
            simp only [Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.I_im] at htri
            rw [abs_of_pos hζ] at htri
            have : |ζ.im - 1| ≤ δ := by rw [abs_le]; constructor <;> linarith
            linarith [hcorn_each.1]
          · rw [abs_of_nonpos h0] at him him_big
            have htri := Complex.norm_le_abs_re_add_abs_im (ζ + Complex.I)
            simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im] at htri
            rw [abs_of_pos hζ] at htri
            have : |ζ.im + 1| ≤ δ := by rw [abs_le]; constructor <;> linarith
            linarith [hcorn_each.2]
        exact (pow_le_pow_left₀ hδ_pos.le hre_ge 2).trans (norm_sq_add_real_sq_ge hζ v)
    rw [(hasDerivAt_uOrigHolo (bt := bt) hΔ hζ).deriv, norm_mul, norm_neg, norm_div, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hI_le : ‖∫ v in Ioo (0 : ℝ) 1,
        ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖ ≤
        (5 / δ ^ 4) * I0 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom : IntegrableOn (fun v : ℝ => (5 / δ ^ 4) * spinL Δ (slitX A v)) (Ioo (0 : ℝ) 1) :=
        hL_int.const_mul _
      have hmeas : Measurable (fun v : ℝ =>
          ‖((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖) := by
        have hm1 : Measurable (fun v : ℝ => ((spinL Δ (slitX A v) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (measurable_spinL_slitX A Δ)
        have hc2 : Continuous (fun v : ℝ => ((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) :=
          continuous_iff_continuousAt.mpr fun v => ContinuousAt.div (by fun_prop) (by fun_prop)
            (pow_ne_zero 2 (sq_add_real_sq_ne_zero hζ v))
        exact (hm1.mul hc2.measurable).norm
      have hpt : ∀ v ∈ Ioo (0 : ℝ) 1,
          ‖((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖ ≤
            (5 / δ ^ 4) * spinL Δ (slitX A v) := by
        intro v hv
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg spinL_nonneg, norm_div, norm_pow]
        have hnum : ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ 5 := by
          calc ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ ‖(v : ℂ) ^ 2‖ + ‖ζ ^ 2‖ := norm_sub_le _ _
            _ = v ^ 2 + ‖ζ‖ ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.1.le, norm_pow]
            _ ≤ 5 := by nlinarith [hv.1, hv.2, norm_nonneg ζ]
        have hden2 : δ ^ 4 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) (hden_all v hv) 2
          linarith [show (δ ^ 2) ^ 2 = δ ^ 4 by ring]
        calc spinL Δ (slitX A v) * (‖(v : ℂ) ^ 2 - ζ ^ 2‖ / ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2)
            ≤ spinL Δ (slitX A v) * (5 / δ ^ 4) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hnum (by positivity) hden2) spinL_nonneg
          _ = (5 / δ ^ 4) * spinL Δ (slitX A v) := by ring
      calc ∫ v in Ioo (0 : ℝ) 1,
            ‖((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖
          ≤ ∫ v in Ioo (0 : ℝ) 1, (5 / δ ^ 4) * spinL Δ (slitX A v) :=
            setIntegral_mono_on
              (hdom.mono' hmeas.aestronglyMeasurable
                ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => by
                  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt v hv)))
              hdom measurableSet_Ioo hpt
        _ = (5 / δ ^ 4) * I0 := integral_const_mul _ _
    have hle : 2 / π * ‖∫ v in Ioo (0 : ℝ) 1,
        ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖ ≤ B_b := by
      calc 2 / π * _ ≤ 2 / π * ((5 / δ ^ 4) * I0) := mul_le_mul_of_nonneg_left hI_le (by positivity)
        _ = B_b := by dsimp [B_b]; ring
    have : B_b ≤ B := by dsimp [B]; linarith [le_max_right B_a B_b]
    linarith

/-- Global lower bound on `Re (spinHW bt Δ (bwMap (aOfBt bt) w))` for `0 < w.re` when
`szC1 bt Δ ≤ 0`. -/
theorem spinHW_global_lower_bound {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (hC1 : szC1 bt Δ ≤ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ w : ℂ, 0 < w.re → -M ≤ (spinHW bt Δ (bwMap (aOfBt bt) w)).re := by
  set A := aOfBt bt
  have hA : 0 < A := aOfBt_pos hbt
  obtain ⟨C_far, hCfar, hfar⟩ := deriv_uOrigB_far_strip_lower_bound hbt hΔ
  obtain ⟨C_tip, hCtip, htip⟩ := deriv_uOrigHolo_tip_lip hbt hΔ
  set ρ : ℝ := min (1 / 4) (Real.sqrt A / 2)
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  set δ₀ : ℝ := (1 + A) * Real.exp (-2 * π * (bt + 2))
  have hδ₀_pos : 0 < δ₀ := by positivity
  obtain ⟨B_mid, hBmid, hmid⟩ := deriv_uOrigHolo_bounded_away_from_corners hbt hΔ hδ₀_pos
  have hL_int : IntegrableOn (fun v : ℝ => spinL Δ (slitX A v)) (Ioo (0 : ℝ) 1) :=
    spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ
  set I0 : ℝ := ∫ v in Ioo (0 : ℝ) 1, spinL Δ (slitX A v)
  have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioo fun _ _ => spinL_nonneg
  set M_tip : ℝ := π * |szC1 bt Δ| * (1 / 4) * Real.sqrt 5 + π * (17 / 16) * C_tip * Real.sqrt 5
  set M_inf : ℝ := (5 * π / 2) * ((2 / π) * (20 / 9) * I0)
  set w_min : ℝ := min (1 / 2) (ρ / (2 * Real.sqrt A))
  have hwmin_pos : 0 < w_min := lt_min (by norm_num) (by positivity)
  set M_mid : ℝ := B_mid * (5 * π / w_min)
  set M : ℝ := max (max C_far M_tip) (max M_inf M_mid) + 1
  refine ⟨M, by positivity, fun w hw => ?_⟩
  set b := bwMap A w
  have hb_half : b ∈ halfSlitStrip bt := bwMap_mem_halfSlitStrip hbt hw
  have hb_slit : b ∈ slitStrip bt := halfSlitStrip_subset_slitStrip hb_half
  -- Since `Re ((π/3)(1 + b / csqrt(b² + Δ))) > 0`, it suffices to lower-bound `(deriv (uOrigB bt Δ) b).re`
  have hL_term_pos : 0 ≤ (((π / 3 : ℝ) : ℂ) * (1 + b / csqrt (b ^ 2 + (Δ : ℂ)))).re := by
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
    have h1 := re_div_csqrt_add_sq_pos hΔ hb_half.1
    rw [add_comm (Δ : ℂ) (b ^ 2)] at h1
    nlinarith [Real.pi_pos]
  suffices hdu : -(M - 1) ≤ (deriv (uOrigB bt Δ) b).re by
    unfold spinHW; rw [Complex.add_re]; linarith
  -- Region 1: Far strip `bt + 2 ≤ b.re`
  by_cases hfar_case : bt + 2 ≤ b.re
  · have h1 := hfar b hb_slit hfar_case
    have h2 : C_far ≤ M - 1 := by dsimp [M]; linarith [le_max_left C_far M_tip, le_max_left (max C_far M_tip) (max M_inf M_mid)]
    linarith
  push Not at hfar_case
  set ζ := zetaB A b
  have hζ_eq : ζ = (Real.sqrt A : ℂ) * w / csqrt (1 + (A : ℂ) + w ^ 2) := zetaB_bwMap hA hw
  have hζ_re : 0 < ζ.re := zetaB_re_pos hbt hb_slit
  have hchain : deriv (uOrigB bt Δ) b = deriv (uOrigHolo bt Δ) ζ * (-(π : ℂ) * (1 + ζ ^ 2) / w) := by
    rw [deriv_uOrigB_eq_chain hbt hΔ hb_slit, deriv_zetaB_bwMap hbt hw]
  have hw_ne : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  -- Region 2: Tip neighborhood `‖ζ‖ ≤ ρ`
  by_cases htip_case : ‖ζ‖ ≤ ρ
  · have hζ_le14 : ‖ζ‖ ≤ 1 / 4 := htip_case.trans (min_le_left _ _)
    have hζ_leA : ‖ζ‖ ≤ Real.sqrt A / 2 := htip_case.trans (min_le_right _ _)
    have hq_slit : 1 + (A : ℂ) + w ^ 2 ∈ Complex.slitPlane := by
      have := add_sq_mem_slitPlane (c := 1 + A) (by linarith) hw; push_cast at this; exact this
    set q := csqrt (1 + (A : ℂ) + w ^ 2)
    have hq_ne : q ≠ 0 := csqrt_ne_zero_of_slitPlane hq_slit
    have hq2 : q ^ 2 = 1 + (A : ℂ) + w ^ 2 := csqrt_sq _
    have hsA2 : ((Real.sqrt A : ℝ) : ℂ) ^ 2 = (A : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hA.le]
    have h1sub : 1 - ζ ^ 2 / (A : ℂ) = (1 + (A : ℂ)) / q ^ 2 := by
      rw [hζ_eq, div_pow, mul_pow, hsA2]
      have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
      field_simp [hAC, hq_ne]; rw [hq2]; ring
    have h1sub_le : ‖1 - ζ ^ 2 / (A : ℂ)‖ ≤ 5 / 4 := by
      calc ‖1 - ζ ^ 2 / (A : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ 2 / (A : ℂ)‖ := norm_sub_le _ _
        _ = 1 + ‖ζ‖ ^ 2 / A := by rw [norm_one, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hA.le]
        _ ≤ 5 / 4 := by
            have hsq : ‖ζ‖ ^ 2 ≤ A / 4 := by
              have h1 := pow_le_pow_left₀ (norm_nonneg _) hζ_leA 2
              rw [div_pow, Real.sq_sqrt hA.le] at h1; norm_num at h1; exact h1
            have : ‖ζ‖ ^ 2 / A ≤ 1 / 4 := by rw [div_le_iff₀ hA]; linarith
            linarith
    have hnorm1A : ‖(1 : ℂ) + (A : ℂ)‖ = 1 + A := by
      rw [show (1 : ℂ) + (A : ℂ) = ((1 + A : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hq_ge : (4 / 5) * (1 + A) ≤ ‖q‖ ^ 2 := by
      have hnorm := congrArg norm h1sub
      rw [norm_div, norm_pow, hnorm1A] at hnorm
      have hq2_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq_ne)
      rw [hnorm, div_le_iff₀ hq2_pos] at h1sub_le
      linarith
    have hratio_le : ‖ζ / w‖ ≤ Real.sqrt 5 := by
      have heq : ζ / w = (Real.sqrt A : ℂ) / q := by rw [hζ_eq]; field_simp [hw_ne, hq_ne]
      rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg A)]
      have hsq : (Real.sqrt A / ‖q‖) ^ 2 ≤ 5 := by
        rw [div_pow, Real.sq_sqrt hA.le, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hq_ne))]
        nlinarith
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    have hsplit_du : deriv (uOrigB bt Δ) b =
        ((-(π * szC1 bt Δ) : ℝ) : ℂ) * (1 / w) +
        ((-(π * szC1 bt Δ) : ℝ) : ℂ) * (ζ ^ 2 / w) +
        (-(π : ℂ) * (1 + ζ ^ 2)) * ((deriv (uOrigHolo bt Δ) ζ - (szC1 bt Δ : ℂ)) / w) := by
      rw [hchain]; push_cast; field_simp [hw_ne]; ring
    have hterm1_nn : 0 ≤ (((-(π * szC1 bt Δ) : ℝ) : ℂ) * (1 / w)).re := by
      rw [Complex.re_ofReal_mul, one_div, Complex.inv_re]
      have h1 : 0 ≤ -(π * szC1 bt Δ) := by nlinarith [Real.pi_pos]
      have h2 : 0 ≤ w.re / Complex.normSq w := div_nonneg hw.le (Complex.normSq_nonneg w)
      exact mul_nonneg h1 h2
    have hterm2_bd : ‖((-(π * szC1 bt Δ) : ℝ) : ℂ) * (ζ ^ 2 / w)‖ ≤
        π * |szC1 bt Δ| * (1 / 4) * Real.sqrt 5 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos Real.pi_pos,
        show ζ ^ 2 / w = ζ * (ζ / w) by ring, norm_mul]
      calc π * |szC1 bt Δ| * (‖ζ‖ * ‖ζ / w‖)
          ≤ π * |szC1 bt Δ| * ((1 / 4) * Real.sqrt 5) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hζ_le14 hratio_le (norm_nonneg _) (by norm_num)) (by positivity)
        _ = π * |szC1 bt Δ| * (1 / 4) * Real.sqrt 5 := by ring
    have hterm3_bd : ‖(-(π : ℂ) * (1 + ζ ^ 2)) * ((deriv (uOrigHolo bt Δ) ζ - (szC1 bt Δ : ℂ)) / w)‖ ≤
        π * (17 / 16) * C_tip * Real.sqrt 5 := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_div]
      have h1ζ : ‖1 + ζ ^ 2‖ ≤ 17 / 16 := by
        calc ‖1 + ζ ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ 2‖ := norm_add_le _ _
          _ = 1 + ‖ζ‖ ^ 2 := by rw [norm_one, norm_pow]
          _ ≤ 17 / 16 := by nlinarith [norm_nonneg ζ]
      have hlip_q : ‖deriv (uOrigHolo bt Δ) ζ - (szC1 bt Δ : ℂ)‖ / ‖w‖ ≤ C_tip * Real.sqrt 5 := by
        calc ‖deriv (uOrigHolo bt Δ) ζ - (szC1 bt Δ : ℂ)‖ / ‖w‖
            ≤ (C_tip * ‖ζ‖) / ‖w‖ := div_le_div_of_nonneg_right (htip ζ hζ_re hζ_le14) (norm_nonneg w)
          _ = C_tip * ‖ζ / w‖ := by rw [norm_div]; ring
          _ ≤ C_tip * Real.sqrt 5 := mul_le_mul_of_nonneg_left hratio_le hCtip.le
      calc π * ‖1 + ζ ^ 2‖ * (‖deriv (uOrigHolo bt Δ) ζ - (szC1 bt Δ : ℂ)‖ / ‖w‖)
          ≤ π * (17 / 16) * (C_tip * Real.sqrt 5) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1ζ Real.pi_pos.le) hlip_q (by positivity) (by positivity)
        _ = π * (17 / 16) * C_tip * Real.sqrt 5 := by ring
    rw [hsplit_du, Complex.add_re, Complex.add_re]
    have hre2 : -(π * |szC1 bt Δ| * (1 / 4) * Real.sqrt 5) ≤
        (((-(π * szC1 bt Δ) : ℝ) : ℂ) * (ζ ^ 2 / w)).re := by
      linarith [neg_abs_le (((-(π * szC1 bt Δ) : ℝ) : ℂ) * (ζ ^ 2 / w)).re,
        Complex.abs_re_le_norm (((-(π * szC1 bt Δ) : ℝ) : ℂ) * (ζ ^ 2 / w))]
    have hre3 : -(π * (17 / 16) * C_tip * Real.sqrt 5) ≤
        ((-(π : ℂ) * (1 + ζ ^ 2)) * ((deriv (uOrigHolo bt Δ) ζ - (szC1 bt Δ : ℂ)) / w)).re := by
      linarith [neg_abs_le ((-(π : ℂ) * (1 + ζ ^ 2)) * ((deriv (uOrigHolo bt Δ) ζ - (szC1 bt Δ : ℂ)) / w)).re,
        Complex.abs_re_le_norm ((-(π : ℂ) * (1 + ζ ^ 2)) * ((deriv (uOrigHolo bt Δ) ζ - (szC1 bt Δ : ℂ)) / w))]
    have hM : M_tip ≤ M - 1 := by
      dsimp [M]; linarith [le_max_right C_far M_tip, le_max_left (max C_far M_tip) (max M_inf M_mid)]
    dsimp [M_tip] at hM; linarith
  push Not at htip_case
  -- Region 3: Large `ζ` (`2 ≤ ‖ζ‖`)
  by_cases hinf_case : 2 ≤ ‖ζ‖
  · have hw_ge : 1 / 2 ≤ ‖w‖ := by
      by_contra hlt; push Not at hlt
      have hq2_ge : 3 / 4 + A ≤ ‖1 + (A : ℂ) + w ^ 2‖ := by
        have hnorm1A : ‖(1 : ℂ) + (A : ℂ)‖ = 1 + A := by
          rw [show (1 : ℂ) + (A : ℂ) = ((1 + A : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
        have htri := norm_sub_norm_le ((1 : ℂ) + (A : ℂ)) (-w ^ 2)
        rw [sub_neg_eq_add, norm_neg, norm_pow, hnorm1A] at htri
        nlinarith [norm_nonneg w]
      have hζ2_val : ‖ζ‖ ^ 2 = A * ‖w‖ ^ 2 / ‖1 + (A : ℂ) + w ^ 2‖ := by
        have hq_sq : ‖csqrt (1 + (A : ℂ) + w ^ 2)‖ ^ 2 = ‖1 + (A : ℂ) + w ^ 2‖ := by
          rw [← norm_pow, csqrt_sq]
        rw [hζ_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg A),
          div_pow, mul_pow, Real.sq_sqrt hA.le, hq_sq]
      have hζ2_lt : ‖ζ‖ ^ 2 < 4 := by
        rw [hζ2_val, div_lt_iff₀ (by linarith)]
        have hw2 : ‖w‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg w]
        nlinarith [mul_lt_mul_of_pos_left hw2 hA]
      nlinarith
    have hdu_holo : ‖deriv (uOrigHolo bt Δ) ζ‖ ≤ ((2 / π) * (20 / 9) * I0) / ‖ζ‖ ^ 2 := by
      rw [(hasDerivAt_uOrigHolo (bt := bt) hΔ hζ_re).deriv, norm_mul, norm_neg, norm_div,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hI_le : ‖∫ v in Ioo (0 : ℝ) 1,
          ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖ ≤
          ((20 / 9) / ‖ζ‖ ^ 2) * I0 := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom : IntegrableOn (fun v : ℝ => ((20 / 9) / ‖ζ‖ ^ 2) * spinL Δ (slitX A v)) (Ioo (0 : ℝ) 1) :=
          hL_int.const_mul _
        have hmeas : Measurable (fun v : ℝ =>
            ‖((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖) := by
          have hm1 : Measurable (fun v : ℝ => ((spinL Δ (slitX A v) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp (measurable_spinL_slitX A Δ)
          have hc2 : Continuous (fun v : ℝ => ((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) :=
            continuous_iff_continuousAt.mpr fun v => ContinuousAt.div (by fun_prop) (by fun_prop)
              (pow_ne_zero 2 (sq_add_real_sq_ne_zero hζ_re v))
          exact (hm1.mul hc2.measurable).norm
        have hpt : ∀ v ∈ Ioo (0 : ℝ) 1,
            ‖((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖ ≤
              ((20 / 9) / ‖ζ‖ ^ 2) * spinL Δ (slitX A v) := by
          intro v hv
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg spinL_nonneg, norm_div, norm_pow]
          have hnum : ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ (5 / 4) * ‖ζ‖ ^ 2 := by
            calc ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ ‖(v : ℂ) ^ 2‖ + ‖ζ ^ 2‖ := norm_sub_le _ _
              _ = v ^ 2 + ‖ζ‖ ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.1.le, norm_pow]
              _ ≤ (5 / 4) * ‖ζ‖ ^ 2 := by nlinarith [hv.1, hv.2]
          have hden : (3 / 4) * ‖ζ‖ ^ 2 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ := by
            have htri := norm_sub_norm_le (ζ ^ 2) (-(v : ℂ) ^ 2)
            rw [sub_neg_eq_add, norm_neg, norm_pow, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hv.1.le] at htri
            nlinarith [hv.1, hv.2]
          have hden2 : (9 / 16) * ‖ζ‖ ^ 4 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hden 2
            linarith [show ((3 / 4) * ‖ζ‖ ^ 2) ^ 2 = (9 / 16) * ‖ζ‖ ^ 4 by ring]
          have hfrac : ‖(v : ℂ) ^ 2 - ζ ^ 2‖ / ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2 ≤ (20 / 9) / ‖ζ‖ ^ 2 := by
            calc ‖(v : ℂ) ^ 2 - ζ ^ 2‖ / ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2
                ≤ ((5 / 4) * ‖ζ‖ ^ 2) / ((9 / 16) * ‖ζ‖ ^ 4) :=
                  div_le_div₀ (by positivity) hnum (by positivity) hden2
              _ = (20 / 9) / ‖ζ‖ ^ 2 := by
                  have hζ0 : ‖ζ‖ ≠ 0 := by linarith
                  field_simp [hζ0]; ring
          calc spinL Δ (slitX A v) * (‖(v : ℂ) ^ 2 - ζ ^ 2‖ / ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2)
              ≤ spinL Δ (slitX A v) * ((20 / 9) / ‖ζ‖ ^ 2) := mul_le_mul_of_nonneg_left hfrac spinL_nonneg
            _ = ((20 / 9) / ‖ζ‖ ^ 2) * spinL Δ (slitX A v) := by ring
        calc ∫ v in Ioo (0 : ℝ) 1,
              ‖((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)‖
            ≤ ∫ v in Ioo (0 : ℝ) 1, ((20 / 9) / ‖ζ‖ ^ 2) * spinL Δ (slitX A v) :=
              setIntegral_mono_on
                (hdom.mono' hmeas.aestronglyMeasurable
                  ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => by
                    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt v hv)))
                hdom measurableSet_Ioo hpt
          _ = ((20 / 9) / ‖ζ‖ ^ 2) * I0 := integral_const_mul _ _
      calc 2 / π * _ ≤ 2 / π * (((20 / 9) / ‖ζ‖ ^ 2) * I0) := mul_le_mul_of_nonneg_left hI_le (by positivity)
        _ = ((2 / π) * (20 / 9) * I0) / ‖ζ‖ ^ 2 := by ring
    have hdz_bd : ‖-(π : ℂ) * (1 + ζ ^ 2) / w‖ ≤ (5 * π / 2) * ‖ζ‖ ^ 2 := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have h1ζ : ‖1 + ζ ^ 2‖ ≤ (5 / 4) * ‖ζ‖ ^ 2 := by
        calc ‖1 + ζ ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ 2‖ := norm_add_le _ _
          _ = 1 + ‖ζ‖ ^ 2 := by rw [norm_one, norm_pow]
          _ ≤ (5 / 4) * ‖ζ‖ ^ 2 := by nlinarith
      calc π * ‖1 + ζ ^ 2‖ / ‖w‖
          ≤ π * ((5 / 4) * ‖ζ‖ ^ 2) / (1 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1ζ Real.pi_pos.le) (by norm_num) hw_ge
        _ = (5 * π / 2) * ‖ζ‖ ^ 2 := by ring
    have hnorm_tot : ‖deriv (uOrigB bt Δ) b‖ ≤ M_inf := by
      rw [hchain, norm_mul]
      calc ‖deriv (uOrigHolo bt Δ) ζ‖ * ‖-(π : ℂ) * (1 + ζ ^ 2) / w‖
          ≤ (((2 / π) * (20 / 9) * I0) / ‖ζ‖ ^ 2) * ((5 * π / 2) * ‖ζ‖ ^ 2) :=
            mul_le_mul hdu_holo hdz_bd (norm_nonneg _) (by positivity)
        _ = M_inf := by
            have hζ0 : ‖ζ‖ ≠ 0 := by linarith
            dsimp [M_inf]; field_simp [hζ0]
    have hM : M_inf ≤ M - 1 := by
      dsimp [M]; linarith [le_max_left M_inf M_mid, le_max_right (max C_far M_tip) (max M_inf M_mid)]
    linarith [neg_abs_le (deriv (uOrigB bt Δ) b).re, Complex.abs_re_le_norm (deriv (uOrigB bt Δ) b)]
  -- Region 4: `b.re < bt + 2`, `ρ < ‖ζ‖ < 2`
  push Not at hinf_case
  have hcorn : δ₀ ≤ ‖ζ ^ 2 + 1‖ := by
    rw [show ζ = zetaB A b from rfl, zetaB_sq_add_one hb_slit, norm_div, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + aOfBt bt)]
    have hch_le : ‖Complex.cosh (π * b)‖ ≤ Real.exp (π * (bt + 2)) := by
      have h1 := norm_cosh_le_exp_abs b
      rw [abs_of_pos hb_half.1] at h1
      exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfar_case.le Real.pi_pos.le))
    have hch2_le : ‖Complex.cosh (π * b)‖ ^ 2 ≤ Real.exp (2 * π * (bt + 2)) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hch_le 2
      rw [← Real.exp_nat_mul] at hsq
      have heq : ((2 : ℕ) : ℝ) * (π * (bt + 2)) = 2 * π * (bt + 2) := by push_cast; ring
      rwa [heq] at hsq
    have hch_pos : 0 < ‖Complex.cosh (π * b)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (cosh_ne_zero hb_slit.1))
    calc δ₀ = (1 + A) / Real.exp (2 * π * (bt + 2)) := by
          dsimp [δ₀]; rw [show -2 * π * (bt + 2) = -(2 * π * (bt + 2)) by ring, Real.exp_neg]; ring
      _ ≤ (1 + A) / ‖Complex.cosh (π * b)‖ ^ 2 :=
          div_le_div_of_nonneg_left (by linarith) hch_pos hch2_le
  have hw_ge : w_min ≤ ‖w‖ := by
    by_contra hlt; push Not at hlt
    have hw12 : ‖w‖ < 1 / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
    have hw_rho : ‖w‖ < ρ / (2 * Real.sqrt A) := lt_of_lt_of_le hlt (min_le_right _ _)
    have hq2_ge : 3 / 4 ≤ ‖1 + (A : ℂ) + w ^ 2‖ := by
      have hnorm1A : ‖(1 : ℂ) + (A : ℂ)‖ = 1 + A := by
        rw [show (1 : ℂ) + (A : ℂ) = ((1 + A : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      have htri := norm_sub_norm_le ((1 : ℂ) + (A : ℂ)) (-w ^ 2)
      rw [sub_neg_eq_add, norm_neg, norm_pow, hnorm1A] at htri
      nlinarith [norm_nonneg w]
    have hq_ge : 1 / 2 ≤ ‖csqrt (1 + (A : ℂ) + w ^ 2)‖ := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖csqrt (1 + (A : ℂ) + w ^ 2)‖ ^ 2 := by
        rw [← norm_pow, csqrt_sq]; linarith
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq (norm_nonneg _)] at this
    have hζ_lt : ‖ζ‖ < ρ := by
      rw [hζ_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg A)]
      calc Real.sqrt A * ‖w‖ / ‖csqrt (1 + (A : ℂ) + w ^ 2)‖
          ≤ Real.sqrt A * ‖w‖ / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hq_ge
        _ = 2 * Real.sqrt A * ‖w‖ := by ring
        _ < 2 * Real.sqrt A * (ρ / (2 * Real.sqrt A)) :=
            mul_lt_mul_of_pos_left hw_rho (by positivity)
        _ = ρ := mul_div_cancel₀ ρ (by positivity)
    linarith
  have hdu_mid := hmid ζ hζ_re hinf_case.le hcorn
  have hdz_mid : ‖-(π : ℂ) * (1 + ζ ^ 2) / w‖ ≤ 5 * π / w_min := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have h1ζ : ‖1 + ζ ^ 2‖ ≤ 5 := by
      calc ‖1 + ζ ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ 2‖ := norm_add_le _ _
        _ = 1 + ‖ζ‖ ^ 2 := by rw [norm_one, norm_pow]
        _ ≤ 5 := by nlinarith [norm_nonneg ζ]
    calc π * ‖1 + ζ ^ 2‖ / ‖w‖
        ≤ π * 5 / w_min :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1ζ Real.pi_pos.le) hwmin_pos hw_ge
      _ = 5 * π / w_min := by ring
  have hnorm_tot : ‖deriv (uOrigB bt Δ) b‖ ≤ M_mid := by
    rw [hchain, norm_mul]
    exact mul_le_mul hdu_mid hdz_mid (norm_nonneg _) hBmid.le
  have hM : M_mid ≤ M - 1 := by
    dsimp [M]; linarith [le_max_right M_inf M_mid, le_max_right (max C_far M_tip) (max M_inf M_mid)]
  linarith [neg_abs_le (deriv (uOrigB bt Δ) b).re, Complex.abs_re_le_norm (deriv (uOrigB bt Δ) b)]

/-! ### Section 3: Boundary limits of `Re (spinHW bt Δ (bwMap (aOfBt bt) w))` along `w → -i t` -/

/-- Helper: limit of `csqrt (c + w²)` as `w → -i t` (`Re w > 0`) when `t² > c`. -/
private lemma csqrt_add_sq_tendsto_of_sq_gt {c t : ℝ} (hc : 0 ≤ c) (ht : c < t ^ 2) :
    Tendsto (fun w : ℂ => csqrt ((c : ℂ) + w ^ 2)) (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
      (𝓝 ((if 0 < t then -Complex.I else Complex.I) * ((Real.sqrt (t ^ 2 - c) : ℝ) : ℂ))) := by
  have ht_ne : t ≠ 0 := by intro h; subst h; simp at ht; linarith
  have hpos : 0 < t ^ 2 - c := by linarith
  have hneg_val : -((c : ℂ) + (-Complex.I * (t : ℂ)) ^ 2) = ((t ^ 2 - c : ℝ) : ℂ) := by
    have hsq : (-Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
      rw [mul_pow, neg_sq, Complex.I_sq]; ring
    rw [hsq]; push_cast; ring
  have hcs_neg_cont : ContinuousAt (fun w : ℂ => csqrt (-((c : ℂ) + w ^ 2))) (-Complex.I * (t : ℂ)) := by
    have hslit : -((c : ℂ) + (-Complex.I * (t : ℂ)) ^ 2) ∈ Complex.slitPlane := by
      rw [hneg_val]; exact Or.inl (by rw [Complex.ofReal_re]; exact hpos)
    exact (csqrt_differentiableAt (f := fun w : ℂ => -((c : ℂ) + w ^ 2)) (by fun_prop) hslit).continuousAt
  have hcs_neg_val : csqrt (-((c : ℂ) + (-Complex.I * (t : ℂ)) ^ 2)) = ((Real.sqrt (t ^ 2 - c) : ℝ) : ℂ) := by
    rw [hneg_val, csqrt_ofReal hpos.le]
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · have hnot : ¬ 0 < t := not_lt.mpr ht_neg.le
    simp only [hnot, ↓reduceIte]
    have hlim : Tendsto (fun w : ℂ => Complex.I * csqrt (-((c : ℂ) + w ^ 2)))
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
        (𝓝 (Complex.I * ((Real.sqrt (t ^ 2 - c) : ℝ) : ℂ))) := by
      rw [← hcs_neg_val]
      exact (continuousAt_const.mul hcs_neg_cont).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    have him_ev : ∀ᶠ w : ℂ in 𝓝 (-Complex.I * (t : ℂ)), 0 < w.im := by
      have hc_im : ContinuousAt Complex.im (-Complex.I * (t : ℂ)) := Complex.continuous_im.continuousAt
      exact hc_im.eventually (lt_mem_nhds (by simp; linarith))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds him_ev] with w hw him_pos
    have hsq_im : 0 < ((c : ℂ) + w ^ 2).im := by
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, sq, Complex.mul_im]
      nlinarith
    exact (csqrt_of_im_pos hsq_im).symm
  · simp only [ht_pos, ↓reduceIte]
    have hlim : Tendsto (fun w : ℂ => -Complex.I * csqrt (-((c : ℂ) + w ^ 2)))
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
        (𝓝 (-Complex.I * ((Real.sqrt (t ^ 2 - c) : ℝ) : ℂ))) := by
      rw [← hcs_neg_val]
      exact (continuousAt_const.mul hcs_neg_cont).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    have him_ev : ∀ᶠ w : ℂ in 𝓝 (-Complex.I * (t : ℂ)), w.im < 0 := by
      have hc_im : ContinuousAt Complex.im (-Complex.I * (t : ℂ)) := Complex.continuous_im.continuousAt
      exact hc_im.eventually (gt_mem_nhds (by simp; linarith))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds him_ev] with w hw him_neg
    have hsq_im : ((c : ℂ) + w ^ 2).im < 0 := by
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, sq, Complex.mul_im]
      nlinarith
    exact (csqrt_of_im_neg hsq_im).symm

/-- On the slit (`0 < |t| < 1`), `Re (spinHW bt Δ (bwMap (aOfBt bt) w)) → 0` as `w → -i t`. -/
lemma spinHW_tendsto_slit {bt Δ t : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (ht0 : t ≠ 0) (ht1 : |t| < 1) :
    Tendsto (fun w : ℂ => (spinHW bt Δ (bwMap (aOfBt bt) w)).re)
      (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 0) := by
  set A := aOfBt bt
  have hA : 0 < A := aOfBt_pos hbt
  have ht2 : t ^ 2 < 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have h1t : 0 < 1 - t ^ 2 := by linarith
  have h1At : 0 < 1 + A - t ^ 2 := by linarith
  set v₀ : ℝ := Real.sqrt A * t / Real.sqrt (1 + A - t ^ 2)
  have hv₀_abs : |v₀| < 1 := by
    have hv2 : v₀ ^ 2 < 1 := by
      dsimp [v₀]; rw [div_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt h1At.le, div_lt_one h1At]
      nlinarith
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hv2
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
  set r : ℝ := (1 + |v₀|) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg v₀]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hv₀_lt_r : |v₀| < r := by dsimp [r]; linarith
  -- Limit of `bwMap A w` is `x₀ = slitX A v₀ > bt`
  set x₀ : ℝ := slitX A v₀
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hbt (slitX_ge_bt hbt hv₀_abs)
  have hp_val : (1 : ℂ) + (-Complex.I * (t : ℂ)) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) := by
    have hsq : (-Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
      rw [mul_pow, neg_sq, Complex.I_sq]; ring
    rw [hsq]; push_cast; ring
  have hq_val : 1 + (A : ℂ) + (-Complex.I * (t : ℂ)) ^ 2 = ((1 + A - t ^ 2 : ℝ) : ℂ) := by
    have hsq : (-Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
      rw [mul_pow, neg_sq, Complex.I_sq]; ring
    rw [hsq]; push_cast; ring
  have hbw_cont : ContinuousAt (bwMap A) (-Complex.I * (t : ℂ)) := by
    have hp_slit : (1 : ℂ) + (-Complex.I * (t : ℂ)) ^ 2 ∈ Complex.slitPlane := by
      rw [hp_val]; exact Or.inl (by rw [Complex.ofReal_re]; exact h1t)
    have hq_slit : 1 + (A : ℂ) + (-Complex.I * (t : ℂ)) ^ 2 ∈ Complex.slitPlane := by
      rw [hq_val]; exact Or.inl (by rw [Complex.ofReal_re]; exact h1At)
    have hp_d := (csqrt_differentiableAt (f := fun w : ℂ => 1 + w ^ 2) (by fun_prop) hp_slit).continuousAt
    have hq_d := (csqrt_differentiableAt (f := fun w : ℂ => 1 + (A : ℂ) + w ^ 2) (by fun_prop) hq_slit).continuousAt
    have hR_val : (csqrt (1 + (A : ℂ) + (-Complex.I * (t : ℂ)) ^ 2) + (Real.sqrt A : ℂ)) /
        csqrt (1 + (-Complex.I * (t : ℂ)) ^ 2) =
        (((Real.sqrt (1 + A - t ^ 2) + Real.sqrt A) / Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) := by
      rw [hp_val, hq_val, csqrt_ofReal h1t.le, csqrt_ofReal h1At.le]; push_cast; rfl
    have hR_slit : (csqrt (1 + (A : ℂ) + (-Complex.I * (t : ℂ)) ^ 2) + (Real.sqrt A : ℂ)) /
        csqrt (1 + (-Complex.I * (t : ℂ)) ^ 2) ∈ Complex.slitPlane := by
      rw [hR_val]; exact Or.inl (by simp; positivity)
    have hR_c : ContinuousAt (fun z : ℂ =>
        (csqrt (1 + (A : ℂ) + z ^ 2) + (Real.sqrt A : ℂ)) / csqrt (1 + z ^ 2)) (-Complex.I * (t : ℂ)) :=
      (hq_d.add (continuousAt_const (y := (Real.sqrt A : ℂ)))).div hp_d (csqrt_ne_zero_of_slitPlane hp_slit)
    have hlog_c : ContinuousAt (fun z : ℂ =>
        Complex.log ((csqrt (1 + (A : ℂ) + z ^ 2) + (Real.sqrt A : ℂ)) / csqrt (1 + z ^ 2)))
        (-Complex.I * (t : ℂ)) :=
      ContinuousAt.comp (g := Complex.log)
        (f := fun z : ℂ => (csqrt (1 + (A : ℂ) + z ^ 2) + (Real.sqrt A : ℂ)) / csqrt (1 + z ^ 2))
        (Complex.differentiableAt_log hR_slit).continuousAt hR_c
    exact hlog_c.div_const _
  have hbw_val : bwMap A (-Complex.I * (t : ℂ)) = (x₀ : ℂ) := by
    unfold bwMap
    rw [hp_val, hq_val, csqrt_ofReal h1t.le, csqrt_ofReal h1At.le]
    set R := (Real.sqrt (1 + A - t ^ 2) + Real.sqrt A) / Real.sqrt (1 - t ^ 2)
    have hR_pos : 0 < R := by positivity
    have hcast : (((Real.sqrt (1 + A - t ^ 2) : ℝ) : ℂ) + (Real.sqrt A : ℂ)) /
        ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) = (R : ℂ) := by dsimp [R]; push_cast; rfl
    rw [hcast, ← Complex.ofReal_log hR_pos.le]
    have hlog_eq : Real.log R / π = x₀ := by
      have hmul_eq : Real.log R = π * x₀ := by
        apply Real.sinh_strictMono.injective
        have hsh_x₀ : Real.sinh (π * x₀) = Real.sqrt ((A + v₀ ^ 2) / (1 - v₀ ^ 2)) := sinh_slitX
        have hv₀2 : v₀ ^ 2 = A * t ^ 2 / (1 + A - t ^ 2) := by
          dsimp [v₀]; rw [div_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt h1At.le]
        have hquot : (A + v₀ ^ 2) / (1 - v₀ ^ 2) = A / (1 - t ^ 2) := by
          rw [hv₀2]
          have h1v : 1 - A * t ^ 2 / (1 + A - t ^ 2) = (1 + A) * (1 - t ^ 2) / (1 + A - t ^ 2) := by
            field_simp [h1At.ne']; ring
          have hAv : A + A * t ^ 2 / (1 + A - t ^ 2) = A * (1 + A) / (1 + A - t ^ 2) := by
            field_simp [h1At.ne']; ring
          rw [hAv, h1v]
          have h1A : 1 + A ≠ 0 := by linarith
          field_simp [h1At.ne', h1t.ne', h1A]
        rw [hsh_x₀, hquot, Real.sqrt_div hA.le, Real.sinh_eq, Real.exp_log hR_pos, Real.exp_neg,
          Real.exp_log hR_pos]
        have hRinv : R⁻¹ = (Real.sqrt (1 + A - t ^ 2) - Real.sqrt A) / Real.sqrt (1 - t ^ 2) := by
          dsimp [R]
          have hprod : (Real.sqrt (1 + A - t ^ 2) + Real.sqrt A) *
              (Real.sqrt (1 + A - t ^ 2) - Real.sqrt A) = 1 - t ^ 2 := by
            have h1 := Real.sq_sqrt h1At.le
            have h2 := Real.sq_sqrt hA.le
            nlinarith
          have hs1 : Real.sqrt (1 + A - t ^ 2) + Real.sqrt A ≠ 0 := by positivity
          have hs2 : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
          have hsq2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
          rw [inv_div]
          field_simp [hs1, hs2]
          linarith
        rw [hRinv]; dsimp [R]; ring
      rw [hmul_eq]; field_simp [Real.pi_pos.ne']
    have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    rw [← hlog_eq]; push_cast; rfl
  -- Limit of `ζ = zetaB A (bwMap A w)` is `-I * v₀`
  have hζ_tend : Tendsto (fun w : ℂ => zetaB A (bwMap A w))
      (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (v₀ : ℂ))) := by
    have hq_slit : 1 + (A : ℂ) + (-Complex.I * (t : ℂ)) ^ 2 ∈ Complex.slitPlane := by
      rw [hq_val]; exact Or.inl (by rw [Complex.ofReal_re]; exact h1At)
    have hc : ContinuousAt (fun w : ℂ => (Real.sqrt A : ℂ) * w / csqrt (1 + (A : ℂ) + w ^ 2))
        (-Complex.I * (t : ℂ)) :=
      (continuousAt_const.mul continuousAt_id).div
        (csqrt_differentiableAt (f := fun w : ℂ => 1 + (A : ℂ) + w ^ 2) (by fun_prop) hq_slit).continuousAt
        (csqrt_ne_zero_of_slitPlane hq_slit)
    have hval : (Real.sqrt A : ℂ) * (-Complex.I * (t : ℂ)) /
        csqrt (1 + (A : ℂ) + (-Complex.I * (t : ℂ)) ^ 2) = -Complex.I * (v₀ : ℂ) := by
      rw [hq_val, csqrt_ofReal h1At.le]; dsimp [v₀]; push_cast; ring
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← hval]
      refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (zetaB_bwMap hA hw).symm
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact zetaB_re_pos hbt (halfSlitStrip_subset_slitStrip (bwMap_mem_halfSlitStrip hbt hw))
  -- Limit of `Im (deriv (uOrigHolo bt Δ) ζ)` as `ζ → -I * v₀` within `{0 < ζ.re}` is `-v₀ * slitPsi bt Δ v₀`
  have him_holo : Tendsto (fun ζ : ℂ => (deriv (uOrigHolo bt Δ) ζ).im)
      (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (v₀ : ℂ))) (𝓝 (-(v₀ * slitPsi bt Δ v₀))) := by
    obtain ⟨L, hL, hlip⟩ := slitPsi_lipschitzOn hbt hΔ hr0 hr1
    have hpsi_cont := continuousOn_slitPsi hbt hΔ hr0 hr1
    have h1_tend : Tendsto (fun ζ : ℂ =>
        ((2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2))).im)
        (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (v₀ : ℂ))) (𝓝 0) := by
      have hden_ne : (-Complex.I * (v₀ : ℂ)) ^ 2 + (r : ℂ) ^ 2 ≠ 0 := by
        have heq : (-Complex.I * (v₀ : ℂ)) ^ 2 + (r : ℂ) ^ 2 = ((r ^ 2 - v₀ ^ 2 : ℝ) : ℂ) := by
          have hsq : (-Complex.I * (v₀ : ℂ)) ^ 2 = -((v₀ : ℂ) ^ 2) := by
            rw [mul_pow, neg_sq, Complex.I_sq]; ring
          rw [hsq]; push_cast; ring
        rw [heq]; exact Complex.ofReal_ne_zero.mpr (by nlinarith [sq_abs v₀, abs_nonneg v₀])
      have hc : ContinuousAt (fun ζ : ℂ =>
          ((2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / (ζ ^ 2 + (r : ℂ) ^ 2))).im)
          (-Complex.I * (v₀ : ℂ)) :=
        Complex.continuous_im.continuousAt.comp
          (continuousAt_const.mul (continuousAt_const.div (by fun_prop) hden_ne))
      have hval : ((2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) *
          ((r : ℂ) / ((-Complex.I * (v₀ : ℂ)) ^ 2 + (r : ℂ) ^ 2))).im = 0 := by
        have heq : (-Complex.I * (v₀ : ℂ)) ^ 2 + (r : ℂ) ^ 2 = ((r ^ 2 - v₀ ^ 2 : ℝ) : ℂ) := by
          have hsq : (-Complex.I * (v₀ : ℂ)) ^ 2 = -((v₀ : ℂ) ^ 2) := by
            rw [mul_pow, neg_sq, Complex.I_sq]; ring
          rw [hsq]; push_cast; ring
        rw [heq]
        have hreal : (2 / (π : ℂ)) * ((spinL Δ (slitX A r) : ℝ) : ℂ) * ((r : ℂ) / ((r ^ 2 - v₀ ^ 2 : ℝ) : ℂ)) =
            ((2 / π * spinL Δ (slitX A r) * (r / (r ^ 2 - v₀ ^ 2)) : ℝ) : ℂ) := by push_cast; rfl
        rw [hreal, Complex.ofReal_im]
      rw [← hval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2_tend : Tendsto (fun ζ : ℂ =>
        ((2 / (π : ℂ)) * ∫ v in Ioo r 1,
          ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)).im)
        (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (v₀ : ℂ))) (𝓝 0) := by
      set δr : ℝ := (r - |v₀|) / 2
      have hδr : 0 < δr := by dsimp [δr]; linarith
      have hL_r1 : IntegrableOn (fun v : ℝ => spinL Δ (slitX A v)) (Ioo r 1) :=
        (spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ).mono_set (fun v hv => ⟨hr0.trans hv.1, hv.2⟩)
      have hcont_int : Tendsto (fun ζ : ℂ => ∫ v in Ioo r 1,
          ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2))
          (𝓝 (-Complex.I * (v₀ : ℂ)))
          (𝓝 (∫ v in Ioo r 1,
            ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - (-Complex.I * (v₀ : ℂ)) ^ 2) /
              ((-Complex.I * (v₀ : ℂ)) ^ 2 + (v : ℂ) ^ 2) ^ 2))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun v => (5 / δr ^ 4) * spinL Δ (slitX A v)) ?_ ?_ (hL_r1.const_mul _) ?_
        · filter_upwards [Metric.ball_mem_nhds (-Complex.I * (v₀ : ℂ)) hδr] with ζ hζb
          have hm1 : Measurable (fun v : ℝ => ((spinL Δ (slitX A v) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp (measurable_spinL_slitX A Δ)
          have hm2 : Measurable (fun v : ℝ => ((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) := by
            have h1 : Measurable (fun v : ℝ => (v : ℂ) ^ 2 - ζ ^ 2) :=
              (Complex.continuous_ofReal.pow 2).measurable.sub measurable_const
            have h2 : Measurable (fun v : ℝ => (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) :=
              (measurable_const.add (Complex.continuous_ofReal.pow 2).measurable).pow_const 2
            exact h1.div h2
          exact (hm1.mul hm2).aestronglyMeasurable
        · filter_upwards [Metric.ball_mem_nhds (-Complex.I * (v₀ : ℂ)) (lt_min hδr zero_lt_one)] with ζ hζb
          refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_)
          have hdist : ‖ζ - (-Complex.I * (v₀ : ℂ))‖ < δr := by
            rw [Metric.mem_ball, dist_eq_norm] at hζb
            exact hζb.trans_le (min_le_left _ _)
          have hζ_norm : ‖ζ‖ ≤ 2 := by
            have h1 : ‖ζ - (-Complex.I * (v₀ : ℂ))‖ < 1 := by
              rw [Metric.mem_ball, dist_eq_norm] at hζb
              exact hζb.trans_le (min_le_right _ _)
            have h2 : ‖-Complex.I * (v₀ : ℂ)‖ = |v₀| := by simp
            calc ‖ζ‖ = ‖(ζ - (-Complex.I * (v₀ : ℂ))) + (-Complex.I * (v₀ : ℂ))‖ := by ring_nf
              _ ≤ ‖ζ - (-Complex.I * (v₀ : ℂ))‖ + ‖-Complex.I * (v₀ : ℂ)‖ := norm_add_le _ _
              _ ≤ 2 := by linarith
          have him_close : |ζ.im - (-v₀)| < δr := by
            have h1 := Complex.abs_im_le_norm (ζ - (-Complex.I * (v₀ : ℂ)))
            simpa using h1.trans_lt hdist
          have hden_ge : δr ^ 2 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ := by
            have hfac : ζ ^ 2 + (v : ℂ) ^ 2 = (ζ - Complex.I * (v : ℂ)) * (ζ + Complex.I * (v : ℂ)) := by
              ring_nf; simp [Complex.I_sq]
            rw [hfac, norm_mul]
            have h1 : δr ≤ ‖ζ - Complex.I * (v : ℂ)‖ := by
              have hle := Complex.abs_im_le_norm (ζ - Complex.I * (v : ℂ))
              simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
                Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add] at hle
              have hcl := abs_lt.mp him_close
              have : -(ζ.im - v) ≤ |ζ.im - v| := neg_le_abs _
              have : -v₀ ≤ |v₀| := neg_le_abs _
              dsimp [δr] at hcl ⊢; linarith [hv.1]
            have h2 : δr ≤ ‖ζ + Complex.I * (v : ℂ)‖ := by
              have hle := Complex.abs_im_le_norm (ζ + Complex.I * (v : ℂ))
              simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
                Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add] at hle
              have hcl := abs_lt.mp him_close
              have : ζ.im + v ≤ |ζ.im + v| := le_abs_self _
              have : v₀ ≤ |v₀| := le_abs_self _
              dsimp [δr] at hcl ⊢; linarith [hv.1]
            calc δr ^ 2 = δr * δr := sq δr
              _ ≤ ‖ζ - Complex.I * (v : ℂ)‖ * ‖ζ + Complex.I * (v : ℂ)‖ :=
                  mul_le_mul h1 h2 hδr.le (norm_nonneg _)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg spinL_nonneg, norm_div, norm_pow]
          have hnum : ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ 5 := by
            calc ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ ‖(v : ℂ) ^ 2‖ + ‖ζ ^ 2‖ := norm_sub_le _ _
              _ = v ^ 2 + ‖ζ‖ ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hr0.trans hv.1).le, norm_pow]
              _ ≤ 5 := by nlinarith [hr0.trans hv.1, hv.2, norm_nonneg ζ]
          have hden2 : δr ^ 4 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hden_ge 2
            linarith [show (δr ^ 2) ^ 2 = δr ^ 4 by ring]
          calc spinL Δ (slitX A v) * (‖(v : ℂ) ^ 2 - ζ ^ 2‖ / ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2)
              ≤ spinL Δ (slitX A v) * (5 / δr ^ 4) :=
                mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hnum (by positivity) hden2) spinL_nonneg
            _ = (5 / δr ^ 4) * spinL Δ (slitX A v) := by ring
        · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_)
          have hden_ne : ((-Complex.I * (v₀ : ℂ)) ^ 2 + (v : ℂ) ^ 2) ^ 2 ≠ 0 := by
            have heq : (-Complex.I * (v₀ : ℂ)) ^ 2 + (v : ℂ) ^ 2 = ((v ^ 2 - v₀ ^ 2 : ℝ) : ℂ) := by
              have hsq : (-Complex.I * (v₀ : ℂ)) ^ 2 = -((v₀ : ℂ) ^ 2) := by
                rw [mul_pow, neg_sq, Complex.I_sq]; ring
              rw [hsq]; push_cast; ring
            rw [heq]
            refine pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ?_)
            have : v₀ ^ 2 < v ^ 2 := by rw [← sq_abs v₀]; nlinarith [hv.1, abs_nonneg v₀]
            linarith
          have hc : ContinuousAt (fun ζ : ℂ =>
              ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2))
              (-Complex.I * (v₀ : ℂ)) :=
            continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) hden_ne)
          exact hc.tendsto
      have hlim_im := (Complex.continuous_im.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (2 / (π : ℂ)))).mul hcont_int)).mono_left
        (nhdsWithin_le_nhds (s := {ζ : ℂ | 0 < ζ.re}))
      have hval_im : ((2 / (π : ℂ)) * ∫ v in Ioo r 1,
          ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - (-Complex.I * (v₀ : ℂ)) ^ 2) /
            ((-Complex.I * (v₀ : ℂ)) ^ 2 + (v : ℂ) ^ 2) ^ 2)).im = 0 := by
        have hreal : ∫ v in Ioo r 1,
            ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - (-Complex.I * (v₀ : ℂ)) ^ 2) /
              ((-Complex.I * (v₀ : ℂ)) ^ 2 + (v : ℂ) ^ 2) ^ 2) =
            ((∫ v in Ioo r 1, spinL Δ (slitX A v) * ((v ^ 2 + v₀ ^ 2) / (v ^ 2 - v₀ ^ 2) ^ 2) : ℝ) : ℂ) := by
          trans (∫ v in Ioo r 1, ((spinL Δ (slitX A v) * ((v ^ 2 + v₀ ^ 2) / (v ^ 2 - v₀ ^ 2) ^ 2) : ℝ) : ℂ))
          · refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
            have hsq : (-Complex.I * (v₀ : ℂ)) ^ 2 = -((v₀ : ℂ) ^ 2) := by
              rw [mul_pow, neg_sq, Complex.I_sq]; ring
            rw [hsq]; push_cast; ring
          · exact integral_ofReal
        rw [hreal, show (2 / (π : ℂ)) = ((2 / π : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
          Complex.ofReal_im]
      rwa [hval_im] at hlim_im
    have h4_tend : Tendsto (fun ζ : ℂ =>
        ((ζ / (π : ℂ)) * ∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))).im)
        (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (v₀ : ℂ))) (𝓝 (-(v₀ * slitPsi bt Δ v₀))) := by
      -- Split `ψ(v) = ψ(ζ.im) + (ψ(v) - ψ(ζ.im))`
      have hrem_tend : Tendsto (fun ζ : ℂ =>
          ((ζ / (π : ℂ)) * ∫ v in (-r : ℝ)..r,
            ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))).im)
          (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (v₀ : ℂ))) (𝓝 0) := by
        have hI_tend : Tendsto (fun ζ : ℂ =>
            ∫ v in Ioc (-r) r,
              ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ)))
            (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (v₀ : ℂ)))
            (𝓝 (∫ v in Ioc (-r) r,
              Complex.I * (((slitPsi bt Δ v - slitPsi bt Δ (-v₀)) / (v + v₀) : ℝ) : ℂ))) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun _ => L) ?_ ?_
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
          · filter_upwards [self_mem_nhdsWithin] with ζ hζ
            have hm1 : ContinuousOn (fun v : ℝ =>
                ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))) (Icc (-r) r) := by
              intro v hv
              have hne : ζ - Complex.I * (v : ℂ) ≠ 0 := by
                intro h; have := congrArg Complex.re h; simp at this; linarith
              exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
                ((hpsi_cont v hv).sub continuousWithinAt_const)).div
                ((by fun_prop : ContinuousAt (fun t : ℝ => ζ - Complex.I * (t : ℂ)) v).continuousWithinAt) hne
            exact (hm1.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
          · have hzim_ev : ∀ᶠ ζ : ℂ in 𝓝 (-Complex.I * (v₀ : ℂ)), ζ.im ∈ Icc (-r) r := by
              have hopen : IsOpen {ζ : ℂ | ζ.im ∈ Ioo (-r) r} :=
                isOpen_Ioo.preimage Complex.continuous_im
              have hmem : (-Complex.I * (v₀ : ℂ)).im ∈ Ioo (-r) r := by
                simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im,
                  mul_zero, Complex.neg_im, Complex.I_im, Complex.ofReal_re, neg_mul, one_mul]
                have := abs_lt.mp hv₀_lt_r; constructor <;> linarith
              filter_upwards [hopen.mem_nhds hmem] with ζ hζ; exact Ioo_subset_Icc_self hζ
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hzim_ev] with ζ hζ hzim
            refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ?_)
            have hv_mem : v ∈ Icc (-r) r := Ioc_subset_Icc_self hv
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
            have hden_ge : |v - ζ.im| ≤ ‖ζ - Complex.I * (v : ℂ)‖ := by
              have him1 : (ζ - Complex.I * (v : ℂ)).im = ζ.im - v := by simp
              calc |v - ζ.im| = |ζ.im - v| := abs_sub_comm _ _
                _ = |(ζ - Complex.I * (v : ℂ)).im| := by rw [him1]
                _ ≤ ‖ζ - Complex.I * (v : ℂ)‖ := Complex.abs_im_le_norm _
            have hden_pos : 0 < ‖ζ - Complex.I * (v : ℂ)‖ := by
              rw [norm_pos_iff]; intro h; have := congrArg Complex.re h; simp at this; linarith
            calc |slitPsi bt Δ v - slitPsi bt Δ ζ.im| / ‖ζ - Complex.I * (v : ℂ)‖
                ≤ (L * |v - ζ.im|) / ‖ζ - Complex.I * (v : ℂ)‖ :=
                  div_le_div_of_nonneg_right (hlip v hv_mem ζ.im hzim) hden_pos.le
              _ ≤ (L * ‖ζ - Complex.I * (v : ℂ)‖) / ‖ζ - Complex.I * (v : ℂ)‖ :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hden_ge hL.le) hden_pos.le
              _ = L := mul_div_cancel_right₀ L hden_pos.ne'
          · have hnull : volume ({-v₀} : Set ℝ) = 0 := volume_singleton
            filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hnull)] with v hv
            have hne_v : v + v₀ ≠ 0 := by intro h; apply hv; simp; linarith
            have hden_ne : (-Complex.I * (v₀ : ℂ)) - Complex.I * (v : ℂ) ≠ 0 := by
              have heq : (-Complex.I * (v₀ : ℂ)) - Complex.I * (v : ℂ) = -Complex.I * ((v + v₀ : ℝ) : ℂ) := by
                push_cast; ring
              rw [heq]
              exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hne_v)
            have hval : ((slitPsi bt Δ v - slitPsi bt Δ (-v₀) : ℝ) : ℂ) /
                ((-Complex.I * (v₀ : ℂ)) - Complex.I * (v : ℂ)) =
                Complex.I * (((slitPsi bt Δ v - slitPsi bt Δ (-v₀)) / (v + v₀) : ℝ) : ℂ) := by
              have heq : (-Complex.I * (v₀ : ℂ)) - Complex.I * (v : ℂ) = -Complex.I * ((v + v₀ : ℝ) : ℂ) := by
                push_cast; ring
              rw [heq]; push_cast
              have hneC : (v : ℂ) + (v₀ : ℂ) ≠ 0 := by exact_mod_cast hne_v
              field_simp [hneC, Complex.I_ne_zero]
              simp [Complex.I_sq]
            rw [← hval]
            have hpsi_c : ContinuousAt (slitPsi bt Δ) (-v₀) :=
              hpsi_cont.continuousAt (Icc_mem_nhds (by linarith [(abs_lt.mp hv₀_lt_r).2])
                (by linarith [(abs_lt.mp hv₀_lt_r).1]))
            have hnum_t : Tendsto (fun ζ : ℂ => ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ))
                (𝓝 (-Complex.I * (v₀ : ℂ))) (𝓝 ((slitPsi bt Δ v - slitPsi bt Δ (-v₀) : ℝ) : ℂ)) := by
              have hc : ContinuousAt (fun ζ : ℂ => ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ))
                  (-Complex.I * (v₀ : ℂ)) := by
                have him_val : (-Complex.I * (v₀ : ℂ)).im = -v₀ := by simp
                have h1 : ContinuousAt (fun ζ : ℂ => slitPsi bt Δ ζ.im) (-Complex.I * (v₀ : ℂ)) :=
                  ContinuousAt.comp (g := slitPsi bt Δ) (by rw [him_val]; exact hpsi_c) Complex.continuous_im.continuousAt
                exact Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.sub h1)
              simpa using hc.tendsto
            have hden_t : Tendsto (fun ζ : ℂ => ζ - Complex.I * (v : ℂ))
                (𝓝 (-Complex.I * (v₀ : ℂ))) (𝓝 ((-Complex.I * (v₀ : ℂ)) - Complex.I * (v : ℂ))) :=
              (continuousAt_id.sub continuousAt_const).tendsto
            exact (hnum_t.div hden_t hden_ne).mono_left nhdsWithin_le_nhds
        have hmul_tend := (tendsto_id.div_const (π : ℂ) |>.mono_left
          (nhdsWithin_le_nhds (s := {ζ : ℂ | 0 < ζ.re}))).mul hI_tend
        have him_mul := Complex.continuous_im.continuousAt.tendsto.comp hmul_tend
        have hlim_zero : ((-Complex.I * (v₀ : ℂ)) / (π : ℂ) *
            ∫ v in Ioc (-r) r, Complex.I * (((slitPsi bt Δ v - slitPsi bt Δ (-v₀)) / (v + v₀) : ℝ) : ℂ)).im = 0 := by
          have hofR : ∫ v in Ioc (-r) r, (((slitPsi bt Δ v - slitPsi bt Δ (-v₀)) / (v + v₀) : ℝ) : ℂ) =
              ((∫ v in Ioc (-r) r, (slitPsi bt Δ v - slitPsi bt Δ (-v₀)) / (v + v₀) : ℝ) : ℂ) :=
            integral_ofReal
          rw [integral_const_mul, hofR]
          set J : ℝ := ∫ v in Ioc (-r) r, (slitPsi bt Δ v - slitPsi bt Δ (-v₀)) / (v + v₀)
          have hreal : (-Complex.I * (v₀ : ℂ)) / (π : ℂ) * (Complex.I * (J : ℂ)) =
              ((v₀ / π * J : ℝ) : ℂ) := by
            push_cast
            have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
            field_simp [hpiC]; ring_nf; simp [Complex.I_sq]
          rw [hreal, Complex.ofReal_im]
        rw [hlim_zero] at him_mul
        refine him_mul.congr' (Eventually.of_forall fun ζ => ?_)
        dsimp only [Function.comp_def, id_eq]
        rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
      -- Log term: `((ζ / π) * ψ(ζ.im) * I * (log(ζ - I r) - log(ζ + I r))).im → -(v₀ * slitPsi bt Δ v₀)`
      have hlog_tend : Tendsto (fun ζ : ℂ =>
          ((ζ / (π : ℂ)) * (((slitPsi bt Δ ζ.im : ℝ) : ℂ) *
            ∫ v in (-r : ℝ)..r, (1 : ℂ) / (ζ - Complex.I * (v : ℂ)))).im)
          (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (v₀ : ℂ))) (𝓝 (-(v₀ * slitPsi bt Δ v₀))) := by
        have hrpv : 0 < r + v₀ := by linarith [(abs_lt.mp hv₀_lt_r).1]
        have hrmv : 0 < r - v₀ := by linarith [(abs_lt.mp hv₀_lt_r).2]
        have hlog1 : Tendsto (fun ζ : ℂ => Complex.log (ζ - Complex.I * (r : ℂ)))
            (𝓝 (-Complex.I * (v₀ : ℂ)))
            (𝓝 ((Real.log (r + v₀) : ℂ) - ((π / 2 : ℝ) : ℂ) * Complex.I)) := by
          have hval : (-Complex.I * (v₀ : ℂ)) - Complex.I * (r : ℂ) = -Complex.I * ((r + v₀ : ℝ) : ℂ) := by
            push_cast; ring
          have hslit : (-Complex.I * (v₀ : ℂ)) - Complex.I * (r : ℂ) ∈ Complex.slitPlane := by
            rw [hval]; refine Or.inr ?_
            rw [Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im]
            linarith
          have hc : ContinuousAt (fun ζ : ℂ => Complex.log (ζ - Complex.I * (r : ℂ))) (-Complex.I * (v₀ : ℂ)) :=
            ContinuousAt.comp (g := Complex.log) (Complex.differentiableAt_log hslit).continuousAt
              (continuousAt_id.sub continuousAt_const)
          have hlog_v : Complex.log (-Complex.I * ((r + v₀ : ℝ) : ℂ)) =
              (Real.log (r + v₀) : ℂ) - ((π / 2 : ℝ) : ℂ) * Complex.I := by
            have heq : -Complex.I * ((r + v₀ : ℝ) : ℂ) = ((r + v₀ : ℝ) : ℂ) * (-Complex.I) := by ring
            rw [heq]
            apply Complex.ext
            · rw [Complex.log_re, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpv.le,
                norm_neg, Complex.norm_I, mul_one]
              simp
            · rw [Complex.log_im, Complex.arg_real_mul (-Complex.I) hrpv, Complex.arg_neg_I]
              simp
          rw [← hlog_v, ← hval]; exact hc.tendsto
        have hlog2 : Tendsto (fun ζ : ℂ => Complex.log (ζ + Complex.I * (r : ℂ)))
            (𝓝 (-Complex.I * (v₀ : ℂ)))
            (𝓝 ((Real.log (r - v₀) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I)) := by
          have hval : (-Complex.I * (v₀ : ℂ)) + Complex.I * (r : ℂ) = Complex.I * ((r - v₀ : ℝ) : ℂ) := by
            push_cast; ring
          have hslit : (-Complex.I * (v₀ : ℂ)) + Complex.I * (r : ℂ) ∈ Complex.slitPlane := by
            rw [hval]; refine Or.inr ?_
            rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
            linarith
          have hc : ContinuousAt (fun ζ : ℂ => Complex.log (ζ + Complex.I * (r : ℂ))) (-Complex.I * (v₀ : ℂ)) :=
            ContinuousAt.comp (g := Complex.log) (Complex.differentiableAt_log hslit).continuousAt
              (continuousAt_id.add continuousAt_const)
          have hlog_v : Complex.log (Complex.I * ((r - v₀ : ℝ) : ℂ)) =
              (Real.log (r - v₀) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
            have heq : Complex.I * ((r - v₀ : ℝ) : ℂ) = ((r - v₀ : ℝ) : ℂ) * Complex.I := by ring
            rw [heq]
            apply Complex.ext
            · rw [Complex.log_re, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrmv.le,
                Complex.norm_I, mul_one]
              simp
            · rw [Complex.log_im, Complex.arg_real_mul Complex.I hrmv, Complex.arg_I]
              simp
          rw [← hlog_v, ← hval]; exact hc.tendsto
        have hpsi_t : Tendsto (fun ζ : ℂ => ((slitPsi bt Δ ζ.im : ℝ) : ℂ))
            (𝓝 (-Complex.I * (v₀ : ℂ))) (𝓝 ((slitPsi bt Δ v₀ : ℝ) : ℂ)) := by
          have hpsi_c : ContinuousAt (slitPsi bt Δ) (-v₀) :=
            hpsi_cont.continuousAt (Icc_mem_nhds (by linarith [(abs_lt.mp hv₀_lt_r).2])
              (by linarith [(abs_lt.mp hv₀_lt_r).1]))
          have him_val : (-Complex.I * (v₀ : ℂ)).im = -v₀ := by simp
          have h1 : ContinuousAt (fun ζ : ℂ => slitPsi bt Δ ζ.im) (-Complex.I * (v₀ : ℂ)) :=
            ContinuousAt.comp (g := slitPsi bt Δ) (by rw [him_val]; exact hpsi_c) Complex.continuous_im.continuousAt
          have := (Complex.continuous_ofReal.continuousAt.comp h1).tendsto
          simpa [Function.comp_def, him_val, slitPsi_neg] using this
        have hprod := ((tendsto_id.div_const (π : ℂ)).mul
          (hpsi_t.mul ((tendsto_const_nhds (x := Complex.I)).mul (hlog1.sub hlog2)))).mono_left
          (nhdsWithin_le_nhds (s := {ζ : ℂ | 0 < ζ.re}))
        have him_p := Complex.continuous_im.continuousAt.tendsto.comp hprod
        have hval_im : ((-Complex.I * (v₀ : ℂ)) / (π : ℂ) *
            (((slitPsi bt Δ v₀ : ℝ) : ℂ) *
              (Complex.I * (((Real.log (r + v₀) : ℂ) - ((π / 2 : ℝ) : ℂ) * Complex.I) -
                ((Real.log (r - v₀) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I))))).im =
            -(v₀ * slitPsi bt Δ v₀) := by
          have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
          have hinner : Complex.I * (((Real.log (r + v₀) : ℂ) - ((π / 2 : ℝ) : ℂ) * Complex.I) -
              ((Real.log (r - v₀) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I)) =
              (π : ℂ) + Complex.I * ((Real.log (r + v₀) - Real.log (r - v₀) : ℝ) : ℂ) := by
            push_cast; ring_nf; simp [Complex.I_sq]
          rw [hinner]
          have hsimp : (-Complex.I * (v₀ : ℂ)) / (π : ℂ) * (((slitPsi bt Δ v₀ : ℝ) : ℂ) *
              ((π : ℂ) + Complex.I * ((Real.log (r + v₀) - Real.log (r - v₀) : ℝ) : ℂ))) =
              ((v₀ * slitPsi bt Δ v₀ * (Real.log (r + v₀) - Real.log (r - v₀)) / π : ℝ) : ℂ) +
              ((-(v₀ * slitPsi bt Δ v₀) : ℝ) : ℂ) * Complex.I := by
            push_cast; field_simp [hpiC]
            ring_nf; rw [Complex.I_sq]; ring
          rw [hsimp]; simp
        rw [hval_im] at him_p
        refine him_p.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ζ hζ
        dsimp only [Function.comp_def, id_eq]
        rw [integral_inv_sub_I_mul hζ r]
      have hsum := hrem_tend.add hlog_tend
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      have hsplit_i : ∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ)) =
          (∫ v in (-r : ℝ)..r, ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))) +
          ((slitPsi bt Δ ζ.im : ℝ) : ℂ) * ∫ v in (-r : ℝ)..r, (1 : ℂ) / (ζ - Complex.I * (v : ℂ)) := by
        have hc1 : IntervalIntegrable (fun v : ℝ =>
            ((slitPsi bt Δ v - slitPsi bt Δ ζ.im : ℝ) : ℂ) / (ζ - Complex.I * (v : ℂ))) volume (-r) r := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le (by linarith : -r ≤ r)]
          intro v hv
          have hne : ζ - Complex.I * (v : ℂ) ≠ 0 := by
            intro h; have := congrArg Complex.re h; simp at this; linarith
          exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            ((hpsi_cont v hv).sub continuousWithinAt_const)).div
            ((by fun_prop : ContinuousAt (fun t : ℝ => ζ - Complex.I * (t : ℂ)) v).continuousWithinAt) hne
        have hc2 : IntervalIntegrable (fun v : ℝ => (1 : ℂ) / (ζ - Complex.I * (v : ℂ))) volume (-r) r := by
          refine ContinuousOn.intervalIntegrable fun v _ => ?_
          have hne : ζ - Complex.I * (v : ℂ) ≠ 0 := by
            intro h; have := congrArg Complex.re h; simp at this; linarith
          exact (ContinuousAt.div continuousAt_const
            (by fun_prop : ContinuousAt (fun t : ℝ => ζ - Complex.I * (t : ℂ)) v) hne).continuousWithinAt
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hc1 (hc2.const_mul _)]
        refine intervalIntegral.integral_congr fun v _ => by push_cast; ring
      rw [hsplit_i, mul_add, Complex.add_im]
    have hcomb := (h1_tend.sub h2_tend).add h4_tend
    simp only [sub_self, zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [deriv_uOrigHolo_ibp hbt hΔ hr0 hr1 hζ]
    have h3_im : ((2 / (π : ℂ)) * ((∫ v in (0 : ℝ)..r, slitPsi bt Δ v : ℝ) : ℂ)).im = 0 := by
      rw [show (2 / (π : ℂ)) = ((2 / π : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_im]
    simp only [Complex.add_im, Complex.sub_im, h3_im, sub_zero]
    dsimp [A]
  -- Now combine `deriv (uOrigB bt Δ) (bwMap A w) = deriv (uOrigHolo bt Δ) ζ * (-π (1 + ζ²) / w)`
  have hdz_tend : Tendsto (fun w : ℂ => -(π : ℂ) * (1 + zetaB A (bwMap A w) ^ 2) / w)
      (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
      (𝓝 (-Complex.I * ((π * (1 - v₀ ^ 2) / t : ℝ) : ℂ))) := by
    have h1 : Tendsto (fun w : ℂ => -(π : ℂ) * (1 + zetaB A (bwMap A w) ^ 2))
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
        (𝓝 (-(π : ℂ) * (1 + (-Complex.I * (v₀ : ℂ)) ^ 2))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add ((hζ_tend.mono_right nhdsWithin_le_nhds).pow 2))
    have h2 : Tendsto (fun w : ℂ => w) (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
        (𝓝 (-Complex.I * (t : ℂ))) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hw0_ne : -Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr ht0)
    have hdiv := h1.div h2 hw0_ne
    have hval : -(π : ℂ) * (1 + (-Complex.I * (v₀ : ℂ)) ^ 2) / (-Complex.I * (t : ℂ)) =
        -Complex.I * ((π * (1 - v₀ ^ 2) / t : ℝ) : ℂ) := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have hsq : (-Complex.I * (v₀ : ℂ)) ^ 2 = -((v₀ : ℂ) ^ 2) := by
        rw [mul_pow, neg_sq, Complex.I_sq]; ring
      rw [hsq]; push_cast; field_simp [htC, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rwa [hval] at hdiv
  -- We also need `Re (deriv (uOrigHolo bt Δ) ζ)` to stay bounded as `ζ → -I * v₀` so `Im(factor) * Re(holo)` → 0!
  -- Actually `Re(-π (1 + ζ²) / w) → 0` and `(deriv (uOrigHolo bt Δ) ζ)` is bounded on a neighborhood of `-I * v₀`!
  have hholo_bd : ∃ B : ℝ, ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)),
      ‖deriv (uOrigHolo bt Δ) (zetaB A (bwMap A w))‖ ≤ B := by
    set δ₀ : ℝ := (1 - v₀ ^ 2) / 2
    have hδ₀ : 0 < δ₀ := by
      have : v₀ ^ 2 < 1 := by rw [← sq_abs v₀]; nlinarith [abs_nonneg v₀]
      dsimp [δ₀]; linarith
    obtain ⟨B, _, hB⟩ := deriv_uOrigHolo_bounded_away_from_corners hbt hΔ hδ₀
    refine ⟨B, ?_⟩
    have hev1 : ∀ᶠ ζ : ℂ in 𝓝 (-Complex.I * (v₀ : ℂ)), ‖ζ‖ ≤ 2 ∧ δ₀ ≤ ‖ζ ^ 2 + 1‖ := by
      have h1 : ∀ᶠ ζ : ℂ in 𝓝 (-Complex.I * (v₀ : ℂ)), ‖ζ‖ < 2 := by
        have hc : ContinuousAt norm (-Complex.I * (v₀ : ℂ)) := continuous_norm.continuousAt
        exact hc.eventually (gt_mem_nhds (by simp; linarith))
      have h2 : ∀ᶠ ζ : ℂ in 𝓝 (-Complex.I * (v₀ : ℂ)), δ₀ < ‖ζ ^ 2 + 1‖ := by
        have hc : ContinuousAt (fun ζ : ℂ => ‖ζ ^ 2 + 1‖) (-Complex.I * (v₀ : ℂ)) := by fun_prop
        have hval : ‖(-Complex.I * (v₀ : ℂ)) ^ 2 + 1‖ = 1 - v₀ ^ 2 := by
          have heq : (-Complex.I * (v₀ : ℂ)) ^ 2 + 1 = ((1 - v₀ ^ 2 : ℝ) : ℂ) := by
            have hsq : (-Complex.I * (v₀ : ℂ)) ^ 2 = -((v₀ : ℂ) ^ 2) := by
              rw [mul_pow, neg_sq, Complex.I_sq]; ring
            rw [hsq]; push_cast; ring
          rw [heq, Complex.norm_real, Real.norm_of_nonneg (by rw [← sq_abs v₀]; nlinarith [abs_nonneg v₀])]
        exact hc.eventually (lt_mem_nhds (by
          dsimp only; rw [hval]
          have : v₀ ^ 2 < 1 := by rw [← sq_abs v₀]; nlinarith [abs_nonneg v₀]
          dsimp [δ₀]; linarith))
      filter_upwards [h1, h2] with ζ h1' h2'
      exact ⟨h1'.le, h2'.le⟩
    filter_upwards [self_mem_nhdsWithin, (hζ_tend.mono_right nhdsWithin_le_nhds).eventually hev1] with w hw hζb
    exact hB _ (zetaB_re_pos hbt (halfSlitStrip_subset_slitStrip (bwMap_mem_halfSlitStrip hbt hw))) hζb.1 hζb.2
  obtain ⟨B, hB_ev⟩ := hholo_bd
  have hdu_tend : Tendsto (fun w : ℂ => (deriv (uOrigB bt Δ) (bwMap A w)).re)
      (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
      (𝓝 (-(π * (1 - v₀ ^ 2) / t * (v₀ * slitPsi bt Δ v₀)))) := by
    have hre_dz0 : Tendsto (fun w : ℂ => (-(π : ℂ) * (1 + zetaB A (bwMap A w) ^ 2) / w).re)
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 0) := by
      have h1 := Complex.continuous_re.continuousAt.tendsto.comp hdz_tend
      have hre0 : (-Complex.I * ((π * (1 - v₀ ^ 2) / t : ℝ) : ℂ)).re = 0 := by
        rw [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hre0] at h1; exact h1
    have him_dz : Tendsto (fun w : ℂ => (-(π : ℂ) * (1 + zetaB A (bwMap A w) ^ 2) / w).im)
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 (-(π * (1 - v₀ ^ 2) / t))) := by
      have h1 := Complex.continuous_im.continuousAt.tendsto.comp hdz_tend
      have him0 : (-Complex.I * ((π * (1 - v₀ ^ 2) / t : ℝ) : ℂ)).im = -(π * (1 - v₀ ^ 2) / t) := by
        rw [Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [him0] at h1; exact h1
    have hp1 : Tendsto (fun w : ℂ =>
        (deriv (uOrigHolo bt Δ) (zetaB A (bwMap A w))).re *
          (-(π : ℂ) * (1 + zetaB A (bwMap A w) ^ 2) / w).re)
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hre_dz0.norm.const_mul (max B 0))
      filter_upwards [hB_ev] with w hBw
      rw [Real.norm_eq_abs, abs_mul]
      have hneg : -(↑π * (1 + zetaB A (bwMap A w) ^ 2)) = -(π : ℂ) * (1 + zetaB A (bwMap A w) ^ 2) := by ring
      rw [hneg]
      exact mul_le_mul_of_nonneg_right
        ((Complex.abs_re_le_norm _).trans (hBw.trans (le_max_left _ _))) (abs_nonneg _)
    have hp2 : Tendsto (fun w : ℂ =>
        (deriv (uOrigHolo bt Δ) (zetaB A (bwMap A w))).im *
          (-(π : ℂ) * (1 + zetaB A (bwMap A w) ^ 2) / w).im)
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
        (𝓝 (-(v₀ * slitPsi bt Δ v₀) * -(π * (1 - v₀ ^ 2) / t))) :=
      (him_holo.comp hζ_tend).mul him_dz
    have hdiff := hp1.sub hp2
    have hval : (0 : ℝ) - -(v₀ * slitPsi bt Δ v₀) * -(π * (1 - v₀ ^ 2) / t) =
        -(π * (1 - v₀ ^ 2) / t * (v₀ * slitPsi bt Δ v₀)) := by ring
    rw [hval] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [deriv_uOrigB_eq_chain hbt hΔ (halfSlitStrip_subset_slitStrip (bwMap_mem_halfSlitStrip hbt hw)),
      deriv_zetaB_bwMap hbt hw, Complex.mul_re]
  -- Limit of the `L_Δ'` term at `bwMap A (-I * t) = x₀ > 0`
  have hL_tend : Tendsto (fun w : ℂ =>
      (((π / 3 : ℝ) : ℂ) * (1 + bwMap A w / csqrt (bwMap A w ^ 2 + (Δ : ℂ)))).re)
      (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
      (𝓝 (π / 3 * (1 + x₀ / Real.sqrt (x₀ ^ 2 + Δ)))) := by
    have hslit : (x₀ : ℂ) ^ 2 + (Δ : ℂ) ∈ Complex.slitPlane := by
      rw [show (x₀ : ℂ) ^ 2 + (Δ : ℂ) = ((x₀ ^ 2 + Δ : ℝ) : ℂ) by push_cast; rfl]
      exact Or.inl (by rw [Complex.ofReal_re]; positivity)
    have hcs_c : ContinuousAt (fun b : ℂ => ((π / 3 : ℝ) : ℂ) * (1 + b / csqrt (b ^ 2 + (Δ : ℂ)))) (x₀ : ℂ) :=
      continuousAt_const.mul (continuousAt_const.add (continuousAt_id.div
        (csqrt_differentiableAt (f := fun b : ℂ => b ^ 2 + (Δ : ℂ)) (by fun_prop) hslit).continuousAt
        (csqrt_ne_zero_of_slitPlane hslit)))
    have hval : (((π / 3 : ℝ) : ℂ) * (1 + (x₀ : ℂ) / csqrt ((x₀ : ℂ) ^ 2 + (Δ : ℂ)))).re =
        π / 3 * (1 + x₀ / Real.sqrt (x₀ ^ 2 + Δ)) := by
      rw [show (x₀ : ℂ) ^ 2 + (Δ : ℂ) = ((x₀ ^ 2 + Δ : ℝ) : ℂ) by push_cast; rfl,
        csqrt_ofReal (by positivity)]
      have h1 : ((π / 3 : ℝ) : ℂ) * (1 + (x₀ : ℂ) / ((Real.sqrt (x₀ ^ 2 + Δ) : ℝ) : ℂ)) =
          ((π / 3 * (1 + x₀ / Real.sqrt (x₀ ^ 2 + Δ)) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.ofReal_re]
    rw [← hval]
    have hcomp : ContinuousAt (fun w : ℂ =>
        (((π / 3 : ℝ) : ℂ) * (1 + bwMap A w / csqrt (bwMap A w ^ 2 + (Δ : ℂ)))).re)
        (-Complex.I * (t : ℂ)) :=
      ContinuousAt.comp (g := fun b : ℂ => (((π / 3 : ℝ) : ℂ) * (1 + b / csqrt (b ^ 2 + (Δ : ℂ)))).re)
        (by rw [hbw_val]; exact Complex.continuous_re.continuousAt.comp hcs_c) hbw_cont
    have ht := hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := {w : ℂ | 0 < w.re}))
    rwa [hbw_val] at ht
  -- Cancellation: `-(π * (1 - v₀²) / t * (v₀ * slitPsi bt Δ v₀)) + (π/3)(1 + x₀/√(x₀²+Δ)) = 0`!
  have hcancel : -(π * (1 - v₀ ^ 2) / t * (v₀ * slitPsi bt Δ v₀)) +
      π / 3 * (1 + x₀ / Real.sqrt (x₀ ^ 2 + Δ)) = 0 := by
    have hv₀2 : v₀ ^ 2 = A * t ^ 2 / (1 + A - t ^ 2) := by
      dsimp [v₀]; rw [div_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt h1At.le]
    have h1v₀2 : 1 - v₀ ^ 2 = (1 + A) * (1 - t ^ 2) / (1 + A - t ^ 2) := by
      rw [hv₀2]; field_simp [h1At.ne']; ring
    have hAv₀2 : A + v₀ ^ 2 = A * (1 + A) / (1 + A - t ^ 2) := by
      rw [hv₀2]; field_simp [h1At.ne']; ring
    have hsAv : Real.sqrt (A + v₀ ^ 2) = Real.sqrt A * Real.sqrt (1 + A) / Real.sqrt (1 + A - t ^ 2) := by
      rw [hAv₀2, Real.sqrt_div (by positivity), Real.sqrt_mul hA.le]
    have h1v_ne : 1 - v₀ ^ 2 ≠ 0 := by
      rw [h1v₀2]; exact div_ne_zero (mul_ne_zero (by linarith) h1t.ne') h1At.ne'
    have hsA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hs1A_ne : Real.sqrt (1 + A) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hs1At_ne : Real.sqrt (1 + A - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1At).ne'
    have hterm_eq : π * (1 - v₀ ^ 2) / t * (v₀ * slitPsi bt Δ v₀) =
        π / 3 * (1 + x₀ / Real.sqrt (x₀ ^ 2 + Δ)) := by
      unfold slitPsi
      change π * (1 - v₀ ^ 2) / t * (v₀ *
        (1 / 3 * (1 + x₀ / Real.sqrt (x₀ ^ 2 + Δ)) * Real.sqrt (1 + A) /
          ((1 - v₀ ^ 2) * Real.sqrt (A + v₀ ^ 2)))) =
        π / 3 * (1 + x₀ / Real.sqrt (x₀ ^ 2 + Δ))
      rw [hsAv]
      have hv₀_eq : v₀ = Real.sqrt A * t / Real.sqrt (1 + A - t ^ 2) := rfl
      rw [hv₀_eq]
      field_simp [ht0, h1v_ne, hsA_ne, hs1A_ne, hs1At_ne]
      have hden_ne : Real.sqrt (1 + A - t ^ 2) ^ 2 - Real.sqrt A ^ 2 * t ^ 2 ≠ 0 := by
        rw [Real.sq_sqrt h1At.le, Real.sq_sqrt hA.le]; nlinarith
      exact div_self hden_ne
    linarith
  have hsum := hdu_tend.add hL_tend
  rw [hcancel] at hsum
  refine hsum.congr' (Eventually.of_forall fun w => by dsimp only; unfold spinHW; rw [Complex.add_re])

/-- On the strip edges (`1 < |t| < √(1 + A)`), `Re (spinHW bt Δ (bwMap (aOfBt bt) w))` tends to
a limit `≥ π / 3` as `w → -i t`. -/
lemma spinHW_tendsto_edge {bt Δ t : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    (ht1 : 1 < |t|) (ht2 : |t| < Real.sqrt (1 + aOfBt bt)) :
    ∃ L : ℝ, π / 3 ≤ L ∧
      Tendsto (fun w : ℂ => (spinHW bt Δ (bwMap (aOfBt bt) w)).re)
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 L) := by
  set A := aOfBt bt
  have hA : 0 < A := aOfBt_pos hbt
  have ht_ne : t ≠ 0 := by intro h; subst h; simp at ht1; linarith
  have ht_sq_gt : 1 < t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have ht_sq_lt : t ^ 2 < 1 + A := by
    have h1 := pow_lt_pow_left₀ ht2 (abs_nonneg t) two_ne_zero
    rw [sq_abs, Real.sq_sqrt (by linarith)] at h1; exact h1
  have h1At : 0 < 1 + A - t ^ 2 := by linarith
  have ht1m : 0 < t ^ 2 - 1 := by linarith
  set v₀ : ℝ := Real.sqrt A * t / Real.sqrt (1 + A - t ^ 2)
  have hv₀_gt : 1 < |v₀| := by
    have hv2 : 1 < v₀ ^ 2 := by
      dsimp [v₀]; rw [div_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt h1At.le, one_lt_div h1At]
      nlinarith
    have := Real.sqrt_lt_sqrt zero_le_one hv2
    rwa [Real.sqrt_one, Real.sqrt_sq_eq_abs] at this
  -- 1. `ζ = zetaB A (bwMap A w) → -I * v₀` with `|v₀| > 1`, so `deriv (uOrigHolo bt Δ) ζ → real`,
  --    while `deriv (zetaB A) → purely imaginary`, giving `Re (deriv (uOrigB bt Δ)) → 0`!
  have hq_val : 1 + (A : ℂ) + (-Complex.I * (t : ℂ)) ^ 2 = ((1 + A - t ^ 2 : ℝ) : ℂ) := by
    have hsq : (-Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
      rw [mul_pow, neg_sq, Complex.I_sq]; ring
    rw [hsq]; push_cast; ring
  have hq_slit : 1 + (A : ℂ) + (-Complex.I * (t : ℂ)) ^ 2 ∈ Complex.slitPlane := by
    rw [hq_val]; exact Or.inl (by rw [Complex.ofReal_re]; exact h1At)
  have hζ_tend : Tendsto (fun w : ℂ => zetaB A (bwMap A w))
      (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 (-Complex.I * (v₀ : ℂ))) := by
    have hc : ContinuousAt (fun w : ℂ => (Real.sqrt A : ℂ) * w / csqrt (1 + (A : ℂ) + w ^ 2))
        (-Complex.I * (t : ℂ)) :=
      (continuousAt_const.mul continuousAt_id).div
        (csqrt_differentiableAt (f := fun w : ℂ => 1 + (A : ℂ) + w ^ 2) (by fun_prop) hq_slit).continuousAt
        (csqrt_ne_zero_of_slitPlane hq_slit)
    have hval : (Real.sqrt A : ℂ) * (-Complex.I * (t : ℂ)) /
        csqrt (1 + (A : ℂ) + (-Complex.I * (t : ℂ)) ^ 2) = -Complex.I * (v₀ : ℂ) := by
      rw [hq_val, csqrt_ofReal h1At.le]; dsimp [v₀]; push_cast; ring
    rw [← hval]
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (zetaB_bwMap hA hw).symm
  have hholo_tend : Tendsto (fun ζ : ℂ => deriv (uOrigHolo bt Δ) ζ)
      (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (v₀ : ℂ)))
      (𝓝 ((-(2 / π) * ∫ v in Ioo (0 : ℝ) 1,
        spinL Δ (slitX A v) * ((v ^ 2 + v₀ ^ 2) / (v ^ 2 - v₀ ^ 2) ^ 2) : ℝ) : ℂ)) := by
    set δe : ℝ := (|v₀| - 1) / 2
    have hδe : 0 < δe := by dsimp [δe]; linarith
    have hL_int : IntegrableOn (fun v : ℝ => spinL Δ (slitX A v)) (Ioo (0 : ℝ) 1) :=
      spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ
    have hI_tend : Tendsto (fun ζ : ℂ => ∫ v in Ioo (0 : ℝ) 1,
        ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2))
        (𝓝 (-Complex.I * (v₀ : ℂ)))
        (𝓝 (∫ v in Ioo (0 : ℝ) 1,
          ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - (-Complex.I * (v₀ : ℂ)) ^ 2) /
            ((-Complex.I * (v₀ : ℂ)) ^ 2 + (v : ℂ) ^ 2) ^ 2))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun v => ((1 + (|v₀| + 1) ^ 2) / δe ^ 4) * spinL Δ (slitX A v)) ?_ ?_ (hL_int.const_mul _) ?_
      · filter_upwards [Metric.ball_mem_nhds (-Complex.I * (v₀ : ℂ)) hδe] with ζ _
        have hm1 : Measurable (fun v : ℝ => ((spinL Δ (slitX A v) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (measurable_spinL_slitX A Δ)
        have hm2 : Measurable (fun v : ℝ => ((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2) :=
          ((Complex.continuous_ofReal.pow 2).measurable.sub measurable_const).div
            ((measurable_const.add (Complex.continuous_ofReal.pow 2).measurable).pow_const 2)
        exact (hm1.mul hm2).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds (-Complex.I * (v₀ : ℂ)) (lt_min hδe zero_lt_one)] with ζ hζb
        refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_)
        have hdist : ‖ζ - (-Complex.I * (v₀ : ℂ))‖ < δe := by
          rw [Metric.mem_ball, dist_eq_norm] at hζb; exact hζb.trans_le (min_le_left _ _)
        have hζ_norm : ‖ζ‖ ≤ |v₀| + 1 := by
          have h1 : ‖ζ - (-Complex.I * (v₀ : ℂ))‖ < 1 := by
            rw [Metric.mem_ball, dist_eq_norm] at hζb; exact hζb.trans_le (min_le_right _ _)
          have h2 : ‖-Complex.I * (v₀ : ℂ)‖ = |v₀| := by simp
          calc ‖ζ‖ = ‖(ζ - (-Complex.I * (v₀ : ℂ))) + (-Complex.I * (v₀ : ℂ))‖ := by ring_nf
            _ ≤ ‖ζ - (-Complex.I * (v₀ : ℂ))‖ + ‖-Complex.I * (v₀ : ℂ)‖ := norm_add_le _ _
            _ ≤ |v₀| + 1 := by linarith
        have him_big : 1 + δe ≤ |ζ.im| := by
          have hcl : |ζ.im - (-v₀)| < δe := by
            have := Complex.abs_im_le_norm (ζ - (-Complex.I * (v₀ : ℂ)))
            simpa using this.trans_lt hdist
          have htri := abs_sub_abs_le_abs_sub (-v₀) ζ.im
          rw [abs_neg, abs_sub_comm] at htri
          dsimp [δe] at hcl ⊢; linarith
        have hden_ge : δe ^ 2 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ := by
          have hfac : ζ ^ 2 + (v : ℂ) ^ 2 = (ζ - Complex.I * (v : ℂ)) * (ζ + Complex.I * (v : ℂ)) := by
            ring_nf; simp [Complex.I_sq]
          rw [hfac, norm_mul]
          have h1 : δe ≤ ‖ζ - Complex.I * (v : ℂ)‖ := by
            have hle := Complex.abs_im_le_norm (ζ - Complex.I * (v : ℂ))
            simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add] at hle
            have htri := abs_sub_abs_le_abs_sub ζ.im v
            rw [abs_of_pos hv.1] at htri; linarith [hv.2, him_big]
          have h2 : δe ≤ ‖ζ + Complex.I * (v : ℂ)‖ := by
            have hle := Complex.abs_im_le_norm (ζ + Complex.I * (v : ℂ))
            simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add] at hle
            have htri := abs_sub_abs_le_abs_sub ζ.im (-v)
            rw [sub_neg_eq_add, abs_neg, abs_of_pos hv.1] at htri; linarith [hv.2, him_big]
          calc δe ^ 2 = δe * δe := sq δe
            _ ≤ ‖ζ - Complex.I * (v : ℂ)‖ * ‖ζ + Complex.I * (v : ℂ)‖ :=
                mul_le_mul h1 h2 hδe.le (norm_nonneg _)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg spinL_nonneg, norm_div, norm_pow]
        have hnum : ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ 1 + (|v₀| + 1) ^ 2 := by
          calc ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ ‖(v : ℂ) ^ 2‖ + ‖ζ ^ 2‖ := norm_sub_le _ _
            _ = v ^ 2 + ‖ζ‖ ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.1.le, norm_pow]
            _ ≤ 1 + (|v₀| + 1) ^ 2 := by nlinarith [hv.1, hv.2, norm_nonneg ζ]
        have hden2 : δe ^ 4 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hden_ge 2
          linarith [show (δe ^ 2) ^ 2 = δe ^ 4 by ring]
        calc spinL Δ (slitX A v) * (‖(v : ℂ) ^ 2 - ζ ^ 2‖ / ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2)
            ≤ spinL Δ (slitX A v) * ((1 + (|v₀| + 1) ^ 2) / δe ^ 4) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity) hden2) spinL_nonneg
          _ = ((1 + (|v₀| + 1) ^ 2) / δe ^ 4) * spinL Δ (slitX A v) := by ring
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_)
        have hden_ne : ((-Complex.I * (v₀ : ℂ)) ^ 2 + (v : ℂ) ^ 2) ^ 2 ≠ 0 := by
          have heq : (-Complex.I * (v₀ : ℂ)) ^ 2 + (v : ℂ) ^ 2 = ((v ^ 2 - v₀ ^ 2 : ℝ) : ℂ) := by
            have hsq : (-Complex.I * (v₀ : ℂ)) ^ 2 = -((v₀ : ℂ) ^ 2) := by
              rw [mul_pow, neg_sq, Complex.I_sq]; ring
            rw [hsq]; push_cast; ring
          rw [heq]; refine pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ?_)
          have : v ^ 2 < v₀ ^ 2 := by rw [← sq_abs v₀]; nlinarith [hv.1, hv.2, abs_nonneg v₀]
          linarith
        have hc : ContinuousAt (fun ζ : ℂ =>
            ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2))
            (-Complex.I * (v₀ : ℂ)) :=
          continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) hden_ne)
        exact hc.tendsto
    have hmul := (tendsto_const_nhds (x := -(2 / (π : ℂ)))).mul
      (hI_tend.mono_left (nhdsWithin_le_nhds (s := {ζ : ℂ | 0 < ζ.re})))
    have hreal : -(2 / (π : ℂ)) * ∫ v in Ioo (0 : ℝ) 1,
        ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - (-Complex.I * (v₀ : ℂ)) ^ 2) /
          ((-Complex.I * (v₀ : ℂ)) ^ 2 + (v : ℂ) ^ 2) ^ 2) =
        ((-(2 / π) * ∫ v in Ioo (0 : ℝ) 1,
          spinL Δ (slitX A v) * ((v ^ 2 + v₀ ^ 2) / (v ^ 2 - v₀ ^ 2) ^ 2) : ℝ) : ℂ) := by
      have h1 : ∫ v in Ioo (0 : ℝ) 1,
          ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - (-Complex.I * (v₀ : ℂ)) ^ 2) /
            ((-Complex.I * (v₀ : ℂ)) ^ 2 + (v : ℂ) ^ 2) ^ 2) =
          ((∫ v in Ioo (0 : ℝ) 1, spinL Δ (slitX A v) * ((v ^ 2 + v₀ ^ 2) / (v ^ 2 - v₀ ^ 2) ^ 2) : ℝ) : ℂ) := by
        trans (∫ v in Ioo (0 : ℝ) 1, ((spinL Δ (slitX A v) * ((v ^ 2 + v₀ ^ 2) / (v ^ 2 - v₀ ^ 2) ^ 2) : ℝ) : ℂ))
        · refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
          have hsq : (-Complex.I * (v₀ : ℂ)) ^ 2 = -((v₀ : ℂ) ^ 2) := by
            rw [mul_pow, neg_sq, Complex.I_sq]; ring
          rw [hsq]; push_cast; ring
        · exact integral_ofReal
      rw [h1]; push_cast; rfl
    rw [hreal] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact (hasDerivAt_uOrigHolo (bt := bt) hΔ hζ).deriv.symm
  have hζ_within : Tendsto (fun w : ℂ => zetaB A (bwMap A w))
      (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (v₀ : ℂ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζ_tend
      (by filter_upwards [self_mem_nhdsWithin] with w hw
          exact zetaB_re_pos hbt (halfSlitStrip_subset_slitStrip (bwMap_mem_halfSlitStrip hbt hw)))
  have hdz_tend : Tendsto (fun w : ℂ => -(π : ℂ) * (1 + zetaB A (bwMap A w) ^ 2) / w)
      (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
      (𝓝 (-Complex.I * ((π * (1 - v₀ ^ 2) / t : ℝ) : ℂ))) := by
    have h1 := (tendsto_const_nhds (x := -(π : ℂ))).mul ((tendsto_const_nhds (x := (1 : ℂ))).add (hζ_tend.pow 2))
    have h2 : Tendsto (fun w : ℂ => w) (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
        (𝓝 (-Complex.I * (t : ℂ))) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hw0_ne : -Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr ht_ne)
    have hdiv := h1.div h2 hw0_ne
    have hval : -(π : ℂ) * (1 + (-Complex.I * (v₀ : ℂ)) ^ 2) / (-Complex.I * (t : ℂ)) =
        -Complex.I * ((π * (1 - v₀ ^ 2) / t : ℝ) : ℂ) := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
      have hsq : (-Complex.I * (v₀ : ℂ)) ^ 2 = -((v₀ : ℂ) ^ 2) := by
        rw [mul_pow, neg_sq, Complex.I_sq]; ring
      rw [hsq]; push_cast; field_simp [htC, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rwa [hval] at hdiv
  have hdu_tend : Tendsto (fun w : ℂ => (deriv (uOrigB bt Δ) (bwMap A w)).re)
      (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 0) := by
    have hprod := (hholo_tend.comp hζ_within).mul hdz_tend
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hprod
    have hval0 : (((-(2 / π) * ∫ v in Ioo (0 : ℝ) 1,
        spinL Δ (slitX A v) * ((v ^ 2 + v₀ ^ 2) / (v ^ 2 - v₀ ^ 2) ^ 2) : ℝ) : ℂ) *
        (-Complex.I * ((π * (1 - v₀ ^ 2) / t : ℝ) : ℂ))).re = 0 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.neg_re,
        Complex.I_re, Complex.neg_im, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hval0] at hre
    refine hre.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    dsimp only [Function.comp_def]
    rw [deriv_uOrigB_eq_chain hbt hΔ (halfSlitStrip_subset_slitStrip (bwMap_mem_halfSlitStrip hbt hw)),
      deriv_zetaB_bwMap hbt hw]
  -- 2. Limit of `bwMap A w` is `x₀ ± I/2` with `x₀ > 0`, so `Re(b / csqrt(b² + Δ)) → > 0`
  set R : ℝ := (Real.sqrt (1 + A - t ^ 2) + Real.sqrt A) / Real.sqrt (t ^ 2 - 1)
  have hR_gt : 1 < R := by
    dsimp [R]; rw [one_lt_div (Real.sqrt_pos.mpr ht1m)]
    have hsq : t ^ 2 - 1 < (Real.sqrt (1 + A - t ^ 2) + Real.sqrt A) ^ 2 := by
      have h1 : Real.sqrt (1 + A - t ^ 2) ^ 2 = 1 + A - t ^ 2 := Real.sq_sqrt h1At.le
      have h2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
      have h3 : 0 < Real.sqrt (1 + A - t ^ 2) * Real.sqrt A := by positivity
      nlinarith
    have := Real.sqrt_lt_sqrt ht1m.le hsq
    rwa [Real.sqrt_sq (by positivity)] at this
  set x₀ : ℝ := Real.log R / π
  have hx₀_pos : 0 < x₀ := div_pos (Real.log_pos hR_gt) Real.pi_pos
  set b₀ : ℂ := (x₀ : ℂ) + (if 0 < t then Complex.I / 2 else -(Complex.I / 2))
  have hb₀_re : 0 < b₀.re := by dsimp [b₀]; split_ifs <;> simp [hx₀_pos]
  have hbw_tend : Tendsto (bwMap A) (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 b₀) := by
    have hp_t := csqrt_add_sq_tendsto_of_sq_gt (c := 1) zero_le_one ht_sq_gt
    have hq_t : Tendsto (fun w : ℂ => csqrt (1 + (A : ℂ) + w ^ 2))
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 ((Real.sqrt (1 + A - t ^ 2) : ℝ) : ℂ)) := by
      have hval : csqrt (1 + (A : ℂ) + (-Complex.I * (t : ℂ)) ^ 2) = ((Real.sqrt (1 + A - t ^ 2) : ℝ) : ℂ) := by
        rw [hq_val, csqrt_ofReal h1At.le]
      rw [← hval]
      exact (csqrt_differentiableAt (f := fun w : ℂ => 1 + (A : ℂ) + w ^ 2) (by fun_prop) hq_slit).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hp_lim_ne : (if 0 < t then -Complex.I else Complex.I) * ((Real.sqrt (t ^ 2 - 1) : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (by split_ifs <;> simp) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht1m).ne')
    have hratio_t := (hq_t.add (tendsto_const_nhds (x := (Real.sqrt A : ℂ)))).div (by simpa using hp_t) hp_lim_ne
    have hratio_val : (((Real.sqrt (1 + A - t ^ 2) : ℝ) : ℂ) + (Real.sqrt A : ℂ)) /
        ((if 0 < t then -Complex.I else Complex.I) * ((Real.sqrt (t ^ 2 - 1) : ℝ) : ℂ)) =
        (if 0 < t then Complex.I else -Complex.I) * (R : ℂ) := by
      dsimp [R]
      have hsr_ne : ((Real.sqrt (t ^ 2 - 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht1m).ne'
      split_ifs <;> (push_cast; field_simp [hsr_ne, Complex.I_ne_zero]; simp [Complex.I_sq])
    rw [hratio_val] at hratio_t
    have hR_slit : (if 0 < t then Complex.I else -Complex.I) * (R : ℂ) ∈ Complex.slitPlane := by
      have hR_pos : 0 < R := by linarith
      split_ifs <;> exact Or.inr (by simp [hR_pos.ne'])
    have hlog_t := ((Complex.differentiableAt_log hR_slit).continuousAt.tendsto.comp hratio_t).div_const (π : ℂ)
    have hlog_val : Complex.log ((if 0 < t then Complex.I else -Complex.I) * (R : ℂ)) / (π : ℂ) = b₀ := by
      have hR_pos : 0 < R := by linarith
      have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      dsimp [b₀, x₀]
      split_ifs
      · have h1 : Complex.log (Complex.I * (R : ℂ)) = (Real.log R : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
          rw [mul_comm]; apply Complex.ext
          · simp [Complex.log_re, abs_of_pos hR_pos]
          · simp [Complex.log_im, Complex.arg_real_mul Complex.I hR_pos, Complex.arg_I]
        rw [h1]; push_cast; field_simp [hpiC]
      · have h1 : Complex.log (-Complex.I * (R : ℂ)) = (Real.log R : ℂ) - ((π / 2 : ℝ) : ℂ) * Complex.I := by
          rw [mul_comm]; apply Complex.ext
          · simp [Complex.log_re, abs_of_pos hR_pos]
          · rw [Complex.log_im, Complex.arg_real_mul (-Complex.I) hR_pos, Complex.arg_neg_I]; simp
        rw [h1]; push_cast; field_simp [hpiC]; ring
    rwa [hlog_val] at hlog_t
  have hslit_b₀ : b₀ ^ 2 + (Δ : ℂ) ∈ Complex.slitPlane := by
    simpa [add_comm] using add_sq_mem_slitPlane hΔ hb₀_re
  have hL_c : ContinuousAt (fun b : ℂ => (((π / 3 : ℝ) : ℂ) * (1 + b / csqrt (b ^ 2 + (Δ : ℂ)))).re) b₀ :=
    Complex.continuous_re.continuousAt.comp
      (continuousAt_const.mul (continuousAt_const.add
        (continuousAt_id.div (csqrt_differentiableAt (f := fun b : ℂ => b ^ 2 + (Δ : ℂ)) (by fun_prop) hslit_b₀).continuousAt
          (csqrt_ne_zero_of_slitPlane hslit_b₀))))
  have hL_tend := hL_c.tendsto.comp hbw_tend
  set L : ℝ := (((π / 3 : ℝ) : ℂ) * (1 + b₀ / csqrt (b₀ ^ 2 + (Δ : ℂ)))).re
  have hL_ge : π / 3 ≤ L := by
    dsimp [L]; rw [Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
    have h1 := re_div_csqrt_add_sq_pos hΔ hb₀_re
    rw [add_comm (Δ : ℂ) (b₀ ^ 2)] at h1
    nlinarith [Real.pi_pos]
  refine ⟨L, hL_ge, ?_⟩
  have hsum := hdu_tend.add hL_tend
  rw [zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun w => by dsimp only [Function.comp_def]; unfold spinHW; rw [Complex.add_re])

/-- On the imaginary axis (`|t| > √(1 + A)`), away from the at most two points where `y₀² = Δ`,
`Re (spinHW bt Δ (bwMap (aOfBt bt) w))` tends to a limit `≥ π / 3` as `w → -i t`. -/
lemma spinHW_tendsto_imag {bt Δ t : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    (ht2 : Real.sqrt (1 + aOfBt bt) < |t|)
    (hyΔ : (Real.arctan (Real.sqrt (aOfBt bt) / Real.sqrt (t ^ 2 - 1 - aOfBt bt)) / π) ^ 2 ≠ Δ) :
    ∃ L : ℝ, π / 3 ≤ L ∧
      Tendsto (fun w : ℂ => (spinHW bt Δ (bwMap (aOfBt bt) w)).re)
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 L) := by
  set A := aOfBt bt
  have hA : 0 < A := aOfBt_pos hbt
  have ht_sq_gtA : 1 + A < t ^ 2 := by
    have h1 := pow_lt_pow_left₀ ht2 (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by linarith), sq_abs] at h1; exact h1
  have ht_sq_gt1 : 1 < t ^ 2 := by linarith
  have ht_ne : t ≠ 0 := by intro h; subst h; simp at ht_sq_gt1; linarith
  have htA_pos : 0 < t ^ 2 - 1 - A := by linarith
  have ht1_pos : 0 < t ^ 2 - 1 := by linarith
  -- 1. `ζ = zetaB A (bwMap A w) → ζ₀ = √A * |t| / √(t² - 1 - A) > 0` (interior!)
  set ζ₀ : ℝ := Real.sqrt A * |t| / Real.sqrt (t ^ 2 - 1 - A)
  have hζ₀_pos : 0 < ζ₀ := by
    have : 0 < |t| := abs_pos.mpr ht_ne
    positivity
  have hq_t := csqrt_add_sq_tendsto_of_sq_gt (c := 1 + A) (by linarith) ht_sq_gtA
  have hq_t' : Tendsto (fun w : ℂ => csqrt (1 + (A : ℂ) + w ^ 2))
      (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
      (𝓝 ((if 0 < t then -Complex.I else Complex.I) * ((Real.sqrt (t ^ 2 - 1 - A) : ℝ) : ℂ))) := by
    have heq : t ^ 2 - (1 + A) = t ^ 2 - 1 - A := by ring
    rw [heq] at hq_t
    simpa [Complex.ofReal_add, Complex.ofReal_one] using hq_t
  have hq_lim_ne : (if 0 < t then -Complex.I else Complex.I) * ((Real.sqrt (t ^ 2 - 1 - A) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (by split_ifs <;> simp) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr htA_pos).ne')
  have hζ_tend : Tendsto (fun w : ℂ => zetaB A (bwMap A w))
      (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 (ζ₀ : ℂ)) := by
    have hnum : Tendsto (fun w : ℂ => (Real.sqrt A : ℂ) * w)
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 ((Real.sqrt A : ℂ) * (-Complex.I * (t : ℂ)))) :=
      (continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    have hdiv := hnum.div hq_t' hq_lim_ne
    have hval : (Real.sqrt A : ℂ) * (-Complex.I * (t : ℂ)) /
        ((if 0 < t then -Complex.I else Complex.I) * ((Real.sqrt (t ^ 2 - 1 - A) : ℝ) : ℂ)) = (ζ₀ : ℂ) := by
      dsimp [ζ₀]
      have hsr_ne : ((Real.sqrt (t ^ 2 - 1 - A) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr htA_pos).ne'
      split_ifs with htp
      · rw [abs_of_pos htp]; push_cast; field_simp [hsr_ne, Complex.I_ne_zero]
      · push Not at htp
        have htn : t < 0 := lt_of_le_of_ne htp ht_ne
        rw [abs_of_neg htn]; push_cast; field_simp [hsr_ne, Complex.I_ne_zero]
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (zetaB_bwMap hA hw).symm
  -- Since `ζ₀ > 0`, `deriv (uOrigHolo bt Δ)` is continuous at `ζ₀` and real there!
  have hdu_tend : Tendsto (fun w : ℂ => (deriv (uOrigB bt Δ) (bwMap A w)).re)
      (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 0) := by
    have hholo_c : ContinuousAt (deriv (uOrigHolo bt Δ)) (ζ₀ : ℂ) :=
      (((uOrigHolo_differentiableOn hΔ).deriv (isOpen_lt continuous_const Complex.continuous_re)).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hζ₀_pos))).continuousAt
    have hholo_real : (deriv (uOrigHolo bt Δ) (ζ₀ : ℂ)).im = 0 := by
      rw [(hasDerivAt_uOrigHolo (bt := bt) hΔ (by simpa using hζ₀_pos)).deriv]
      have h1 : ∫ v in Ioo (0 : ℝ) 1,
          ((spinL Δ (slitX A v) : ℝ) : ℂ) * (((v : ℂ) ^ 2 - (ζ₀ : ℂ) ^ 2) / ((ζ₀ : ℂ) ^ 2 + (v : ℂ) ^ 2) ^ 2) =
          ((∫ v in Ioo (0 : ℝ) 1, spinL Δ (slitX A v) * ((v ^ 2 - ζ₀ ^ 2) / (ζ₀ ^ 2 + v ^ 2) ^ 2) : ℝ) : ℂ) := by
        trans (∫ v in Ioo (0 : ℝ) 1, ((spinL Δ (slitX A v) * ((v ^ 2 - ζ₀ ^ 2) / (ζ₀ ^ 2 + v ^ 2) ^ 2) : ℝ) : ℂ))
        · refine setIntegral_congr_fun measurableSet_Ioo fun v _ => by push_cast; rfl
        · exact integral_ofReal
      rw [h1]
      have h2 : -(2 / (π : ℂ)) *
          ((∫ v in Ioo (0 : ℝ) 1, spinL Δ (slitX A v) * ((v ^ 2 - ζ₀ ^ 2) / (ζ₀ ^ 2 + v ^ 2) ^ 2) : ℝ) : ℂ) =
          ((-(2 / π) * ∫ v in Ioo (0 : ℝ) 1, spinL Δ (slitX A v) * ((v ^ 2 - ζ₀ ^ 2) / (ζ₀ ^ 2 + v ^ 2) ^ 2) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [h2, Complex.ofReal_im]
    have hdz_tend : Tendsto (fun w : ℂ => -(π : ℂ) * (1 + zetaB A (bwMap A w) ^ 2) / w)
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
        (𝓝 (-Complex.I * ((π * (1 + ζ₀ ^ 2) / t : ℝ) : ℂ))) := by
      have h1 := (tendsto_const_nhds (x := -(π : ℂ))).mul ((tendsto_const_nhds (x := (1 : ℂ))).add (hζ_tend.pow 2))
      have h2 : Tendsto (fun w : ℂ => w) (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
          (𝓝 (-Complex.I * (t : ℂ))) := tendsto_id.mono_left nhdsWithin_le_nhds
      have hw0_ne : -Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr ht_ne)
      have hdiv := h1.div h2 hw0_ne
      have hval : -(π : ℂ) * (1 + (ζ₀ : ℂ) ^ 2) / (-Complex.I * (t : ℂ)) =
          -Complex.I * ((π * (1 + ζ₀ ^ 2) / t : ℝ) : ℂ) := by
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
        push_cast; field_simp [htC, Complex.I_ne_zero]
        rw [Complex.I_sq]; ring
      rwa [hval] at hdiv
    have hprod := (hholo_c.tendsto.comp hζ_tend).mul hdz_tend
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hprod
    have hval0 : (deriv (uOrigHolo bt Δ) (ζ₀ : ℂ) * (-Complex.I * ((π * (1 + ζ₀ ^ 2) / t : ℝ) : ℂ))).re = 0 := by
      rw [Complex.mul_re, hholo_real, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hval0] at hre
    refine hre.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    dsimp only [Function.comp_def]
    rw [deriv_uOrigB_eq_chain hbt hΔ (halfSlitStrip_subset_slitStrip (bwMap_mem_halfSlitStrip hbt hw)),
      deriv_zetaB_bwMap hbt hw]
  -- 2. Limit of `bwMap A w` is `I * y₀`, with `y₀ = ±arctan(√A / √(t² - 1 - A)) / π`
  set α : ℝ := Real.arctan (Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A))
  have hα_pos : 0 < α := Real.arctan_pos.mpr (by positivity)
  have hα_lt : α < π / 2 := Real.arctan_lt_pi_div_two _
  set y₀ : ℝ := (if 0 < t then α else -α) / π
  have hy₀_ne : y₀ ≠ 0 := by
    dsimp [y₀]; split_ifs <;> exact div_ne_zero (by linarith) Real.pi_pos.ne'
  have hy₀_sq : y₀ ^ 2 = (α / π) ^ 2 := by dsimp [y₀]; split_ifs <;> ring
  have hbw_tend : Tendsto (bwMap A) (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
      (𝓝 ((y₀ : ℂ) * Complex.I)) := by
    have hp_t := csqrt_add_sq_tendsto_of_sq_gt (c := 1) zero_le_one ht_sq_gt1
    have hp_lim_ne : (if 0 < t then -Complex.I else Complex.I) * ((Real.sqrt (t ^ 2 - 1) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (by split_ifs <;> simp) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht1_pos).ne')
    have hratio_t := (hq_t'.add (tendsto_const_nhds (x := (Real.sqrt A : ℂ)))).div (by simpa using hp_t) hp_lim_ne
    set u : ℂ := ((Real.sqrt (t ^ 2 - 1 - A) / Real.sqrt (t ^ 2 - 1) : ℝ) : ℂ) +
      ((if 0 < t then Real.sqrt A else -Real.sqrt A) / Real.sqrt (t ^ 2 - 1) : ℝ) * Complex.I
    have hratio_val :
        ((if 0 < t then -Complex.I else Complex.I) * ((Real.sqrt (t ^ 2 - 1 - A) : ℝ) : ℂ) + (Real.sqrt A : ℂ)) /
        ((if 0 < t then -Complex.I else Complex.I) * ((Real.sqrt (t ^ 2 - 1) : ℝ) : ℂ)) = u := by
      dsimp [u]
      have hsr_ne : ((Real.sqrt (t ^ 2 - 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht1_pos).ne'
      split_ifs
      · push_cast; field_simp [hsr_ne, Complex.I_ne_zero]
        ring_nf; rw [Complex.I_sq]; ring
      · push_cast; field_simp [hsr_ne, Complex.I_ne_zero]
        ring_nf; rw [Complex.I_sq]; ring
    rw [hratio_val] at hratio_t
    have hu_re : 0 < u.re := by dsimp [u]; simp; positivity
    have hu_slit : u ∈ Complex.slitPlane := Or.inl hu_re
    have hlog_u : Complex.log u / (π : ℂ) = (y₀ : ℂ) * Complex.I := by
      set θ : ℝ := if 0 < t then α else -α
      have h1plus : 1 + (Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A)) ^ 2 = (t ^ 2 - 1) / (t ^ 2 - 1 - A) := by
        rw [div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt htA_pos.le]
        field_simp [htA_pos.ne']; ring
      have hcos_α : Real.cos α = Real.sqrt (t ^ 2 - 1 - A) / Real.sqrt (t ^ 2 - 1) := by
        dsimp [α]; rw [Real.cos_arctan, h1plus, Real.sqrt_div ht1_pos.le, one_div_div]
      have hsin_α : Real.sin α = Real.sqrt A / Real.sqrt (t ^ 2 - 1) := by
        dsimp [α]; rw [Real.sin_arctan, h1plus, Real.sqrt_div ht1_pos.le]
        have hsA : Real.sqrt (t ^ 2 - 1 - A) ≠ 0 := (Real.sqrt_pos.mpr htA_pos).ne'
        have hs1 : Real.sqrt (t ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr ht1_pos).ne'
        field_simp [hsA, hs1]
      have hu_exp : u = Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        dsimp [u, θ]
        split_ifs
        · rw [hcos_α, hsin_α]
        · rw [Real.cos_neg, Real.sin_neg, hcos_α, hsin_α, neg_div]
      have hθ_lo : -π < ((θ : ℂ) * Complex.I).im := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero]
        dsimp [θ]; split_ifs <;> linarith [Real.pi_pos]
      have hθ_hi : ((θ : ℂ) * Complex.I).im ≤ π := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero]
        dsimp [θ]; split_ifs <;> linarith [Real.pi_pos]
      have hlog : Complex.log u = (θ : ℂ) * Complex.I := by
        rw [hu_exp, Complex.log_exp hθ_lo hθ_hi]
      rw [hlog]; dsimp [y₀, θ]; push_cast; ring
    have hlog_t := ((Complex.differentiableAt_log hu_slit).continuousAt.tendsto.comp hratio_t).div_const (π : ℂ)
    rwa [hlog_u] at hlog_t
  -- 3. Limit of `Re (b / csqrt(b² + Δ))` as `b → I * y₀` with `Re b > 0`:
  --    case `y₀² < Δ` (→ `0`) vs `Δ < y₀²` (→ `|y₀| / √(y₀² - Δ) > 0`).
  have hy_ne_sq : y₀ ^ 2 ≠ Δ := by rwa [hy₀_sq]
  rcases lt_or_gt_of_ne hy_ne_sq with hlt | hgt
  · -- `y₀² < Δ`: `b² + Δ → Δ - y₀² > 0 ∈ slitPlane`, so `Re(b / csqrt(b² + Δ)) → 0`
    have hpos : 0 < Δ - y₀ ^ 2 := by linarith
    have hval_sq : ((y₀ : ℂ) * Complex.I) ^ 2 + (Δ : ℂ) = ((Δ - y₀ ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    have hslit : ((y₀ : ℂ) * Complex.I) ^ 2 + (Δ : ℂ) ∈ Complex.slitPlane := by
      rw [hval_sq]; exact Or.inl (by rw [Complex.ofReal_re]; exact hpos)
    have hL_c : ContinuousAt (fun b : ℂ => (((π / 3 : ℝ) : ℂ) * (1 + b / csqrt (b ^ 2 + (Δ : ℂ)))).re)
        ((y₀ : ℂ) * Complex.I) :=
      Complex.continuous_re.continuousAt.comp
        (continuousAt_const.mul (continuousAt_const.add
          (continuousAt_id.div (csqrt_differentiableAt (f := fun b : ℂ => b ^ 2 + (Δ : ℂ)) (by fun_prop) hslit).continuousAt
            (csqrt_ne_zero_of_slitPlane hslit))))
    have hval_re : (((π / 3 : ℝ) : ℂ) * (1 + ((y₀ : ℂ) * Complex.I) /
        csqrt (((y₀ : ℂ) * Complex.I) ^ 2 + (Δ : ℂ)))).re = π / 3 := by
      rw [hval_sq, csqrt_ofReal hpos.le, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
      have hdiv : (((y₀ : ℂ) * Complex.I) / ((Real.sqrt (Δ - y₀ ^ 2) : ℝ) : ℂ)).re = 0 := by
        have : ((y₀ : ℂ) * Complex.I) / ((Real.sqrt (Δ - y₀ ^ 2) : ℝ) : ℂ) =
            ((y₀ / Real.sqrt (Δ - y₀ ^ 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this]; simp
      rw [hdiv, add_zero, mul_one]
    have hL_tend : Tendsto (fun w : ℂ =>
        (((π / 3 : ℝ) : ℂ) * (1 + bwMap A w / csqrt (bwMap A w ^ 2 + (Δ : ℂ)))).re)
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 (π / 3)) := by
      have h1 := hL_c.tendsto.comp hbw_tend
      rwa [hval_re] at h1
    refine ⟨π / 3, le_rfl, ?_⟩
    have hsum := hdu_tend.add hL_tend
    rw [zero_add] at hsum
    exact hsum.congr' (Eventually.of_forall fun w => by dsimp only; unfold spinHW; rw [Complex.add_re])
  · -- `Δ < y₀²`: `csqrt(b² + Δ) → (sign y₀) * I * √(y₀² - Δ)`, so `b / csqrt(b² + Δ) → |y₀| / √(y₀² - Δ) > 0`
    have hpos : 0 < y₀ ^ 2 - Δ := by linarith
    have hneg_val : -(((y₀ : ℂ) * Complex.I) ^ 2 + (Δ : ℂ)) = ((y₀ ^ 2 - Δ : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    have hslit_neg : -(((y₀ : ℂ) * Complex.I) ^ 2 + (Δ : ℂ)) ∈ Complex.slitPlane := by
      rw [hneg_val]; exact Or.inl (by rw [Complex.ofReal_re]; exact hpos)
    have hcs_neg_c : ContinuousAt (fun b : ℂ => csqrt (-(b ^ 2 + (Δ : ℂ)))) ((y₀ : ℂ) * Complex.I) :=
      (csqrt_differentiableAt (f := fun b : ℂ => -(b ^ 2 + (Δ : ℂ))) (by fun_prop) hslit_neg).continuousAt
    have hcs_neg_v : csqrt (-(((y₀ : ℂ) * Complex.I) ^ 2 + (Δ : ℂ))) = ((Real.sqrt (y₀ ^ 2 - Δ) : ℝ) : ℂ) := by
      rw [hneg_val, csqrt_ofReal hpos.le]
    have hcs_tend : Tendsto (fun w : ℂ => csqrt (bwMap A w ^ 2 + (Δ : ℂ)))
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
        (𝓝 ((if 0 < y₀ then Complex.I else -Complex.I) * ((Real.sqrt (y₀ ^ 2 - Δ) : ℝ) : ℂ))) := by
      have hbw_within : Tendsto (bwMap A) (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ)))
          (𝓝[{b : ℂ | 0 < b.re}] ((y₀ : ℂ) * Complex.I)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbw_tend
          (by filter_upwards [self_mem_nhdsWithin] with w hw; exact (bwMap_mem_halfSlitStrip hbt hw).1)
      have h_inner : Tendsto (fun b : ℂ => csqrt (b ^ 2 + (Δ : ℂ)))
          (𝓝[{b : ℂ | 0 < b.re}] ((y₀ : ℂ) * Complex.I))
          (𝓝 ((if 0 < y₀ then Complex.I else -Complex.I) * ((Real.sqrt (y₀ ^ 2 - Δ) : ℝ) : ℂ))) := by
        rcases lt_or_gt_of_ne hy₀_ne with hy_neg | hy_pos
        · have hnot : ¬ 0 < y₀ := not_lt.mpr hy_neg.le
          simp only [hnot, ↓reduceIte]
          have h1 : Tendsto (fun b : ℂ => -Complex.I * csqrt (-(b ^ 2 + (Δ : ℂ))))
              (𝓝[{b : ℂ | 0 < b.re}] ((y₀ : ℂ) * Complex.I))
              (𝓝 (-Complex.I * ((Real.sqrt (y₀ ^ 2 - Δ) : ℝ) : ℂ))) := by
            rw [← hcs_neg_v]; exact (continuousAt_const.mul hcs_neg_c).tendsto.mono_left nhdsWithin_le_nhds
          refine h1.congr' ?_
          have hev : ∀ᶠ b : ℂ in 𝓝 ((y₀ : ℂ) * Complex.I), b.im < 0 :=
            Complex.continuous_im.continuousAt.eventually (gt_mem_nhds (by simpa using hy_neg))
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with b hb him
          have hsq_im : (b ^ 2 + (Δ : ℂ)).im < 0 := by
            simp only [Complex.add_im, Complex.ofReal_im, add_zero, sq, Complex.mul_im]; nlinarith
          exact (csqrt_of_im_neg hsq_im).symm
        · simp only [hy_pos, ↓reduceIte]
          have h1 : Tendsto (fun b : ℂ => Complex.I * csqrt (-(b ^ 2 + (Δ : ℂ))))
              (𝓝[{b : ℂ | 0 < b.re}] ((y₀ : ℂ) * Complex.I))
              (𝓝 (Complex.I * ((Real.sqrt (y₀ ^ 2 - Δ) : ℝ) : ℂ))) := by
            rw [← hcs_neg_v]; exact (continuousAt_const.mul hcs_neg_c).tendsto.mono_left nhdsWithin_le_nhds
          refine h1.congr' ?_
          have hev : ∀ᶠ b : ℂ in 𝓝 ((y₀ : ℂ) * Complex.I), 0 < b.im :=
            Complex.continuous_im.continuousAt.eventually (lt_mem_nhds (by simpa using hy_pos))
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with b hb him
          have hsq_im : 0 < (b ^ 2 + (Δ : ℂ)).im := by
            simp only [Complex.add_im, Complex.ofReal_im, add_zero, sq, Complex.mul_im]; nlinarith
          exact (csqrt_of_im_pos hsq_im).symm
      exact h_inner.comp hbw_within
    have hcs_lim_ne : (if 0 < y₀ then Complex.I else -Complex.I) * ((Real.sqrt (y₀ ^ 2 - Δ) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (by split_ifs <;> simp) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
    have hdiv_t := hbw_tend.div hcs_tend hcs_lim_ne
    have hdiv_val : ((y₀ : ℂ) * Complex.I) /
        ((if 0 < y₀ then Complex.I else -Complex.I) * ((Real.sqrt (y₀ ^ 2 - Δ) : ℝ) : ℂ)) =
        ((|y₀| / Real.sqrt (y₀ ^ 2 - Δ) : ℝ) : ℂ) := by
      have hsr_ne : ((Real.sqrt (y₀ ^ 2 - Δ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
      split_ifs with hyp
      · rw [abs_of_pos hyp]; push_cast; field_simp [hsr_ne, Complex.I_ne_zero]
      · push Not at hyp
        have hyn : y₀ < 0 := lt_of_le_of_ne hyp hy₀_ne
        rw [abs_of_neg hyn]; push_cast; field_simp [hsr_ne, Complex.I_ne_zero]
    rw [hdiv_val] at hdiv_t
    set L : ℝ := π / 3 * (1 + |y₀| / Real.sqrt (y₀ ^ 2 - Δ))
    have hL_ge : π / 3 ≤ L := by
      dsimp [L]; have : 0 ≤ |y₀| / Real.sqrt (y₀ ^ 2 - Δ) := by positivity
      nlinarith [Real.pi_pos]
    have hL_tend : Tendsto (fun w : ℂ =>
        (((π / 3 : ℝ) : ℂ) * (1 + bwMap A w / csqrt (bwMap A w ^ 2 + (Δ : ℂ)))).re)
        (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (t : ℂ))) (𝓝 L) := by
      have h1 := Complex.continuous_re.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := ((π / 3 : ℝ) : ℂ))).mul ((tendsto_const_nhds (x := (1 : ℂ))).add hdiv_t))
      have hval : (((π / 3 : ℝ) : ℂ) * (1 + ((|y₀| / Real.sqrt (y₀ ^ 2 - Δ) : ℝ) : ℂ))).re = L := by
        dsimp [L]; rw [show ((π / 3 : ℝ) : ℂ) * (1 + ((|y₀| / Real.sqrt (y₀ ^ 2 - Δ) : ℝ) : ℂ)) =
          ((π / 3 * (1 + |y₀| / Real.sqrt (y₀ ^ 2 - Δ)) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      rwa [hval] at h1
    refine ⟨L, hL_ge, ?_⟩
    have hsum := hdu_tend.add hL_tend
    rw [zero_add] at hsum
    exact hsum.congr' (Eventually.of_forall fun w => by dsimp only; unfold spinHW; rw [Complex.add_re])

/-! ### Section 4: `isl:F3`(2) interior positivity and negativity -/

/-- **`isl:F3`(2), interior positivity**: for `b_t > 0`, `Δ ≥ 0`, and `C_1(b_t, Δ) ≤ 0`, the real
derivative `(U_orig^{(b_t)} + L_Δ)'(x)` is strictly positive on `(0, b_t)`. -/
theorem uOrig_add_spinL_deriv_pos {bt Δ x : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    (hC1 : szC1 bt Δ ≤ 0) (hx0 : 0 < x) (hx1 : x < bt) :
    0 < deriv (fun t : ℝ => uOrig bt Δ (t : ℂ) + spinL Δ t) x := by
  set A := aOfBt bt
  have hA : 0 < A := aOfBt_pos hbt
  -- First show `deriv (fun t => uOrig bt Δ t + spinL Δ t) x = (spinHW bt Δ (x : ℂ)).re`
  have hderiv_eq : deriv (fun t : ℝ => uOrig bt Δ (t : ℂ) + spinL Δ t) x = (spinHW bt Δ (x : ℂ)).re := by
    have hx_slit : (x : ℂ) ∈ slitStrip bt := by
      refine ⟨by simp, ?_⟩
      rintro ⟨_, habs⟩; simp only [Complex.ofReal_re, abs_of_pos hx0] at habs; linarith
    have isOpen_slit : IsOpen (slitStrip bt) := by
      have hstrip : IsOpen {b : ℂ | |b.im| < 1 / 2} :=
        isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
      have hslit : IsClosed {b : ℂ | b.im = 0 ∧ bt ≤ |b.re|} :=
        (isClosed_eq Complex.continuous_im continuous_const).inter
          (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_re))
      exact hstrip.inter hslit.isOpen_compl
    have hd_uB : HasDerivAt (uOrigB bt Δ) (deriv (uOrigB bt Δ) (x : ℂ)) (x : ℂ) :=
      ((uOrigB_differentiableOn hbt hΔ).differentiableAt (isOpen_slit.mem_nhds hx_slit)).hasDerivAt
    have hd_u : HasDerivAt (fun t : ℝ => uOrig bt Δ (t : ℂ)) (deriv (uOrigB bt Δ) (x : ℂ)).re x := by
      have h1 : HasDerivAt (fun t : ℝ => uOrigB bt Δ (t : ℂ)) (deriv (uOrigB bt Δ) (x : ℂ)) x := by
        have hcomp := (hd_uB.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt
        exact hcomp.congr_deriv (by simp)
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
    have hd_L := hasDerivAt_spinL_pos hx0 hΔ
    have hd_sum : HasDerivAt (fun t : ℝ => uOrig bt Δ (t : ℂ) + spinL Δ t)
        ((deriv (uOrigB bt Δ) (x : ℂ)).re + π / 3 * (x / Real.sqrt (x ^ 2 + Δ) + 1)) x :=
      hd_u.add hd_L
    rw [hd_sum.deriv]
    unfold spinHW
    rw [Complex.add_re]
    congr 1
    have hsq_eq : ((x : ℂ) ^ 2 + (Δ : ℂ)) = ((x ^ 2 + Δ : ℝ) : ℂ) := by push_cast; rfl
    rw [hsq_eq, csqrt_ofReal (by positivity)]
    have h1 : ((π / 3 : ℝ) : ℂ) * (1 + (x : ℂ) / ((Real.sqrt (x ^ 2 + Δ) : ℝ) : ℂ)) =
        ((π / 3 * (x / Real.sqrt (x ^ 2 + Δ) + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.ofReal_re]
  rw [hderiv_eq]
  -- Apply `halfPlane_re_poissonJensen` to `G z = -spinHW bt Δ (bwMap A (-I * z))`
  obtain ⟨M, _, hM⟩ := spinHW_global_lower_bound hbt hΔ hC1
  let G : ℂ → ℂ := fun z => -spinHW bt Δ (bwMap A (-Complex.I * z))
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} := by
    have hrot : DifferentiableOn ℂ (fun z : ℂ => -Complex.I * z) {z : ℂ | 0 < z.im} :=
      (differentiable_id.const_mul (-Complex.I)).differentiableOn
    have hbw : DifferentiableOn ℂ (fun z : ℂ => bwMap A (-Complex.I * z)) {z : ℂ | 0 < z.im} :=
      (bwMap_differentiableOn hA).comp hrot fun z hz => by simpa using hz
    have hcomp : DifferentiableOn ℂ (fun z : ℂ => spinHW bt Δ (bwMap A (-Complex.I * z))) {z : ℂ | 0 < z.im} :=
      (spinHW_differentiableOn hbt hΔ).comp hbw fun z hz => bwMap_mem_halfSlitStrip hbt (by simpa using hz)
    exact hcomp.neg
  have hG_bd : ∀ z : ℂ, 0 < z.im → (G z).re ≤ M := fun z hz => by
    dsimp [G]; linarith [hM (-Complex.I * z) (by simpa using hz)]
  -- Build the boundary function `u_bdy : ℝ → ℝ` using `Classical.choose` on the good points
  let S_bad : Set ℝ :=
    ({0, 1, -1, Real.sqrt (1 + A), -Real.sqrt (1 + A)} : Set ℝ) ∪
    {t : ℝ | Real.sqrt (1 + A) < |t| ∧
      (Real.arctan (Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A)) / π) ^ 2 = Δ}
  have hS_fin : S_bad.Finite := by
    refine (Set.toFinite _).union ?_
    -- At most 2 solutions to `arctan(√A / √(t² - 1 - A)) / π = ±√Δ`, i.e., `t² = 1 + A + A / tan²(π √Δ)`
    by_cases hΔ0 : Δ = 0
    · refine Set.Finite.subset (s := ∅) Set.finite_empty fun t ht => ?_
      have h1 : 0 < Real.arctan (Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A)) / π := by
        have hsq : 1 + A < t ^ 2 := by
          have := pow_lt_pow_left₀ ht.1 (Real.sqrt_nonneg _) two_ne_zero
          rw [Real.sq_sqrt (by linarith), sq_abs] at this; exact this
        have : 0 < Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A) :=
          div_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr (by linarith))
        exact div_pos (Real.arctan_pos.mpr this) Real.pi_pos
      rw [hΔ0] at ht
      nlinarith [ht.2]
    · by_cases hΔ_ge : 1 / 4 ≤ Δ
      · refine Set.Finite.subset (s := ∅) Set.finite_empty fun t ht => ?_
        have hlt : Real.arctan (Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A)) / π < 1 / 2 := by
          have := Real.arctan_lt_pi_div_two (Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A))
          rw [div_lt_iff₀ Real.pi_pos]; linarith
        have hnn : 0 ≤ Real.arctan (Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A)) / π := by
          have hsq : 1 + A < t ^ 2 := by
            have := pow_lt_pow_left₀ ht.1 (Real.sqrt_nonneg _) two_ne_zero
            rw [Real.sq_sqrt (by linarith), sq_abs] at this; exact this
          have : 0 ≤ Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A) := by positivity
          exact div_nonneg (Real.arctan_nonneg.mpr this) Real.pi_pos.le
        have : (Real.arctan (Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A)) / π) ^ 2 < 1 / 4 := by nlinarith
        linarith [ht.2]
      · push Not at hΔ_ge
        set c := Real.sqrt (1 + A + A / Real.tan (π * Real.sqrt Δ) ^ 2)
        refine Set.Finite.subset (s := ({c, -c} : Set ℝ)) (Set.toFinite _) fun t ht => ?_
        have hsq : 1 + A < t ^ 2 := by
          have := pow_lt_pow_left₀ ht.1 (Real.sqrt_nonneg _) two_ne_zero
          rw [Real.sq_sqrt (by linarith), sq_abs] at this; exact this
        have hpos_arg : 0 < Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A) :=
          div_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr (by linarith))
        have harctan_pos : 0 < Real.arctan (Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A)) :=
          Real.arctan_pos.mpr hpos_arg
        have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm hΔ0)
        have heq_rt : Real.arctan (Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A)) / π = Real.sqrt Δ := by
          have h1 := congrArg Real.sqrt ht.2
          rwa [Real.sqrt_sq (div_nonneg harctan_pos.le Real.pi_pos.le)] at h1
        have heq_arc : Real.arctan (Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A)) = π * Real.sqrt Δ := by
          rw [← heq_rt]; field_simp [Real.pi_pos.ne']
        have htan : Real.tan (π * Real.sqrt Δ) = Real.sqrt A / Real.sqrt (t ^ 2 - 1 - A) := by
          rw [← heq_arc, Real.tan_arctan]
        have htan_pos : 0 < Real.tan (π * Real.sqrt Δ) := by rw [htan]; exact hpos_arg
        have ht2_eq : t ^ 2 = 1 + A + A / Real.tan (π * Real.sqrt Δ) ^ 2 := by
          have h1 : Real.tan (π * Real.sqrt Δ) ^ 2 = A / (t ^ 2 - 1 - A) := by
            rw [htan, div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt (by linarith)]
          rw [h1]
          have hne : t ^ 2 - 1 - A ≠ 0 := by linarith
          field_simp [hA.ne', hne]; ring
        have hc2 : c ^ 2 = 1 + A + A / Real.tan (π * Real.sqrt Δ) ^ 2 := Real.sq_sqrt (by positivity)
        have htsq : t ^ 2 = c ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp htsq with rfl | rfl <;> simp
  -- Pointwise existence of boundary limit `u(σ)` with `u(σ) ≤ 0` and `u(σ) ≤ -π/3` on `(1, √(1+A))`
  have hlim_ex : ∀ σ : ℝ, σ ∉ S_bad →
      ∃ L : ℝ, (1 < |σ| → π / 3 ≤ L) ∧ (0 ≤ L) ∧
        Tendsto (fun z : ℂ => (G z).re) (𝓝[{z : ℂ | 0 < z.im}] (σ : ℂ)) (𝓝 (-L)) := by
    intro σ hσ
    have hσ0 : σ ≠ 0 := fun h => hσ (Or.inl (by simp [h]))
    have hσ1 : |σ| ≠ 1 := by
      intro h; rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
      · exact hσ (Or.inl (by simp))
      · exact hσ (Or.inl (by simp))
    have hσA : |σ| ≠ Real.sqrt (1 + A) := by
      intro h; rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
      · exact hσ (Or.inl (by simp))
      · exact hσ (Or.inl (by simp))
    have hrot : Tendsto (fun z : ℂ => -Complex.I * z)
        (𝓝[{z : ℂ | 0 < z.im}] (σ : ℂ)) (𝓝[{w : ℂ | 0 < w.re}] (-Complex.I * (σ : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz; simpa using hz
    rcases lt_or_gt_of_ne hσ1 with hlt1 | hgt1
    · refine ⟨0, fun h => absurd h (not_lt.mpr hlt1.le), le_rfl, ?_⟩
      have h1 := ((spinHW_tendsto_slit hbt hΔ hσ0 hlt1).comp hrot).neg
      simpa [G, Complex.neg_re] using h1
    · rcases lt_or_gt_of_ne hσA with hltA | hgtA
      · obtain ⟨L, hL, htend⟩ := spinHW_tendsto_edge hbt hΔ hgt1 hltA
        refine ⟨L, fun _ => hL, by linarith [Real.pi_pos], ?_⟩
        have h1 := (htend.comp hrot).neg
        simpa [G, Complex.neg_re] using h1
      · have hyΔ : (Real.arctan (Real.sqrt A / Real.sqrt (σ ^ 2 - 1 - A)) / π) ^ 2 ≠ Δ :=
          fun h => hσ (Or.inr ⟨hgtA, h⟩)
        obtain ⟨L, hL, htend⟩ := spinHW_tendsto_imag hbt hΔ hgtA hyΔ
        refine ⟨L, fun _ => hL, by linarith [Real.pi_pos], ?_⟩
        have h1 := (htend.comp hrot).neg
        simpa [G, Complex.neg_re] using h1
  classical
  let u : ℝ → ℝ := fun σ =>
    if h : σ ∈ S_bad then 0 else -(Classical.choose (hlim_ex σ h))
  have hG_bdy : ∀ᵐ σ : ℝ ∂volume,
      Tendsto (fun z : ℂ => (G z).re) (𝓝[{z : ℂ | 0 < z.im}] (σ : ℂ)) (𝓝 (u σ)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hS_fin.measure_zero volume)] with σ hσ
    dsimp [u]; simp only [hσ, ↓reduceDIte]
    exact (Classical.choose_spec (hlim_ex σ hσ)).2.2
  -- Evaluate at `z₀ = I * w₀` where `bwMap A w₀ = x`
  obtain ⟨w₀, hw₀_pos, hbw₀⟩ := bwMap_pos_real_surj hbt hx0 hx1
  set z₀ : ℂ := Complex.I * (w₀ : ℂ)
  have hz₀_im : 0 < z₀.im := by dsimp [z₀]; simp [hw₀_pos]
  obtain ⟨hInt_u, hLe_u⟩ := halfPlane_re_poissonJensen hG_diff hG_bd hG_bdy hz₀_im
  have hGz₀ : (G z₀).re = -(spinHW bt Δ (x : ℂ)).re := by
    have hrot0 : -Complex.I * z₀ = (w₀ : ℂ) := by
      dsimp [z₀]; rw [← mul_assoc]; simp
    dsimp [G]; rw [hrot0, hbw₀]
  -- Show `∫ σ, u σ * poissonKernel z₀.re z₀.im σ < 0` because `u ≤ 0` everywhere and `u ≤ -π/3` on `Ioo 1 (√(1+A))`!
  have hsqrt_gt : 1 < Real.sqrt (1 + A) := by
    have : (1 : ℝ) < 1 + A := by linarith
    simpa using Real.sqrt_lt_sqrt zero_le_one this
  have hu_nonpos : ∀ σ : ℝ, u σ ≤ 0 := fun σ => by
    dsimp [u]
    by_cases hσ : σ ∈ S_bad
    · simp only [hσ, ↓reduceDIte]; exact le_rfl
    · simp only [hσ, ↓reduceDIte]; linarith [(Classical.choose_spec (hlim_ex σ hσ)).2.1]
  have hu_edge : ∀ σ ∈ Ioo 1 (Real.sqrt (1 + A)), u σ ≤ -(π / 3) := by
    intro σ hσ
    have hnot_bad : σ ∉ S_bad := by
      rintro (h1 | h2)
      · simp only [mem_insert_iff, mem_singleton_iff] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> linarith [hσ.1, hσ.2, Real.sqrt_nonneg (1 + A)]
      · have h2' : Real.sqrt (1 + A) < |σ| := h2.1
        rw [abs_of_pos (by linarith [hσ.1] : 0 < σ)] at h2'
        linarith [h2', hσ.2]
    dsimp [u]; simp only [hnot_bad, ↓reduceDIte]
    have hgt1 : 1 < |σ| := by rw [abs_of_pos (by linarith [hσ.1] : 0 < σ)]; exact hσ.1
    linarith [(Classical.choose_spec (hlim_ex σ hnot_bad)).1 hgt1]
  have hint_neg : ∫ σ : ℝ, u σ * poissonKernel z₀.re z₀.im σ < 0 := by
    have h1 : ∫ σ : ℝ, u σ * poissonKernel z₀.re z₀.im σ ≤
        ∫ σ in Ioo 1 (Real.sqrt (1 + A)), u σ * poissonKernel z₀.re z₀.im σ := by
      have hneg_ge : ∫ σ in Ioo 1 (Real.sqrt (1 + A)), -(u σ * poissonKernel z₀.re z₀.im σ) ≤
          ∫ σ : ℝ, -(u σ * poissonKernel z₀.re z₀.im σ) := by
        conv_rhs => rw [← setIntegral_univ]
        refine setIntegral_mono_set
          (show IntegrableOn (fun σ => -(u σ * poissonKernel z₀.re z₀.im σ)) univ volume from hInt_u.neg.integrableOn)
          (Eventually.of_forall fun σ =>
            neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hu_nonpos σ) (poissonKernel_nonneg hz₀_im.le σ)))
          (Eventually.of_forall fun _ _ => mem_univ _)
      rw [integral_neg, integral_neg] at hneg_ge
      linarith
    have h2 : ∫ σ in Ioo 1 (Real.sqrt (1 + A)), u σ * poissonKernel z₀.re z₀.im σ ≤
        ∫ σ in Ioo 1 (Real.sqrt (1 + A)), (-(π / 3)) * poissonKernel z₀.re z₀.im σ := by
      refine setIntegral_mono_on hInt_u.integrableOn
        ((integrable_poissonKernel z₀.re hz₀_im).integrableOn.const_mul _)
        measurableSet_Ioo fun σ hσ =>
          mul_le_mul_of_nonneg_right (hu_edge σ hσ) (poissonKernel_nonneg hz₀_im.le σ)
    have hpk_pos : 0 < ∫ σ in Ioo 1 (Real.sqrt (1 + A)), poissonKernel z₀.re z₀.im σ := by
      have hcont : ContinuousOn (poissonKernel z₀.re z₀.im) (Icc 1 (Real.sqrt (1 + A))) :=
        (continuous_poissonKernel z₀.re hz₀_im).continuousOn
      obtain ⟨σ0, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, ⟨le_rfl, hsqrt_gt.le⟩⟩ hcont
      have hmin_pos : 0 < poissonKernel z₀.re z₀.im σ0 := poissonKernel_pos hz₀_im σ0
      have hconst_int : IntegrableOn (fun _ : ℝ => poissonKernel z₀.re z₀.im σ0) (Ioo 1 (Real.sqrt (1 + A))) :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      have hle := setIntegral_mono_on hconst_int (integrable_poissonKernel z₀.re hz₀_im).integrableOn
        measurableSet_Ioo fun σ hσ => hmin (Ioo_subset_Icc_self hσ)
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hsqrt_gt.le, smul_eq_mul] at hle
      have hpos_prod : 0 < (Real.sqrt (1 + A) - 1) * poissonKernel z₀.re z₀.im σ0 :=
        mul_pos (by linarith) hmin_pos
      linarith
    rw [integral_const_mul] at h2
    nlinarith [Real.pi_pos]
  rw [hGz₀] at hLe_u
  linarith

/-- **`isl:F3`(2), interior negativity**: for `b_t > 0`, `Δ ≥ 0`, and `C_1(b_t, Δ) ≤ 0`,
`U_orig^{(b_t)}(x) + L_Δ(x) < 0` for all `x ∈ [0, b_t)`. -/
theorem uOrig_add_spinL_neg {bt Δ x : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    (hC1 : szC1 bt Δ ≤ 0) (hx0 : 0 ≤ x) (hx1 : x < bt) :
    uOrig bt Δ (x : ℂ) + spinL Δ x < 0 := by
  let f : ℝ → ℝ := fun t => uOrig bt Δ (t : ℂ) + spinL Δ t
  have hf_cont : ContinuousOn f (Ico 0 bt) := by
    have h1 : ContinuousOn (fun t : ℝ => uOrig bt Δ (t : ℂ)) (Ico 0 bt) :=
      (continuousOn_uOrig_real hbt hΔ).mono fun t ht => ⟨by linarith [ht.1], ht.2⟩
    have h2 : ContinuousOn (spinL Δ) (Ico 0 bt) := by
      have : Continuous (spinL Δ) := by unfold spinL; fun_prop
      exact this.continuousOn
    exact h1.add h2
  have hf_mono : StrictMonoOn f (Ico 0 bt) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 bt) hf_cont ?_
    intro t ht
    rw [interior_Ico] at ht
    exact uOrig_add_spinL_deriv_pos hbt hΔ hC1 ht.1 ht.2
  -- Pick midpoint `m = (x + bt) / 2 ∈ (x, bt)`: `f x < f m`, and `f m ≤ lim_{y ↑ bt} f y = 0`!
  set m : ℝ := (x + bt) / 2
  have hxm : x < m := by dsimp [m]; linarith
  have hm_lt : m < bt := by dsimp [m]; linarith
  have hfx_lt : f x < f m := hf_mono ⟨hx0, hx1⟩ ⟨by linarith, hm_lt⟩ hxm
  have hf_lim : Tendsto f (𝓝[<] bt) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => uOrig bt Δ (t : ℂ)) (𝓝[<] bt) (𝓝 (-spinL Δ bt)) := by
      have hmaps : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] bt) (𝓝[slitStrip bt] (bt : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -bt < bt))]
          with t ht1 ht2
        refine ⟨by simp, ?_⟩
        rintro ⟨_, habs⟩
        simp only [Complex.ofReal_re] at habs
        have hlt : |t| < bt := abs_lt.mpr ⟨ht2, ht1⟩
        linarith
      exact (uOrig_tendsto_tip hbt hΔ).comp hmaps
    have h2 : Tendsto (spinL Δ) (𝓝[<] bt) (𝓝 (spinL Δ bt)) := by
      have : Continuous (spinL Δ) := by unfold spinL; fun_prop
      exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [f] using h1.add h2
  have hfm_le : f m ≤ 0 := by
    refine ge_of_tendsto hf_lim ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hm_lt)] with y hy1 hy2
    exact (hf_mono ⟨by linarith, hm_lt⟩ ⟨by linarith [mem_Ioi.mp hy2], hy1⟩ hy2).le
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.uOrig_add_spinL_deriv_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uOrig_add_spinL_deriv_pos

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.uOrig_add_spinL_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uOrig_add_spinL_neg

end FormalResearch.ModularBootstrap.Spin.SpinZ

