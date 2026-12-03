module

public import FormalResearch.ModularBootstrap.FiveTerm.RegulariserDefect

/-!
# Two-sided detuning estimates for the regularised minimiser (`ctu:common-functional` (3))

`constant_term_universality.tex`, Lemma ctu.2a (3): with `m_ε = mEps ε`, `q(y) = 4y²/(1+y²)²`,
`u = m_ε(iy)`, `v = m_ε(e^{-iψ})`, the detuning of `F_ε = m_ε F_*` is `D_ε(y) = |1 + q(y) v/u|`
and `R_ε(y) = q(y) |v/u|`.  For `ε ∈ (0, 1/2)`, `y ∈ (0,1)`:

* `detEps_bounds`: `1 < D_ε ≤ 1 + R_ε` and `R_ε/12 ≤ D_ε - 1`, `R_ε ≤ 3/2`, so `1 < D_ε ≤ 1 + √2`;
* `rEps_bounds`: `(1/2) y^{5/2} (ε+y)^{-1/2} ≤ R_ε ≤ 8 y^{5/2} (ε+y)^{-1/2}`.

These involve only `m_ε` and `q`, hence are independent of the datum `(w, A)` (the phase-locked ratio
`K F_*(e^{-iψ})/F_*(iy) = q(y)` is `ctu:qy`, `fStar_detuning_WA`).  Proved unconditionally.  The numerical
comparison `1 + √2 < cosh(π/2)` of the paper is not part of this module.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real
open FormalResearch.ModularBootstrap.FiveTerm

namespace FormalResearch.ModularBootstrap.Mixtures

/-- The phase-locked detuning ratio `q(y) = 4y²/(1+y²)²` (`ctu:qy`). -/
noncomputable def qDet (y : ℝ) : ℝ := 4 * y ^ 2 / (1 + y ^ 2) ^ 2

/-- `D_ε(y) = |1 + q(y) m_ε(e^{-iψ})/m_ε(iy)|`. -/
noncomputable def detEps (ε y : ℝ) : ℝ :=
  ‖1 + (qDet y : ℂ) * (mEps ε (starRingEnd ℂ (wPt y)) / mEps ε (Complex.I * (y : ℂ)))‖

/-- `R_ε(y) = q(y) |m_ε(e^{-iψ})/m_ε(iy)|`. -/
noncomputable def rEps (ε y : ℝ) : ℝ :=
  qDet y * (‖mEps ε (starRingEnd ℂ (wPt y))‖ / ‖mEps ε (Complex.I * (y : ℂ))‖)

section

variable {ε y : ℝ}

lemma norm_u_pow4 (hy0 : 0 < y) (hy1 : y < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ‖mEps ε (Complex.I * (y : ℂ))‖ ^ 4 = (1 + y ^ 2) / (1 + (1 - ε) ^ 2 * y ^ 2) := by
  have h := mEps_slit_sq hy0 hy1 hε0 hε1
  have e : ‖mEps ε (Complex.I * (y : ℂ))‖ ^ 4 = Complex.normSq (mEps ε (Complex.I * (y : ℂ)) ^ 2) := by
    rw [Complex.normSq_eq_norm_sq, norm_pow]; ring
  rw [e, h, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
  have hA : (1 + (1 - ε) ^ 2 * y ^ 2) ≠ 0 := by positivity
  field_simp
  ring

lemma norm_v_pow4 (hy0 : 0 < y) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ‖mEps ε (starRingEnd ℂ (wPt y))‖ ^ 4 = 4 * y ^ 2 / (ε ^ 2 + (2 - ε) ^ 2 * y ^ 2) := by
  have h := mEps_arc_sq hy0 hε0 hε1
  have e : ‖mEps ε (starRingEnd ℂ (wPt y))‖ ^ 4 =
      Complex.normSq (mEps ε (starRingEnd ℂ (wPt y)) ^ 2) := by
    rw [Complex.normSq_eq_norm_sq, norm_pow]; ring
  rw [e, h, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
  have hD : (ε ^ 2 + (2 - ε) ^ 2 * y ^ 2) ≠ 0 := by positivity
  field_simp
  ring

lemma norm_u_bounds (hy0 : 0 < y) (hy1 : y < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 ≤ ‖mEps ε (Complex.I * (y : ℂ))‖ ∧ ‖mEps ε (Complex.I * (y : ℂ))‖ ≤ 6 / 5 := by
  have h4 := norm_u_pow4 hy0 hy1 hε0 hε1
  set x := ‖mEps ε (Complex.I * (y : ℂ))‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have hA : 0 < 1 + (1 - ε) ^ 2 * y ^ 2 := by positivity
  have hy2 : y ^ 2 < 1 := by nlinarith only [hy0, hy1]
  constructor
  · by_contra h
    push Not at h
    have h1 := pow_lt_one₀ hx0 h (by norm_num : (4 : ℕ) ≠ 0)
    rw [h4, div_lt_one hA] at h1
    nlinarith only [h1, sq_nonneg y, mul_nonneg (sq_nonneg (1 - ε)) (sq_nonneg y), hε0, hε1,
      mul_nonneg (mul_nonneg hε0.le (sub_nonneg.2 hε1.le)) (sq_nonneg y), mul_nonneg hε0.le (sq_nonneg y)]
  · by_contra h
    push Not at h
    have h1 : (6 / 5 : ℝ) ^ 4 < x ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [h4, lt_div_iff₀ hA] at h1
    nlinarith only [h1, hy2, sq_nonneg y, mul_nonneg (sq_nonneg (1 - ε)) (sq_nonneg y)]

lemma norm_v_le (hy0 : 0 < y) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ‖mEps ε (starRingEnd ℂ (wPt y))‖ ≤ 6 / 5 := by
  have h4 := norm_v_pow4 hy0 hε0 (by linarith)
  set x := ‖mEps ε (starRingEnd ℂ (wPt y))‖ with hx
  have hD : 0 < ε ^ 2 + (2 - ε) ^ 2 * y ^ 2 := by positivity
  by_contra h
  push Not at h
  have h1 : (6 / 5 : ℝ) ^ 4 < x ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [h4, lt_div_iff₀ hD] at h1
  have h2 : (2 : ℝ) ≤ (2 - ε) ^ 2 := by nlinarith only [hε1, hε0]
  nlinarith only [h1, h2, sq_nonneg ε, sq_nonneg y, mul_nonneg (sq_nonneg y) (sub_nonneg.2 h2),
    mul_nonneg (sq_nonneg ε) (sq_nonneg y)]

/-- Abstract core of the detuning estimate: `u` close to the positive axis, `v` in the sector `|Im v| ≤ Re v`. -/
lemma det_core {u v : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hu1 : 1 ≤ ‖u‖) (hu2 : ‖u‖ ≤ 6 / 5)
    (hu0 : 1 / 2 ≤ u.re) (hu4 : |u.im| ≤ 1 / 2) (hv1 : 0 < v.re) (hv2 : |v.im| ≤ v.re)
    (hv3 : ‖v‖ ≤ 6 / 5) :
    1 < ‖1 + (q : ℂ) * (v / u)‖ ∧ ‖1 + (q : ℂ) * (v / u)‖ ≤ 1 + q * (‖v‖ / ‖u‖) ∧
      q * (‖v‖ / ‖u‖) / 12 ≤ ‖1 + (q : ℂ) * (v / u)‖ - 1 ∧ q * (‖v‖ / ‖u‖) ≤ 6 / 5 := by
  set z : ℂ := (q : ℂ) * (v / u) with hz
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le one_pos hu1
  have hv_pos : 0 < ‖v‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h] at hv1; simp at hv1
  have hzn : ‖z‖ = q * (‖v‖ / ‖u‖) := by
    rw [hz, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hzpos : 0 < ‖z‖ := by rw [hzn]; positivity
  have hN : Complex.normSq u = ‖u‖ ^ 2 := by rw [Complex.normSq_eq_norm_sq]
  have hNpos : 0 < Complex.normSq u := by rw [hN]; positivity
  have hN1 : 1 ≤ Complex.normSq u := by rw [hN]; nlinarith only [hu1]
  have hN2 : Complex.normSq u ≤ 36 / 25 := by rw [hN]; nlinarith only [hu2, hu_pos]
  have hu3 : 4 / 5 ≤ u.re := by
    by_contra h
    push Not at h
    have : u.re ^ 2 + u.im ^ 2 = Complex.normSq u := by rw [Complex.normSq_apply]; ring
    have h2 : |u.im| ^ 2 ≤ 1 / 4 := by nlinarith only [hu4, abs_nonneg u.im]
    rw [sq_abs] at h2
    nlinarith only [this, hN1, h2, h, hu0]
  have hvim : v.im * u.im ≥ -(v.re / 2) := by
    have h1 : |v.im * u.im| ≤ v.re / 2 := by
      rw [abs_mul]
      nlinarith only [hv2, hu4, abs_nonneg v.im, abs_nonneg u.im]
    linarith only [(abs_le.1 h1).1]
  have hre_num : 3 / 10 * v.re ≤ v.re * u.re + v.im * u.im := by
    nlinarith only [hvim, hu3, hv1]
  have hRe : z.re = q * ((v.re * u.re + v.im * u.im) / Complex.normSq u) := by
    rw [hz, Complex.re_ofReal_mul, Complex.div_re]
    congr 1
    have : v.im * u.im / Complex.normSq u + v.re * u.re / Complex.normSq u =
      (v.re * u.re + v.im * u.im) / Complex.normSq u := by ring
    simp only [mul_comm]
    ring
  -- Re(v/u) ≥ ‖v/u‖ / 6
  have hvsq : ‖v‖ ^ 2 ≤ 2 * v.re ^ 2 := by
    have : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : v.im ^ 2 ≤ v.re ^ 2 := by
      rw [← sq_abs v.im]; exact pow_le_pow_left₀ (abs_nonneg _) hv2 2
    nlinarith only [this, h2]
  have hq6 : ‖v‖ / ‖u‖ / 6 ≤ (v.re * u.re + v.im * u.im) / Complex.normSq u := by
    have hlow : 3 / 10 * v.re / Complex.normSq u ≤ (v.re * u.re + v.im * u.im) / Complex.normSq u :=
      div_le_div_of_nonneg_right hre_num hNpos.le
    refine le_trans ?_ hlow
    have hsq : (‖v‖ / ‖u‖ / 6) ^ 2 ≤ (3 / 10 * v.re / Complex.normSq u) ^ 2 := by
      have hu2' : ‖u‖ ^ 2 ≤ 36 / 25 := by nlinarith only [hu2, hu_pos]
      have hn : 0 < ‖u‖ ^ 2 := by positivity
      have e1 : (‖v‖ / ‖u‖ / 6) ^ 2 = ‖v‖ ^ 2 / (36 * ‖u‖ ^ 2) := by
        field_simp; norm_num
      have e2 : (3 / 10 * v.re / Complex.normSq u) ^ 2 = 9 * v.re ^ 2 / (100 * (‖u‖ ^ 2) ^ 2) := by
        rw [hN]; field_simp; norm_num
      rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
      have hk : 100 * ‖v‖ ^ 2 * ‖u‖ ^ 2 ≤ 324 * v.re ^ 2 := by
        have := mul_le_mul hvsq hu2' hn.le (by positivity)
        nlinarith only [this, sq_nonneg v.re]
      nlinarith only [mul_le_mul_of_nonneg_left hk hn.le]
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  have hRez : ‖z‖ / 6 ≤ z.re := by
    rw [hRe, hzn]
    have := mul_le_mul_of_nonneg_left hq6 hq0.le
    linarith only [this]
  have hq_le : ‖v‖ / ‖u‖ ≤ 6 / 5 := by
    rw [div_le_iff₀ hu_pos]; nlinarith only [hv3, hu1]
  have hzle : ‖z‖ ≤ 6 / 5 := by
    rw [hzn]; calc q * (‖v‖ / ‖u‖) ≤ 1 * (‖v‖ / ‖u‖) :=
          mul_le_mul_of_nonneg_right hq1 (by positivity)
      _ ≤ 6 / 5 := by linarith only [hq_le]
  have hD2 : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  have hDle : ‖1 + z‖ ≤ 1 + ‖z‖ := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 1 + ‖z‖ := by rw [norm_one]
  have hDgt : 1 < ‖1 + z‖ := by
    by_contra h
    push Not at h
    have h2 : ‖1 + z‖ ^ 2 ≤ 1 := by nlinarith only [h, norm_nonneg (1 + z)]
    nlinarith only [h2, hD2, hRez, hzpos]
  rw [← hzn]
  refine ⟨hDgt, hDle, ?_, hzle⟩
  have hD0 : ‖1 + z‖ ≤ 11 / 5 := by linarith only [hDle, hzle]
  nlinarith only [hD2, hRez, hzpos, hD0, hDgt, mul_nonneg (sub_nonneg.2 hDgt.le) (sub_nonneg.2 hD0)]

lemma qDet_pos (hy0 : 0 < y) : 0 < qDet y := by unfold qDet; positivity

lemma qDet_le_one : qDet y ≤ 1 := by
  unfold qDet
  rw [div_le_one (by positivity)]
  nlinarith only [sq_nonneg (1 - y ^ 2)]

/-- **`ctu:common-functional` (3), `1 < D_ε ≤ 1 + R_ε ≤ 1 + 6/5 < 1 + √2` and `D_ε - 1 ≥ R_ε / 12`.** -/
theorem detEps_bounds (hy0 : 0 < y) (hy1 : y < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    1 < detEps ε y ∧ detEps ε y ≤ 1 + rEps ε y ∧ rEps ε y / 12 ≤ detEps ε y - 1 ∧
      rEps ε y ≤ 6 / 5 := by
  have hε1' : ε < 1 := by linarith
  obtain ⟨a1, a2, a3⟩ := slit_facts hy0 hy1 hε0 hε1'
  obtain ⟨b1, b2, b3⟩ := arc_facts hy0 hε0 hε1'
  obtain ⟨n1, n2⟩ := norm_u_bounds hy0 hy1 hε0 hε1'
  have n3 := norm_v_le hy0 hε0 hε1
  have h4 : |(mEps ε (Complex.I * (y : ℂ))).im| ≤ 1 / 2 := by
    refine a3.trans ?_
    nlinarith only [hε1, hy1, hε0, hy0, mul_pos hε0 hy0]
  exact det_core (qDet_pos hy0) qDet_le_one n1 n2 (by linarith only [a1]) h4 b1 b2 n3

lemma rEps_pow4 (hy0 : 0 < y) (hy1 : y < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    rEps ε y ^ 4 = qDet y ^ 4 * (4 * y ^ 2 / (ε ^ 2 + (2 - ε) ^ 2 * y ^ 2)) /
      ((1 + y ^ 2) / (1 + (1 - ε) ^ 2 * y ^ 2)) := by
  unfold rEps
  rw [mul_pow, div_pow, norm_v_pow4 hy0 hε0 hε1, norm_u_pow4 hy0 hy1 hε0 hε1]
  ring

lemma tBound_pow4 (hy0 : 0 < y) (hε0 : 0 < ε) :
    (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)) ^ 4 = y ^ 10 / (ε + y) ^ 2 := by
  have hεy : 0 < ε + y := by linarith
  have h1 : (y ^ (5 / 2 : ℝ)) ^ 4 = y ^ 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le,
      show (5 / 2 : ℝ) * ((4 : ℕ) : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : ((ε + y) ^ (-1 / 2 : ℝ)) ^ 4 = ((ε + y) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hεy.le,
      show (-1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hεy.le,
      Real.rpow_natCast]
  rw [mul_pow, h1, h2, div_eq_mul_inv]

/-- **`ctu:common-functional` (3), `D_ε - 1 ≍ R_ε ≍ y^{5/2}(ε+y)^{-1/2}`** (the estimate on `R_ε`):
`(1/2) y^{5/2} (ε+y)^{-1/2} ≤ R_ε ≤ 8 y^{5/2} (ε+y)^{-1/2}`. -/
theorem rEps_bounds (hy0 : 0 < y) (hy1 : y < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    1 / 2 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)) ≤ rEps ε y ∧
      rEps ε y ≤ 8 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)) := by
  have hε1' : ε < 1 := by linarith
  have hεy : 0 < ε + y := by linarith
  have hR0 : 0 ≤ rEps ε y := by
    unfold rEps; exact mul_nonneg (qDet_pos hy0).le (by positivity)
  have hT0 : 0 ≤ y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ) := by positivity
  have hT4 := tBound_pow4 hy0 hε0
  have hR4 := rEps_pow4 hy0 hy1 hε0 hε1'
  set T := y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ) with hT
  set R := rEps ε y with hR
  have hD : 0 < ε ^ 2 + (2 - ε) ^ 2 * y ^ 2 := by positivity
  have hA : 0 < 1 + (1 - ε) ^ 2 * y ^ 2 := by positivity
  have hy2 : y ^ 2 < 1 := by nlinarith only [hy0, hy1]
  have hq1 : y ^ 2 ≤ qDet y := by
    unfold qDet; rw [le_div_iff₀ (by positivity)]
    nlinarith only [hy2, sq_nonneg y, mul_nonneg (sq_nonneg y) (sq_nonneg y)]
  have hq2 : qDet y ≤ 4 * y ^ 2 := by
    unfold qDet; rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg y, mul_nonneg (sq_nonneg y) (sq_nonneg y),
      mul_nonneg (mul_nonneg (sq_nonneg y) (sq_nonneg y)) (sq_nonneg y)]
  have hq0 : 0 ≤ qDet y := (qDet_pos hy0).le
  have hDup : ε ^ 2 + (2 - ε) ^ 2 * y ^ 2 ≤ 4 * (ε + y) ^ 2 := by
    have h2 : (2 - ε) ^ 2 ≤ 4 := by nlinarith only [hε0, hε1]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg y), hε0, hy0, mul_pos hε0 hy0, sq_nonneg ε]
  have hDlo : (ε + y) ^ 2 ≤ 2 * (ε ^ 2 + (2 - ε) ^ 2 * y ^ 2) := by
    have h2 : (1 : ℝ) ≤ (2 - ε) ^ 2 := by nlinarith only [hε1]
    nlinarith only [sq_nonneg (ε - y), mul_nonneg (sq_nonneg y) (sub_nonneg.2 h2)]
  have hF : R ^ 4 = qDet y ^ 4 * (4 * y ^ 2 / (ε ^ 2 + (2 - ε) ^ 2 * y ^ 2)) *
      ((1 + (1 - ε) ^ 2 * y ^ 2) / (1 + y ^ 2)) := by
    rw [hR4, div_div_eq_mul_div]
    field_simp
  have hfrac_lo : 1 / 2 ≤ (1 + (1 - ε) ^ 2 * y ^ 2) / (1 + y ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hy2, sq_nonneg ((1 - ε) * y)]
  have hfrac_hi : (1 + (1 - ε) ^ 2 * y ^ 2) / (1 + y ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg hε0.le (sub_nonneg.2 hε1'.le)) (sq_nonneg y),
      mul_nonneg hε0.le (sq_nonneg y), sq_nonneg y, mul_nonneg (sq_nonneg ε) (sq_nonneg y)]
  have hDq_lo : y ^ 2 / (ε + y) ^ 2 ≤ 4 * y ^ 2 / (ε ^ 2 + (2 - ε) ^ 2 * y ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) hD]
    nlinarith only [mul_le_mul_of_nonneg_left hDup (sq_nonneg y)]
  have hDq_hi : 4 * y ^ 2 / (ε ^ 2 + (2 - ε) ^ 2 * y ^ 2) ≤ 8 * y ^ 2 / (ε + y) ^ 2 := by
    rw [div_le_div_iff₀ hD (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hDlo (sq_nonneg y)]
  constructor
  · -- `R⁴ ≥ y^{10}/(2(ε+y)²) ≥ (T/2)⁴`
    have hq4 : y ^ 8 ≤ qDet y ^ 4 := by
      calc y ^ 8 = (y ^ 2) ^ 4 := by ring
        _ ≤ qDet y ^ 4 := pow_le_pow_left₀ (sq_nonneg y) hq1 4
    have h5 : y ^ 8 * (y ^ 2 / (ε + y) ^ 2) * (1 / 2) ≤ R ^ 4 := by
      rw [hF]
      exact mul_le_mul (mul_le_mul hq4 hDq_lo (by positivity) (by positivity)) hfrac_lo (by norm_num)
        (by positivity)
    have h6 : (1 / 2 * T) ^ 4 ≤ R ^ 4 := by
      rw [mul_pow, hT4]
      have e : y ^ 8 * (y ^ 2 / (ε + y) ^ 2) * (1 / 2) = y ^ 10 / (ε + y) ^ 2 * (1 / 2) := by
        field_simp
      have hnn : 0 ≤ y ^ 10 / (ε + y) ^ 2 := by positivity
      nlinarith only [h5, e, hnn]
    exact (pow_le_pow_iff_left₀ (by positivity) hR0 (by norm_num)).1 h6
  · have hq4 : qDet y ^ 4 ≤ 256 * y ^ 8 := by
      calc qDet y ^ 4 ≤ (4 * y ^ 2) ^ 4 := pow_le_pow_left₀ hq0 hq2 4
        _ = 256 * y ^ 8 := by ring
    have h5 : R ^ 4 ≤ 256 * y ^ 8 * (8 * y ^ 2 / (ε + y) ^ 2) * 1 := by
      rw [hF]
      exact mul_le_mul (mul_le_mul hq4 hDq_hi (by positivity) (by positivity)) hfrac_hi (by positivity)
        (by positivity)
    have h6 : R ^ 4 ≤ (8 * T) ^ 4 := by
      rw [mul_pow, hT4]
      have e : 256 * y ^ 8 * (8 * y ^ 2 / (ε + y) ^ 2) * 1 = 2048 * (y ^ 10 / (ε + y) ^ 2) := by
        field_simp; ring
      have hnn : 0 ≤ y ^ 10 / (ε + y) ^ 2 := by positivity
      nlinarith only [h5, e, hnn]
    exact (pow_le_pow_iff_left₀ hR0 (by positivity) (by norm_num)).1 h6

/-- **`ctu:common-functional` (3), `D_ε - 1 ≍ y^{5/2}(ε+y)^{-1/2}`**, with `1 < D_ε ≤ 11/5 < 1 + √2`:
`(1/24) y^{5/2} (ε+y)^{-1/2} ≤ D_ε - 1 ≤ 8 y^{5/2} (ε+y)^{-1/2}`, uniformly in `y ∈ (0,1)`, `ε ∈ (0,1/2)`. -/
theorem detEps_sub_one_bounds (hy0 : 0 < y) (hy1 : y < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    1 < detEps ε y ∧ detEps ε y ≤ 1 + √2 ∧
      1 / 24 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)) ≤ detEps ε y - 1 ∧
      detEps ε y - 1 ≤ 8 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)) := by
  obtain ⟨d1, d2, d3, d4⟩ := detEps_bounds hy0 hy1 hε0 hε1
  obtain ⟨r1, r2⟩ := rEps_bounds hy0 hy1 hε0 hε1
  have hs : (6 / 5 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  refine ⟨d1, by linarith only [d2, d4, hs], by linarith only [d3, r1], by linarith only [d2, r2]⟩

end

end FormalResearch.ModularBootstrap.Mixtures

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.detEps_sub_one_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.detEps_sub_one_bounds

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.rEps_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.rEps_bounds
