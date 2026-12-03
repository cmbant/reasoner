module

public import FormalResearch.ModularBootstrap.Spin.SpinZFStar

/-!
# SPIN-Z: continuous bounded descent `FStarHat` of `F_*` to `{Re zeta >= 0}` (`isl:H2`(1))

Paper II, `CFT/modular_bootstrap/paper/spinning_integer_multipliers.tex`, Section `isl:H2`(1),
formula `isl:eq-H25`.  At `b_t = xi_*` (`A = sinh^2(pi xi_*) = 1`), the conformal coordinate
`zeta = zeta_{xi_*}(b)` satisfies `sinh(pi b) = sqrt(1 - zeta^2) / sqrt(1 + zeta^2)` and
`sqrt(1 - sinh^2(pi b)) = sqrt 2 * zeta / sqrt(1 + zeta^2)` on the fourth quadrant.  Using
branch-cut-free square roots `sqrtUpper` on `{Im w >= 0}` and `sqrtLower` on `{Im w <= 0}`,
the descent `FStarHat` is defined explicitly on the closed fourth quadrant
`closedFourthQuad = {Re zeta >= 0, Im zeta <= 0}` and extended to `{Re zeta >= 0}` by
real symmetry (`FStarHat (conj zeta) = conj (FStarHat zeta)`).

Main results:
* `FStarHat_continuousOn`: `ContinuousOn FStarHat {zeta : ℂ | 0 ≤ zeta.re}`, including at
  `zeta = 1` (`b = 0`, value `2 pi`), `zeta = 0` (`b = xi_*`, value `pi / xi_*`), and
  `zeta = +-i` (`Re b -> +inf`, values `-+ 2 pi i`);
* `FStarHat_conj`: `FStarHat (conj zeta) = conj (FStarHat zeta)` on `{Re zeta >= 0}`;
* `FStarHat_zetaB`: `FStarHat (zetaB 1 b) = FStar b` on `slitStrip xiStar`;
* `FStarHat_tendsto_infty`: `FStarHat zeta -> 4 pi xi_*` as `‖zeta‖ -> +inf` in `{Re zeta >= 0}`;
* `FStarHat_bdd` and `FStar_bdd`: uniform bounds on `{Re zeta >= 0}` and `slitStrip xiStar`.
-/

@[expose] public section

open Real Complex Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Branch-cut-free half-plane square roots -/

/-- `omega = (1 + i) / sqrt 2`, square root of `i`. -/
noncomputable def omegaPos : ℂ := (1 + Complex.I) / ((√2 : ℝ) : ℂ)

/-- `omega' = (1 - i) / sqrt 2`, square root of `-i`. -/
noncomputable def omegaNeg : ℂ := (1 - Complex.I) / ((√2 : ℝ) : ℂ)

lemma sqrt_two_ne_zero_C : ((√2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'

lemma sqrt_two_sq_C : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num

lemma omegaPos_sq : omegaPos ^ 2 = Complex.I := by
  unfold omegaPos
  rw [div_pow, sqrt_two_sq_C]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma omegaNeg_sq : omegaNeg ^ 2 = -Complex.I := by
  unfold omegaNeg
  rw [div_pow, sqrt_two_sq_C]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma omegaPos_mul_omegaNeg : omegaPos * omegaNeg = 1 := by
  unfold omegaPos omegaNeg
  rw [div_mul_div_comm, ← pow_two, sqrt_two_sq_C]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma omegaNeg_mul_omegaPos : omegaNeg * omegaPos = 1 := by
  rw [mul_comm, omegaPos_mul_omegaNeg]

/-- Upper-half-plane continuous square root `sqrtUpper w = omega * csqrt (-i w)`. -/
noncomputable def sqrtUpper (w : ℂ) : ℂ := omegaPos * csqrt (-Complex.I * w)

/-- Lower-half-plane continuous square root `sqrtLower w = omega' * csqrt (i w)`. -/
noncomputable def sqrtLower (w : ℂ) : ℂ := omegaNeg * csqrt (Complex.I * w)

lemma sqrtUpper_sq (w : ℂ) : sqrtUpper w ^ 2 = w := by
  unfold sqrtUpper
  rw [mul_pow, omegaPos_sq, csqrt_sq]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma sqrtLower_sq (w : ℂ) : sqrtLower w ^ 2 = w := by
  unfold sqrtLower
  rw [mul_pow, omegaNeg_sq, csqrt_sq]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma norm_csqrt (z : ℂ) : ‖csqrt z‖ = √‖z‖ := by
  have h : ‖csqrt z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, csqrt_sq]
  rw [← Real.sqrt_sq (norm_nonneg (csqrt z)), h]

lemma csqrt_continuousAt_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) : ContinuousAt csqrt z := by
  by_cases h0 : z = 0
  · subst h0
    rw [ContinuousAt, show csqrt 0 = 0 by simp [csqrt]]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun w : ℂ => √‖w‖) := Real.continuous_sqrt.comp continuous_norm
    simpa [norm_csqrt] using hcont.tendsto (0 : ℂ)
  · have hslit : z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases eq_or_lt_of_le hz with hre | hre
      · right; intro him; exact h0 (Complex.ext hre.symm him)
      · left; exact hre
    exact continuousAt_cpow_const hslit

lemma sqrtUpper_continuousAt {w : ℂ} (hw : 0 ≤ w.im) : ContinuousAt sqrtUpper w := by
  have hre : 0 ≤ (-Complex.I * w).re := by simp [hw]
  have h1 : ContinuousAt csqrt (-Complex.I * w) := csqrt_continuousAt_of_re_nonneg hre
  have h2 : ContinuousAt (fun z : ℂ => -Complex.I * z) w := (continuous_const.mul continuous_id).continuousAt
  unfold sqrtUpper
  exact continuousAt_const.mul (h1.comp h2)

lemma sqrtLower_continuousAt {w : ℂ} (hw : w.im ≤ 0) : ContinuousAt sqrtLower w := by
  have hre : 0 ≤ (Complex.I * w).re := by simp [hw]
  have h1 : ContinuousAt csqrt (Complex.I * w) := csqrt_continuousAt_of_re_nonneg hre
  have h2 : ContinuousAt (fun z : ℂ => Complex.I * z) w := (continuous_const.mul continuous_id).continuousAt
  unfold sqrtLower
  exact continuousAt_const.mul (h1.comp h2)

lemma csqrt_abs_im_le_re {z : ℂ} (hz : 0 ≤ z.re) : |((csqrt z).im)| ≤ (csqrt z).re := by
  have hre := csqrt_re_nonneg z
  have hsq : (csqrt z).re ^ 2 - (csqrt z).im ^ 2 = z.re := by
    have := congrArg Complex.re (csqrt_sq z)
    rwa [sq_re] at this
  rw [abs_le]
  constructor <;> nlinarith

lemma sqrtUpper_re_im_nonneg {w : ℂ} (hw : 0 ≤ w.im) :
    0 ≤ (sqrtUpper w).re ∧ 0 ≤ (sqrtUpper w).im := by
  have hz : 0 ≤ (-Complex.I * w).re := by simp [hw]
  have habs := csqrt_abs_im_le_re hz
  have ⟨h1, h2⟩ := abs_le.mp habs
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  set s := csqrt (-Complex.I * w)
  have hre : (omegaPos * s).re = (s.re - s.im) / √2 := by
    unfold omegaPos
    rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
    simp [Complex.mul_re]
  have him : (omegaPos * s).im = (s.re + s.im) / √2 := by
    unfold omegaPos
    rw [div_mul_eq_mul_div, Complex.div_ofReal_im]
    simp [Complex.mul_im]; ring
  unfold sqrtUpper
  rw [hre, him]
  exact ⟨div_nonneg (by linarith) hs2.le, div_nonneg (by linarith) hs2.le⟩

lemma sqrtLower_re_nonneg_im_nonpos {w : ℂ} (hw : w.im ≤ 0) :
    0 ≤ (sqrtLower w).re ∧ (sqrtLower w).im ≤ 0 := by
  have hz : 0 ≤ (Complex.I * w).re := by simp [hw]
  have habs := csqrt_abs_im_le_re hz
  have ⟨h1, h2⟩ := abs_le.mp habs
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  set s := csqrt (Complex.I * w)
  have hre : (omegaNeg * s).re = (s.re + s.im) / √2 := by
    unfold omegaNeg
    rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
    simp [Complex.mul_re]
  have him : (omegaNeg * s).im = (s.im - s.re) / √2 := by
    unfold omegaNeg
    rw [div_mul_eq_mul_div, Complex.div_ofReal_im]
    simp [Complex.mul_im]; ring
  unfold sqrtLower
  rw [hre, him]
  exact ⟨div_nonneg (by linarith) hs2.le, div_nonpos_of_nonpos_of_nonneg (by linarith) hs2.le⟩

lemma sqrtUpper_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : sqrtUpper (x : ℂ) = ((√x : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [sqrtUpper, csqrt]
  · unfold sqrtUpper
    have hsq : (omegaNeg * ((√x : ℝ) : ℂ)) ^ 2 = -Complex.I * (x : ℂ) := by
      rw [mul_pow, omegaNeg_sq, ← Complex.ofReal_pow, Real.sq_sqrt hx]
    have hre : 0 < (omegaNeg * ((√x : ℝ) : ℂ)).re := by
      unfold omegaNeg
      rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
      simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.I_re, Complex.ofReal_re,
        Complex.sub_im, Complex.one_im, Complex.I_im, Complex.ofReal_im, sub_zero, mul_zero,
        one_mul]
      exact div_pos (Real.sqrt_pos.mpr hpos) (Real.sqrt_pos.mpr zero_lt_two)
    rw [← hsq, csqrt_sq_of_re_pos hre, ← mul_assoc, omegaPos_mul_omegaNeg, one_mul]

lemma sqrtUpper_ofReal_nonpos {x : ℝ} (hx : x ≤ 0) :
    sqrtUpper (x : ℂ) = Complex.I * ((√(-x) : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hx with rfl | hneg
  · simp [sqrtUpper, csqrt]
  · unfold sqrtUpper
    have hpos : 0 < -x := by linarith
    have hsq : (omegaPos * ((√(-x) : ℝ) : ℂ)) ^ 2 = -Complex.I * (x : ℂ) := by
      rw [mul_pow, omegaPos_sq, ← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
      push_cast; ring
    have hre : 0 < (omegaPos * ((√(-x) : ℝ) : ℂ)).re := by
      unfold omegaPos
      rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
      simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re, Complex.ofReal_re,
        Complex.add_im, Complex.one_im, Complex.I_im, Complex.ofReal_im, add_zero, mul_zero,
        sub_zero, one_mul]
      exact div_pos (Real.sqrt_pos.mpr hpos) (Real.sqrt_pos.mpr zero_lt_two)
    rw [← hsq, csqrt_sq_of_re_pos hre, ← mul_assoc, ← pow_two, omegaPos_sq]

lemma sqrtUpper_eq_csqrt {w : ℂ} (hw : 0 < w.im) : sqrtUpper w = csqrt w := by
  obtain ⟨hre, him⟩ := csqrt_quadrant_of_im_pos hw
  set s := csqrt w
  have hsq : (omegaNeg * s) ^ 2 = -Complex.I * w := by
    rw [mul_pow, omegaNeg_sq, csqrt_sq]
  have hre' : 0 < (omegaNeg * s).re := by
    unfold omegaNeg
    rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.I_re, Complex.sub_im,
      Complex.one_im, Complex.I_im]
    exact div_pos (by linarith) (Real.sqrt_pos.mpr zero_lt_two)
  unfold sqrtUpper
  rw [← hsq, csqrt_sq_of_re_pos hre', ← mul_assoc, omegaPos_mul_omegaNeg, one_mul]

lemma sqrtLower_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : sqrtLower (x : ℂ) = ((√x : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [sqrtLower, csqrt]
  · unfold sqrtLower
    have hsq : (omegaPos * ((√x : ℝ) : ℂ)) ^ 2 = Complex.I * (x : ℂ) := by
      rw [mul_pow, omegaPos_sq, ← Complex.ofReal_pow, Real.sq_sqrt hx]
    have hre : 0 < (omegaPos * ((√x : ℝ) : ℂ)).re := by
      unfold omegaPos
      rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
      simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re, Complex.ofReal_re,
        Complex.add_im, Complex.one_im, Complex.I_im, Complex.ofReal_im, add_zero, mul_zero,
        sub_zero, one_mul]
      exact div_pos (Real.sqrt_pos.mpr hpos) (Real.sqrt_pos.mpr zero_lt_two)
    rw [← hsq, csqrt_sq_of_re_pos hre, ← mul_assoc, omegaNeg_mul_omegaPos, one_mul]

lemma sqrtLower_ofReal_nonpos {x : ℝ} (hx : x ≤ 0) :
    sqrtLower (x : ℂ) = -Complex.I * ((√(-x) : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hx with rfl | hneg
  · simp [sqrtLower, csqrt]
  · unfold sqrtLower
    have hpos : 0 < -x := by linarith
    have hsq : (omegaNeg * ((√(-x) : ℝ) : ℂ)) ^ 2 = Complex.I * (x : ℂ) := by
      rw [mul_pow, omegaNeg_sq, ← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
      push_cast; ring
    have hre : 0 < (omegaNeg * ((√(-x) : ℝ) : ℂ)).re := by
      unfold omegaNeg
      rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
      simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.I_re, Complex.ofReal_re,
        Complex.sub_im, Complex.one_im, Complex.I_im, Complex.ofReal_im, sub_zero, mul_zero,
        one_mul]
      exact div_pos (Real.sqrt_pos.mpr hpos) (Real.sqrt_pos.mpr zero_lt_two)
    rw [← hsq, csqrt_sq_of_re_pos hre, ← mul_assoc, ← pow_two, omegaNeg_sq]

lemma sqrtLower_eq_csqrt {w : ℂ} (hw : w.im < 0) : sqrtLower w = csqrt w := by
  obtain ⟨hre, him⟩ := csqrt_quadrant_of_im_neg hw
  set s := csqrt w
  have hsq : (omegaPos * s) ^ 2 = Complex.I * w := by
    rw [mul_pow, omegaPos_sq, csqrt_sq]
  have hre' : 0 < (omegaPos * s).re := by
    unfold omegaPos
    rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
    simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re, Complex.add_im,
      Complex.one_im, Complex.I_im]
    exact div_pos (by linarith) (Real.sqrt_pos.mpr zero_lt_two)
  unfold sqrtLower
  rw [← hsq, csqrt_sq_of_re_pos hre', ← mul_assoc, omegaNeg_mul_omegaPos, one_mul]

/-! ### Explicit descent `FStarHat` on the closed right half-plane -/

/-- Closed fourth quadrant `{Re zeta >= 0, Im zeta <= 0}`. -/
def closedFourthQuad : Set ℂ := {ζ | 0 ≤ ζ.re ∧ ζ.im ≤ 0}

/-- `sqrt(1 - zeta^2)` on `closedFourthQuad`. -/
noncomputable def fN (ζ : ℂ) : ℂ := sqrtUpper (1 - ζ ^ 2)

/-- `sqrt(1 + zeta^2)` on `closedFourthQuad`. -/
noncomputable def fD (ζ : ℂ) : ℂ := sqrtLower (1 + ζ ^ 2)

/-- `(sqrt 2 + sqrt(1 - zeta^2)) / sqrt(1 + zeta^2)` = `exp(pi b(zeta))`. -/
noncomputable def fE (ζ : ℂ) : ℂ := (((√2 : ℝ) : ℂ) + fN ζ) / fD ζ

/-- `(sqrt 2 * zeta + i sqrt(1 - zeta^2)) / sqrt(1 + zeta^2)` = `i sinh(pi b) + sqrt(1 - sinh^2(pi b))`. -/
noncomputable def fU (ζ : ℂ) : ℂ := (((√2 : ℝ) : ℂ) * ζ + Complex.I * fN ζ) / fD ζ

/-- Inverse chart `b(zeta) = log(fE zeta) / pi` extended to `closedFourthQuad \ {-i}`. -/
noncomputable def fB (ζ : ℂ) : ℂ := Complex.log (fE ζ) / (π : ℂ)

/-- Descent of `F_*` on the closed fourth quadrant `closedFourthQuad`. -/
noncomputable def FStarHatQ (ζ : ℂ) : ℂ :=
  if ζ = 1 then (2 * π : ℂ)
  else if ζ = -Complex.I then 2 * (π : ℂ) * Complex.I
  else (-2 * Complex.I * Complex.log (fU ζ)) / fB ζ

/-- Descent of `F_*` on the closed right half-plane `{Re zeta >= 0}`, extended from
`closedFourthQuad` by real symmetry (`isl:H2`(1), `isl:eq-H25`). -/
noncomputable def FStarHat (ζ : ℂ) : ℂ :=
  if ζ.im ≤ 0 then FStarHatQ ζ else starRingEnd ℂ (FStarHatQ (starRingEnd ℂ ζ))

lemma one_sub_sq_im_nonneg {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) : 0 ≤ (1 - ζ ^ 2).im := by
  simp only [Complex.sub_im, Complex.one_im, sq_im, zero_sub]
  nlinarith [hζ.1, hζ.2]

lemma one_add_sq_im_nonpos {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) : (1 + ζ ^ 2).im ≤ 0 := by
  simp only [Complex.add_im, Complex.one_im, sq_im, zero_add]
  nlinarith [hζ.1, hζ.2]

lemma fN_sq (ζ : ℂ) : fN ζ ^ 2 = 1 - ζ ^ 2 := sqrtUpper_sq _
lemma fD_sq (ζ : ℂ) : fD ζ ^ 2 = 1 + ζ ^ 2 := sqrtLower_sq _

lemma fN_re_im_nonneg {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) : 0 ≤ (fN ζ).re ∧ 0 ≤ (fN ζ).im :=
  sqrtUpper_re_im_nonneg (one_sub_sq_im_nonneg hζ)

lemma fD_re_nonneg_im_nonpos {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) :
    0 ≤ (fD ζ).re ∧ (fD ζ).im ≤ 0 :=
  sqrtLower_re_nonneg_im_nonpos (one_add_sq_im_nonpos hζ)

lemma fN_continuousAt {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) : ContinuousAt fN ζ := by
  have h1 : ContinuousAt (fun z : ℂ => (1 : ℂ) - z ^ 2) ζ := by fun_prop
  exact ContinuousAt.comp (f := fun z : ℂ => (1 : ℂ) - z ^ 2)
    (sqrtUpper_continuousAt (one_sub_sq_im_nonneg hζ)) h1

lemma fD_continuousAt {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) : ContinuousAt fD ζ := by
  have h1 : ContinuousAt (fun z : ℂ => (1 : ℂ) + z ^ 2) ζ := by fun_prop
  exact ContinuousAt.comp (f := fun z : ℂ => (1 : ℂ) + z ^ 2)
    (sqrtLower_continuousAt (one_add_sq_im_nonpos hζ)) h1

lemma fD_ne_zero {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (hne : ζ ≠ -Complex.I) : fD ζ ≠ 0 := by
  intro h0
  have h1 : 1 + ζ ^ 2 = 0 := by rw [← fD_sq ζ, h0]; simp
  have h2 : (ζ - Complex.I) * (ζ + Complex.I) = 0 := by
    have : (ζ - Complex.I) * (ζ + Complex.I) = ζ ^ 2 + 1 := by ring_nf; rw [Complex.I_sq]; ring
    rw [this]; linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · have : ζ = Complex.I := sub_eq_zero.mp h
    have him := hζ.2; rw [this] at him; simp at him; linarith
  · exact hne (eq_neg_of_add_eq_zero_left h)

lemma fN_eq_zero_iff {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) : fN ζ = 0 ↔ ζ = 1 := by
  constructor
  · intro h0
    have h1 : 1 - ζ ^ 2 = 0 := by rw [← fN_sq ζ, h0]; simp
    have h2 : (ζ - 1) * (ζ + 1) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · have : ζ = -1 := eq_neg_of_add_eq_zero_left h
      have hre := hζ.1; rw [this] at hre; simp at hre; linarith
  · rintro rfl
    unfold fN sqrtUpper; simp [csqrt]

lemma fE_mem_slitPlane {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (hne : ζ ≠ -Complex.I) :
    fE ζ ∈ Complex.slitPlane := by
  have hD0 := fD_ne_zero hζ hne
  obtain ⟨hNr, hNi⟩ := fN_re_im_nonneg hζ
  obtain ⟨hDr, hDi⟩ := fD_re_nonneg_im_nonpos hζ
  have hDn : 0 < Complex.normSq (fD ζ) := Complex.normSq_pos.mpr hD0
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  set a := ((√2 : ℝ) : ℂ) + fN ζ with ha
  have har : 0 < a.re := by simp [ha]; linarith
  have hai : 0 ≤ a.im := by simp [ha]; linarith
  have him_eq : (fE ζ).im = (a.im * (fD ζ).re - a.re * (fD ζ).im) / Complex.normSq (fD ζ) := by
    unfold fE; rw [← ha, Complex.div_im]; ring
  have him_nonneg : 0 ≤ (fE ζ).im := by
    rw [him_eq]
    exact div_nonneg (by nlinarith) hDn.le
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le him_nonneg with h0 | hpos
  · left
    have hnum0 : a.im * (fD ζ).re - a.re * (fD ζ).im = 0 := by
      have := h0.symm
      rw [him_eq, div_eq_zero_iff] at this
      exact this.resolve_right hDn.ne'
    have hDi0 : (fD ζ).im = 0 := by nlinarith
    have hDr_pos : 0 < (fD ζ).re := lt_of_le_of_ne hDr fun h => hD0 (Complex.ext h.symm hDi0)
    unfold fE
    rw [← ha, Complex.div_re, hDi0]
    have : 0 < a.re * (fD ζ).re / Complex.normSq (fD ζ) := div_pos (mul_pos har hDr_pos) hDn
    simpa using this
  · exact Or.inr hpos.ne'

lemma fE_inv {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (hne : ζ ≠ -Complex.I) :
    (fE ζ)⁻¹ = (((√2 : ℝ) : ℂ) - fN ζ) / fD ζ := by
  have hD0 := fD_ne_zero hζ hne
  have hprod : fE ζ * ((((√2 : ℝ) : ℂ) - fN ζ) / fD ζ) = 1 := by
    unfold fE
    rw [div_mul_div_comm, ← pow_two]
    have hnum : (((√2 : ℝ) : ℂ) + fN ζ) * (((√2 : ℝ) : ℂ) - fN ζ) = fD ζ ^ 2 := by
      have : (((√2 : ℝ) : ℂ) + fN ζ) * (((√2 : ℝ) : ℂ) - fN ζ) =
          ((√2 : ℝ) : ℂ) ^ 2 - fN ζ ^ 2 := by ring
      rw [this, sqrt_two_sq_C, fN_sq, fD_sq]; ring
    rw [hnum, div_self (pow_ne_zero 2 hD0)]
  exact inv_eq_of_mul_eq_one_right hprod

lemma sinh_cosh_fB {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (hne : ζ ≠ -Complex.I) :
    Complex.sinh (π * fB ζ) = fN ζ / fD ζ ∧ Complex.cosh (π * fB ζ) = ((√2 : ℝ) : ℂ) / fD ζ := by
  have hE0 : fE ζ ≠ 0 := Complex.slitPlane_ne_zero (fE_mem_slitPlane hζ hne)
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hm : (π : ℂ) * fB ζ = Complex.log (fE ζ) := by unfold fB; field_simp
  have hexp : Complex.exp (Complex.log (fE ζ)) = fE ζ := Complex.exp_log hE0
  have hexp' : Complex.exp (-Complex.log (fE ζ)) = (((√2 : ℝ) : ℂ) - fN ζ) / fD ζ := by
    rw [Complex.exp_neg, hexp, fE_inv hζ hne]
  constructor
  · rw [hm, Complex.sinh, hexp, hexp']; unfold fE; ring
  · rw [hm, Complex.cosh, hexp, hexp']; unfold fE; ring

lemma fB_ne_zero {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (h1 : ζ ≠ 1) (hI : ζ ≠ -Complex.I) :
    fB ζ ≠ 0 := by
  intro h0
  have hs := (sinh_cosh_fB hζ hI).1
  rw [h0, mul_zero, Complex.sinh_zero] at hs
  have hN0 : fN ζ = 0 := (div_eq_zero_iff.mp hs.symm).resolve_right (fD_ne_zero hζ hI)
  exact h1 ((fN_eq_zero_iff hζ).mp hN0)

/-- For `ζ in closedFourthQuad` with `0 < ζ.re`, `Re (sqrt 2 * ζ / fD ζ) > 0`. -/
lemma sqrt_two_mul_div_fD_re_pos {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (hre : 0 < ζ.re) :
    0 < (((√2 : ℝ) : ℂ) * ζ / fD ζ).re := by
  have hne : ζ ≠ -Complex.I := by intro e; rw [e] at hre; simp at hre
  have hD0 := fD_ne_zero hζ hne
  obtain ⟨hDr, hDi⟩ := fD_re_nonneg_im_nonpos hζ
  have hDn : 0 < Complex.normSq (fD ζ) := Complex.normSq_pos.mpr hD0
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hDr_pos : 0 < (fD ζ).re := by
    refine lt_of_le_of_ne hDr fun h0 => ?_
    have hDi_neg : (fD ζ).im < 0 := lt_of_le_of_ne hDi fun h1 => hD0 (Complex.ext h0.symm h1)
    have him0 : (1 + ζ ^ 2).im = 0 := by
      rw [← fD_sq ζ, sq_im, ← h0]; ring
    simp only [Complex.add_im, Complex.one_im, sq_im, zero_add] at him0
    have hζi : ζ.im = 0 := by nlinarith
    have hre_pos : 0 < (1 + ζ ^ 2).re := by
      simp only [Complex.add_re, Complex.one_re, sq_re, hζi]; nlinarith
    have hre_neg : (1 + ζ ^ 2).re < 0 := by
      rw [← fD_sq ζ, sq_re, ← h0]; nlinarith
    linarith
  rw [mul_div_assoc, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_pos hs2 ?_
  rw [Complex.div_re, ← add_div]
  have hnum : 0 < ζ.re * (fD ζ).re + ζ.im * (fD ζ).im := by nlinarith [hζ.2]
  exact div_pos hnum hDn

/-- For `ζ in closedFourthQuad` with `0 < ζ.re`, `FStarHatQ ζ = FStar (fB ζ)`. -/
lemma FStarHatQ_eq_FStar_fB {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (hre : 0 < ζ.re) :
    FStarHatQ ζ = FStar (fB ζ) := by
  have hneI : ζ ≠ -Complex.I := by intro e; rw [e] at hre; simp at hre
  by_cases h1 : ζ = 1
  · subst h1
    have hE1 : fE 1 = 1 := by
      unfold fE fN fD
      have h1N : sqrtUpper (1 - (1 : ℂ) ^ 2) = 0 := by simp [sqrtUpper, csqrt]
      have h1D : sqrtLower (1 + (1 : ℂ) ^ 2) = ((√2 : ℝ) : ℂ) := by
        rw [show (1 : ℂ) + (1 : ℂ) ^ 2 = ((2 : ℝ) : ℂ) by norm_num, sqrtLower_ofReal_nonneg zero_le_two]
      rw [h1N, h1D, add_zero, div_self sqrt_two_ne_zero_C]
    have hfB1 : fB 1 = 0 := by unfold fB; rw [hE1, Complex.log_one, zero_div]
    rw [hfB1, FStar_zero]
    simp [FStarHatQ]
  · have hfB0 : fB ζ ≠ 0 := fB_ne_zero hζ h1 hneI
    have hD0 := fD_ne_zero hζ hneI
    obtain ⟨hsh, _⟩ := sinh_cosh_fB hζ hneI
    have hc_re : 0 < (((√2 : ℝ) : ℂ) * ζ / fD ζ).re := sqrt_two_mul_div_fD_re_pos hζ hre
    have hc_sq : (((√2 : ℝ) : ℂ) * ζ / fD ζ) ^ 2 = 1 - Complex.sinh (π * fB ζ) ^ 2 := by
      rw [hsh, div_pow, div_pow, mul_pow, sqrt_two_sq_C, fN_sq, fD_sq]
      have h1ζ : 1 + ζ ^ 2 ≠ 0 := by rw [← fD_sq]; exact pow_ne_zero 2 hD0
      field_simp
      ring
    have hcsqrt : csqrt (1 - Complex.sinh (π * fB ζ) ^ 2) = ((√2 : ℝ) : ℂ) * ζ / fD ζ := by
      rw [← hc_sq, csqrt_sq_of_re_pos hc_re]
    have harg : Complex.I * Complex.sinh (π * fB ζ) + csqrt (1 - Complex.sinh (π * fB ζ) ^ 2) =
        fU ζ := by
      rw [hcsqrt, hsh]; unfold fU; ring
    rw [FStar_of_ne_zero hfB0]
    unfold FStarHatQ FStarNum asinC
    simp only [h1, hneI, ↓reduceIte]
    rw [harg]
    ring

lemma fU_mem_slitPlane {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (hne : ζ ≠ -Complex.I) :
    fU ζ ∈ Complex.slitPlane := by
  have hD0 := fD_ne_zero hζ hne
  rcases eq_or_lt_of_le hζ.1 with hre0 | hre_pos
  · -- Imaginary axis: `ζ = -I * t` with `t ≥ 0`, `t ≠ 1`
    set t : ℝ := -ζ.im with ht_def
    have ht0 : 0 ≤ t := by linarith [hζ.2]
    have hζ_eq : ζ = -Complex.I * (t : ℂ) := by
      apply Complex.ext
      · simp [hre0.symm]
      · simp [ht_def]
    have ht1 : t ≠ 1 := by
      intro e; apply hne; rw [hζ_eq, e]; simp
    have hsq : ζ ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
      rw [hζ_eq]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have h1sub : 1 - ζ ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by rw [hsq]; push_cast; ring
    have h1add : 1 + ζ ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) := by rw [hsq]; push_cast; ring
    have hN : fN ζ = ((√(1 + t ^ 2) : ℝ) : ℂ) := by
      unfold fN; rw [h1sub, sqrtUpper_ofReal_nonneg (by positivity)]
    rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · -- `0 ≤ t < 1`: `fU(-i t) = i * (sqrt(1 + t^2) - sqrt 2 * t) / sqrt(1 - t^2)` has `Im > 0`
      have h1mt : 0 < 1 - t ^ 2 := by nlinarith
      have hD : fD ζ = ((√(1 - t ^ 2) : ℝ) : ℂ) := by
        unfold fD; rw [h1add, sqrtLower_ofReal_nonneg h1mt.le]
      have hnum_pos : 0 < √(1 + t ^ 2) - √2 * t := by
        have hsq1 : (√2 * t) ^ 2 < (√(1 + t ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]; nlinarith
        nlinarith [Real.sqrt_nonneg (1 + t ^ 2), Real.sqrt_nonneg 2]
      have hU : fU ζ = Complex.I * (((√(1 + t ^ 2) - √2 * t) / √(1 - t ^ 2) : ℝ) : ℂ) := by
        unfold fU; rw [hN, hD, hζ_eq]; push_cast; ring
      rw [hU, Complex.mem_slitPlane_iff]
      right
      simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.ofReal_re,
        zero_mul, one_mul, zero_add]
      exact (div_pos hnum_pos (Real.sqrt_pos.mpr h1mt)).ne'
    · -- `t > 1`: `fU(-i t) = (sqrt 2 * t - sqrt(1 + t^2)) / sqrt(t^2 - 1)` has `Re > 0`
      have htm1 : 0 < t ^ 2 - 1 := by nlinarith
      have hD : fD ζ = -Complex.I * ((√(t ^ 2 - 1) : ℝ) : ℂ) := by
        unfold fD; rw [h1add, sqrtLower_ofReal_nonpos (by linarith)]
        rw [show -(1 - t ^ 2) = t ^ 2 - 1 by ring]
      have hnum_pos : 0 < √2 * t - √(1 + t ^ 2) := by
        have hsq1 : (√(1 + t ^ 2)) ^ 2 < (√2 * t) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]; nlinarith
        have hpos : 0 ≤ √2 * t := by positivity
        nlinarith [Real.sqrt_nonneg (1 + t ^ 2), hpos]
      have hU : fU ζ = (((√2 * t - √(1 + t ^ 2)) / √(t ^ 2 - 1) : ℝ) : ℂ) := by
        unfold fU; rw [hN, hD, hζ_eq]
        have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
        have hr : ((√(t ^ 2 - 1) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr htm1).ne'
        push_cast
        field_simp [hI, hr]
        ring
      rw [hU, Complex.mem_slitPlane_iff]
      left
      simpa using div_pos hnum_pos (Real.sqrt_pos.mpr htm1)
  · -- `0 < ζ.re`: `fU ζ = I * w + s` with `s = sqrt 2 * ζ / fD ζ`, `Re s > 0`, `s^2 + w^2 = 1`
    set s := ((√2 : ℝ) : ℂ) * ζ / fD ζ with hs_def
    set w := fN ζ / fD ζ with hw_def
    have hs_re : 0 < s.re := sqrt_two_mul_div_fD_re_pos hζ hre_pos
    have hsw : s ^ 2 = 1 - w ^ 2 := by
      rw [hs_def, hw_def, div_pow, div_pow, mul_pow, sqrt_two_sq_C, fN_sq, fD_sq]
      have h1ζ : 1 + ζ ^ 2 ≠ 0 := by rw [← fD_sq]; exact pow_ne_zero 2 hD0
      field_simp; ring
    have hw_slit : 1 - w ^ 2 ∈ Complex.slitPlane := by
      rw [← hsw]
      by_contra hnot
      rw [Complex.mem_slitPlane_iff] at hnot
      push Not at hnot
      obtain ⟨hr, hi⟩ := hnot
      rw [sq_im] at hi
      have hsi : s.im = 0 := by nlinarith
      rw [sq_re, hsi] at hr
      nlinarith
    have hcs : csqrt (1 - w ^ 2) = s := by rw [← hsw, csqrt_sq_of_re_pos hs_re]
    have hU : fU ζ = Complex.I * w + csqrt (1 - w ^ 2) := by
      rw [hcs, hs_def, hw_def]; unfold fU; ring
    rw [hU]
    exact asinArg_mem_slitPlane hw_slit

/-! ### Continuity of `FStarHatQ` on `closedFourthQuad` -/

lemma clog_mul_of_arg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h1 : -π < z.arg + w.arg) (h2 : z.arg + w.arg ≤ π) :
    Complex.log (z * w) = Complex.log z + Complex.log w := by
  have hexp : Complex.exp (Complex.log z + Complex.log w) = z * w := by
    rw [Complex.exp_add, Complex.exp_log hz, Complex.exp_log hw]
  rw [← hexp, Complex.log_exp] <;> simpa [Complex.log_im]

lemma clog_div_of_arg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h1 : -π < z.arg - w.arg) (h2 : z.arg - w.arg ≤ π) :
    Complex.log (z / w) = Complex.log z - Complex.log w := by
  have hexp : Complex.exp (Complex.log z - Complex.log w) = z / w := by
    rw [Complex.exp_sub, Complex.exp_log hz, Complex.exp_log hw]
  rw [← hexp, Complex.log_exp] <;> simp [Complex.log_im] <;> linarith

lemma arg_mem_Icc_of_re_nonneg_im_nonpos {d : ℂ} (hd : d ≠ 0) (hre : 0 ≤ d.re) (him : d.im ≤ 0) :
    -(π / 2) ≤ d.arg ∧ d.arg ≤ 0 := by
  rcases eq_or_lt_of_le him with hi0 | hi_neg
  · have hre_pos : 0 < d.re := lt_of_le_of_ne hre fun h => hd (Complex.ext h.symm hi0)
    have harg0 : d.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre_pos.le, hi0⟩
    rw [harg0]
    exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  · have harg_neg : d.arg < 0 := Complex.arg_neg_iff.mpr hi_neg
    refine ⟨?_, harg_neg.le⟩
    by_contra hlt
    push Not at hlt
    have hcos_neg : Real.cos d.arg < 0 := by
      have h1 : Real.cos (-d.arg) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [Complex.neg_pi_lt_arg d])
      simpa [Real.cos_neg] using h1
    have hcos_nonneg : 0 ≤ Real.cos d.arg := by
      rw [Complex.cos_arg hd]
      exact div_nonneg hre (norm_nonneg d)
    linarith

/-- Continuity of `FStarHatQ` at `ζ = -i` within `closedFourthQuad` (value `2 pi i`). -/
lemma FStarHatQ_continuousWithinAt_neg_I :
    ContinuousWithinAt FStarHatQ closedFourthQuad (-Complex.I) := by
  have hmemI : (-Complex.I : ℂ) ∈ closedFourthQuad := by simp [closedFourthQuad]
  have hfN_I : fN (-Complex.I) = ((√2 : ℝ) : ℂ) := by
    unfold fN
    have : (1 : ℂ) - (-Complex.I) ^ 2 = ((2 : ℝ) : ℂ) := by
      rw [neg_sq, Complex.I_sq]; norm_num
    rw [this, sqrtUpper_ofReal_nonneg zero_le_two]
  have hfD_I : fD (-Complex.I) = 0 := by
    unfold fD sqrtLower
    have : (1 : ℂ) + (-Complex.I) ^ 2 = 0 := by rw [neg_sq, Complex.I_sq]; ring
    rw [this]; simp [csqrt]
  set a : ℂ → ℂ := fun ζ => ((√2 : ℝ) : ℂ) + fN ζ with ha_def
  set q : ℂ → ℂ := fun ζ => ((√2 : ℝ) : ℂ) * ζ - Complex.I * fN ζ with hq_def
  set c : ℂ → ℂ := fun ζ => (q ζ)⁻¹ with hc_def
  set W : ℂ → ℂ := fun ζ => a ζ * c ζ with hW_def
  have ha_I : a (-Complex.I) = ((2 * √2 : ℝ) : ℂ) := by
    simp only [ha_def, hfN_I]; push_cast; ring
  have hq_I : q (-Complex.I) = -Complex.I * ((2 * √2 : ℝ) : ℂ) := by
    simp only [hq_def, hfN_I]; push_cast; ring
  have hc_I : c (-Complex.I) = Complex.I / ((2 * √2 : ℝ) : ℂ) := by
    simp only [hc_def, hq_I]
    have h2 : ((2 * √2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)).ne'
    have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    field_simp [h2, hI]
    simp [Complex.I_sq]
  have hW_I : W (-Complex.I) = Complex.I := by
    simp only [hW_def, ha_I, hc_I]
    have h2 : ((2 * √2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)).ne'
    field_simp [h2]
  have ha_cont : ContinuousAt a (-Complex.I) := continuousAt_const.add (fN_continuousAt hmemI)
  have hq_cont : ContinuousAt q (-Complex.I) :=
    (continuousAt_const.mul continuousAt_id).sub (continuousAt_const.mul (fN_continuousAt hmemI))
  have hq_ne : q (-Complex.I) ≠ 0 := by
    rw [hq_I]
    refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_
    exact_mod_cast (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)).ne'
  have hc_cont : ContinuousAt c (-Complex.I) := hq_cont.inv₀ hq_ne
  have hW_cont : ContinuousAt W (-Complex.I) := ha_cont.mul hc_cont
  -- Near `-I`, `a` has `arg ∈ (-π/4, π/4)` and `c` has `arg ∈ (π/4, 3π/4)`
  have ha_slit : a (-Complex.I) ∈ Complex.slitPlane := by
    rw [ha_I, Complex.mem_slitPlane_iff]; left
    simp
  have hc_slit : c (-Complex.I) ∈ Complex.slitPlane := by
    rw [hc_I, Complex.mem_slitPlane_iff]; right
    rw [Complex.div_ofReal_im]
    simp only [Complex.I_im]
    exact (div_pos one_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two))).ne'
  have ha_arg0 : (a (-Complex.I)).arg = 0 := by
    rw [ha_I]
    exact Complex.arg_ofReal_of_nonneg (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)).le
  have hc_arg0 : (c (-Complex.I)).arg = π / 2 := by
    rw [hc_I, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.arg_real_mul _
      (inv_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two))), Complex.arg_I]
  have ha_arg_ev : ∀ᶠ ζ in 𝓝 (-Complex.I), -(π / 4) < (a ζ).arg ∧ (a ζ).arg < π / 4 := by
    have hcont : ContinuousAt (fun ζ => (a ζ).arg) (-Complex.I) :=
      (Complex.continuousAt_arg ha_slit).comp ha_cont
    have hmem : Set.Ioo (-(π / 4)) (π / 4) ∈ 𝓝 (a (-Complex.I)).arg := by
      rw [ha_arg0]
      exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    exact hcont.tendsto.eventually hmem
  have hc_arg_ev : ∀ᶠ ζ in 𝓝 (-Complex.I), π / 4 < (c ζ).arg ∧ (c ζ).arg < 3 * π / 4 := by
    have hcont : ContinuousAt (fun ζ => (c ζ).arg) (-Complex.I) :=
      (Complex.continuousAt_arg hc_slit).comp hc_cont
    have hmem : Set.Ioo (π / 4) (3 * π / 4) ∈ 𝓝 (c (-Complex.I)).arg := by
      rw [hc_arg0]
      exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    exact hcont.tendsto.eventually hmem
  have ha_ne_ev : ∀ᶠ ζ in 𝓝 (-Complex.I), a ζ ≠ 0 :=
    ha_cont.eventually_ne (Complex.slitPlane_ne_zero ha_slit)
  have hq_ne_ev : ∀ᶠ ζ in 𝓝 (-Complex.I), q ζ ≠ 0 := hq_cont.eventually_ne hq_ne
  have hne1_ev : ∀ᶠ ζ in 𝓝 (-Complex.I), ζ ≠ 1 :=
    continuousAt_id.eventually_ne (by intro h; have := congrArg Complex.im h; simp at this)
  -- `‖fB ζ‖ → +∞` as `ζ → -I` within `closedFourthQuad \ {-I}`
  have hnormE_tendsto : Tendsto (fun ζ => ‖fE ζ‖) (𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I)) atTop := by
    have h1 : Tendsto (fun ζ => ‖a ζ‖) (𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I))
        (𝓝 (2 * √2)) := by
      have h0 : Tendsto (fun ζ => ‖a ζ‖) (𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I))
          (𝓝 ‖a (-Complex.I)‖) := ha_cont.norm.tendsto.mono_left nhdsWithin_le_nhds
      rw [ha_I, Complex.norm_of_nonneg (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)).le] at h0
      exact h0
    have h2 : Tendsto (fun ζ => ‖fD ζ‖) (𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun ζ => ‖fD ζ‖) (𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I))
            (𝓝 ‖fD (-Complex.I)‖) := (fD_continuousAt hmemI).norm.tendsto.mono_left nhdsWithin_le_nhds
        simpa [hfD_I] using h0
      · filter_upwards [self_mem_nhdsWithin] with ζ hζ
        exact norm_pos_iff.mpr (fD_ne_zero hζ.1 hζ.2)
    have hdiv : Tendsto (fun ζ => ‖a ζ‖ * (‖fD ζ‖)⁻¹) (𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I)) atTop :=
      Tendsto.pos_mul_atTop (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)) h1
        (tendsto_inv_nhdsGT_zero.comp h2)
    refine hdiv.congr' (Eventually.of_forall fun ζ => ?_)
    simp [fE, ha_def, div_eq_mul_inv]
  have hnormB_tendsto : Tendsto (fun ζ => ‖fB ζ‖) (𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I)) atTop := by
    have hlog : Tendsto (fun ζ => Real.log ‖fE ζ‖ / π)
        (𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I)) atTop :=
      (Real.tendsto_log_atTop.comp hnormE_tendsto).atTop_div_const Real.pi_pos
    refine tendsto_atTop_mono (fun ζ => ?_) hlog
    calc Real.log ‖fE ζ‖ / π = (fB ζ).re := by
          unfold fB; rw [Complex.div_ofReal_re, Complex.log_re]
      _ ≤ |(fB ζ).re| := le_abs_self _
      _ ≤ ‖fB ζ‖ := Complex.abs_re_le_norm _
  -- `-2 I * log (W ζ) / fB ζ → 0`
  have hnum_tendsto : Tendsto (fun ζ => -2 * Complex.I * Complex.log (W ζ))
      (𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I)) (𝓝 (-2 * Complex.I * Complex.log Complex.I)) := by
    have hW_slit : W (-Complex.I) ∈ Complex.slitPlane := by rw [hW_I]; simp [Complex.mem_slitPlane_iff]
    have hlog_c : ContinuousAt Complex.log (W (-Complex.I)) :=
      (differentiableAt_id.clog hW_slit).continuousAt
    have hcont : ContinuousAt (fun ζ => -2 * Complex.I * Complex.log (W ζ)) (-Complex.I) :=
      continuousAt_const.mul (hlog_c.comp hW_cont)
    have h0 : Tendsto (fun ζ => -2 * Complex.I * Complex.log (W ζ))
        (𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I))
        (𝓝 (-2 * Complex.I * Complex.log (W (-Complex.I)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hW_I] at h0
  have hratio_zero : Tendsto (fun ζ => (-2 * Complex.I * Complex.log (W ζ)) / fB ζ)
      (𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := hnum_tendsto.norm
    have h2 : Tendsto (fun ζ => (‖fB ζ‖)⁻¹) (𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnormB_tendsto
    have h3 := h1.mul h2
    simp only [mul_zero] at h3
    refine h3.congr' (Eventually.of_forall fun ζ => ?_)
    dsimp only
    rw [norm_div, div_eq_mul_inv]
  have hlim_punct : Tendsto FStarHatQ (𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I))
      (𝓝 (2 * (π : ℂ) * Complex.I)) := by
    have hadd := (tendsto_const_nhds (x := 2 * (π : ℂ) * Complex.I)).add hratio_zero
    simp only [add_zero] at hadd
    refine hadd.congr' ?_
    have hnhds : ∀ᶠ ζ in 𝓝[closedFourthQuad \ {-Complex.I}] (-Complex.I),
        ζ ∈ closedFourthQuad ∧ ζ ≠ -Complex.I ∧ ζ ≠ 1 ∧ a ζ ≠ 0 ∧ q ζ ≠ 0 ∧
        (-(π / 4) < (a ζ).arg ∧ (a ζ).arg < π / 4) ∧
        (π / 4 < (c ζ).arg ∧ (c ζ).arg < 3 * π / 4) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds hne1_ev, nhdsWithin_le_nhds ha_ne_ev,
        nhdsWithin_le_nhds hq_ne_ev, nhdsWithin_le_nhds ha_arg_ev,
        nhdsWithin_le_nhds hc_arg_ev] with ζ hζ h1 ha0 hq0 haa hca
      exact ⟨hζ.1, hζ.2, h1, ha0, hq0, haa, hca⟩
    filter_upwards [hnhds] with ζ ⟨hζQ, hneI, hne1, ha0, hq0, haa, hca⟩
    have hD0 := fD_ne_zero hζQ hneI
    have hc0 : c ζ ≠ 0 := inv_ne_zero hq0
    obtain ⟨hDr, hDi⟩ := fD_re_nonneg_im_nonpos hζQ
    obtain ⟨hd1, hd2⟩ := arg_mem_Icc_of_re_nonneg_im_nonpos hD0 hDr hDi
    -- `fU ζ = c ζ * fD ζ`
    have hU_eq : fU ζ = c ζ * fD ζ := by
      unfold fU
      rw [hc_def, inv_mul_eq_div]
      have hprod : (((√2 : ℝ) : ℂ) * ζ + Complex.I * fN ζ) * q ζ = fD ζ ^ 2 := by
        rw [hq_def]
        have : (((√2 : ℝ) : ℂ) * ζ + Complex.I * fN ζ) * (((√2 : ℝ) : ℂ) * ζ - Complex.I * fN ζ) =
            ((√2 : ℝ) : ℂ) ^ 2 * ζ ^ 2 + fN ζ ^ 2 := by
          ring_nf; rw [Complex.I_sq]; ring
        rw [this, sqrt_two_sq_C, fN_sq, fD_sq]; ring
      field_simp [hD0, hq0]
      linear_combination hprod
    have hlogE : Complex.log (fE ζ) = Complex.log (a ζ) - Complex.log (fD ζ) := by
      show Complex.log (a ζ / fD ζ) = _
      exact clog_div_of_arg ha0 hD0 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hlogU : Complex.log (fU ζ) = Complex.log (c ζ) + Complex.log (fD ζ) := by
      rw [hU_eq]
      exact clog_mul_of_arg hc0 hD0 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hlogW : Complex.log (W ζ) = Complex.log (a ζ) + Complex.log (c ζ) := by
      exact clog_mul_of_arg ha0 hc0 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hsum_log : Complex.log (fU ζ) = Complex.log (W ζ) - Complex.log (fE ζ) := by
      rw [hlogU, hlogW, hlogE]; ring
    have hfB0 : fB ζ ≠ 0 := fB_ne_zero hζQ hne1 hneI
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hlogE_eq : Complex.log (fE ζ) = (π : ℂ) * fB ζ := by unfold fB; field_simp
    unfold FStarHatQ
    simp only [hne1, hneI, ↓reduceIte]
    rw [hsum_log, hlogE_eq]
    field_simp [hfB0]
    ring
  -- Convert punctured `Tendsto` to `ContinuousWithinAt`
  have hvalI : FStarHatQ (-Complex.I) = 2 * (π : ℂ) * Complex.I := by
    unfold FStarHatQ
    have hne : (-Complex.I : ℂ) ≠ 1 := by intro h; have := congrArg Complex.im h; simp at this
    simp [hne]
  have hins : closedFourthQuad = insert (-Complex.I) (closedFourthQuad \ {-Complex.I}) :=
    (Set.insert_sdiff_self_of_mem hmemI).symm
  rw [ContinuousWithinAt, hins, nhdsWithin_insert, tendsto_sup]
  exact ⟨tendsto_pure_nhds FStarHatQ (-Complex.I), by rwa [hvalI]⟩

/-- Continuity of `FStarHatQ` on the entire closed fourth quadrant `closedFourthQuad`. -/
theorem FStarHatQ_continuousOn : ContinuousOn FStarHatQ closedFourthQuad := by
  intro ζ hζ
  by_cases hI : ζ = -Complex.I
  · subst hI; exact FStarHatQ_continuousWithinAt_neg_I
  · by_cases h1 : ζ = 1
    · subst h1
      -- Near `1` in `closedFourthQuad`, `0 < ζ.re` so `FStarHatQ = FStar ∘ fB`
      have hmem1 : (1 : ℂ) ∈ closedFourthQuad := by simp [closedFourthQuad]
      have hD1 : fD 1 ≠ 0 := fD_ne_zero hmem1 hI
      have hE1 : fE 1 = 1 := by
        unfold fE fN fD
        have h1N : sqrtUpper (1 - (1 : ℂ) ^ 2) = 0 := by simp [sqrtUpper, csqrt]
        have h1D : sqrtLower (1 + (1 : ℂ) ^ 2) = ((√2 : ℝ) : ℂ) := by
          rw [show (1 : ℂ) + (1 : ℂ) ^ 2 = ((2 : ℝ) : ℂ) by norm_num, sqrtLower_ofReal_nonneg zero_le_two]
        rw [h1N, h1D, add_zero, div_self sqrt_two_ne_zero_C]
      have hB1 : fB 1 = 0 := by unfold fB; rw [hE1, Complex.log_one, zero_div]
      have hfE_cont : ContinuousAt fE 1 :=
        (continuousAt_const.add (fN_continuousAt hmem1)).div (fD_continuousAt hmem1) hD1
      have hlog1 : ContinuousAt Complex.log (fE 1) :=
        (differentiableAt_id.clog (by rw [hE1]; simp [Complex.mem_slitPlane_iff])).continuousAt
      have hfB_cont : ContinuousAt fB 1 := (hlog1.comp hfE_cont).div_const _
      have hF_cont : ContinuousAt FStar 0 :=
        (FStar_differentiableOn.differentiableAt
          ((isOpen_slitStrip xiStar).mem_nhds (zeroMem_slitStrip xiStar_pos))).continuousAt
      have hF_cont' : ContinuousAt FStar (fB 1) := by rw [hB1]; exact hF_cont
      have hcomp : ContinuousWithinAt (fun z => FStar (fB z)) closedFourthQuad 1 :=
        (hF_cont'.comp hfB_cont).continuousWithinAt
      have hev : FStarHatQ =ᶠ[𝓝[closedFourthQuad] (1 : ℂ)] fun z => FStar (fB z) := by
        have hopen : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with z hz hzre
        exact FStarHatQ_eq_FStar_fB hz hzre
      exact hcomp.congr_of_eventuallyEq hev (FStarHatQ_eq_FStar_fB hmem1 (by simp))
    · -- Away from `1` and `-I`, `fU ζ ∈ slitPlane` and `fB ζ ≠ 0`
      have hD0 := fD_ne_zero hζ hI
      have hE_slit := fE_mem_slitPlane hζ hI
      have hU_slit := fU_mem_slitPlane hζ hI
      have hB0 := fB_ne_zero hζ h1 hI
      have hfN_c := fN_continuousAt hζ
      have hfD_c := fD_continuousAt hζ
      have hfE_c : ContinuousAt fE ζ := (continuousAt_const.add hfN_c).div hfD_c hD0
      have hfU_c : ContinuousAt fU ζ :=
        ((continuousAt_const.mul continuousAt_id).add (continuousAt_const.mul hfN_c)).div hfD_c hD0
      have hfB_c : ContinuousAt fB ζ :=
        (ContinuousAt.comp (f := fE) (differentiableAt_id.clog hE_slit).continuousAt hfE_c).div_const _
      have hrat_c : ContinuousAt (fun z => (-2 * Complex.I * Complex.log (fU z)) / fB z) ζ :=
        (continuousAt_const.mul
          (ContinuousAt.comp (f := fU) (differentiableAt_id.clog hU_slit).continuousAt hfU_c)).div hfB_c hB0
      have hev : FStarHatQ =ᶠ[𝓝[closedFourthQuad] ζ]
          fun z => (-2 * Complex.I * Complex.log (fU z)) / fB z := by
        have h1ev : ∀ᶠ z in 𝓝 ζ, z ≠ 1 := continuousAt_id.eventually_ne h1
        have hIev : ∀ᶠ z in 𝓝 ζ, z ≠ -Complex.I := continuousAt_id.eventually_ne hI
        filter_upwards [nhdsWithin_le_nhds h1ev, nhdsWithin_le_nhds hIev] with z hz1 hzI
        simp [FStarHatQ, hz1, hzI]
      exact hrat_c.continuousWithinAt.congr_of_eventuallyEq hev (by simp [FStarHatQ, h1, hI])

/-! ### Real-valuedness on `[0, +inf)` and Schwarz gluing to `{Re zeta >= 0}` -/

lemma FStarHatQ_ofReal_im_zero {ξ : ℝ} (hξ : 0 ≤ ξ) : (FStarHatQ (ξ : ℂ)).im = 0 := by
  by_cases h1 : ξ = 1
  · subst h1; simp [FStarHatQ]
  · have h1C : (ξ : ℂ) ≠ 1 := by exact_mod_cast h1
    have hIC : (ξ : ℂ) ≠ -Complex.I := by intro h; have := congrArg Complex.im h; simp at this
    have hζQ : (ξ : ℂ) ∈ closedFourthQuad := by simp [closedFourthQuad, hξ]
    have hD : fD (ξ : ℂ) = ((√(1 + ξ ^ 2) : ℝ) : ℂ) := by
      unfold fD
      rw [show (1 : ℂ) + (ξ : ℂ) ^ 2 = ((1 + ξ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        sqrtLower_ofReal_nonneg (by positivity)]
    have hd_pos : 0 < √(1 + ξ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · -- `0 ≤ ξ < 1`: `fE ξ > 1` real, `‖fU ξ‖ = 1`
      have h1m : 0 < 1 - ξ ^ 2 := by nlinarith
      have hN : fN (ξ : ℂ) = ((√(1 - ξ ^ 2) : ℝ) : ℂ) := by
        unfold fN
        rw [show (1 : ℂ) - (ξ : ℂ) ^ 2 = ((1 - ξ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          sqrtUpper_ofReal_nonneg h1m.le]
      have hE_real : fE (ξ : ℂ) = (((√2 + √(1 - ξ ^ 2)) / √(1 + ξ ^ 2) : ℝ) : ℂ) := by
        unfold fE; rw [hN, hD]; push_cast; ring
      have hE_pos : 0 < (√2 + √(1 - ξ ^ 2)) / √(1 + ξ ^ 2) :=
        div_pos (by linarith [Real.sqrt_pos.mpr zero_lt_two, Real.sqrt_pos.mpr h1m]) hd_pos
      have hfB_real : fB (ξ : ℂ) = ((Real.log ((√2 + √(1 - ξ ^ 2)) / √(1 + ξ ^ 2)) / π : ℝ) : ℂ) := by
        unfold fB; rw [hE_real, ← Complex.ofReal_log hE_pos.le]; push_cast; rfl
      have hU_norm : ‖fU (ξ : ℂ)‖ = 1 := by
        have hnsq : Complex.normSq (fU (ξ : ℂ)) = 1 := by
          unfold fU; rw [hN, hD, map_div₀]
          have hn1 : Complex.normSq (((√2 : ℝ) : ℂ) * (ξ : ℂ) + Complex.I * ((√(1 - ξ ^ 2) : ℝ) : ℂ)) =
              1 + ξ ^ 2 := by
            rw [Complex.normSq_apply]
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero,
              zero_mul, add_zero, one_mul, zero_add]
            nlinarith [Real.sq_sqrt zero_le_two, Real.sq_sqrt h1m.le]
          have hn2 : Complex.normSq ((√(1 + ξ ^ 2) : ℝ) : ℂ) = 1 + ξ ^ 2 := by
            rw [Complex.normSq_ofReal]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ξ ^ 2 by positivity)]
          rw [hn1, hn2, div_self (by positivity)]
        rw [Complex.norm_def, hnsq, Real.sqrt_one]
      have hlogU_re : (Complex.log (fU (ξ : ℂ))).re = 0 := by
        rw [Complex.log_re, hU_norm, Real.log_one]
      unfold FStarHatQ
      simp only [h1C, hIC, ↓reduceIte]
      rw [hfB_real, Complex.div_ofReal_im]
      simp [Complex.mul_im, Complex.mul_re, hlogU_re]
    · -- `1 < ξ`: `‖fE ξ‖ = 1` (so `fB ξ` purely imaginary) and `fU ξ > 0` real
      have hxm1 : 0 < ξ ^ 2 - 1 := by nlinarith
      have hN : fN (ξ : ℂ) = Complex.I * ((√(ξ ^ 2 - 1) : ℝ) : ℂ) := by
        unfold fN
        rw [show (1 : ℂ) - (ξ : ℂ) ^ 2 = ((1 - ξ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          sqrtUpper_ofReal_nonpos (by linarith), show -(1 - ξ ^ 2) = ξ ^ 2 - 1 by ring]
      have hE_norm : ‖fE (ξ : ℂ)‖ = 1 := by
        have hnsq : Complex.normSq (fE (ξ : ℂ)) = 1 := by
          unfold fE; rw [hN, hD, map_div₀]
          have hn1 : Complex.normSq (((√2 : ℝ) : ℂ) + Complex.I * ((√(ξ ^ 2 - 1) : ℝ) : ℂ)) =
              1 + ξ ^ 2 := by
            rw [Complex.normSq_apply]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero,
              zero_mul, sub_zero, add_zero, one_mul, zero_add]
            nlinarith [Real.sq_sqrt zero_le_two, Real.sq_sqrt hxm1.le]
          have hn2 : Complex.normSq ((√(1 + ξ ^ 2) : ℝ) : ℂ) = 1 + ξ ^ 2 := by
            rw [Complex.normSq_ofReal]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ξ ^ 2 by positivity)]
          rw [hn1, hn2, div_self (by positivity)]
        rw [Complex.norm_def, hnsq, Real.sqrt_one]
      have hfB_re : (fB (ξ : ℂ)).re = 0 := by
        unfold fB; rw [Complex.div_ofReal_re, Complex.log_re, hE_norm, Real.log_one, zero_div]
      have hU_pos : 0 < (√2 * ξ - √(ξ ^ 2 - 1)) / √(1 + ξ ^ 2) := by
        refine div_pos ?_ hd_pos
        have hsq1 : (√(ξ ^ 2 - 1)) ^ 2 < (√2 * ξ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hxm1.le]; nlinarith
        have hpos : 0 ≤ √2 * ξ := by positivity
        nlinarith [Real.sqrt_nonneg (ξ ^ 2 - 1), hpos]
      have hU_real : fU (ξ : ℂ) = (((√2 * ξ - √(ξ ^ 2 - 1)) / √(1 + ξ ^ 2) : ℝ) : ℂ) := by
        unfold fU; rw [hN, hD]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      have hlogU_im : (Complex.log (fU (ξ : ℂ))).im = 0 := by
        rw [hU_real, ← Complex.ofReal_log hU_pos.le]; simp
      unfold FStarHatQ
      simp only [h1C, hIC, ↓reduceIte]
      rw [Complex.div_im, hfB_re]
      simp [Complex.mul_re, Complex.mul_im, hlogU_im]

/-- **Real symmetry of `FStarHat` on `{Re zeta >= 0}`** (`isl:H2`(1)). -/
theorem FStarHat_conj {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    FStarHat (starRingEnd ℂ ζ) = starRingEnd ℂ (FStarHat ζ) := by
  unfold FStarHat
  rcases lt_trichotomy ζ.im 0 with him | him | him
  · have h1 : ζ.im ≤ 0 := him.le
    have h2 : ¬ (starRingEnd ℂ ζ).im ≤ 0 := by simp; linarith
    simp only [h1, h2, ↓reduceIte, RingHomCompTriple.comp_apply, RingHom.id_apply]
  · have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simpa using him)
    have h1 : ζ.im ≤ 0 := him.le
    have h2 : (starRingEnd ℂ ζ).im ≤ 0 := by simp [him]
    simp only [h1, h2, ↓reduceIte]
    rw [hζ_eq, Complex.conj_ofReal]
    have him0 := FStarHatQ_ofReal_im_zero hζ
    exact (Complex.conj_eq_iff_im.mpr him0).symm
  · have h1 : ¬ ζ.im ≤ 0 := not_le.mpr him
    have h2 : (starRingEnd ℂ ζ).im ≤ 0 := by simp; linarith
    simp only [h1, h2, ↓reduceIte]
    simp

/-- **Continuity of `FStarHat` on `{Re zeta >= 0}`** (`isl:H2`(1), hypothesis of `eq_H2_slit`). -/
theorem FStarHat_continuousOn : ContinuousOn FStarHat {ζ : ℂ | 0 ≤ ζ.re} := by
  set S₁ : Set ℂ := closedFourthQuad
  set S₂ : Set ℂ := {ζ : ℂ | 0 ≤ ζ.re ∧ 0 ≤ ζ.im}
  have hS₁_closed : IsClosed S₁ :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_im continuous_const)
  have hS₂_closed : IsClosed S₂ :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le continuous_const Complex.continuous_im)
  have hunion : {ζ : ℂ | 0 ≤ ζ.re} = S₁ ∪ S₂ := by
    ext ζ; simp only [S₁, S₂, closedFourthQuad, mem_union, mem_ofPred_eq]
    constructor
    · intro h; rcases le_total ζ.im 0 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hcont1 : ContinuousOn FStarHat S₁ :=
    FStarHatQ_continuousOn.congr fun ζ hζ => by simp [FStarHat, hζ.2]
  have hcont2 : ContinuousOn FStarHat S₂ := by
    have hcomp : ContinuousOn (fun ζ => starRingEnd ℂ (FStarHatQ (starRingEnd ℂ ζ))) S₂ := by
      refine Complex.continuous_conj.comp_continuousOn ?_
      refine FStarHatQ_continuousOn.comp Complex.continuous_conj.continuousOn ?_
      intro ζ hζ
      exact ⟨by simpa using hζ.1, by simp; linarith [hζ.2]⟩
    refine hcomp.congr fun ζ hζ => ?_
    rcases eq_or_lt_of_le hζ.2 with h0 | hpos
    · have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simpa using h0.symm)
      simp only [FStarHat, h0.symm, le_refl, ↓reduceIte]
      rw [hζ_eq, Complex.conj_ofReal]
      exact (Complex.conj_eq_iff_im.mpr (FStarHatQ_ofReal_im_zero hζ.1)).symm
    · simp [FStarHat, not_le.mpr hpos]
  rw [hunion]
  exact hcont1.union_of_isClosed hcont2 hS₁_closed hS₂_closed

/-! ### Descent relation `FStarHat (zetaB 1 b) = FStar b` on `Omega_{xi_*}` -/

lemma FStarHat_zetaB_quarter {b : ℂ} (hb : b ∈ quarterStrip) :
    FStarHat (zetaB 1 b) = FStar b := by
  have hζ : zetaB 1 b ∈ fourthQuadrant := zetaB_mem_fourthQuadrant zero_lt_one hb
  have hζQ : zetaB 1 b ∈ closedFourthQuad := ⟨hζ.1.le, hζ.2.le⟩
  have h1 : FStarHat (zetaB 1 b) = FStarHatQ (zetaB 1 b) := by simp [FStarHat, hζ.2.le]
  rw [h1, FStarHatQ_eq_FStar_fB hζQ hζ.1]
  -- Show `fB (zetaB 1 b) = psiB 1 (zetaB 1 b) = b`
  have hζ2 : (zetaB 1 b ^ 2).im < 0 := by rw [sq_im]; nlinarith [hζ.1, hζ.2]
  have hN_eq : fN (zetaB 1 b) = psiN 1 (zetaB 1 b) := by
    unfold fN psiN
    exact sqrtUpper_eq_csqrt (by simp; linarith)
  have hD_eq : fD (zetaB 1 b) = psiD (zetaB 1 b) := by
    unfold fD psiD
    exact sqrtLower_eq_csqrt (by simp; linarith)
  have hB_eq : fB (zetaB 1 b) = psiB 1 (zetaB 1 b) := by
    unfold fB fE psiB psiK
    rw [hN_eq, hD_eq]
    norm_num
  rw [hB_eq, psiB_zetaB zero_lt_one hb]

lemma FStarHat_zetaB_nonneg {b : ℂ} (hb : b ∈ slitStrip xiStar) (hre : 0 ≤ b.re) (him : 0 ≤ b.im) :
    FStarHat (zetaB 1 b) = FStar b := by
  have hζ_cont : ContinuousAt (zetaB 1) b := by
    have := zetaB_differentiableAt_slit xiStar_pos hb
    rw [aOfBt_xiStar] at this
    exact this.continuousAt
  have hζ_re : 0 < (zetaB 1 b).re := by
    have := zetaB_re_pos xiStar_pos hb
    rwa [aOfBt_xiStar] at this
  have hHat_cont : ContinuousAt FStarHat (zetaB 1 b) :=
    FStarHat_continuousOn.continuousAt
      (Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hζ_re)
        fun _ h => le_of_lt h)
  have hF_cont : ContinuousAt FStar b :=
    (FStar_differentiableOn.differentiableAt ((isOpen_slitStrip xiStar).mem_nhds hb)).continuousAt
  -- Approach `b` from `quarterStrip` along `b + ε * (1 + i)`
  let path : ℝ → ℂ := fun ε => b + (ε : ℂ) * (1 + Complex.I)
  have hpath0 : Tendsto path (𝓝[>] 0) (𝓝 b) := by
    have : Continuous path := by fun_prop
    have h := this.tendsto 0
    simp only [path, Complex.ofReal_zero, zero_mul, add_zero] at h ⊢
    exact h.mono_left nhdsWithin_le_nhds
  have hδ : 0 < 1 / 2 - b.im := by
    have := hb.1; rw [abs_of_nonneg him] at this; linarith
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, path ε ∈ quarterStrip := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    refine ⟨?_, ?_, ?_⟩
    · simp only [path, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.add_re,
        Complex.one_re, Complex.I_re, Complex.ofReal_im, Complex.add_im, Complex.one_im,
        Complex.I_im]; linarith [hε.1]
    · simp only [path, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.add_im,
        Complex.one_im, Complex.I_im, Complex.ofReal_im, Complex.add_re, Complex.one_re,
        Complex.I_re]; linarith [hε.1]
    · simp only [path, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.add_im,
        Complex.one_im, Complex.I_im, Complex.ofReal_im, Complex.add_re, Complex.one_re,
        Complex.I_re]; linarith [hε.2]
  have h1 : Tendsto (fun ε => FStarHat (zetaB 1 (path ε))) (𝓝[>] 0) (𝓝 (FStarHat (zetaB 1 b))) :=
    (hHat_cont.comp hζ_cont).tendsto.comp hpath0
  have h2 : Tendsto (fun ε => FStar (path ε)) (𝓝[>] 0) (𝓝 (FStar b)) :=
    hF_cont.tendsto.comp hpath0
  exact tendsto_nhds_unique h1 (h2.congr' (hev.mono fun ε hε => (FStarHat_zetaB_quarter hε).symm))

/-- **Descent identity on `Omega_{xi_*}`**: `FStarHat (zetaB (aOfBt xiStar) b) = FStar b`
(`isl:H2`(1), hypothesis of `eq_H2_slit`). -/
theorem FStarHat_zetaB {b : ℂ} (hb : b ∈ slitStrip xiStar) :
    FStarHat (zetaB (aOfBt xiStar) b) = FStar b := by
  rw [aOfBt_xiStar]
  have hsl : ∀ b' ∈ slitStrip xiStar, (1 : ℂ) - Complex.sinh (π * b') ^ 2 ∈ Complex.slitPlane :=
    fun _ hb' => one_sub_sinh_sq_mem_slitPlane hb'
  have hre_pos : ∀ b' ∈ slitStrip xiStar, 0 ≤ (zetaB 1 b').re := fun b' hb' => by
    have := zetaB_re_pos xiStar_pos hb'; rw [aOfBt_xiStar] at this; exact this.le
  by_cases hre : b.re < 0
  · by_cases him : b.im < 0
    · have hb2 := slitStrip_neg hb
      have h := FStarHat_zetaB_nonneg hb2 (by simp; linarith) (by simp; linarith)
      rwa [zetaB_neg, FStar_even hb] at h
    · have hb2 := slitStrip_neg (slitStrip_conj hb)
      have h := FStarHat_zetaB_nonneg hb2 (by simp; linarith) (by simp; linarith)
      rw [zetaB_neg, zetaB_conj (hsl b hb), FStarHat_conj (hre_pos b hb),
        FStar_even (slitStrip_conj hb), FStar_conj hb] at h
      exact (starRingEnd ℂ).injective h
  · by_cases him : b.im < 0
    · have hb2 := slitStrip_conj hb
      have h := FStarHat_zetaB_nonneg hb2 (by simp; linarith) (by simp; linarith)
      rw [zetaB_conj (hsl b hb), FStarHat_conj (hre_pos b hb), FStar_conj hb] at h
      exact (starRingEnd ℂ).injective h
    · exact FStarHat_zetaB_nonneg hb (by linarith) (by linarith)

/-! ### Limit as `‖zeta‖ -> +inf` and uniform boundedness -/

lemma fN_large {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (hnorm : 2 ≤ ‖ζ‖) :
    fN ζ = Complex.I * ζ * csqrt (1 - ζ⁻¹ ^ 2) := by
  have hζ0 : ζ ≠ 0 := by intro e; rw [e, norm_zero] at hnorm; linarith
  set w : ℂ := 1 - ζ⁻¹ ^ 2 with hw_def
  have hw_dist : ‖w - 1‖ ≤ 1 / 4 := by
    rw [hw_def, show (1 : ℂ) - ζ⁻¹ ^ 2 - 1 = -(ζ⁻¹ ^ 2) by ring, norm_neg, norm_pow, norm_inv]
    have hinv : ‖ζ‖⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; exact hnorm
    nlinarith [norm_nonneg ζ, inv_nonneg.mpr (norm_nonneg ζ)]
  have hw_re : 3 / 4 ≤ w.re := by
    have := (Complex.abs_re_le_norm (w - 1)).trans hw_dist
    rw [Complex.sub_re, Complex.one_re] at this
    linarith [(abs_le.mp this).1]
  have hw_im : |w.im| ≤ 1 / 4 := by
    have := (Complex.abs_im_le_norm (w - 1)).trans hw_dist
    simpa using this
  set s := csqrt w with hs_def
  have hs_re : 0 < s.re := csqrt_re_pos_of_mem_slitPlane (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))
  have hs_sq_re : s.re ^ 2 - s.im ^ 2 = w.re := by
    have := congrArg Complex.re (csqrt_sq w); rwa [sq_re] at this
  have hs_sq_im : 2 * s.re * s.im = w.im := by
    have := congrArg Complex.im (csqrt_sq w); rwa [sq_im] at this
  have hs_re_lb : 1 / 2 ≤ s.re := by nlinarith [sq_nonneg s.im]
  have hs_im_ub : |s.im| ≤ 1 / 4 := by
    have : 2 * s.re * |s.im| = |w.im| := by
      rw [← hs_sq_im, abs_mul (2 * s.re) s.im, abs_mul (2 : ℝ) s.re,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num), abs_of_pos hs_re]
    nlinarith
  have hsq : (omegaPos * ζ * s) ^ 2 = -Complex.I * (1 - ζ ^ 2) := by
    rw [mul_pow, mul_pow, omegaPos_sq, hs_def, csqrt_sq, hw_def]
    field_simp [hζ0]
    ring
  set u := omegaPos * ζ with hu_def
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hu_re : u.re = (ζ.re - ζ.im) / √2 := by
    rw [hu_def]; unfold omegaPos
    rw [div_mul_eq_mul_div, Complex.div_ofReal_re]; simp [Complex.mul_re]
  have hu_im : u.im = (ζ.re + ζ.im) / √2 := by
    rw [hu_def]; unfold omegaPos
    rw [div_mul_eq_mul_div, Complex.div_ofReal_im]; simp [Complex.mul_im]; ring
  have hu_re_pos : 0 < u.re := by
    rw [hu_re]
    refine div_pos ?_ hs2
    have hns : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith [hζ.1, hζ.2]
  have hu_im_le : |u.im| ≤ u.re := by
    rw [hu_re, hu_im, abs_le]
    constructor
    · rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith [hζ.1]) hs2.le
    · exact div_le_div_of_nonneg_right (by linarith [hζ.2]) hs2.le
  have hprod_re : 0 < (u * s).re := by
    rw [Complex.mul_re]
    have h1 : |u.im * s.im| ≤ u.re * (1 / 4) := by
      rw [abs_mul]
      exact mul_le_mul hu_im_le hs_im_ub (abs_nonneg _) hu_re_pos.le
    have h2 := (abs_le.mp h1).2
    nlinarith
  unfold fN sqrtUpper
  rw [← hsq, csqrt_sq_of_re_pos hprod_re, hu_def]
  calc omegaPos * (omegaPos * ζ * s) = omegaPos ^ 2 * ζ * s := by ring
    _ = Complex.I * ζ * s := by rw [omegaPos_sq]

lemma fD_large {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (hnorm : 2 ≤ ‖ζ‖) :
    fD ζ = ζ * csqrt (1 + ζ⁻¹ ^ 2) := by
  have hζ0 : ζ ≠ 0 := by intro e; rw [e, norm_zero] at hnorm; linarith
  set w : ℂ := 1 + ζ⁻¹ ^ 2 with hw_def
  have hw_dist : ‖w - 1‖ ≤ 1 / 4 := by
    rw [hw_def, show (1 : ℂ) + ζ⁻¹ ^ 2 - 1 = ζ⁻¹ ^ 2 by ring, norm_pow, norm_inv]
    have hinv : ‖ζ‖⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; exact hnorm
    nlinarith [norm_nonneg ζ, inv_nonneg.mpr (norm_nonneg ζ)]
  have hw_re : 3 / 4 ≤ w.re := by
    have := (Complex.abs_re_le_norm (w - 1)).trans hw_dist
    rw [Complex.sub_re, Complex.one_re] at this
    linarith [(abs_le.mp this).1]
  have hw_im : |w.im| ≤ 1 / 4 := by
    have := (Complex.abs_im_le_norm (w - 1)).trans hw_dist
    simpa using this
  set s := csqrt w with hs_def
  have hs_re : 0 < s.re := csqrt_re_pos_of_mem_slitPlane (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))
  have hs_sq_re : s.re ^ 2 - s.im ^ 2 = w.re := by
    have := congrArg Complex.re (csqrt_sq w); rwa [sq_re] at this
  have hs_sq_im : 2 * s.re * s.im = w.im := by
    have := congrArg Complex.im (csqrt_sq w); rwa [sq_im] at this
  have hs_re_lb : 1 / 2 ≤ s.re := by nlinarith [sq_nonneg s.im]
  have hs_im_ub : |s.im| ≤ 1 / 4 := by
    have : 2 * s.re * |s.im| = |w.im| := by
      rw [← hs_sq_im, abs_mul (2 * s.re) s.im, abs_mul (2 : ℝ) s.re,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num), abs_of_pos hs_re]
    nlinarith
  have hsq : (omegaPos * ζ * s) ^ 2 = Complex.I * (1 + ζ ^ 2) := by
    rw [mul_pow, mul_pow, omegaPos_sq, hs_def, csqrt_sq, hw_def]
    field_simp [hζ0]
    ring
  set u := omegaPos * ζ with hu_def
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hu_re : u.re = (ζ.re - ζ.im) / √2 := by
    rw [hu_def]; unfold omegaPos
    rw [div_mul_eq_mul_div, Complex.div_ofReal_re]; simp [Complex.mul_re]
  have hu_im : u.im = (ζ.re + ζ.im) / √2 := by
    rw [hu_def]; unfold omegaPos
    rw [div_mul_eq_mul_div, Complex.div_ofReal_im]; simp [Complex.mul_im]; ring
  have hu_re_pos : 0 < u.re := by
    rw [hu_re]
    refine div_pos ?_ hs2
    have hns : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith [hζ.1, hζ.2]
  have hu_im_le : |u.im| ≤ u.re := by
    rw [hu_re, hu_im, abs_le]
    constructor
    · rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith [hζ.1]) hs2.le
    · exact div_le_div_of_nonneg_right (by linarith [hζ.2]) hs2.le
  have hprod_re : 0 < (u * s).re := by
    rw [Complex.mul_re]
    have h1 : |u.im * s.im| ≤ u.re * (1 / 4) := by
      rw [abs_mul]
      exact mul_le_mul hu_im_le hs_im_ub (abs_nonneg _) hu_re_pos.le
    have h2 := (abs_le.mp h1).2
    nlinarith
  unfold fD sqrtLower
  rw [← hsq, csqrt_sq_of_re_pos hprod_re, hu_def]
  calc omegaNeg * (omegaPos * ζ * s) = (omegaNeg * omegaPos) * ζ * s := by ring
    _ = ζ * s := by rw [omegaNeg_mul_omegaPos, one_mul]

/-- As `‖ζ‖ → +∞` in `closedFourthQuad`, `FStarHatQ ζ → 4 pi xi_*`. -/
lemma FStarHatQ_tendsto_infty :
    Tendsto FStarHatQ (Filter.comap norm atTop ⊓ 𝓟 closedFourthQuad) (𝓝 ((4 * π * xiStar : ℝ) : ℂ)) := by
  set l : Filter ℂ := Filter.comap norm atTop ⊓ 𝓟 closedFourthQuad with hl
  have hnorm_atTop : Tendsto (norm : ℂ → ℝ) l atTop := tendsto_comap.mono_left inf_le_left
  have hinv_zero : Tendsto (fun ζ : ℂ => ζ⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := tendsto_inv_atTop_zero.comp hnorm_atTop
    simpa [Function.comp_def, norm_inv] using h
  have h1c : csqrt (1 : ℂ) = 1 := by simpa using csqrt_ofReal (x := 1) zero_le_one
  have h1slit : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have hcsqrt_c : ContinuousAt csqrt (1 : ℂ) := continuousAt_cpow_const h1slit
  have hsm : Tendsto (fun ζ : ℂ => csqrt (1 - ζ⁻¹ ^ 2)) l (𝓝 1) := by
    have h1 : Tendsto (fun ζ : ℂ => (1 : ℂ) - ζ⁻¹ ^ 2) l (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hinv_zero.pow 2)
    have h2 := hcsqrt_c.tendsto.comp h1
    simpa [Function.comp_def, h1c] using h2
  have hsp : Tendsto (fun ζ : ℂ => csqrt (1 + ζ⁻¹ ^ 2)) l (𝓝 1) := by
    have h1 : Tendsto (fun ζ : ℂ => (1 : ℂ) + ζ⁻¹ ^ 2) l (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hinv_zero.pow 2)
    have h2 := hcsqrt_c.tendsto.comp h1
    simpa [Function.comp_def, h1c] using h2
  have hev : ∀ᶠ ζ : ℂ in l, ζ ∈ closedFourthQuad ∧ 2 ≤ ‖ζ‖ := by
    have h2 : ∀ᶠ ζ : ℂ in l, 2 ≤ ‖ζ‖ := hnorm_atTop.eventually (Filter.eventually_ge_atTop 2)
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _), h2] with ζ h1 h2
    exact ⟨h1, h2⟩
  have hE_tendsto : Tendsto fE l (𝓝 Complex.I) := by
    have hnum : Tendsto (fun ζ : ℂ => ((√2 : ℝ) : ℂ) * ζ⁻¹ + Complex.I * csqrt (1 - ζ⁻¹ ^ 2))
        l (𝓝 Complex.I) := by
      have h := (hinv_zero.const_mul ((√2 : ℝ) : ℂ)).add (hsm.const_mul Complex.I)
      simpa using h
    have h1 : Tendsto (fun ζ : ℂ => (((√2 : ℝ) : ℂ) * ζ⁻¹ + Complex.I * csqrt (1 - ζ⁻¹ ^ 2)) /
        csqrt (1 + ζ⁻¹ ^ 2)) l (𝓝 Complex.I) := by
      have h := hnum.div hsp one_ne_zero
      rw [div_one] at h
      exact h
    refine h1.congr' (hev.mono fun ζ ⟨hζQ, h2⟩ => ?_)
    have hζ0 : ζ ≠ 0 := by intro e; rw [e, norm_zero] at h2; linarith
    unfold fE
    rw [fN_large hζQ h2, fD_large hζQ h2]
    field_simp [hζ0]
  have hU_tendsto : Tendsto fU l (𝓝 (((√2 - 1 : ℝ) : ℂ))) := by
    have hnum : Tendsto (fun ζ : ℂ => ((√2 : ℝ) : ℂ) - csqrt (1 - ζ⁻¹ ^ 2))
        l (𝓝 (((√2 - 1 : ℝ) : ℂ))) := by
      have h := tendsto_const_nhds (x := ((√2 : ℝ) : ℂ)) |>.sub hsm
      simpa using h
    have h1 : Tendsto (fun ζ : ℂ => (((√2 : ℝ) : ℂ) - csqrt (1 - ζ⁻¹ ^ 2)) / csqrt (1 + ζ⁻¹ ^ 2))
        l (𝓝 (((√2 - 1 : ℝ) : ℂ))) := by
      have h := hnum.div hsp one_ne_zero
      rw [div_one] at h
      exact h
    refine h1.congr' (hev.mono fun ζ ⟨hζQ, h2⟩ => ?_)
    have hζ0 : ζ ≠ 0 := by intro e; rw [e, norm_zero] at h2; linarith
    unfold fU
    rw [fN_large hζQ h2, fD_large hζQ h2]
    have hmul : Complex.I * (Complex.I * ζ * csqrt (1 - ζ⁻¹ ^ 2)) = -(ζ * csqrt (1 - ζ⁻¹ ^ 2)) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hmul]
    field_simp [hζ0]
    ring
  have hB_tendsto : Tendsto fB l (𝓝 (Complex.I / 2)) := by
    have hlogI : ContinuousAt Complex.log Complex.I :=
      (differentiableAt_id.clog (by simp [Complex.mem_slitPlane_iff])).continuousAt
    have hlog := hlogI.tendsto.comp hE_tendsto
    have hdiv := hlog.div_const (π : ℂ)
    have hval : Complex.log Complex.I / (π : ℂ) = Complex.I / 2 := by
      rw [Complex.log_I]
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp [hpi]
    rwa [hval] at hdiv
  have hs2m1_pos : (0 : ℝ) < √2 - 1 := by
    have : (1 : ℝ) < √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  have hlog_s2m1 : Real.log (√2 - 1) = -(π * xiStar) := by
    have h1 : Real.arsinh 1 = Real.log (1 + √2) := by
      unfold Real.arsinh; norm_num
    have hprod : (√2 - 1) * (1 + √2) = 1 := by nlinarith [Real.sq_sqrt zero_le_two]
    have hinv : √2 - 1 = (1 + √2)⁻¹ := inv_eq_of_mul_eq_one_right (by linarith) |>.symm
    rw [hinv, Real.log_inv, ← h1]
    unfold xiStar
    field_simp [Real.pi_ne_zero]
  have hU_slit : (((√2 - 1 : ℝ) : ℂ)) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left; simpa using hs2m1_pos
  have hnum_tendsto : Tendsto (fun ζ => -2 * Complex.I * Complex.log (fU ζ))
      l (𝓝 (2 * Complex.I * ((π * xiStar : ℝ) : ℂ))) := by
    have hlogU : ContinuousAt Complex.log (((√2 - 1 : ℝ) : ℂ)) :=
      (differentiableAt_id.clog hU_slit).continuousAt
    have hlog := hlogU.tendsto.comp hU_tendsto
    have hmul := hlog.const_mul (-2 * Complex.I)
    have hval : -2 * Complex.I * Complex.log ((√2 - 1 : ℝ) : ℂ) = 2 * Complex.I * ((π * xiStar : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log hs2m1_pos.le, hlog_s2m1]; push_cast; ring
    rwa [hval] at hmul
  have hrat := hnum_tendsto.div hB_tendsto (div_ne_zero Complex.I_ne_zero two_ne_zero)
  have hval_final : 2 * Complex.I * ((π * xiStar : ℝ) : ℂ) / (Complex.I / 2) =
      ((4 * π * xiStar : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.I_ne_zero]; ring
  rw [hval_final] at hrat
  refine hrat.congr' (hev.mono fun ζ ⟨_, h2⟩ => ?_)
  have hne1 : ζ ≠ 1 := by intro e; rw [e, norm_one] at h2; linarith
  have hneI : ζ ≠ -Complex.I := by intro e; rw [e, norm_neg, Complex.norm_I] at h2; linarith
  simp [FStarHatQ, hne1, hneI]

/-- **Uniform boundedness of `FStarHat` on `{Re zeta >= 0}`** (`isl:H2`(1)). -/
theorem FStarHat_bdd : ∃ C : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ‖FStarHat ζ‖ ≤ C := by
  have hlim := FStarHatQ_tendsto_infty
  have hball : Metric.ball ((4 * π * xiStar : ℝ) : ℂ) 1 ∈ 𝓝 ((4 * π * xiStar : ℝ) : ℂ) :=
    Metric.ball_mem_nhds _ one_pos
  have hev := hlim.eventually hball
  rw [Filter.eventually_inf_principal, Filter.eventually_comap] at hev
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
  set S_bd := {ζ : ℂ | 0 ≤ ζ.re} ∩ Metric.closedBall (0 : ℂ) (max R 0)
  have hS_compact : IsCompact S_bd :=
    (isCompact_closedBall (0 : ℂ) (max R 0)).inter_left (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨C₁, hC₁⟩ := hS_compact.exists_bound_of_continuousOn
    (FStarHat_continuousOn.mono inter_subset_left)
  refine ⟨max C₁ (‖((4 * π * xiStar : ℝ) : ℂ)‖ + 1), fun ζ hζ => ?_⟩
  by_cases hle : ‖ζ‖ ≤ max R 0
  · have hmem : ζ ∈ S_bd := ⟨hζ, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
    exact (hC₁ ζ hmem).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hgt : R ≤ ‖ζ‖ := le_trans (le_max_left R 0) (not_le.mp hle).le
    by_cases him : ζ.im ≤ 0
    · have hdist : dist (FStarHatQ ζ) ((4 * π * xiStar : ℝ) : ℂ) < 1 :=
        hR ‖ζ‖ hgt ζ rfl ⟨hζ, him⟩
      rw [dist_eq_norm] at hdist
      have hEq : FStarHat ζ = FStarHatQ ζ := by simp [FStarHat, him]
      rw [hEq]
      have htri := norm_sub_norm_le (FStarHatQ ζ) ((4 * π * xiStar : ℝ) : ℂ)
      linarith
    · have hQ : starRingEnd ℂ ζ ∈ closedFourthQuad := ⟨by simpa using hζ, by simp; linarith⟩
      have hnorm_c : R ≤ ‖starRingEnd ℂ ζ‖ := by simpa using hgt
      have hdist : dist (FStarHatQ (starRingEnd ℂ ζ)) ((4 * π * xiStar : ℝ) : ℂ) < 1 :=
        hR ‖starRingEnd ℂ ζ‖ hnorm_c (starRingEnd ℂ ζ) rfl hQ
      rw [dist_eq_norm] at hdist
      have hEq : ‖FStarHat ζ‖ = ‖FStarHatQ (starRingEnd ℂ ζ)‖ := by
        simp [FStarHat, him]
      rw [hEq]
      have htri := norm_sub_norm_le (FStarHatQ (starRingEnd ℂ ζ)) ((4 * π * xiStar : ℝ) : ℂ)
      linarith

/-- **Uniform boundedness of `F_*` on `Omega_{xi_*}`** (`isl:H2`(1), hypothesis of `eq_H2_slit`). -/
theorem FStar_bdd : ∃ C : ℝ, ∀ b ∈ slitStrip xiStar, ‖FStar b‖ ≤ C := by
  obtain ⟨C, hC⟩ := FStarHat_bdd
  refine ⟨C, fun b hb => ?_⟩
  rw [← FStarHat_zetaB hb]
  exact hC _ (zetaB_re_pos xiStar_pos hb).le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.FStarHat_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.FStarHat_continuousOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.FStarHat_zetaB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.FStarHat_zetaB

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.FStar_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.FStar_bdd

end FormalResearch.ModularBootstrap.Spin.SpinZ
