module

public import FormalResearch.ModularBootstrap.Spin.SpinZFStarDescent

/-!
# SPIN-Z: boundary values of `FStarHat` and `eq_H2_slit` for `F_* - pi / xi_*` (`isl:H2`(1))

Paper II, `CFT/modular_bootstrap/paper/spinning_integer_multipliers.tex`, Section `isl:H2`(1),
formulae `isl:eq-H25` and `isl:eq-H26` (steps 1 and 2 of half (B)):

* Identifies the boundary values of the descent `FStarHat` on `{Re zeta = 0}` with the
  existing definitions `slitFStar` and `edgeFStar` of `SpinZEnclosures`:
  - `FStarHat_zero`: `FStarHat 0 = pi / xi_*`;
  - `FStarHat_neg_I` / `FStarHat_I`: `FStarHat (-i) = 2 pi i`, `FStarHat i = -2 pi i`;
  - `FStarHat_slit`: `FStarHat (-i v) = slitFStar v` (`0 < v < 1`), with real part `pi / slitX 1 v`;
  - `FStarHat_edge`: `FStarHat (-i / s) = edgeFStar s` (`0 < s < 1`), with real part `rStar (edgeU0 s) / 2`.
* Verifies every hypothesis of `eq_H2_slit` (`SpinZEqH2Slit`) for `FStarSub b = FStar b - pi / xi_*`
  and its descent `FStarSubHat ζ = FStarHat ζ - pi / xi_*` at `bt = xi_*`.
* Applies `eq_H2_slit` to obtain `FStarSub_eq_H2_slit`, the exact Poisson formula for
  `Re F_*(b) - pi / xi_*` on `0 <= b < xi_*` in terms of `slitX 1` and `rStar ∘ edgeU0`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Exact boundary values of `FStarHat` on `Re zeta = 0` -/

/-- Value at the tip `zeta = 0`: `FStarHat 0 = pi / xi_*` (`isl:H2`(1)). -/
theorem FStarHat_zero : FStarHat 0 = ((π / xiStar : ℝ) : ℂ) := by
  have h0Q : (0 : ℂ).im ≤ 0 := by simp
  have h01 : (0 : ℂ) ≠ 1 := zero_ne_one
  have h0I : (0 : ℂ) ≠ -Complex.I := by intro h; have := congrArg Complex.im h; simp at this
  have hN0 : fN 0 = 1 := by
    unfold fN; simpa using sqrtUpper_ofReal_nonneg (x := 1) zero_le_one
  have hD0 : fD 0 = 1 := by
    unfold fD; simpa using sqrtLower_ofReal_nonneg (x := 1) zero_le_one
  have hE0 : fE 0 = ((√2 + 1 : ℝ) : ℂ) := by
    unfold fE; rw [hN0, hD0, div_one]; push_cast; ring
  have hU0 : fU 0 = Complex.I := by
    unfold fU; rw [hN0, hD0]; simp
  have hs2p1_pos : (0 : ℝ) < √2 + 1 := by linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hlogE0 : Real.log (√2 + 1) = π * xiStar := by
    have h1 : Real.arsinh 1 = Real.log (√2 + 1) := by
      unfold Real.arsinh; norm_num; ring_nf
    unfold xiStar
    rw [← h1]
    field_simp [Real.pi_ne_zero]
  have hfB0 : fB 0 = (xiStar : ℂ) := by
    unfold fB
    rw [hE0, ← Complex.ofReal_log hs2p1_pos.le, hlogE0]
    push_cast
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hpi]
  unfold FStarHat FStarHatQ
  simp only [h0Q, h01, h0I, ↓reduceIte]
  rw [hU0, Complex.log_I, hfB0]
  have hxi : (xiStar : ℂ) ≠ 0 := by exact_mod_cast xiStar_pos.ne'
  push_cast
  field_simp [hxi]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Value at `zeta = -i` (`Re b -> +inf` in the upper half-strip): `FStarHat (-i) = 2 pi i`. -/
theorem FStarHat_neg_I : FStarHat (-Complex.I) = 2 * (π : ℂ) * Complex.I := by
  have him : (-Complex.I : ℂ).im ≤ 0 := by simp
  have hne1 : (-Complex.I : ℂ) ≠ 1 := by intro h; have := congrArg Complex.im h; simp at this
  unfold FStarHat FStarHatQ
  simp [hne1]

/-- Value at `zeta = i` (`Re b -> +inf` in the lower half-strip): `FStarHat i = -2 pi i`. -/
theorem FStarHat_I : FStarHat Complex.I = -(2 * (π : ℂ) * Complex.I) := by
  have h := FStarHat_conj (ζ := -Complex.I) (by simp)
  rw [show starRingEnd ℂ (-Complex.I) = Complex.I by simp, FStarHat_neg_I] at h
  rw [h]
  simp [map_ofNat]

lemma slitFStar_re (v : ℝ) : (slitFStar v).re = π / slitX 1 v := by
  unfold slitFStar
  rw [Complex.div_ofReal_re]
  simp [Complex.mul_re]

lemma edgeFStar_re (s : ℝ) : (edgeFStar s).re = rStar (edgeU0 s) / 2 := by
  unfold edgeFStar
  simp [Complex.mul_re]

/-- **Upper slit edge identification (`isl:H2`(1))**: `FStarHat (-i v) = slitFStar v` for `v in (0, 1)`. -/
theorem FStarHat_slit {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    FStarHat (-Complex.I * (v : ℂ)) = slitFStar v := by
  set ζ : ℂ := -Complex.I * (v : ℂ) with hζ_def
  have hζ_im : ζ.im ≤ 0 := by simp [hζ_def]; linarith
  have hne1 : ζ ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hζ_def] at this
  have hneI : ζ ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h; simp [hζ_def] at this; linarith
  have h1mv : 0 < 1 - v ^ 2 := by nlinarith
  have h1pv : 0 < 1 + v ^ 2 := by positivity
  have hsq : ζ ^ 2 = ((-(v ^ 2) : ℝ) : ℂ) := by
    rw [hζ_def]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hN : fN ζ = ((√(1 + v ^ 2) : ℝ) : ℂ) := by
    unfold fN
    rw [show (1 : ℂ) - ζ ^ 2 = ((1 + v ^ 2 : ℝ) : ℂ) by rw [hsq]; push_cast; ring,
      sqrtUpper_ofReal_nonneg h1pv.le]
  have hD : fD ζ = ((√(1 - v ^ 2) : ℝ) : ℂ) := by
    unfold fD
    rw [show (1 : ℂ) + ζ ^ 2 = ((1 - v ^ 2 : ℝ) : ℂ) by rw [hsq]; push_cast; ring,
      sqrtLower_ofReal_nonneg h1mv.le]
  -- Identify `fB ζ = slitX 1 v`
  set x : ℝ := slitX 1 v with hx_def
  have hsh : Real.sinh (π * x) = √(1 + v ^ 2) / √(1 - v ^ 2) := by
    rw [hx_def, sinh_slitX, Real.sqrt_div h1pv.le]
  have hch : Real.cosh (π * x) = √2 / √(1 - v ^ 2) := by
    have hsq_c : Real.cosh (π * x) ^ 2 = (√2 / √(1 - v ^ 2)) ^ 2 := by
      rw [Real.cosh_sq, hsh, div_pow, div_pow, Real.sq_sqrt h1pv.le, Real.sq_sqrt h1mv.le,
        Real.sq_sqrt zero_le_two]
      field_simp [h1mv.ne']
      ring
    have hpos1 : 0 ≤ Real.cosh (π * x) := (Real.cosh_pos _).le
    have hpos2 : 0 ≤ √2 / √(1 - v ^ 2) := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hexp_x : Real.exp (π * x) = (√2 + √(1 + v ^ 2)) / √(1 - v ^ 2) := by
    rw [← Real.cosh_add_sinh, hch, hsh]; ring
  have hE_eq : fE ζ = ((Real.exp (π * x) : ℝ) : ℂ) := by
    unfold fE; rw [hN, hD, hexp_x]; push_cast; ring
  have hfB_eq : fB ζ = (x : ℂ) := by
    unfold fB
    rw [hE_eq, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    push_cast
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hpi]
  -- Identify `fU ζ = i * r` where `r⁻¹ = sinh(pi x) + sqrt(sinh^2(pi x) - 1)`
  set r : ℝ := (√(1 + v ^ 2) - √2 * v) / √(1 - v ^ 2) with hr_def
  have hr_num_pos : 0 < √(1 + v ^ 2) - √2 * v := by
    have h1 : (√2 * v) ^ 2 < (√(1 + v ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt h1pv.le]; nlinarith
    have h2 : 0 ≤ √2 * v := by positivity
    nlinarith [Real.sqrt_nonneg (1 + v ^ 2), h2]
  have hr_pos : 0 < r := div_pos hr_num_pos (Real.sqrt_pos.mpr h1mv)
  have hr_inv : r⁻¹ = (√(1 + v ^ 2) + √2 * v) / √(1 - v ^ 2) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hr_def, div_mul_div_comm, ← pow_two, Real.sq_sqrt h1mv.le]
    have hnum : (√(1 + v ^ 2) - √2 * v) * (√(1 + v ^ 2) + √2 * v) = 1 - v ^ 2 := by
      nlinarith [Real.sq_sqrt h1pv.le, Real.sq_sqrt zero_le_two]
    rw [hnum, div_self h1mv.ne']
  have hsq_sh : √(Real.sinh (π * x) ^ 2 - 1) = √2 * v / √(1 - v ^ 2) := by
    have h1 : Real.sinh (π * x) ^ 2 - 1 = (√2 * v / √(1 - v ^ 2)) ^ 2 := by
      rw [hsh, div_pow, div_pow, mul_pow, Real.sq_sqrt h1pv.le, Real.sq_sqrt h1mv.le,
        Real.sq_sqrt zero_le_two]
      field_simp [h1mv.ne']
      ring
    rw [h1, Real.sqrt_sq (by positivity)]
  have harccosh : arccoshR (Real.sinh (π * x)) = -Real.log r := by
    unfold arccoshR
    rw [hsq_sh, hsh, ← add_div, ← hr_inv, Real.log_inv]
  have hU_eq : fU ζ = Complex.I * (r : ℂ) := by
    unfold fU; rw [hN, hD, hζ_def, hr_def]; push_cast; ring
  have hlogU : Complex.log (fU ζ) = ((Real.log r : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
    have hexp : Complex.exp (((Real.log r : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I) = fU ζ := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [hU_eq]; push_cast; ring
    rw [← hexp, Complex.log_exp] <;> simp <;> linarith [Real.pi_pos]
  unfold FStarHat FStarHatQ slitFStar
  simp only [hζ_im, hne1, hneI, ↓reduceIte]
  rw [hlogU, hfB_eq, harccosh, hx_def]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Real part on the upper slit edge: `Re FStarHat (-i v) = pi / slitX 1 v` (`isl:H2`(1)). -/
theorem FStarHat_slit_re {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    (FStarHat (-Complex.I * (v : ℂ))).re = π / slitX 1 v := by
  rw [FStarHat_slit hv0 hv1, slitFStar_re]

/-- **Upper strip edge identification (`isl:H2`(1))**: `FStarHat (-i / s) = edgeFStar s` for `s in (0, 1)`. -/
theorem FStarHat_edge {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    FStarHat (-Complex.I / (s : ℂ)) = edgeFStar s := by
  set ζ : ℂ := -Complex.I / (s : ℂ) with hζ_def
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hζ_im : ζ.im ≤ 0 := by
    rw [hζ_def, Complex.div_ofReal_im]; simp only [Complex.neg_im, Complex.I_im]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hs0.le
  have hne1 : ζ ≠ 1 := by
    intro h; have := congrArg Complex.re h
    rw [hζ_def, Complex.div_ofReal_re] at this; simp at this
  have hneI : ζ ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h
    rw [hζ_def, Complex.div_ofReal_im] at this
    simp only [Complex.neg_im, Complex.I_im] at this
    have h1 : (-1 : ℝ) / s = -1 := this
    have h2 : s = 1 := by field_simp [hs0.ne'] at h1; linarith
    linarith
  have h1ms : 0 < 1 - s ^ 2 := by nlinarith
  have h1ps : 0 < 1 + s ^ 2 := by positivity
  have hsq : ζ ^ 2 = ((-(1 / s ^ 2) : ℝ) : ℂ) := by
    rw [hζ_def]; push_cast; field_simp [hsC]; ring_nf; rw [Complex.I_sq]
  have h1sub : (1 : ℂ) - ζ ^ 2 = (((1 + s ^ 2) / s ^ 2 : ℝ) : ℂ) := by
    rw [hsq]; push_cast; field_simp [hsC]; ring
  have h1add : (1 : ℂ) + ζ ^ 2 = (((-(1 - s ^ 2)) / s ^ 2 : ℝ) : ℂ) := by
    rw [hsq]; push_cast; field_simp [hsC]; ring
  have hN : fN ζ = ((√(1 + s ^ 2) / s : ℝ) : ℂ) := by
    unfold fN
    rw [h1sub, sqrtUpper_ofReal_nonneg (by positivity), Real.sqrt_div h1ps.le, Real.sqrt_sq hs0.le]
  have hD : fD ζ = -Complex.I * ((√(1 - s ^ 2) / s : ℝ) : ℂ) := by
    unfold fD
    rw [h1add, sqrtLower_ofReal_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg s))]
    congr 2
    rw [show -(-(1 - s ^ 2) / s ^ 2) = (1 - s ^ 2) / s ^ 2 by ring,
      Real.sqrt_div h1ms.le, Real.sqrt_sq hs0.le]
  -- Identify `fB ζ = edgeU0 s + i / 2`
  set u : ℝ := edgeU0 s with hu_def
  have hsh : Real.sinh (π * u) = √2 * s / √(1 - s ^ 2) := by
    rw [hu_def]; unfold edgeU0
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
  have hch : Real.cosh (π * u) = √(1 + s ^ 2) / √(1 - s ^ 2) := by
    have hsq_c : Real.cosh (π * u) ^ 2 = (√(1 + s ^ 2) / √(1 - s ^ 2)) ^ 2 := by
      rw [Real.cosh_sq, hsh, div_pow, mul_pow, div_pow, Real.sq_sqrt zero_le_two,
        Real.sq_sqrt h1ms.le, Real.sq_sqrt h1ps.le]
      field_simp [h1ms.ne']
      ring
    have hpos1 : 0 ≤ Real.cosh (π * u) := (Real.cosh_pos _).le
    have hpos2 : 0 ≤ √(1 + s ^ 2) / √(1 - s ^ 2) :=
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hexp_u : Real.exp (π * u) = (√2 * s + √(1 + s ^ 2)) / √(1 - s ^ 2) := by
    rw [← Real.cosh_add_sinh, hch, hsh]; ring
  have hE_eq : fE ζ = Complex.I * ((Real.exp (π * u) : ℝ) : ℂ) := by
    unfold fE
    rw [hN, hD, hexp_u]
    have hr : ((√(1 - s ^ 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr h1ms).ne'
    have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    push_cast
    field_simp [hsC, hr, hI]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hlogE : Complex.log (fE ζ) = ((π * u : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
    have hexp : Complex.exp (((π * u : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I) = fE ζ := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [hE_eq]; push_cast; ring
    rw [← hexp, Complex.log_exp] <;> simp <;> linarith [Real.pi_pos]
  have hfB_eq : fB ζ = (u : ℂ) + Complex.I / 2 := by
    unfold fB
    rw [hlogE]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  -- Identify `fU ζ = (sqrt 2 - sqrt(1 + s^2)) / sqrt(1 - s^2) = exp(-arsinh(cosh(pi u)))`
  set r : ℝ := (√2 - √(1 + s ^ 2)) / √(1 - s ^ 2) with hr_def
  have hr_num_pos : 0 < √2 - √(1 + s ^ 2) := by
    have h1 : (√(1 + s ^ 2)) ^ 2 < (√2) ^ 2 := by
      rw [Real.sq_sqrt h1ps.le, Real.sq_sqrt zero_le_two]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 + s ^ 2), Real.sqrt_nonneg 2]
  have hr_pos : 0 < r := div_pos hr_num_pos (Real.sqrt_pos.mpr h1ms)
  have hr_inv : r⁻¹ = (√(1 + s ^ 2) + √2) / √(1 - s ^ 2) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hr_def, div_mul_div_comm, ← pow_two, Real.sq_sqrt h1ms.le]
    have hnum : (√2 - √(1 + s ^ 2)) * (√(1 + s ^ 2) + √2) = 1 - s ^ 2 := by
      nlinarith [Real.sq_sqrt h1ps.le, Real.sq_sqrt zero_le_two]
    rw [hnum, div_self h1ms.ne']
  have hsq_ch : √(1 + Real.cosh (π * u) ^ 2) = √2 / √(1 - s ^ 2) := by
    have h1 : 1 + Real.cosh (π * u) ^ 2 = (√2 / √(1 - s ^ 2)) ^ 2 := by
      rw [hch, div_pow, div_pow, Real.sq_sqrt h1ps.le, Real.sq_sqrt h1ms.le, Real.sq_sqrt zero_le_two]
      field_simp [h1ms.ne']
      ring
    rw [h1, Real.sqrt_sq (by positivity)]
  have harsinh : Real.arsinh (Real.cosh (π * u)) = -Real.log r := by
    unfold Real.arsinh
    rw [hsq_ch, hch, ← add_div, ← hr_inv, Real.log_inv]
  have hU_eq : fU ζ = (r : ℂ) := by
    unfold fU
    rw [hN, hD, hζ_def, hr_def]
    have hr : ((√(1 - s ^ 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr h1ms).ne'
    have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    push_cast
    field_simp [hsC, hr, hI]
    ring
  have hlogU : Complex.log (fU ζ) = -((Real.arsinh (Real.cosh (π * u)) : ℝ) : ℂ) := by
    rw [hU_eq, ← Complex.ofReal_log hr_pos.le, harsinh]; push_cast; ring
  unfold FStarHat FStarHatQ edgeFStar rStar
  simp only [hζ_im, hne1, hneI, ↓reduceIte]
  rw [hlogU, hfB_eq, ← hu_def]
  have hden1 : (u : ℂ) + Complex.I / 2 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hden2 : (u : ℂ) ^ 2 + 1 / 4 ≠ 0 := by
    have : ((u ^ 2 + 1 / 4 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (0 : ℝ) < u ^ 2 + 1 / 4 by positivity).ne'
    simpa using this
  rw [div_eq_iff hden1]
  push_cast
  have hden2' : ((u : ℂ) ^ 2 + 1 / 4) ≠ 0 := hden2
  have hmul_rhs :
      (((2 * (Real.arsinh (Real.cosh (π * u)) : ℂ) / ((u : ℂ) ^ 2 + 1 / 4) / 2) +
        Complex.I * ((u : ℂ) * (2 * (Real.arsinh (Real.cosh (π * u)) : ℂ) / ((u : ℂ) ^ 2 + 1 / 4)))) *
        ((u : ℂ) + Complex.I / 2)) =
      2 * (Real.arsinh (Real.cosh (π * u)) : ℂ) * Complex.I * (((u : ℂ) ^ 2 + 1 / 4) / ((u : ℂ) ^ 2 + 1 / 4)) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hmul_rhs, div_self hden2']
  ring

/-- Real part on the upper strip edge: `Re FStarHat (-i / s) = rStar (edgeU0 s) / 2` (`isl:H2`(1)). -/
theorem FStarHat_edge_re {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (FStarHat (-Complex.I / (s : ℂ))).re = rStar (edgeU0 s) / 2 := by
  rw [FStarHat_edge hs0 hs1, edgeFStar_re]

/-- Strip-edge identification in the exact form appearing in `eq_H2_slit`:
`FStarHat (zetaB (aOfBt xiStar) (edgeU (aOfBt xiStar) s + i/2)) = edgeFStar s`. -/
theorem FStarHat_edge_zetaB {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    FStarHat (zetaB (aOfBt xiStar) ((edgeU (aOfBt xiStar) s : ℂ) + Complex.I / 2)) = edgeFStar s := by
  have hA : aOfBt xiStar = 1 := aOfBt_xiStar
  have hζ : zetaB (aOfBt xiStar) ((edgeU (aOfBt xiStar) s : ℂ) + Complex.I / 2) =
      -Complex.I / (s : ℂ) :=
    zetaB_edge (aOfBt_pos xiStar_pos).le hs0 hs1 (sinh_edgeU (aOfBt_pos xiStar_pos).le hs0 hs1)
  rw [hζ, FStarHat_edge hs0 hs1]

/-! ### `G = F_* - pi / xi_*`, hypotheses of `eq_H2_slit`, and Poisson representation -/

/-- Shifted dual extremiser `G(b) = F_*(b) - pi / xi_*` (`isl:H2`(1)). -/
noncomputable def FStarSub (b : ℂ) : ℂ := FStar b - ((π / xiStar : ℝ) : ℂ)

/-- Descent `Ghat(zeta) = FStarHat(zeta) - pi / xi_*` on `{Re zeta >= 0}`. -/
noncomputable def FStarSubHat (ζ : ℂ) : ℂ := FStarHat ζ - ((π / xiStar : ℝ) : ℂ)

theorem FStarSub_differentiableOn : DifferentiableOn ℂ FStarSub (slitStrip xiStar) :=
  FStar_differentiableOn.sub (differentiableOn_const _)

theorem FStarSub_bdd : ∃ C : ℝ, ∀ b ∈ slitStrip xiStar, ‖FStarSub b‖ ≤ C := by
  obtain ⟨C, hC⟩ := FStar_bdd
  refine ⟨C + ‖((π / xiStar : ℝ) : ℂ)‖, fun b hb => ?_⟩
  unfold FStarSub
  linarith [norm_sub_le (FStar b) ((π / xiStar : ℝ) : ℂ), hC b hb]

theorem FStarSub_even {b : ℂ} (hb : b ∈ slitStrip xiStar) : FStarSub (-b) = FStarSub b := by
  unfold FStarSub; rw [FStar_even hb]

theorem FStarSub_conj {b : ℂ} (hb : b ∈ slitStrip xiStar) :
    FStarSub (starRingEnd ℂ b) = starRingEnd ℂ (FStarSub b) := by
  unfold FStarSub; rw [FStar_conj hb, map_sub, Complex.conj_ofReal]

theorem FStarSubHat_zetaB {b : ℂ} (hb : b ∈ slitStrip xiStar) :
    FStarSubHat (zetaB (aOfBt xiStar) b) = FStarSub b := by
  unfold FStarSubHat FStarSub; rw [FStarHat_zetaB hb]

theorem FStarSubHat_continuousOn : ContinuousOn FStarSubHat {ζ : ℂ | 0 ≤ ζ.re} :=
  FStarHat_continuousOn.sub continuousOn_const

theorem FStarSubHat_zero : FStarSubHat 0 = 0 := by
  unfold FStarSubHat; rw [FStarHat_zero, sub_self]

theorem FStarSubHat_slit_re {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    (FStarSubHat (-Complex.I * (v : ℂ))).re = π / slitX 1 v - π / xiStar := by
  unfold FStarSubHat
  rw [Complex.sub_re, Complex.ofReal_re, FStarHat_slit_re hv0 hv1]

theorem FStarSubHat_edge_re {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (FStarSubHat (-Complex.I / (s : ℂ))).re = rStar (edgeU0 s) / 2 - π / xiStar := by
  unfold FStarSubHat
  rw [Complex.sub_re, Complex.ofReal_re, FStarHat_edge_re hs0 hs1]

/-- **Poisson representation of `F_* - pi / xi_*` on `0 <= b < xi_*`** (`isl:H2`(1), `isl:eq-H2`
applied to `FStarSub` via `eq_H2_slit`, with boundary values identified with `slitFStar` and
`edgeFStar`). -/
theorem FStarSub_eq_H2_slit {b : ℝ} (hb0 : 0 ≤ b) (hb : b < xiStar) :
    (FStar (b : ℂ)).re - π / xiStar =
      2 / π * (∫ v in (0 : ℝ)..1, (π / slitX 1 v - π / xiStar) *
          (zetaReal xiStar b / (zetaReal xiStar b ^ 2 + v ^ 2))) +
      2 / π * (∫ s in (0 : ℝ)..1, (rStar (edgeU0 s) / 2 - π / xiStar) *
          (zetaReal xiStar b / (1 + zetaReal xiStar b ^ 2 * s ^ 2))) := by
  obtain ⟨C, hC⟩ := FStarSub_bdd
  have h := eq_H2_slit xiStar_pos FStarSub_differentiableOn hC
    (fun _ hz => FStarSub_even hz) (fun _ hz => FStarSub_conj hz)
    (fun _ hz => FStarSubHat_zetaB hz) FStarSubHat_continuousOn hb0 hb
  have hlhs : (FStarSub (b : ℂ)).re = (FStar (b : ℂ)).re - π / xiStar := by
    unfold FStarSub; simp
  rw [hlhs] at h
  rw [h]
  have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  congr 1
  · congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne1] with v hv hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    rw [FStarSubHat_slit_re hmem.1 (lt_of_le_of_ne hmem.2 hv)]
  · congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne1] with s hs hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have hs1 : s < 1 := lt_of_le_of_ne hmem.2 hs
    unfold FStarSubHat
    rw [Complex.sub_re, Complex.ofReal_re, FStarHat_edge_zetaB hmem.1 hs1, edgeFStar_re]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.FStarHat_slit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.FStarHat_slit

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.FStarHat_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.FStarHat_edge

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.FStarSub_eq_H2_slit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.FStarSub_eq_H2_slit

end FormalResearch.ModularBootstrap.Spin.SpinZ
