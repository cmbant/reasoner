module

public import FormalResearch.ModularBootstrap.Spin.SpinZEqH2Slit

/-!
# SPIN-Z: the dual extremiser `F_*` on the slit strip `Omega_{xi_*}` (`isl:H2`(1), `isl:eq-H25`)

Paper II, `CFT/modular_bootstrap/paper/spinning_integer_multipliers.tex`, Section `isl:H2`(1),
formula `isl:eq-H25`: at `Delta = 0` and `b_t = xi_* = arsinh(1)/pi` (`A = sinh^2(pi xi_*) = 1`),
the dual extremiser is

`F_*(b) = 2 arcsin(sinh(pi b)) / b`   (`b in Omega_{xi_*}`),   `F_*(0) = 2 pi`,

where `arcsin(w) = -i log(i w + sqrt(1 - w^2))` with the principal square root and principal
logarithm.

This module defines `asinC`, `FStarNum`, and `FStar`, and proves:
* `aOfBt_xiStar`: `aOfBt xiStar = 1`, and `edgeU_one`: `edgeU 1 s = edgeU0 s`;
* `asinArg_mem_slitPlane`: `i w + csqrt(1 - w^2) in Complex.slitPlane` whenever `1 - w^2` is;
* `FStar_differentiableOn`: `FStar` is holomorphic on `slitStrip xiStar` (using `dslope` at `0`);
* `FStar_even`: `FStar (-b) = FStar b` on `slitStrip xiStar`;
* `FStar_conj`: `FStar (conj b) = conj (FStar b)` on `slitStrip xiStar`;
* `FStar_ofReal`: on the real interval `0 < b < xiStar`, `FStar b = 2 arcsin(sinh(pi b)) / b`.

Boundedness of `FStar`, the explicit continuous descent `FStarHat` on `{Re zeta >= 0}`, and the
boundary value identifications with `slitFStar` / `edgeFStar` are in `SpinZFStarDescent` and
`SpinZFStarBoundary`.
-/

@[expose] public section

open Real Complex Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Specialisation `bt = xi_*` (`A = 1`) and principal-root leaf lemmas -/

/-- At `b_t = xi_*`, `A = sinh^2(pi xi_*) = 1`. -/
lemma aOfBt_xiStar : aOfBt xiStar = 1 := by
  unfold aOfBt
  rw [sinh_pi_mul_xiStar, one_pow]

/-- At `A = 1`, the strip-edge chart `edgeU 1` equals the reference chart `edgeU0`. -/
lemma edgeU_one (s : ℝ) : edgeU 1 s = edgeU0 s := by
  unfold edgeU
  have h1 : √((1 + (1 : ℝ)) / 2) = 1 := by norm_num
  rw [h1, one_mul, Real.arsinh_sinh, mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-- On the slit plane, the principal square root has strictly positive real part. -/
lemma csqrt_re_pos_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (csqrt z).re := by
  rcases lt_trichotomy z.im 0 with him | him | him
  · exact (csqrt_quadrant_of_im_neg him).1
  · have hre : 0 < z.re := by
      rcases Complex.mem_slitPlane_iff.mp hz with h | h
      · exact h
      · exact absurd him h
    have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [hz', csqrt_ofReal hre.le]
    simpa using Real.sqrt_pos.mpr hre
  · exact (csqrt_quadrant_of_im_pos him).1

/-- For `1 - w^2 in Complex.slitPlane`, the arcsine argument `i w + sqrt(1 - w^2)` lies in
`Complex.slitPlane`. -/
lemma asinArg_mem_slitPlane {w : ℂ} (hw : 1 - w ^ 2 ∈ Complex.slitPlane) :
    Complex.I * w + csqrt (1 - w ^ 2) ∈ Complex.slitPlane := by
  set s := csqrt (1 - w ^ 2) with hs_def
  have hs_re : 0 < s.re := csqrt_re_pos_of_mem_slitPlane hw
  have hs2 : s ^ 2 = 1 - w ^ 2 := csqrt_sq (1 - w ^ 2)
  set z := Complex.I * w + s with hz_def
  have hprod : z * (-Complex.I * w + s) = 1 := by
    have : (Complex.I * w + s) * (-Complex.I * w + s) = s ^ 2 + w ^ 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hz_def, this, hs2]; ring
  have hz_ne : z ≠ 0 := fun h => by rw [h, zero_mul] at hprod; exact zero_ne_one hprod
  by_contra hnot
  rw [Complex.mem_slitPlane_iff] at hnot
  push Not at hnot
  obtain ⟨hre, him⟩ := hnot
  have hre_lt : z.re < 0 := lt_of_le_of_ne hre fun h0 => hz_ne (Complex.ext h0 him)
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hinv : -Complex.I * w + s = ((z.re)⁻¹ : ℂ) := by
    have h1 : (z.re : ℂ) ≠ 0 := by exact_mod_cast hre_lt.ne
    have h2 : (z.re : ℂ) * (-Complex.I * w + s) = 1 := by rw [← hz_eq]; exact hprod
    have h3 : -Complex.I * w + s = (z.re : ℂ)⁻¹ := (inv_eq_of_mul_eq_one_right h2).symm
    rw [h3, ← Complex.ofReal_inv]
  have hsum : 2 * s = z + (-Complex.I * w + s) := by rw [hz_def]; ring
  have hsum_re : 2 * s.re = z.re + (z.re)⁻¹ := by
    have := congrArg Complex.re hsum
    rw [hz_eq, hinv] at this
    simpa using this
  have hinv_neg : (z.re)⁻¹ < 0 := inv_neg''.mpr hre_lt
  linarith

/-! ### Definition of `F_*` on `Omega_{xi_*}` (`isl:eq-H25`) -/

/-- Principal complex arcsine `arcsin(w) = -i log(i w + sqrt(1 - w^2))`. -/
noncomputable def asinC (w : ℂ) : ℂ :=
  -Complex.I * Complex.log (Complex.I * w + csqrt (1 - w ^ 2))

/-- Numerator `2 arcsin(sinh(pi b))` of the dual extremiser `F_*` (`isl:eq-H25`). -/
noncomputable def FStarNum (b : ℂ) : ℂ :=
  2 * asinC (Complex.sinh (π * b))

/-- The exact `Delta -> 0+` dual extremiser `F_*(b) = 2 arcsin(sinh(pi b)) / b` on `Omega_{xi_*}`,
with removable value `F_*(0) = 2 pi` (`isl:H2`(1), `isl:eq-H25`). -/
noncomputable def FStar (b : ℂ) : ℂ :=
  if b = 0 then (2 * π : ℂ) else FStarNum b / b

lemma FStar_zero : FStar 0 = (2 * π : ℂ) := by simp [FStar]

lemma FStar_of_ne_zero {b : ℂ} (hb : b ≠ 0) : FStar b = FStarNum b / b := by
  simp [FStar, hb]

lemma one_sub_sinh_sq_mem_slitPlane {b : ℂ} (hb : b ∈ slitStrip xiStar) :
    (1 : ℂ) - Complex.sinh (π * b) ^ 2 ∈ Complex.slitPlane := by
  have h := sub_sinh_sq_mem_slitPlane xiStar_pos hb
  rwa [aOfBt_xiStar, Complex.ofReal_one] at h

lemma FStarNum_zero : FStarNum 0 = 0 := by
  unfold FStarNum asinC
  have h1 : csqrt (1 : ℂ) = 1 := by simpa using csqrt_ofReal (x := 1) zero_le_one
  simp [h1]

lemma FStarNum_differentiableAt {b : ℂ} (hb : b ∈ slitStrip xiStar) :
    DifferentiableAt ℂ FStarNum b := by
  have hw := one_sub_sinh_sq_mem_slitPlane hb
  have harg := asinArg_mem_slitPlane hw
  have hsinh : DifferentiableAt ℂ (fun z : ℂ => Complex.sinh (π * z)) b := by fun_prop
  have hsub : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) - Complex.sinh (π * z) ^ 2) b := by fun_prop
  have hsqrt : DifferentiableAt ℂ (fun z : ℂ => csqrt ((1 : ℂ) - Complex.sinh (π * z) ^ 2)) b :=
    csqrt_differentiableAt hsub hw
  have hsum : DifferentiableAt ℂ
      (fun z : ℂ => Complex.I * Complex.sinh (π * z) + csqrt ((1 : ℂ) - Complex.sinh (π * z) ^ 2)) b :=
    (hsinh.const_mul Complex.I).add hsqrt
  have hlog : DifferentiableAt ℂ
      (fun z : ℂ => Complex.log (Complex.I * Complex.sinh (π * z) +
        csqrt ((1 : ℂ) - Complex.sinh (π * z) ^ 2))) b :=
    hsum.clog harg
  unfold FStarNum asinC
  exact (hlog.const_mul (-Complex.I)).const_mul 2

lemma FStarNum_differentiableOn : DifferentiableOn ℂ FStarNum (slitStrip xiStar) :=
  fun _ hb => (FStarNum_differentiableAt hb).differentiableWithinAt

/-- Derivative of `2 arcsin(sinh(pi b))` at `b = 0` is `2 pi`. -/
lemma hasDerivAt_FStarNum_zero : HasDerivAt FStarNum (2 * π : ℂ) 0 := by
  have hπ : HasDerivAt (fun z : ℂ => (π : ℂ) * z) (π : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)
  have hsinh : HasDerivAt (fun z : ℂ => Complex.sinh (π * z)) (π : ℂ) 0 := by
    have h := hπ.csinh
    simpa using h
  have hsq : HasDerivAt (fun z : ℂ => Complex.sinh (π * z) ^ 2) 0 0 := by
    have h := hsinh.fun_pow 2
    simpa using h
  have hsub : HasDerivAt (fun z : ℂ => (1 : ℂ) - Complex.sinh (π * z) ^ 2) 0 0 := by
    have h := hsq.const_sub (1 : ℂ)
    simpa using h
  have h1slit : (1 : ℂ) - Complex.sinh (π * (0 : ℂ)) ^ 2 ∈ Complex.slitPlane := by
    simp [Complex.mem_slitPlane_iff]
  have hsqrt : HasDerivAt (fun z : ℂ => csqrt ((1 : ℂ) - Complex.sinh (π * z) ^ 2)) 0 0 := by
    unfold csqrt
    have h := hsub.cpow_const (c := (1 / 2 : ℂ)) h1slit
    simpa using h
  have hsum : HasDerivAt
      (fun z : ℂ => Complex.I * Complex.sinh (π * z) + csqrt ((1 : ℂ) - Complex.sinh (π * z) ^ 2))
      (Complex.I * π) 0 := by
    have h := (hsinh.const_mul Complex.I).fun_add hsqrt
    simpa using h
  have h1c : csqrt (1 : ℂ) = 1 := by simpa using csqrt_ofReal (x := 1) zero_le_one
  have hval : Complex.I * Complex.sinh (π * (0 : ℂ)) +
      csqrt ((1 : ℂ) - Complex.sinh (π * (0 : ℂ)) ^ 2) = 1 := by
    simp [h1c]
  have hlog : HasDerivAt
      (fun z : ℂ => Complex.log (Complex.I * Complex.sinh (π * z) +
        csqrt ((1 : ℂ) - Complex.sinh (π * z) ^ 2)))
      (Complex.I * π) 0 := by
    have h := hsum.clog (by rw [hval]; simp [Complex.mem_slitPlane_iff])
    simpa [h1c] using h
  have h2 := (hlog.const_mul (-Complex.I)).const_mul 2
  have hval2 : 2 * (-Complex.I * (Complex.I * (π : ℂ))) = (2 * π : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hval2] at h2
  exact h2

lemma FStar_eq_dslope : FStar = dslope FStarNum 0 := by
  ext b
  by_cases hb : b = 0
  · subst hb
    rw [FStar_zero, dslope_same, hasDerivAt_FStarNum_zero.deriv]
  · rw [FStar_of_ne_zero hb, dslope_of_ne _ hb, slope_def_field, FStarNum_zero, sub_zero, sub_zero]

/-- **Holomorphy of `F_*` on `Omega_{xi_*}`** (`isl:H2`(1), `isl:eq-H25`). -/
theorem FStar_differentiableOn : DifferentiableOn ℂ FStar (slitStrip xiStar) := by
  rw [FStar_eq_dslope]
  have h0 : slitStrip xiStar ∈ 𝓝 (0 : ℂ) :=
    (isOpen_slitStrip xiStar).mem_nhds (zeroMem_slitStrip xiStar_pos)
  exact (Complex.differentiableOn_dslope h0).mpr FStarNum_differentiableOn

/-! ### Evenness and real symmetry of `F_*` (`isl:H2`(1)) -/

lemma asinC_neg {w : ℂ} (hw : 1 - w ^ 2 ∈ Complex.slitPlane) :
    asinC (-w) = -asinC w := by
  unfold asinC
  set s := csqrt (1 - w ^ 2) with hs_def
  set z := Complex.I * w + s with hz_def
  have hz : z ∈ Complex.slitPlane := asinArg_mem_slitPlane hw
  have harg : z.arg ≠ π := (Complex.mem_slitPlane_iff_arg.mp hz).1
  have hprod : z * (-Complex.I * w + s) = 1 := by
    have hsq : s ^ 2 = 1 - w ^ 2 := csqrt_sq (1 - w ^ 2)
    have : (Complex.I * w + s) * (-Complex.I * w + s) = s ^ 2 + w ^ 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hz_def, this, hsq]; ring
  have hinv : Complex.I * (-w) + csqrt (1 - (-w) ^ 2) = z⁻¹ := by
    rw [neg_sq, ← hs_def]
    have : Complex.I * (-w) + s = -Complex.I * w + s := by ring
    rw [this]
    exact (inv_eq_of_mul_eq_one_right hprod).symm
  rw [hinv, Complex.log_inv z harg]
  ring

/-- **Evenness of `F_*` on `Omega_{xi_*}`** (`isl:H2`(1)). -/
theorem FStar_even {b : ℂ} (hb : b ∈ slitStrip xiStar) : FStar (-b) = FStar b := by
  by_cases h0 : b = 0
  · subst h0; simp [FStar_zero]
  · rw [FStar_of_ne_zero (neg_ne_zero.mpr h0), FStar_of_ne_zero h0]
    unfold FStarNum
    rw [mul_neg, Complex.sinh_neg, asinC_neg (one_sub_sinh_sq_mem_slitPlane hb)]
    ring

lemma asinC_conj {w : ℂ} (hw : 1 - w ^ 2 ∈ Complex.slitPlane) :
    asinC (starRingEnd ℂ w) = starRingEnd ℂ (asinC w) := by
  unfold asinC
  set s := csqrt (1 - w ^ 2) with hs_def
  set z := Complex.I * w + s with hz_def
  have hz : z ∈ Complex.slitPlane := asinArg_mem_slitPlane hw
  have harg : z.arg ≠ π := (Complex.mem_slitPlane_iff_arg.mp hz).1
  have hcz_slit : starRingEnd ℂ z ∈ Complex.slitPlane := by
    rcases Complex.mem_slitPlane_iff.mp hz with h | h
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using h))
    · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using h))
  have hcz_arg : (starRingEnd ℂ z).arg ≠ π := (Complex.mem_slitPlane_iff_arg.mp hcz_slit).1
  have hprod : z * (-Complex.I * w + s) = 1 := by
    have hsq : s ^ 2 = 1 - w ^ 2 := csqrt_sq (1 - w ^ 2)
    have : (Complex.I * w + s) * (-Complex.I * w + s) = s ^ 2 + w ^ 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hz_def, this, hsq]; ring
  have hinv_z : -Complex.I * w + s = z⁻¹ := (inv_eq_of_mul_eq_one_right hprod).symm
  have hcsqrt : csqrt (1 - (starRingEnd ℂ w) ^ 2) = starRingEnd ℂ s := by
    have : 1 - (starRingEnd ℂ w) ^ 2 = starRingEnd ℂ (1 - w ^ 2) := by simp
    rw [this, csqrt_conj hw, hs_def]
  have harg_eq : Complex.I * starRingEnd ℂ w + csqrt (1 - (starRingEnd ℂ w) ^ 2) =
      (starRingEnd ℂ z)⁻¹ := by
    rw [hcsqrt, ← map_inv₀, ← hinv_z]
    simp [map_add, map_mul, map_neg]
  rw [harg_eq, Complex.log_inv _ hcz_arg, Complex.log_conj z harg]
  simp [map_mul, map_neg]

/-- **Real symmetry of `F_*` on `Omega_{xi_*}`** (`isl:H2`(1)). -/
theorem FStar_conj {b : ℂ} (hb : b ∈ slitStrip xiStar) :
    FStar (starRingEnd ℂ b) = starRingEnd ℂ (FStar b) := by
  by_cases h0 : b = 0
  · subst h0; simp [FStar_zero, map_ofNat]
  · have hc0 : starRingEnd ℂ b ≠ 0 := by simpa using h0
    rw [FStar_of_ne_zero hc0, FStar_of_ne_zero h0, map_div₀]
    congr 1
    unfold FStarNum
    have hπ : (π : ℂ) * starRingEnd ℂ b = starRingEnd ℂ ((π : ℂ) * b) := by simp
    rw [hπ, Complex.sinh_conj, asinC_conj (one_sub_sinh_sq_mem_slitPlane hb)]
    simp [map_ofNat]

/-! ### Value of `F_*` on the real segment `(0, xi_*)` -/

/-- On `w in (-1, 1)` real, `asinC w = Real.arcsin w`. -/
lemma asinC_ofReal {w : ℝ} (hw1 : -1 < w) (hw2 : w < 1) :
    asinC (w : ℂ) = (Real.arcsin w : ℂ) := by
  unfold asinC
  have h1 : 0 < 1 - w ^ 2 := by nlinarith
  have hsq : csqrt (1 - (w : ℂ) ^ 2) = ((√(1 - w ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, csqrt_ofReal h1.le]
  rw [hsq]
  set θ := Real.arcsin w with hθ
  have hsin : Real.sin θ = w := Real.sin_arcsin hw1.le hw2.le
  have hcos : Real.cos θ = √(1 - w ^ 2) := Real.cos_arcsin w
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.I * (w : ℂ) + ((√(1 - w ^ 2) : ℝ) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    ring
  have hθ_gt : -(π : ℝ) < ((θ : ℂ) * Complex.I).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
      mul_one, mul_zero, add_zero]
    linarith [Real.neg_pi_div_two_le_arcsin w, Real.pi_pos]
  have hθ_le : ((θ : ℂ) * Complex.I).im ≤ π := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
      mul_one, mul_zero, add_zero]
    linarith [Real.arcsin_le_pi_div_two w, Real.pi_pos]
  rw [← hexp, Complex.log_exp hθ_gt hθ_le]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- On the interior real segment `0 < b < xi_*`, `FStar b = 2 Real.arcsin (Real.sinh (pi b)) / b`. -/
theorem FStar_ofReal {b : ℝ} (hb0 : 0 < b) (hb1 : b < xiStar) :
    FStar (b : ℂ) = ((2 * Real.arcsin (Real.sinh (π * b)) / b : ℝ) : ℂ) := by
  have hbne : (b : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
  rw [FStar_of_ne_zero hbne]
  unfold FStarNum
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
  have hs0 : 0 < Real.sinh (π * b) := Real.sinh_pos_iff.mpr (by positivity)
  have hs1 : Real.sinh (π * b) < 1 := by
    rw [← sinh_pi_mul_xiStar]
    exact Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hb1 Real.pi_pos)
  rw [asinC_ofReal (by linarith) hs1]
  push_cast
  rfl

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.FStar_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.FStar_differentiableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.FStar_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.FStar_even

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.FStar_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.FStar_conj

end FormalResearch.ModularBootstrap.Spin.SpinZ
