module

public import FormalResearch.ModularBootstrap.Spin.SpinZEnclosures

/-!
# SPIN-Z: the conformal coordinate `zeta_{b_t}` and its boundary correspondence (`isl:H0`)

Paper II, `spinning_integer_multipliers.tex`, Section `isl:H0`, formula `isl:eq-H1`:
`zeta_{b_t}(b) = sqrt(A - sinh^2(pi b)) / cosh(pi b)`, `A = sinh^2(pi b_t)`, principal square root.
This module proves the boundary correspondence listed there, in the exact form used by `isl:eq-H2`:

* `zetaB_real`: on the interior segment `0 <= b < b_t`, `zeta` is the positive number
  `sqrt(A - sinh^2(pi b))/cosh(pi b)` (and `sinh^2(pi b) = (A - xi^2)/(1 + xi^2)`, `zetaB_sinh_sq`);
* `zetaB_edge`: on the upper strip edge, `zeta(u(s) + i/2) = -i/s` (`u(s) = edgeU A s`);
* `zetaB_slit_tendsto`: on the upper slit edge, `zeta(x(v) + i eps) -> -i v` as `eps -> 0+`
  (`x(v) = slitX A v`).
-/

@[expose] public section

open Real Complex Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- The slit-domain coordinate `zeta_{b_t}(b) = sqrt(A - sinh^2(pi b))/cosh(pi b)` (`isl:eq-H1`), with
the principal square root, `A = sinh^2(pi b_t)`. -/
noncomputable def zetaB (A : ℝ) (b : ℂ) : ℂ :=
  csqrt ((A : ℂ) - Complex.sinh (π * b) ^ 2) / Complex.cosh (π * b)

lemma csqrt_ofReal {x : ℝ} (hx : 0 ≤ x) : csqrt (x : ℂ) = ((√x : ℝ) : ℂ) := by
  unfold csqrt
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  norm_num

/-- Interior segment: `zeta` is the positive number `sqrt(A - sinh^2(pi b))/cosh(pi b)`. -/
theorem zetaB_real {A b : ℝ} (h : Real.sinh (π * b) ^ 2 ≤ A) :
    zetaB A (b : ℂ) = ((√(A - Real.sinh (π * b) ^ 2) / Real.cosh (π * b) : ℝ) : ℂ) := by
  unfold zetaB
  have e1 : (A : ℂ) - Complex.sinh (π * (b : ℂ)) ^ 2 = ((A - Real.sinh (π * b) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_sinh, Complex.ofReal_mul]
  have e2 : Complex.cosh (π * (b : ℂ)) = ((Real.cosh (π * b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_cosh]
  rw [e1, e2, csqrt_ofReal (by linarith)]
  push_cast; rfl

/-- `sinh^2(pi b) = (A - xi^2)/(1 + xi^2)` for `xi = zeta_{b_t}(b)` real (`isl:H0`, first bullet). -/
theorem zetaB_sinh_sq {A b : ℝ} (h : Real.sinh (π * b) ^ 2 ≤ A) :
    Real.sinh (π * b) ^ 2 =
      (A - (√(A - Real.sinh (π * b) ^ 2) / Real.cosh (π * b)) ^ 2) /
        (1 + (√(A - Real.sinh (π * b) ^ 2) / Real.cosh (π * b)) ^ 2) := by
  have hc : 0 < Real.cosh (π * b) := Real.cosh_pos _
  have hc2 : Real.cosh (π * b) ^ 2 = 1 + Real.sinh (π * b) ^ 2 := by
    rw [Real.cosh_sq]; ring
  rw [div_pow, Real.sq_sqrt (by linarith), hc2]
  have hp : 0 < 1 + Real.sinh (π * b) ^ 2 := by positivity
  field_simp
  ring

lemma sinh_edgeU {A : ℝ} (hA : 0 ≤ A) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Real.sinh (π * edgeU A s) = s * √((1 + A) / (1 - s ^ 2)) := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  unfold edgeU
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
  unfold edgeU0
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
  have h2 : √2 ≠ 0 := by positivity
  have h3 : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  rw [Real.sqrt_div (by linarith : 0 ≤ 1 + A), Real.sqrt_div (by linarith : 0 ≤ 1 + A)]
  field_simp

lemma pi_mul_add_eq (x ε : ℝ) :
    (π : ℂ) * ((x : ℂ) + (ε : ℂ) * Complex.I) = ((π * x : ℝ) : ℂ) + ((π * ε : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

lemma sinh_pi_add_I (x ε : ℝ) :
    Complex.sinh (π * ((x : ℂ) + (ε : ℂ) * Complex.I)) =
      ((Real.sinh (π * x) * Real.cos (π * ε) : ℝ) : ℂ) +
        ((Real.cosh (π * x) * Real.sin (π * ε) : ℝ) : ℂ) * Complex.I := by
  rw [pi_mul_add_eq, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  push_cast; ring

lemma cosh_pi_add_I (x ε : ℝ) :
    Complex.cosh (π * ((x : ℂ) + (ε : ℂ) * Complex.I)) =
      ((Real.cosh (π * x) * Real.cos (π * ε) : ℝ) : ℂ) +
        ((Real.sinh (π * x) * Real.sin (π * ε) : ℝ) : ℂ) * Complex.I := by
  rw [pi_mul_add_eq, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  push_cast; ring

/-- Upper strip edge: `zeta_{b_t}(u(s) + i/2) = -i/s` (`isl:H0`, third bullet), for the real `u` with
`sinh(pi u) = s sqrt((1 + A)/(1 - s^2))`. -/
theorem zetaB_edge {A u s : ℝ} (hA : 0 ≤ A) (hs0 : 0 < s) (hs1 : s < 1)
    (hu : Real.sinh (π * u) = s * √((1 + A) / (1 - s ^ 2))) :
    zetaB A ((u : ℂ) + Complex.I / 2) = -Complex.I / (s : ℂ) := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  set R : ℝ := √((1 + A) / (1 - s ^ 2)) with hR
  have hR2 : R ^ 2 = (1 + A) / (1 - s ^ 2) := Real.sq_sqrt (by positivity)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hb : (u : ℂ) + Complex.I / 2 = (u : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hcos : Real.cos (π * (1 / 2)) = 0 := by rw [show π * (1 / 2) = π / 2 by ring]; exact Real.cos_pi_div_two
  have hsin : Real.sin (π * (1 / 2)) = 1 := by rw [show π * (1 / 2) = π / 2 by ring]; exact Real.sin_pi_div_two
  have hch : Real.cosh (π * u) ^ 2 = 1 + (s * R) ^ 2 := by rw [Real.cosh_sq, hu]; ring
  have hA : (A : ℝ) + Real.cosh (π * u) ^ 2 = R ^ 2 := by
    rw [hch, mul_pow, hR2]; field_simp; ring
  unfold zetaB
  rw [hb, sinh_pi_add_I, cosh_pi_add_I, hcos, hsin, hu]
  have e1 : (A : ℂ) - (((s * R * 0 : ℝ) : ℂ) + ((Real.cosh (π * u) * 1 : ℝ) : ℂ) * Complex.I) ^ 2 =
      ((R ^ 2 : ℝ) : ℂ) := by
    rw [← hA]; push_cast; ring_nf; simp [Complex.I_sq]
  rw [e1, csqrt_ofReal (by positivity), Real.sqrt_sq hRpos.le]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
  have : ((Real.cosh (π * u) * 0 : ℝ) : ℂ) + ((s * R * 1 : ℝ) : ℂ) * Complex.I = (s : ℂ) * R * Complex.I := by
    push_cast; ring
  rw [this]
  field_simp
  simp [Complex.I_sq]

lemma csqrt_of_im_neg {z : ℂ} (h : z.im < 0) : csqrt z = -Complex.I * csqrt (-z) := by
  have hw : 0 < (-z).im := by simp; linarith
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have hz' : -z ≠ 0 := neg_ne_zero.mpr hz
  have hlog : Complex.log z = Complex.log (-z) - π * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re, norm_neg]
    · have := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw
      rw [neg_neg] at this
      simp [Complex.log_im, this]
  unfold csqrt
  rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hz', hlog]
  have : (Complex.log (-z) - π * Complex.I) * (1 / 2 : ℂ) =
      Complex.log (-z) * (1 / 2 : ℂ) + (-(π / 2 : ℂ) * Complex.I) := by ring
  rw [this, Complex.exp_add, mul_comm (Complex.exp _), neg_mul, Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I]
  simp

lemma sinh_slitX {A : ℝ} {v : ℝ} :
    Real.sinh (π * slitX A v) = √((A + v ^ 2) / (1 - v ^ 2)) := by
  unfold slitX
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]

/-- Upper slit edge: `zeta_{b_t}(x(v) + i eps) -> -i v` as `eps -> 0+` (`isl:H0`, second bullet). -/
theorem zetaB_slit_tendsto {A : ℝ} (hA : 0 < A) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    Tendsto (fun ε : ℝ => zetaB A ((slitX A v : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (-Complex.I * (v : ℂ))) := by
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  set x : ℝ := slitX A v with hx
  set S : ℝ := Real.sinh (π * x) with hS
  have hSv : S = √((A + v ^ 2) / (1 - v ^ 2)) := sinh_slitX
  have hS2 : S ^ 2 = (A + v ^ 2) / (1 - v ^ 2) := by rw [hSv]; exact Real.sq_sqrt (by positivity)
  have hSpos : 0 < S := by rw [hSv]; exact Real.sqrt_pos.mpr (by positivity)
  have hC2 : Real.cosh (π * x) ^ 2 = (1 + A) / (1 - v ^ 2) := by
    rw [Real.cosh_sq, ← hS, hS2]; field_simp; ring
  set r : ℝ := S ^ 2 - A with hr
  have hrpos : 0 < r := by
    rw [hr, hS2, sub_pos, lt_div_iff₀ h1]; nlinarith
  have hr2 : r = v ^ 2 * Real.cosh (π * x) ^ 2 := by
    rw [hr, hS2, hC2]; field_simp; ring
  -- the numerator and denominator as continuous functions of `eps`
  set φ : ℝ → ℂ := fun ε => (x : ℂ) + (ε : ℂ) * Complex.I with hφ
  have hφc : Continuous φ := by fun_prop
  have hφ0 : φ 0 = (x : ℂ) := by simp [hφ]
  set N : ℝ → ℂ := fun ε => -((A : ℂ) - Complex.sinh (π * φ ε) ^ 2) with hN
  set D : ℝ → ℂ := fun ε => Complex.cosh (π * φ ε) with hD
  have hNc : Continuous N := by
    simp only [hN]; fun_prop
  have hDc : Continuous D := by
    simp only [hD]; fun_prop
  have hN0 : N 0 = (r : ℂ) := by
    simp only [hN, hφ0]
    rw [show Complex.sinh (π * (x : ℂ)) = (S : ℂ) by rw [hS, ← Complex.ofReal_mul, Complex.ofReal_sinh]]
    rw [hr]; push_cast; ring
  have hD0 : D 0 = ((Real.cosh (π * x) : ℝ) : ℂ) := by
    simp only [hD, hφ0]; rw [← Complex.ofReal_mul, Complex.ofReal_cosh]
  have hslit : (r : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hrpos)
  have hsq : Tendsto (fun ε : ℝ => csqrt (N ε)) (𝓝 0) (𝓝 (csqrt (r : ℂ))) := by
    have hcont : ContinuousAt (fun z : ℂ => csqrt z) (r : ℂ) :=
      continuousAt_cpow_const hslit
    have h2 : Tendsto N (𝓝 0) (𝓝 (r : ℂ)) := by rw [← hN0]; exact hNc.tendsto 0
    exact hcont.tendsto.comp h2
  have hlim : Tendsto (fun ε : ℝ => (-Complex.I * csqrt (N ε)) / D ε) (𝓝 0)
      (𝓝 ((-Complex.I * csqrt (r : ℂ)) / ((Real.cosh (π * x) : ℝ) : ℂ))) := by
    have hD0' : D 0 ≠ 0 := by
      rw [hD0]; exact_mod_cast (Real.cosh_pos _).ne'
    have := (hsq.const_mul (-Complex.I)).div (hDc.tendsto 0) hD0'
    rw [hD0] at this
    exact this
  have hval : (-Complex.I * csqrt (r : ℂ)) / ((Real.cosh (π * x) : ℝ) : ℂ) = -Complex.I * (v : ℂ) := by
    rw [csqrt_ofReal hrpos.le, hr2, Real.sqrt_mul (by positivity), Real.sqrt_sq hv0.le,
      Real.sqrt_sq (Real.cosh_pos _).le]
    have : ((Real.cosh (π * x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
    rw [Complex.ofReal_mul]
    field_simp
  rw [hval] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  -- for small `eps > 0` the numerator argument has negative imaginary part
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 / 2 := by
    exact Filter.eventually_of_mem (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)) fun ε hε => hε
  filter_upwards [hev] with ε hε
  obtain ⟨he0, he1⟩ := hε
  have hcos : 0 < Real.cos (π * ε) := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin (π * ε) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity); nlinarith [Real.pi_pos]
  have hq : ((A : ℂ) - Complex.sinh (π * φ ε) ^ 2).im < 0 := by
    simp only [hφ]
    rw [sinh_pi_add_I]
    simp only [Complex.sub_im, Complex.ofReal_im, pow_two, Complex.mul_im, Complex.add_im, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    have := Real.cosh_pos (π * x)
    nlinarith [mul_pos (mul_pos hSpos hcos) (mul_pos this hsin)]
  show -Complex.I * csqrt (N ε) / D ε = zetaB A (φ ε)
  unfold zetaB
  rw [csqrt_of_im_neg hq]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_real

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_edge

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_slit_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_slit_tendsto

end FormalResearch.ModularBootstrap.Spin.SpinZ
