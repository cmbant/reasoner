module

public import FormalResearch.ModularBootstrap.Spin.SpinZChartBij
public import FormalResearch.ModularBootstrap.Spin.SpinZEqH2

/-!
# SPIN-Z: the coordinate `zeta_{b_t}` on the whole slit strip `Omega_{b_t}` (`isl:H0`)

`slitStrip bt = {|Im b| < 1/2} \ ((-inf,-b_t] union [b_t,inf))`, `A = sinh^2(pi b_t)`.  Facts used by
the descent of an even function to the right half-plane (`SpinZChartCover`):

* `zetaB_neg` (evenness), `zetaB_conj` (real symmetry), `zetaB_re_pos` (`Re zeta_{b_t} > 0` on `Omega`);
* `A - sinh^2(pi b)` lies in the slit plane and `cosh(pi b) != 0` on `Omega`;
* `zetaB_real_axis`, `zetaB_imag_axis`: `zeta` on the real segment and on the imaginary axis (`isl:H0`, bullets 1 and 4).
-/

@[expose] public section

open Real Complex Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- `Omega_{b_t} = {|Im b| < 1/2} \ ((-inf,-b_t] union [b_t,inf))`. -/
def slitStrip (bt : ℝ) : Set ℂ := {b | |b.im| < 1 / 2 ∧ ¬ (b.im = 0 ∧ bt ≤ |b.re|)}

lemma slitStrip_neg {bt : ℝ} {b : ℂ} (hb : b ∈ slitStrip bt) : -b ∈ slitStrip bt := by
  obtain ⟨h1, h2⟩ := hb
  refine ⟨by simpa using h1, ?_⟩
  simpa using h2

lemma slitStrip_conj {bt : ℝ} {b : ℂ} (hb : b ∈ slitStrip bt) : starRingEnd ℂ b ∈ slitStrip bt := by
  obtain ⟨h1, h2⟩ := hb
  refine ⟨by simpa using h1, ?_⟩
  simpa using h2

lemma isOpen_slitStrip (bt : ℝ) : IsOpen (slitStrip bt) := by
  have h1 : IsOpen {b : ℂ | |b.im| < 1 / 2} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have h2 : IsClosed {b : ℂ | b.im = 0 ∧ bt ≤ |b.re|} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_re))
  have : slitStrip bt = {b : ℂ | |b.im| < 1 / 2} ∩ {b : ℂ | b.im = 0 ∧ bt ≤ |b.re|}ᶜ := by
    ext b; simp [slitStrip]
  rw [this]; exact h1.inter h2.isOpen_compl

lemma zeroMem_slitStrip {bt : ℝ} (hbt : 0 < bt) : (0 : ℂ) ∈ slitStrip bt := by
  refine ⟨by simp, ?_⟩
  simp; linarith

lemma sinh_re_im (b : ℂ) :
    (Complex.sinh (π * b)).re = Real.sinh (π * b.re) * Real.cos (π * b.im) ∧
    (Complex.sinh (π * b)).im = Real.cosh (π * b.re) * Real.sin (π * b.im) ∧
    (Complex.cosh (π * b)).re = Real.cosh (π * b.re) * Real.cos (π * b.im) ∧
    (Complex.cosh (π * b)).im = Real.sinh (π * b.re) * Real.sin (π * b.im) := by
  have hb : b = (b.re : ℂ) + (b.im : ℂ) * Complex.I := (Complex.re_add_im b).symm
  generalize b.re = x at hb ⊢
  generalize b.im = y at hb ⊢
  subst hb
  rw [sinh_pi_add_I, cosh_pi_add_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.mul_im,
    Complex.I_im, Complex.add_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, zero_add, add_zero,
    and_self]

lemma cos_pi_pos_of_abs {y : ℝ} (hy : |y| < 1 / 2) : 0 < Real.cos (π * y) := by
  have := abs_lt.mp hy
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

lemma cosh_re_pos {b : ℂ} (hb : |b.im| < 1 / 2) : 0 < (Complex.cosh (π * b)).re := by
  rw [(sinh_re_im b).2.2.1]
  exact mul_pos (Real.cosh_pos _) (cos_pi_pos_of_abs hb)

lemma cosh_ne_zero {b : ℂ} (hb : |b.im| < 1 / 2) : Complex.cosh (π * b) ≠ 0 := by
  intro e; have := cosh_re_pos hb; rw [e] at this; simp at this

/-- On `Omega_{b_t}`, `A - sinh^2(pi b)` lies in the slit plane. -/
lemma sub_sinh_sq_mem_slitPlane {bt : ℝ} (hbt : 0 < bt) {b : ℂ} (hb : b ∈ slitStrip bt) :
    ((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * b) ^ 2 ∈ Complex.slitPlane := by
  obtain ⟨hb1, hb2⟩ := hb
  have hA : 0 < aOfBt bt := by
    unfold aOfBt; have := Real.sinh_pos_iff.mpr (by positivity : 0 < π * bt); positivity
  obtain ⟨e1, e2, -, -⟩ := sinh_re_im b
  refine Complex.mem_slitPlane_iff.mpr ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨hre, him⟩ := hcon
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sq_re, sq_im] at hre him
  set wr := (Complex.sinh (π * b)).re
  set wi := (Complex.sinh (π * b)).im
  have hprod : wr * wi = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h0 | h0
  · nlinarith [sq_nonneg wi]
  · -- wi = 0
    rw [e2] at h0
    have hsin : Real.sin (π * b.im) = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (Real.cosh_pos _).ne'
      · exact h
    have hy : b.im = 0 := by
      have := abs_lt.mp hb1
      have h3 : π * b.im = 0 := by
        apply (Real.sin_eq_zero_iff_of_lt_of_lt ?_ ?_).mp hsin
        · nlinarith [Real.pi_pos]
        · nlinarith [Real.pi_pos]
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h Real.pi_ne_zero
      · exact h
    apply hb2
    refine ⟨hy, ?_⟩
    by_contra hlt
    have hlt' := not_le.mp hlt
    -- |x| < bt, so sinh^2 < A
    have hx : Real.sinh (π * b.re) ^ 2 < aOfBt bt := by
      unfold aOfBt
      have hab : |π * b.re| < π * bt := by
        rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_lt_mul_of_pos_left hlt' Real.pi_pos
      have hc : Real.cosh (π * b.re) < Real.cosh (π * bt) := by
        rw [Real.cosh_lt_cosh, abs_of_pos (by positivity : 0 < π * bt)]; exact hab
      have h1 := Real.cosh_pos (π * b.re)
      have e1 := Real.cosh_sq (π * b.re)
      have e2 := Real.cosh_sq (π * bt)
      nlinarith
    rw [e1, hy] at hre
    simp [Real.cos_zero] at hre
    nlinarith [hx]


lemma zetaB_neg (A : ℝ) (b : ℂ) : zetaB A (-b) = zetaB A b := by
  unfold zetaB
  rw [mul_neg, Complex.sinh_neg, Complex.cosh_neg, neg_sq]

lemma zetaB_conj {A : ℝ} {b : ℂ} (h : (A : ℂ) - Complex.sinh (π * b) ^ 2 ∈ Complex.slitPlane) :
    zetaB A (starRingEnd ℂ b) = starRingEnd ℂ (zetaB A b) := by
  have hπ : (π : ℂ) * starRingEnd ℂ b = starRingEnd ℂ ((π : ℂ) * b) := by
    rw [map_mul, Complex.conj_ofReal]
  unfold zetaB
  rw [hπ, Complex.sinh_conj, Complex.cosh_conj, map_div₀, ← csqrt_conj h]
  congr 2
  simp [map_sub, map_pow]

/-- Real segment: `zeta_{b_t}(x)` for `|x| < b_t` is the positive number `sqrt(A - sinh^2)/cosh`. -/
theorem zetaB_real_axis_pos {bt : ℝ} {x : ℝ} (hx : Real.sinh (π * x) ^ 2 < aOfBt bt) :
    0 < (zetaB (aOfBt bt) (x : ℂ)).re := by
  rw [zetaB_real hx.le]
  simp only [Complex.ofReal_re]
  exact div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.cosh_pos _)

/-- Imaginary axis (`isl:H0`, bullet 4): `zeta(i y) = sqrt(A + sin^2(pi y))/cos(pi y)`. -/
theorem zetaB_imag_axis {A y : ℝ} (hA : 0 ≤ A) :
    zetaB A ((y : ℂ) * Complex.I) =
      (((√(A + Real.sin (π * y) ^ 2) / Real.cos (π * y) : ℝ)) : ℂ) := by
  have hm : (π : ℂ) * ((y : ℂ) * Complex.I) = ((π * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  unfold zetaB
  rw [hm, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  have e1 : (A : ℂ) - (((Real.sin (π * y) : ℝ) : ℂ) * Complex.I) ^ 2 =
      ((A + Real.sin (π * y) ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [mul_pow, Complex.I_sq]; ring
  rw [e1, csqrt_ofReal (by positivity)]
  push_cast; rfl

lemma zetaB_imag_axis_pos {A y : ℝ} (hA : 0 < A) (hy : |y| < 1 / 2) :
    0 < (zetaB A ((y : ℂ) * Complex.I)).re := by
  rw [zetaB_imag_axis hA.le]
  simp only [Complex.ofReal_re]
  have hcos := cos_pi_pos_of_abs hy
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) hcos


lemma aOfBt_pos {bt : ℝ} (hbt : 0 < bt) : 0 < aOfBt bt := by
  unfold aOfBt
  have := Real.sinh_pos_iff.mpr (by positivity : 0 < π * bt)
  positivity

lemma slitStrip_abs_re_lt {bt : ℝ} {b : ℂ} (hb : b ∈ slitStrip bt) (hi : b.im = 0) : |b.re| < bt := by
  by_contra h
  exact hb.2 ⟨hi, not_lt.mp h⟩

lemma sinh_sq_lt_of_abs_lt {bt x : ℝ} (hbt : 0 < bt) (hx : |x| < bt) :
    Real.sinh (π * x) ^ 2 < aOfBt bt := by
  unfold aOfBt
  have hab : |π * x| < π * bt := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_lt_mul_of_pos_left hx Real.pi_pos
  have hc : Real.cosh (π * x) < Real.cosh (π * bt) := by
    rw [Real.cosh_lt_cosh, abs_of_pos (by positivity : 0 < π * bt)]; exact hab
  have h1 := Real.cosh_pos (π * x)
  have e1 := Real.cosh_sq (π * x)
  have e2 := Real.cosh_sq (π * bt)
  nlinarith

/-- Quadrant-reduced half of `zetaB_re_pos`. -/
lemma zetaB_re_pos_aux {bt : ℝ} (hbt : 0 < bt) {b : ℂ} (hb : b ∈ slitStrip bt) (h0 : 0 ≤ b.re)
    (h1 : 0 ≤ b.im) : 0 < (zetaB (aOfBt bt) b).re := by
  have hA := aOfBt_pos hbt
  by_cases hi : b.im = 0
  · have hb' : b = ((b.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hi]
    rw [hb']
    exact zetaB_real_axis_pos (sinh_sq_lt_of_abs_lt hbt (slitStrip_abs_re_lt hb hi))
  · have hip : 0 < b.im := lt_of_le_of_ne h1 (Ne.symm hi)
    by_cases hr : b.re = 0
    · have hb' : b = ((b.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hr]
      rw [hb']
      exact zetaB_imag_axis_pos hA (by rw [abs_of_pos hip]; have := hb.1; rwa [abs_of_pos hip] at this)
    · have hrp : 0 < b.re := lt_of_le_of_ne h0 (Ne.symm hr)
      have hq : b ∈ quarterStrip := ⟨hrp, hip, by have := hb.1; rwa [abs_of_pos hip] at this⟩
      exact (zetaB_mem_fourthQuadrant hA hq).1

/-- `Re zeta_{b_t} > 0` on `Omega_{b_t}` (`isl:H0`: `zeta` maps `Omega` into the right half-plane). -/
theorem zetaB_re_pos {bt : ℝ} (hbt : 0 < bt) {b : ℂ} (hb : b ∈ slitStrip bt) :
    0 < (zetaB (aOfBt bt) b).re := by
  have hsl : ∀ b' ∈ slitStrip bt, ((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * b') ^ 2 ∈ Complex.slitPlane :=
    fun b' hb' => sub_sinh_sq_mem_slitPlane hbt hb'
  have hconj : ∀ b' ∈ slitStrip bt, (zetaB (aOfBt bt) (starRingEnd ℂ b')).re = (zetaB (aOfBt bt) b').re := by
    intro b' hb'
    rw [zetaB_conj (hsl b' hb')]; simp
  by_cases hre : b.re < 0
  · by_cases him : b.im < 0
    · have hb2 := slitStrip_neg hb
      have := zetaB_re_pos_aux hbt hb2 (by simp; linarith) (by simp; linarith)
      rwa [zetaB_neg] at this
    · have hb2 := slitStrip_neg (slitStrip_conj hb)
      have := zetaB_re_pos_aux hbt hb2 (by simp; linarith) (by simp; linarith)
      rw [zetaB_neg, hconj b hb] at this
      exact this
  · by_cases him : b.im < 0
    · have hb2 := slitStrip_conj hb
      have := zetaB_re_pos_aux hbt hb2 (by simp; linarith) (by simp; linarith)
      rwa [hconj b hb] at this
    · exact zetaB_re_pos_aux hbt hb (by linarith) (by linarith)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_re_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_re_pos

end FormalResearch.ModularBootstrap.Spin.SpinZ
