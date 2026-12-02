module

public import FormalResearch.ModularBootstrap.Spin.SpinZCsqrt

/-!
# SPIN-Z: `zeta_{b_t}` maps the quarter strip bijectively onto the fourth quadrant (`isl:H0`)

Paper II, `spinning_integer_multipliers.tex`, `isl:H0`: for `A = sinh^2(pi b_t) > 0` the coordinate
`zeta_{b_t}(b) = sqrt(A - sinh^2(pi b))/cosh(pi b)` maps the quarter strip
`Omega^+ = {Re b > 0, 0 < Im b < 1/2}` conformally onto the fourth quadrant
`Q = {Re zeta > 0, Im zeta < 0}`, with inverse
`pi b = log((sqrt(1 + A) + sqrt(A - zeta^2))/sqrt(1 + zeta^2))` (principal roots).

* `zetaB_mem_fourthQuadrant`: `zeta(Omega^+) subseteq Q`;
* `psiB` the inverse, `psiB_mem_quarterStrip`, `zetaB_psiB`, `psiB_zetaB`;
* `zetaB_bijOn`: `Set.BijOn (zetaB A) quarterStrip fourthQuadrant`;
* `psiB_differentiableOn`, `zetaB_differentiableOn`, `zetaB_deriv_ne_zero` (conformality).
-/

@[expose] public section

open Real Complex Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- The quarter strip `Omega^+ = {Re b > 0, 0 < Im b < 1/2}`. -/
def quarterStrip : Set ℂ := {b | 0 < b.re ∧ 0 < b.im ∧ b.im < 1 / 2}

/-- The fourth quadrant `Q = {Re zeta > 0, Im zeta < 0}`. -/
def fourthQuadrant : Set ℂ := {ζ | 0 < ζ.re ∧ ζ.im < 0}

lemma sinh_cosh_quadrant {b : ℂ} (hb : b ∈ quarterStrip) :
    0 < (Complex.sinh (π * b)).re ∧ 0 < (Complex.sinh (π * b)).im ∧
      0 < (Complex.cosh (π * b)).re ∧ 0 < (Complex.cosh (π * b)).im := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, b = (x : ℂ) + (y : ℂ) * Complex.I :=
    ⟨b.re, b.im, (Complex.re_add_im b).symm⟩
  obtain ⟨h0, h1, h2⟩ := hb
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.mul_im,
    Complex.I_im, Complex.add_im, Complex.ofReal_im] at h0 h1 h2
  simp only [mul_zero, mul_one, sub_zero, zero_add, add_zero] at h0 h1 h2
  rw [sinh_pi_add_I, cosh_pi_add_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.mul_im,
    Complex.I_im, Complex.add_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
  have hcos : 0 < Real.cos (π * y) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsin : 0 < Real.sin (π * y) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsx : 0 < Real.sinh (π * x) := Real.sinh_pos_iff.mpr (by positivity)
  have hcx : 0 < Real.cosh (π * x) := Real.cosh_pos _
  exact ⟨mul_pos hsx hcos, mul_pos hcx hsin, mul_pos hcx hcos, mul_pos hsx hsin⟩

/-- Imaginary part of the Moebius map `s |-> (A - s)/(1 + s)`. -/
lemma mobius_im (A : ℝ) {s : ℂ} (h : 1 + s ≠ 0) :
    (((A : ℂ) - s) / (1 + s)).im = -(1 + A) * s.im / Complex.normSq (1 + s) := by
  have hn : Complex.normSq (1 + s) ≠ 0 := (Complex.normSq_pos.mpr h).ne'
  rw [Complex.div_im]
  simp only [Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im]
  field_simp
  ring

lemma one_add_ne_zero_of_im_ne {s : ℂ} (h : s.im ≠ 0) : 1 + s ≠ 0 := by
  intro e
  apply h
  have := congrArg Complex.im e
  simpa using this

/-- `Im (zeta^2) = 2 Re zeta Im zeta`. -/
lemma sq_im (z : ℂ) : (z ^ 2).im = 2 * z.re * z.im := by
  simp [pow_two, Complex.mul_im]; ring

lemma sq_re (z : ℂ) : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
  simp [pow_two, Complex.mul_re]

lemma cosh_sq_eq (z : ℂ) : Complex.cosh z ^ 2 = 1 + Complex.sinh z ^ 2 := by
  have := Complex.cosh_sq z
  rw [this]; ring

/-- `zeta_{b_t}` maps the quarter strip into the fourth quadrant. -/
theorem zetaB_mem_fourthQuadrant {A : ℝ} (hA : 0 < A) {b : ℂ} (hb : b ∈ quarterStrip) :
    zetaB A b ∈ fourthQuadrant := by
  obtain ⟨hwr, hwi, hcr, hci⟩ := sinh_cosh_quadrant hb
  set w := Complex.sinh (π * b) with hw
  set c := Complex.cosh (π * b) with hc
  have hsim : (w ^ 2).im = 2 * w.re * w.im := sq_im w
  have hz : (((A : ℂ) - w ^ 2)).im < 0 := by
    simp only [Complex.sub_im, Complex.ofReal_im]
    rw [hsim]; nlinarith [mul_pos hwr hwi]
  obtain ⟨hpr, hpi⟩ := csqrt_quadrant_of_im_neg hz
  set p := csqrt ((A : ℂ) - w ^ 2) with hp
  have hcn : 0 < Complex.normSq c := Complex.normSq_pos.mpr (by
    intro e; rw [e] at hcr; simp at hcr)
  have himζ : (p / c).im < 0 := by
    rw [Complex.div_im]
    have h1 : p.im * c.re / Complex.normSq c < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hpi hcr) hcn
    have h2 : 0 < p.re * c.im / Complex.normSq c := div_pos (mul_pos hpr hci) hcn
    linarith
  show 0 < (p / c).re ∧ (p / c).im < 0
  refine ⟨?_, himζ⟩
  have hsq : (p / c) ^ 2 = ((A : ℂ) - w ^ 2) / (1 + w ^ 2) := by
    rw [div_pow, hp, csqrt_sq, hc, cosh_sq_eq]
  have h1s : 1 + w ^ 2 ≠ 0 := one_add_ne_zero_of_im_ne (by rw [hsim]; nlinarith [mul_pos hwr hwi])
  have hneg : ((p / c) ^ 2).im < 0 := by
    rw [hsq, mobius_im A h1s]
    refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.mpr h1s)
    rw [hsim]
    have : 0 < 2 * w.re * w.im := by positivity
    nlinarith
  rw [sq_im] at hneg
  by_contra hre
  have hre' := not_lt.mp hre
  nlinarith

/-- Core of the construction: a first-quadrant pair `(w, c)` with `c^2 - w^2 = 1` is
`(sinh pi b, cosh pi b)` for a unique `b` in the quarter strip, namely `b = log(w + c)/pi`. -/
lemma exists_b_of_quadrant {w c : ℂ} (hwr : 0 < w.re) (hwi : 0 < w.im) (hcr : 0 < c.re)
    (hci : 0 < c.im) (h : c ^ 2 - w ^ 2 = 1) :
    Complex.log (w + c) / π ∈ quarterStrip ∧ Complex.sinh (π * (Complex.log (w + c) / π)) = w ∧
      Complex.cosh (π * (Complex.log (w + c) / π)) = c := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hef : (w + c) ≠ 0 := by
    intro e; have := congrArg Complex.re e; simp at this; linarith
  have hinv : (w + c) * (c - w) = 1 := by linear_combination h
  have hmul : π * (Complex.log (w + c) / π) = Complex.log (w + c) := by field_simp
  have hexp : Complex.exp (Complex.log (w + c)) = w + c := Complex.exp_log hef
  have hexp' : Complex.exp (-Complex.log (w + c)) = c - w := by
    rw [Complex.exp_neg, hexp]
    exact (inv_eq_of_mul_eq_one_right hinv)
  refine ⟨?_, ?_, ?_⟩
  · -- arg and modulus
    have hre : 0 < (w + c).re := by simp; linarith
    have him : 0 < (w + c).im := by simp; linarith
    have harg0 : 0 < Complex.arg (w + c) := by
      rcases (Complex.arg_nonneg_iff.mpr him.le).lt_or_eq with h' | h'
      · exact h'
      · exfalso; have := (Complex.arg_eq_zero_iff.mp h'.symm).2; linarith
    have harg1 : Complex.arg (w + c) < π / 2 := by
      have := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
      exact (abs_lt.mp this).2
    -- modulus > 1
    have hnorm : 1 < ‖w + c‖ := by
      have hX : Complex.normSq (w + c) - Complex.normSq (c - w) = 4 * (w.re * c.re + w.im * c.im) := by
        simp [Complex.normSq_apply]; ring
      have hpos : 0 < w.re * c.re + w.im * c.im := by positivity
      have hXY : Complex.normSq (w + c) * Complex.normSq (c - w) = 1 := by
        rw [← map_mul, hinv]; simp
      have hY : 0 < Complex.normSq (c - w) := by
        refine Complex.normSq_pos.mpr ?_
        intro e; rw [e] at hinv; simp at hinv
      have hXgt : 1 < Complex.normSq (w + c) := by
        by_contra hle; have hle := not_lt.mp hle
        nlinarith
      rw [Complex.normSq_eq_norm_sq] at hXgt
      nlinarith [norm_nonneg (w + c)]
    simp only [quarterStrip, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.div_ofReal_re, Complex.log_re]
      exact div_pos (Real.log_pos hnorm) Real.pi_pos
    · rw [Complex.div_ofReal_im, Complex.log_im]
      exact div_pos harg0 Real.pi_pos
    · rw [Complex.div_ofReal_im, Complex.log_im, div_lt_iff₀ Real.pi_pos]
      linarith
  · rw [hmul, Complex.sinh, hexp, hexp']; ring
  · rw [hmul, Complex.cosh, hexp, hexp']; ring

/-- If `A - sinh^2 = (zeta cosh)^2` and `Re (zeta cosh) > 0` then `zeta_{b_t}(b) = zeta`. -/
lemma zetaB_eq_of_sq {A : ℝ} {b ζ : ℂ} (hc0 : Complex.cosh (π * b) ≠ 0)
    (h : (A : ℂ) - Complex.sinh (π * b) ^ 2 = (ζ * Complex.cosh (π * b)) ^ 2)
    (hre : 0 < (ζ * Complex.cosh (π * b)).re) : zetaB A b = ζ := by
  unfold zetaB
  rw [h, csqrt_sq_of_re_pos hre]
  field_simp


/-! ### The inverse chart -/

/-- `sqrt(A - zeta^2)` (principal). -/
noncomputable def psiN (A : ℝ) (ζ : ℂ) : ℂ := csqrt ((A : ℂ) - ζ ^ 2)

/-- `sqrt(1 + zeta^2)` (principal). -/
noncomputable def psiD (ζ : ℂ) : ℂ := csqrt (1 + ζ ^ 2)

/-- `sqrt(1 + A)` as a complex number. -/
noncomputable def psiK (A : ℝ) : ℂ := ((√(1 + A) : ℝ) : ℂ)

/-- The inverse of `zeta_{b_t}` on the fourth quadrant (`isl:H0`):
`psi(zeta) = (1/pi) log((sqrt(1 + A) + sqrt(A - zeta^2))/sqrt(1 + zeta^2))`, principal roots. -/
noncomputable def psiB (A : ℝ) (ζ : ℂ) : ℂ :=
  Complex.log ((psiK A + psiN A ζ) / psiD ζ) / π

lemma psiK_sq {A : ℝ} (hA : 0 < A) : psiK A ^ 2 = 1 + A := by
  unfold psiK
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring

lemma psiK_re {A : ℝ} (hA : 0 < A) : 0 < (psiK A).re := by
  unfold psiK
  simp only [Complex.ofReal_re]
  exact Real.sqrt_pos.mpr (by linarith)

lemma psiK_im (A : ℝ) : (psiK A).im = 0 := by simp [psiK]

/-- Quadrant data of the inverse chart on `Q`. -/
lemma psi_data {A : ℝ} (hA : 0 < A) {ζ : ℂ} (hζ : ζ ∈ fourthQuadrant) :
    let w := psiN A ζ / psiD ζ
    let c := psiK A / psiD ζ
    0 < w.re ∧ 0 < w.im ∧ 0 < c.re ∧ 0 < c.im ∧ c ^ 2 - w ^ 2 = 1 ∧
      psiN A ζ ^ 2 = (A : ℂ) - ζ ^ 2 ∧ psiD ζ ^ 2 = 1 + ζ ^ 2 ∧ psiD ζ ≠ 0 := by
  intro w c
  obtain ⟨hr, hi⟩ := hζ
  have hζ2 : (ζ ^ 2).im < 0 := by rw [sq_im]; nlinarith
  have hN : 0 < ((A : ℂ) - ζ ^ 2).im := by simp; linarith
  have hD : (1 + ζ ^ 2).im < 0 := by simp; linarith
  obtain ⟨hNr, hNi⟩ := csqrt_quadrant_of_im_pos hN
  obtain ⟨hDr, hDi⟩ := csqrt_quadrant_of_im_neg hD
  have hN2 : psiN A ζ ^ 2 = (A : ℂ) - ζ ^ 2 := csqrt_sq _
  have hD2 : psiD ζ ^ 2 = 1 + ζ ^ 2 := csqrt_sq _
  have hD0 : psiD ζ ≠ 0 := by
    intro e; have : (psiD ζ).re = 0 := by rw [e]; simp
    unfold psiD at this; linarith
  have hDn : 0 < Complex.normSq (psiD ζ) := Complex.normSq_pos.mpr hD0
  have h1ζ : 1 + ζ ^ 2 ≠ 0 := one_add_ne_zero_of_im_ne hζ2.ne
  have hwi : 0 < w.im := by
    show 0 < (psiN A ζ / psiD ζ).im
    rw [Complex.div_im]
    have h1 : 0 < (psiN A ζ).im * (psiD ζ).re / Complex.normSq (psiD ζ) := div_pos (mul_pos hNi hDr) hDn
    have h2 : (psiN A ζ).re * (psiD ζ).im / Complex.normSq (psiD ζ) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hNr hDi) hDn
    linarith
  have hw2 : w ^ 2 = ((A : ℂ) - ζ ^ 2) / (1 + ζ ^ 2) := by
    show (psiN A ζ / psiD ζ) ^ 2 = _
    rw [div_pow, hN2, hD2]
  have hw2i : 0 < (w ^ 2).im := by
    rw [hw2, mobius_im A h1ζ]
    refine div_pos ?_ (Complex.normSq_pos.mpr h1ζ)
    nlinarith
  have hwr : 0 < w.re := by
    rw [sq_im] at hw2i
    by_contra hh
    have hh' := not_lt.mp hh
    nlinarith
  have hcr : 0 < c.re := by
    show 0 < (psiK A / psiD ζ).re
    rw [Complex.div_re, psiK_im]
    have := psiK_re hA
    have h1 : 0 < (psiK A).re * (psiD ζ).re / Complex.normSq (psiD ζ) := div_pos (mul_pos this hDr) hDn
    simpa using h1
  have hci : 0 < c.im := by
    show 0 < (psiK A / psiD ζ).im
    rw [Complex.div_im, psiK_im]
    have := psiK_re hA
    have h1 : (psiK A).re * (psiD ζ).im / Complex.normSq (psiD ζ) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg this hDi) hDn
    simp only [zero_mul, zero_div, zero_sub]
    linarith
  have hcw : c ^ 2 - w ^ 2 = 1 := by
    show (psiK A / psiD ζ) ^ 2 - (psiN A ζ / psiD ζ) ^ 2 = 1
    rw [div_pow, div_pow, psiK_sq hA, hN2, hD2]
    field_simp
    ring
  exact ⟨hwr, hwi, hcr, hci, hcw, hN2, hD2, hD0⟩

lemma psiB_spec {A : ℝ} (hA : 0 < A) {ζ : ℂ} (hζ : ζ ∈ fourthQuadrant) :
    psiB A ζ ∈ quarterStrip ∧ Complex.sinh (π * psiB A ζ) = psiN A ζ / psiD ζ ∧
      Complex.cosh (π * psiB A ζ) = psiK A / psiD ζ := by
  obtain ⟨hwr, hwi, hcr, hci, hcw, -, -, -⟩ := psi_data hA hζ
  have := exists_b_of_quadrant hwr hwi hcr hci hcw
  have hsum : psiN A ζ / psiD ζ + psiK A / psiD ζ = (psiK A + psiN A ζ) / psiD ζ := by ring
  unfold psiB
  rw [← hsum]
  exact this

theorem psiB_mem_quarterStrip {A : ℝ} (hA : 0 < A) {ζ : ℂ} (hζ : ζ ∈ fourthQuadrant) :
    psiB A ζ ∈ quarterStrip := (psiB_spec hA hζ).1

/-- `zeta_{b_t} o psi = id` on the fourth quadrant. -/
theorem zetaB_psiB {A : ℝ} (hA : 0 < A) {ζ : ℂ} (hζ : ζ ∈ fourthQuadrant) :
    zetaB A (psiB A ζ) = ζ := by
  obtain ⟨-, hs, hc⟩ := psiB_spec hA hζ
  obtain ⟨hwr, hwi, hcr, hci, hcw, hN2, hD2, hD0⟩ := psi_data hA hζ
  obtain ⟨hr, hi⟩ := hζ
  have hcne : psiK A / psiD ζ ≠ 0 := by
    intro e; rw [e] at hcr; simp at hcr
  refine zetaB_eq_of_sq (by rw [hc]; exact hcne) ?_ ?_
  · rw [hs, hc, div_pow, mul_pow, div_pow, hN2, hD2, psiK_sq hA]
    have h1 : 1 + ζ ^ 2 ≠ 0 := by rw [← hD2]; exact pow_ne_zero 2 hD0
    field_simp
    ring
  · rw [hc, Complex.mul_re]
    nlinarith

lemma zetaB_mul_cosh {A : ℝ} {b : ℂ} (hc0 : Complex.cosh (π * b) ≠ 0) :
    zetaB A b * Complex.cosh (π * b) = csqrt ((A : ℂ) - Complex.sinh (π * b) ^ 2) := by
  unfold zetaB; field_simp

lemma eq_of_sq_eq_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (hxy : x ^ 2 = y ^ 2) :
    x = y := by
  have : (x - y) * (x + y) = 0 := by linear_combination hxy
  rcases mul_eq_zero.mp this with h0 | h0
  · exact sub_eq_zero.mp h0
  · exfalso
    have := congrArg Complex.re h0
    simp at this; linarith

/-- `exp(pi b)` determines `b` in the strip `|Im b| < 1/2`. -/
lemma eq_of_exp_pi_eq {b b' : ℂ} (hb : |b.im| < 1 / 2) (hb' : |b'.im| < 1 / 2)
    (h : Complex.exp (π * b) = Complex.exp (π * b')) : b = b' := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb2 : b = b' + n * (2 * Complex.I) := by
    apply mul_left_cancel₀ hpi
    rw [mul_add, hn]; ring
  have him := congrArg Complex.im hb2
  simp at him
  have a1 := abs_lt.mp hb
  have a2 := abs_lt.mp hb'
  have hn1 : (n : ℝ) < 1 := by linarith
  have hn2 : (-1 : ℝ) < n := by linarith
  have hn0 : n = 0 := by
    have h3 : n < 1 := by exact_mod_cast hn1
    have h4 : -1 < n := by exact_mod_cast hn2
    omega
  rw [hb2, hn0]; simp

/-- `zeta_{b_t}` is injective on the quarter strip. -/
theorem zetaB_injOn {A : ℝ} (hA : 0 < A) : Set.InjOn (zetaB A) quarterStrip := by
  intro b₁ h₁ b₂ h₂ h
  obtain ⟨hw1r, hw1i, hc1r, hc1i⟩ := sinh_cosh_quadrant h₁
  obtain ⟨hw2r, hw2i, hc2r, hc2i⟩ := sinh_cosh_quadrant h₂
  have hζ := zetaB_mem_fourthQuadrant hA h₁
  set ζ := zetaB A b₁ with hζdef
  have hne : ∀ b : ℂ, 0 < (Complex.cosh (π * b)).re → Complex.cosh (π * b) ≠ 0 := by
    intro b hb e; rw [e] at hb; simp at hb
  have key : ∀ b : ℂ, b ∈ quarterStrip → zetaB A b = ζ →
      ζ ^ 2 * (1 + Complex.sinh (π * b) ^ 2) = (A : ℂ) - Complex.sinh (π * b) ^ 2 := by
    intro b hb hbζ
    have hcn := hne b (sinh_cosh_quadrant hb).2.2.1
    have := zetaB_mul_cosh (A := A) hcn
    rw [hbζ] at this
    have h2 := congrArg (· ^ 2) this
    simp only [mul_pow, csqrt_sq] at h2
    rw [← h2, cosh_sq_eq]
  have e1 := key b₁ h₁ rfl
  have e2 := key b₂ h₂ h.symm
  have h1ζ : 1 + ζ ^ 2 ≠ 0 := by
    apply one_add_ne_zero_of_im_ne
    rw [sq_im]; nlinarith [hζ.1, hζ.2]
  have hws : Complex.sinh (π * b₁) ^ 2 = Complex.sinh (π * b₂) ^ 2 := by
    have : (1 + ζ ^ 2) * (Complex.sinh (π * b₁) ^ 2 - Complex.sinh (π * b₂) ^ 2) = 0 := by
      linear_combination e1 - e2
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 h1ζ
    · exact sub_eq_zero.mp h0
  have hcs : Complex.cosh (π * b₁) ^ 2 = Complex.cosh (π * b₂) ^ 2 := by
    rw [cosh_sq_eq, cosh_sq_eq, hws]
  have hw := eq_of_sq_eq_of_re_pos hw1r hw2r hws
  have hc := eq_of_sq_eq_of_re_pos hc1r hc2r hcs
  have hexp : Complex.exp (π * b₁) = Complex.exp (π * b₂) := by
    rw [← Complex.cosh_add_sinh, ← Complex.cosh_add_sinh, hw, hc]
  obtain ⟨-, a1, a2⟩ := h₁
  obtain ⟨-, b1, b2⟩ := h₂
  exact (eq_of_exp_pi_eq (by rw [abs_of_pos a1]; exact a2) (by rw [abs_of_pos b1]; exact b2) hexp

/-- `psi o zeta_{b_t} = id` on the quarter strip. -/
theorem psiB_zetaB {A : ℝ} (hA : 0 < A) {b : ℂ} (hb : b ∈ quarterStrip) :
    psiB A (zetaB A b) = b := by
  have hζ := zetaB_mem_fourthQuadrant hA hb
  exact zetaB_injOn hA (psiB_mem_quarterStrip hA hζ) hb (zetaB_psiB hA hζ)

/-- **Bijectivity (`isl:H0`)**: `zeta_{b_t}` maps the quarter strip onto the fourth quadrant. -/
theorem zetaB_bijOn {A : ℝ} (hA : 0 < A) : Set.BijOn (zetaB A) quarterStrip fourthQuadrant :=
  ⟨fun _ hb => zetaB_mem_fourthQuadrant hA hb, zetaB_injOn hA,
    fun ζ hζ => ⟨psiB A ζ, psiB_mem_quarterStrip hA hζ, zetaB_psiB hA hζ⟩⟩


/-! ### Holomorphy and conformality -/

lemma isOpen_quarterStrip : IsOpen quarterStrip := by
  have h1 : IsOpen {b : ℂ | 0 < b.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {b : ℂ | 0 < b.im} := isOpen_lt continuous_const Complex.continuous_im
  have h3 : IsOpen {b : ℂ | b.im < 1 / 2} := isOpen_lt Complex.continuous_im continuous_const
  exact (h1.inter (h2.inter h3))

lemma isOpen_fourthQuadrant : IsOpen fourthQuadrant := by
  have h1 : IsOpen {b : ℂ | 0 < b.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {b : ℂ | b.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  exact h1.inter h2

lemma csqrt_differentiableAt {f : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℂ f x)
    (h : f x ∈ Complex.slitPlane) : DifferentiableAt ℂ (fun z => csqrt (f z)) x := by
  unfold csqrt
  exact hf.cpow_const h

theorem psiB_differentiableOn {A : ℝ} (hA : 0 < A) : DifferentiableOn ℂ (psiB A) fourthQuadrant := by
  intro ζ hζ
  apply DifferentiableAt.differentiableWithinAt
  obtain ⟨hr, hi⟩ := hζ
  have hζ' : ζ ∈ fourthQuadrant := ⟨hr, hi⟩
  have hζ2 : (ζ ^ 2).im < 0 := by rw [sq_im]; nlinarith
  have hN : (A : ℂ) - ζ ^ 2 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
  have hD : 1 + ζ ^ 2 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
  obtain ⟨hwr, hwi, hcr, hci, hcw, hN2, hD2, hD0⟩ := psi_data hA hζ'
  have hdN : DifferentiableAt ℂ (fun z => psiN A z) ζ :=
    csqrt_differentiableAt (by fun_prop) hN
  have hdD : DifferentiableAt ℂ (fun z => psiD z) ζ :=
    csqrt_differentiableAt (by fun_prop) hD
  have hq : DifferentiableAt ℂ (fun z => (psiK A + psiN A z) / psiD z) ζ :=
    (hdN.const_add _).div hdD hD0
  have hslit : (psiK A + psiN A ζ) / psiD ζ ∈ Complex.slitPlane := by
    have := psiB_spec hA hζ'
    have hsum : (psiK A + psiN A ζ) / psiD ζ = psiN A ζ / psiD ζ + psiK A / psiD ζ := by ring
    rw [hsum]
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    simp only [Complex.add_re]
    linarith
  unfold psiB
  exact (hq.clog hslit).div_const _

theorem zetaB_differentiableOn {A : ℝ} : DifferentiableOn ℂ (zetaB A) quarterStrip := by
  intro b hb
  apply DifferentiableAt.differentiableWithinAt
  obtain ⟨hwr, hwi, hcr, hci⟩ := sinh_cosh_quadrant hb
  have hcne : Complex.cosh (π * b) ≠ 0 := by intro e; rw [e] at hcr; simp at hcr
  have hz : (A : ℂ) - Complex.sinh (π * b) ^ 2 ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
    simp only [Complex.sub_im, Complex.ofReal_im]
    rw [sq_im]; nlinarith [mul_pos hwr hwi]
  unfold zetaB
  exact (csqrt_differentiableAt (f := fun b => (A : ℂ) - Complex.sinh (π * b) ^ 2) (by fun_prop) hz).div
    (by fun_prop) hcne

/-- `zeta_{b_t}` is conformal on the quarter strip: its derivative never vanishes. -/
theorem zetaB_deriv_ne_zero {A : ℝ} (hA : 0 < A) {b : ℂ} (hb : b ∈ quarterStrip) :
    deriv (zetaB A) b ≠ 0 := by
  have hζ := zetaB_mem_fourthQuadrant hA hb
  have h1 : HasDerivAt (zetaB A) (deriv (zetaB A) b) b :=
    ((zetaB_differentiableOn (A := A)).differentiableAt (isOpen_quarterStrip.mem_nhds hb)).hasDerivAt
  have h2 : HasDerivAt (psiB A) (deriv (psiB A) (zetaB A b)) (zetaB A b) :=
    ((psiB_differentiableOn hA).differentiableAt (isOpen_fourthQuadrant.mem_nhds hζ)).hasDerivAt
  have h3 := h2.comp b h1
  have h4 : (psiB A ∘ zetaB A) =ᶠ[𝓝 b] id := by
    filter_upwards [isOpen_quarterStrip.mem_nhds hb] with y hy
    exact psiB_zetaB hA hy
  have h5 : HasDerivAt id (1 : ℂ) b := hasDerivAt_id b
  have h6 := h3.congr_of_eventuallyEq h4.symm
  have := h5.unique h6
  intro e
  rw [e] at this
  simp at this

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_bijOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_deriv_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_deriv_ne_zero

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.psiB_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.psiB_differentiableOn

end FormalResearch.ModularBootstrap.Spin.SpinZ
