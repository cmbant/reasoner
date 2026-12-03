module

public import FormalResearch.ModularBootstrap.Spin.SpinZH8Holo
public import FormalResearch.ModularBootstrap.Spin.SpinS22Strip

/-!
# SPIN-Z: the real `eq:L2` shift identity for `h8F` (route 2.1d, `isl:F1`, `spinnotes:L0b`(2))

Paper II, `spinning_integer_poincare.tex`, Section `isl:F1` (equation `eq:L2`), and
`spinning_integer_liouville.tex`, Lemma L.0b(2) (`spinnotes:L0b`).

For `a > 0`, `Φ ∈ SpinTestClass a` (`\overline{\mathcal A}_{\rm spin}`), `N, M, j ∈ ℕ`, and real
`b ∈ ℝ`, the Fourier-integral form `h8F a Φ N M j (b : ℂ)` of `SpinZH8Holo` agrees with the
8-point finite difference
`[(1 - S_L^N)(1 - S_R^N)(1 - S_L^M S_R^M) Φ](2 a b² + j, 2 a b²)` (`h8Shift`), written in spectral
coordinates `(t_L, t_R)` through `spinEvalT`.

Route:
1. Rewrite `chiC c (A : ℂ) ((s² / 2 : ℝ) : ℂ)` at real `A` using real square roots via
   `chiC_eq_cos_of_sq` — yielding `Real.cos` for `A ≥ 0` (`chiC_ofReal_nonneg`) and `Real.cosh`
   for `A ≤ 0` (`chiC_ofReal_nonpos`).
2. For `a > 0` and `t_L, t_R ≥ 0`, `spinG_eq_cosine_integral` (`SpinS22Strip`) directly identifies
   `spinEvalT Φ (t_L, t_R)` with `-∫ Φ(p) C_1(t_L, p₁²/2) C_1(t_R, p₂²/2) dp`
   (`spinEvalT_eq_chiC_integral`), bypassing cosine Fourier transforms and pointwise Fourier
   inversion.
3. Expand the 8 terms of `h8F` at real `b` (where all 8 shifted coordinates `2 a b² + k` are
   nonnegative, so each term has bounded real cosines against `hΦ.int`), apply linearity of the
   integral and `spinEvalT_eq_chiC_integral` termwise to get `h8F_eq_shift_real`.
4. Combine with `spinZ_H8_strip`, `h8F_continuousOn_strip`, and `h8F_conj` (`SpinZH8Holo`) for the
   full closed-strip statement `spinZ_L0b_part2`, and record closed-strip uniqueness
   (`eqOn_h8F_closedStrip_of_real`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### Section 1: `chiC` at real arguments (`cos` for `A ≥ 0`, `cosh` for `A ≤ 0`) -/

/-- For real `A ≥ 0`, `C_c(A, s²/2) = cos((2π/c) √(2A) s)`. -/
lemma chiC_ofReal_nonneg (c : ℝ) {A : ℝ} (hA : 0 ≤ A) (s : ℝ) :
    chiC c (A : ℂ) ((s ^ 2 / 2 : ℝ) : ℂ) =
      ((Real.cos (2 * π / c * Real.sqrt (2 * A) * s) : ℝ) : ℂ) := by
  have hr : (((Real.sqrt (2 * A) * s / 2 : ℝ) : ℂ)) ^ 2 = (A : ℂ) * ((s ^ 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  rw [chiC_eq_cos_of_sq hr]
  have harg : ((4 * π / c : ℝ) : ℂ) * ((Real.sqrt (2 * A) * s / 2 : ℝ) : ℂ) =
      ((2 * π / c * Real.sqrt (2 * A) * s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    ring
  rw [harg, Complex.ofReal_cos]

/-- For real `A ≤ 0`, `C_c(A, s²/2) = cosh((2π/c) √(-2A) s)`. -/
lemma chiC_ofReal_nonpos (c : ℝ) {A : ℝ} (hA : A ≤ 0) (s : ℝ) :
    chiC c (A : ℂ) ((s ^ 2 / 2 : ℝ) : ℂ) =
      ((Real.cosh (2 * π / c * Real.sqrt (-(2 * A)) * s) : ℝ) : ℂ) := by
  have hr : (((Real.sqrt (-(2 * A)) * s / 2 : ℝ) : ℂ) * Complex.I) ^ 2 =
      (A : ℂ) * ((s ^ 2 / 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow]
    have hsq : (Real.sqrt (-(2 * A)) * s / 2) ^ 2 = -(A * (s ^ 2 / 2)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    rw [hsq]
    push_cast
    ring
  rw [chiC_eq_cos_of_sq hr]
  have harg : ((4 * π / c : ℝ) : ℂ) * (((Real.sqrt (-(2 * A)) * s / 2 : ℝ) : ℂ) * Complex.I) =
      ((2 * π / c * Real.sqrt (-(2 * A)) * s : ℝ) : ℂ) * Complex.I := by
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    ring
  rw [harg, Complex.cos_mul_I, Complex.ofReal_cosh]

/-- Specialisation of `chiC_ofReal_nonneg` to `c = 1`: `C_1(A, s²/2) = cos(2π √(2A) s)`. -/
lemma chiC_one_ofReal_nonneg {A : ℝ} (hA : 0 ≤ A) (s : ℝ) :
    chiC 1 (A : ℂ) ((s ^ 2 / 2 : ℝ) : ℂ) =
      ((Real.cos (2 * π * Real.sqrt (2 * A) * s) : ℝ) : ℂ) := by
  simpa using chiC_ofReal_nonneg 1 hA s

/-- Specialisation of `chiC_ofReal_nonpos` to `c = 1`: `C_1(A, s²/2) = cosh(2π √(-2A) s)`. -/
lemma chiC_one_ofReal_nonpos {A : ℝ} (hA : A ≤ 0) (s : ℝ) :
    chiC 1 (A : ℂ) ((s ^ 2 / 2 : ℝ) : ℂ) =
      ((Real.cosh (2 * π * Real.sqrt (-(2 * A)) * s) : ℝ) : ℂ) := by
  simpa using chiC_ofReal_nonpos 1 hA s

/-! ### Section 2: Termwise cosine representation and integrability -/

/-- For `Φ ∈ SpinTestClass a` and `t_L, t_R ≥ 0`, the single-term integrand
`p ↦ Φ(p) C_1(t_L, p₁²/2) C_1(t_R, p₂²/2)` is integrable (bounded real cosines against `hΦ.int`). -/
lemma integrable_mul_chiC_ofReal_nonneg {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {tL tR : ℝ} (htL : 0 ≤ tL) (htR : 0 ≤ tR) :
    Integrable (fun p : ℝ × ℝ =>
      (Φ p : ℂ) * chiC 1 (tL : ℂ) ((p.1 ^ 2 / 2 : ℝ) : ℂ) *
        chiC 1 (tR : ℂ) ((p.2 ^ 2 / 2 : ℝ) : ℂ)) := by
  have heq : (fun p : ℝ × ℝ =>
      (Φ p : ℂ) * chiC 1 (tL : ℂ) ((p.1 ^ 2 / 2 : ℝ) : ℂ) *
        chiC 1 (tR : ℂ) ((p.2 ^ 2 / 2 : ℝ) : ℂ)) =
      fun p : ℝ × ℝ =>
        (Φ p : ℂ) * ((Real.cos (2 * π * Real.sqrt (2 * tL) * p.1) : ℝ) : ℂ) *
          ((Real.cos (2 * π * Real.sqrt (2 * tR) * p.2) : ℝ) : ℂ) := by
    ext p
    rw [chiC_one_ofReal_nonneg htL p.1, chiC_one_ofReal_nonneg htR p.2]
  rw [heq]
  refine (hΦ.int.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
  · have hc1 : Continuous (fun p : ℝ × ℝ => (Φ p : ℂ)) := Complex.continuous_ofReal.comp hΦ.cont
    have hc2 : Continuous (fun p : ℝ × ℝ =>
        ((Real.cos (2 * π * Real.sqrt (2 * tL) * p.1) : ℝ) : ℂ)) := by fun_prop
    have hc3 : Continuous (fun p : ℝ × ℝ =>
        ((Real.cos (2 * π * Real.sqrt (2 * tR) * p.2) : ℝ) : ℂ)) := by fun_prop
    exact ((hc1.mul hc2).mul hc3).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |Real.cos (2 * π * Real.sqrt (2 * tL) * p.1)| ≤ 1 := Real.abs_cos_le_one _
    have h2 : |Real.cos (2 * π * Real.sqrt (2 * tR) * p.2)| ≤ 1 := Real.abs_cos_le_one _
    calc |Φ p| * |Real.cos (2 * π * Real.sqrt (2 * tL) * p.1)| *
            |Real.cos (2 * π * Real.sqrt (2 * tR) * p.2)|
        ≤ |Φ p| * 1 * 1 := by gcongr
      _ = |Φ p| := by ring

/-- Pointwise cosine representation of `spinEvalT Φ (t_L, t_R)` on `t_L, t_R ≥ 0`, obtained
directly from `spinG_eq_cosine_integral` (`SpinS22Strip`) and `chiC_one_ofReal_nonneg`. -/
lemma spinEvalT_eq_chiC_integral {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {tL tR : ℝ} (htL : 0 ≤ tL) (htR : 0 ≤ tR) :
    ((spinEvalT Φ (tL, tR) : ℝ) : ℂ) =
      -(∫ p : ℝ × ℝ, (Φ p : ℂ) *
        chiC 1 (tL : ℂ) ((p.1 ^ 2 / 2 : ℝ) : ℂ) *
        chiC 1 (tR : ℂ) ((p.2 ^ 2 / 2 : ℝ) : ℂ)) := by
  have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  set xL : ℝ := Real.sqrt (2 * tL) / (2 * Real.sqrt a)
  set xR : ℝ := Real.sqrt (2 * tR) / (2 * Real.sqrt a)
  have hG : spinEvalT Φ (tL, tR) = spinG a Φ xL xR := by
    unfold spinEvalT spinG
    have h1 : 2 * Real.sqrt a * xL = Real.sqrt (2 * tL) := by dsimp [xL]; field_simp [hsqa]
    have h2 : 2 * Real.sqrt a * xR = Real.sqrt (2 * tR) := by dsimp [xR]; field_simp [hsqa]
    rw [h1, h2]
  rw [hG, spinG_eq_cosine_integral ha.le hΦ xL xR]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hc1 : Complex.cos (4 * π * (Real.sqrt a : ℂ) * (p.1 : ℂ) * (xL : ℂ)) =
      chiC 1 (tL : ℂ) ((p.1 ^ 2 / 2 : ℝ) : ℂ) := by
    rw [chiC_one_ofReal_nonneg htL p.1, Complex.ofReal_cos]
    congr 1
    have hr : 4 * π * Real.sqrt a * p.1 * xL = 2 * π * Real.sqrt (2 * tL) * p.1 := by
      dsimp [xL]; field_simp [hsqa]; ring
    rw [← hr]; push_cast; ring
  have hc2 : Complex.cos (4 * π * (Real.sqrt a : ℂ) * (p.2 : ℂ) * (xR : ℂ)) =
      chiC 1 (tR : ℂ) ((p.2 ^ 2 / 2 : ℝ) : ℂ) := by
    rw [chiC_one_ofReal_nonneg htR p.2, Complex.ofReal_cos]
    congr 1
    have hr : 4 * π * Real.sqrt a * p.2 * xR = 2 * π * Real.sqrt (2 * tR) * p.2 := by
      dsimp [xR]; field_simp [hsqa]; ring
    rw [← hr]; push_cast; ring
  dsimp only
  rw [hc1, hc2]

/-! ### Section 3: The 8-point shift form (`isl:F1`, `eq:L2`) and `h8F_eq_shift_real` -/

/-- The 8-point finite-difference operator
`[(1 - S_L^N)(1 - S_R^N)(1 - S_L^M S_R^M) f](t_L, t_R)` (`spinning_integer_poincare.tex`,
`isl:F1`, `eq:L2`), where `(S_L f)(t_L, t_R) = f(t_L + 1, t_R)` and
`(S_R f)(t_L, t_R) = f(t_L, t_R + 1)`. -/
def h8ShiftOp (N M : ℕ) (f : ℝ × ℝ → ℝ) (tL tR : ℝ) : ℝ :=
  (f (tL, tR) - f (tL + N, tR) - f (tL, tR + N) + f (tL + N, tR + N)) -
    (f (tL + M, tR + M) - f (tL + M + N, tR + M) - f (tL + M, tR + M + N) +
      f (tL + M + N, tR + M + N))

/-- Verification that `h8ShiftOp N M f tL tR` equals the iterated difference
`((1 - S_L^N)(1 - S_R^N)(1 - S_L^M S_R^M) f)(t_L, t_R)`. -/
lemma h8ShiftOp_eq_iterated (N M : ℕ) (f : ℝ × ℝ → ℝ) (tL tR : ℝ) :
    let SL : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) := fun g p => g (p.1 + N, p.2)
    let SR : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) := fun g p => g (p.1, p.2 + N)
    let SM : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) := fun g p => g (p.1 + M, p.2 + M)
    let D : ((ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) :=
      fun S g p => g p - S g p
    D SL (D SR (D SM f)) (tL, tR) = h8ShiftOp N M f tL tR := by
  intro SL SR SM D
  simp only [D, SL, SR, SM, h8ShiftOp]
  have hL : tL + (N : ℝ) + (M : ℝ) = tL + (M : ℝ) + (N : ℝ) := by ring
  have hR : tR + (N : ℝ) + (M : ℝ) = tR + (M : ℝ) + (N : ℝ) := by ring
  rw [hL, hR]
  ring

/-- The real 8-point shift combination
`[(1 - S_L^N)(1 - S_R^N)(1 - S_L^M S_R^M) Φ](2 a b² + j, 2 a b²)` (`isl:F1`, `eq:L2`),
evaluated through `spinEvalT`. -/
noncomputable def h8Shift (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M j : ℕ) (b : ℝ) : ℝ :=
  h8ShiftOp N M (spinEvalT Φ) (2 * a * b ^ 2 + j) (2 * a * b ^ 2)

/-- Explicit 8-term expansion of `h8Shift` in terms of `spinEvalT`. -/
lemma h8Shift_eq (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M j : ℕ) (b : ℝ) :
    h8Shift a Φ N M j b =
      spinEvalT Φ (2 * a * b ^ 2 + j, 2 * a * b ^ 2)
      - spinEvalT Φ (2 * a * b ^ 2 + j + N, 2 * a * b ^ 2)
      - spinEvalT Φ (2 * a * b ^ 2 + j, 2 * a * b ^ 2 + N)
      + spinEvalT Φ (2 * a * b ^ 2 + j + N, 2 * a * b ^ 2 + N)
      - spinEvalT Φ (2 * a * b ^ 2 + j + M, 2 * a * b ^ 2 + M)
      + spinEvalT Φ (2 * a * b ^ 2 + j + M + N, 2 * a * b ^ 2 + M)
      + spinEvalT Φ (2 * a * b ^ 2 + j + M, 2 * a * b ^ 2 + M + N)
      - spinEvalT Φ (2 * a * b ^ 2 + j + M + N, 2 * a * b ^ 2 + M + N) := by
  unfold h8Shift h8ShiftOp
  ring

/-- **Headline (`isl:F1`, `eq:L2`, route 2.1d).** For `a > 0`, `Φ ∈ SpinTestClass a`, `N, M, j ∈ ℕ`,
and real `b ∈ ℝ`, the Fourier-integral form `h8F a Φ N M j (b : ℂ)` equals the 8-point shift
combination `[(1 - S_L^N)(1 - S_R^N)(1 - S_L^M S_R^M) Φ](2 a b² + j, 2 a b²)` (`h8Shift`). -/
theorem h8F_eq_shift_real {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M j : ℕ) (b : ℝ) :
    h8F a Φ N M j (b : ℂ) = ((h8Shift a Φ N M j b : ℝ) : ℂ) := by
  set tL : ℝ := 2 * a * b ^ 2 + j
  set tR : ℝ := 2 * a * b ^ 2
  have htL0 : 0 ≤ tL := by dsimp [tL]; positivity
  have htR0 : 0 ≤ tR := by dsimp [tR]; positivity
  have htLN : 0 ≤ tL + N := by positivity
  have htRN : 0 ≤ tR + N := by positivity
  have htLM : 0 ≤ tL + M := by positivity
  have htRM : 0 ≤ tR + M := by positivity
  have htLMN : 0 ≤ tL + M + N := by positivity
  have htRMN : 0 ≤ tR + M + N := by positivity
  let term : ℝ → ℝ → ℝ × ℝ → ℂ := fun u v p =>
    (Φ p : ℂ) * chiC 1 (u : ℂ) ((p.1 ^ 2 / 2 : ℝ) : ℂ) *
      chiC 1 (v : ℂ) ((p.2 ^ 2 / 2 : ℝ) : ℂ)
  have hint : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → Integrable (term u v) :=
    fun hu hv => integrable_mul_chiC_ofReal_nonneg hΦ hu hv
  have h1 := hint htL0 htR0
  have h2 := hint htLN htR0
  have h3 := hint htL0 htRN
  have h4 := hint htLN htRN
  have h5 := hint htLM htRM
  have h6 := hint htLMN htRM
  have h7 := hint htLM htRMN
  have h8 := hint htLMN htRMN
  have hpt : ∀ p : ℝ × ℝ,
      h8Integrand a Φ N M j (b : ℂ) p =
        (term tL tR p - term (tL + N) tR p - term tL (tR + N) p + term (tL + N) (tR + N) p) -
        (term (tL + M) (tR + M) p - term (tL + M + N) (tR + M) p -
          term (tL + M) (tR + M + N) p + term (tL + M + N) (tR + M + N) p) := by
    intro p
    have eL0 : 2 * (a : ℂ) * (b : ℂ) ^ 2 + (j : ℂ) = (tL : ℂ) := by
      dsimp [tL]; push_cast; ring
    have eLN : 2 * (a : ℂ) * (b : ℂ) ^ 2 + (j : ℂ) + (N : ℂ) = ((tL + N : ℝ) : ℂ) := by
      dsimp [tL]; push_cast; ring
    have eR0 : 2 * (a : ℂ) * (b : ℂ) ^ 2 + ((0 : ℕ) : ℂ) = (tR : ℂ) := by
      dsimp [tR]; push_cast; ring
    have eRN : 2 * (a : ℂ) * (b : ℂ) ^ 2 + ((0 : ℕ) : ℂ) + (N : ℂ) = ((tR + N : ℝ) : ℂ) := by
      dsimp [tR]; push_cast; ring
    have eLM : 2 * (a : ℂ) * (b : ℂ) ^ 2 + ((j + M : ℕ) : ℂ) = ((tL + M : ℝ) : ℂ) := by
      dsimp [tL]; push_cast; ring
    have eLMN : 2 * (a : ℂ) * (b : ℂ) ^ 2 + ((j + M : ℕ) : ℂ) + (N : ℂ) =
        ((tL + M + N : ℝ) : ℂ) := by
      dsimp [tL]; push_cast; ring
    have eRM : 2 * (a : ℂ) * (b : ℂ) ^ 2 + (M : ℂ) = ((tR + M : ℝ) : ℂ) := by
      dsimp [tR]; push_cast; ring
    have eRMN : 2 * (a : ℂ) * (b : ℂ) ^ 2 + (M : ℂ) + (N : ℂ) = ((tR + M + N : ℝ) : ℂ) := by
      dsimp [tR]; push_cast; ring
    unfold h8Integrand h8K
    rw [eLN, eL0, eRN, eR0, eLMN, eLM, eRMN, eRM]
    dsimp [term]
    ring
  have h12 : Integrable (fun p => term tL tR p - term (tL + N) tR p) := h1.sub h2
  have h123 : Integrable (fun p => term tL tR p - term (tL + N) tR p - term tL (tR + N) p) :=
    h12.sub h3
  have hG1 : Integrable (fun p => term tL tR p - term (tL + N) tR p - term tL (tR + N) p +
      term (tL + N) (tR + N) p) := h123.add h4
  have h56 : Integrable (fun p => term (tL + M) (tR + M) p - term (tL + M + N) (tR + M) p) :=
    h5.sub h6
  have h567 : Integrable (fun p => term (tL + M) (tR + M) p - term (tL + M + N) (tR + M) p -
      term (tL + M) (tR + M + N) p) := h56.sub h7
  have hG2 : Integrable (fun p => term (tL + M) (tR + M) p - term (tL + M + N) (tR + M) p -
      term (tL + M) (tR + M + N) p + term (tL + M + N) (tR + M + N) p) := h567.add h8
  unfold h8F
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_sub hG1 hG2,
    integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    integral_add h567 h8, integral_sub h56 h7, integral_sub h5 h6]
  have heval : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
      -(∫ p, term u v p) = ((spinEvalT Φ (u, v) : ℝ) : ℂ) :=
    fun hu hv => (spinEvalT_eq_chiC_integral ha hΦ hu hv).symm
  have h1' := heval htL0 htR0
  have h2' := heval htLN htR0
  have h3' := heval htL0 htRN
  have h4' := heval htLN htRN
  have h5' := heval htLM htRM
  have h6' := heval htLMN htRM
  have h7' := heval htLM htRMN
  have h8' := heval htLMN htRMN
  unfold h8Shift h8ShiftOp
  push_cast
  rw [← h1', ← h2', ← h3', ← h4', ← h5', ← h6', ← h7', ← h8']
  ring

/-! ### Section 4: Closed-strip statement (`spinnotes:L0b`(2)) and uniqueness -/

/-- **Headline (route 2.1d, `spinnotes:L0b`(2), full statement).** For `a ≥ 2`,
`Φ ∈ SpinTestClass a`, `N ≥ 1`, and `M, j ∈ ℕ`, `h8F a Φ N M j` is:
(1) holomorphic on the open strip `{|Im b| < 1/2}`;
(2) continuous on the closed strip `{|Im b| ≤ 1/2}`;
(3) uniformly bounded on the closed strip by `2 (4 a + 8 π²)² N² M_2[Φ]`;
(4) even (`H(-b) = H(b)`) and real-symmetric (`H(conj b) = conj(H b)`);
(5) equal on `ℝ` to the 8-point shift combination
    `[(1 - S_L^N)(1 - S_R^N)(1 - S_L^M S_R^M) Φ](2 a b² + j, 2 a b²)` (`h8Shift`). -/
theorem spinZ_L0b_part2 {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {N : ℕ} (hN : 1 ≤ N) (M j : ℕ) :
    DifferentiableOn ℂ (h8F a Φ N M j) (spinStrip (1 / 2)) ∧
    ContinuousOn (h8F a Φ N M j) {b : ℂ | |b.im| ≤ 1 / 2} ∧
    (∀ b : ℂ, |b.im| ≤ 1 / 2 →
      ‖h8F a Φ N M j b‖ ≤ 2 * ((4 * a + 8 * π ^ 2) * N) ^ 2 * spinM2 a Φ) ∧
    (∀ b : ℂ, h8F a Φ N M j (-b) = h8F a Φ N M j b) ∧
    (∀ b : ℂ, h8F a Φ N M j (starRingEnd ℂ b) = starRingEnd ℂ (h8F a Φ N M j b)) ∧
    (∀ b : ℝ, h8F a Φ N M j (b : ℂ) = ((h8Shift a Φ N M j b : ℝ) : ℂ)) := by
  obtain ⟨hhol, hbd, heven⟩ := spinZ_H8_strip ha hΦ hN M j
  exact ⟨hhol, h8F_continuousOn_strip ha hΦ hN M j, hbd, heven, h8F_conj a Φ N M j,
    h8F_eq_shift_real (by linarith) hΦ N M j⟩

/-- **Uniqueness of the closed-strip holomorphic extension of `h8Shift` (`spinnotes:L0b`(2)).**
Any function holomorphic on `{|Im b| < 1/2}`, continuous on `{|Im b| ≤ 1/2}`, and agreeing with
`h8Shift a Φ N M j` on `ℝ` coincides with `h8F a Φ N M j` on the entire closed strip
`{|Im b| ≤ 1/2}`. -/
theorem eqOn_h8F_closedStrip_of_real {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {N : ℕ} (hN : 1 ≤ N) (M j : ℕ) {G : ℂ → ℂ}
    (hG_hol : DifferentiableOn ℂ G (spinStrip (1 / 2)))
    (hG_cont : ContinuousOn G {b : ℂ | |b.im| ≤ 1 / 2})
    (hG_real : ∀ b : ℝ, G (b : ℂ) = ((h8Shift a Φ N M j b : ℝ) : ℂ)) :
    ∀ b : ℂ, |b.im| ≤ 1 / 2 → G b = h8F a Φ N M j b := by
  obtain ⟨hH_hol, hH_cont, _, _, _, hH_real⟩ := spinZ_L0b_part2 ha hΦ hN M j
  have hopen : IsOpen (spinStrip (1 / 2)) :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hpre : IsPreconnected (spinStrip (1 / 2)) := by
    have heq : spinStrip (1 / 2) = {b : ℂ | -(1 / 2 : ℝ) < b.im} ∩ {b : ℂ | b.im < 1 / 2} := by
      ext b; simp [spinStrip, abs_lt]
    rw [heq]
    exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have hopen_eq : EqOn G (h8F a Φ N M j) (spinStrip (1 / 2)) := by
    have han : AnalyticOnNhd ℂ (fun b => G b - h8F a Φ N M j b) (spinStrip (1 / 2)) :=
      (hG_hol.sub hH_hol).analyticOnNhd hopen
    have h0 : (0 : ℂ) ∈ spinStrip (1 / 2) := by simp [spinStrip]
    have htend : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun x hx => Complex.ofReal_ne_zero.mpr hx
    have hfreq : ∃ᶠ b in 𝓝[≠] (0 : ℂ), G b - h8F a Φ N M j b = 0 := by
      refine htend.frequently (Eventually.frequently (eventually_nhdsWithin_of_forall fun x _ => ?_))
      rw [hG_real x, hH_real x, sub_self]
    intro b hb
    exact sub_eq_zero.mp (han.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre h0 hfreq hb)
  intro b hb
  let seq : ℕ → ℂ := fun n => (b.re : ℂ) + (((1 - 1 / ((n : ℝ) + 2)) * b.im : ℝ) : ℂ) * Complex.I
  have hseq_im : ∀ n : ℕ, (seq n).im = (1 - 1 / ((n : ℝ) + 2)) * b.im := fun n => by
    dsimp [seq]
    rw [Complex.mul_I_im, Complex.ofReal_re, zero_add]
  have hseq_mem : ∀ n : ℕ, seq n ∈ spinStrip (1 / 2) := by
    intro n
    change |(seq n).im| < 1 / 2
    rw [hseq_im n]
    have hpos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    rw [abs_mul, abs_of_pos hpos]
    rcases eq_or_lt_of_le (abs_nonneg b.im) with h0 | hpos'
    · rw [← h0, mul_zero]; norm_num
    · calc (1 - 1 / ((n : ℝ) + 2)) * |b.im| < 1 * |b.im| := mul_lt_mul_of_pos_right hlt1 hpos'
        _ = |b.im| := one_mul _
        _ ≤ 1 / 2 := hb
  have hseq_cl : ∀ n : ℕ, seq n ∈ {z : ℂ | |z.im| ≤ 1 / 2} := fun n =>
    show |(seq n).im| ≤ 1 / 2 from le_of_lt (hseq_mem n)
  have htend_seq : Tendsto seq atTop (𝓝 b) := by
    have hdiv0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have him : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * b.im) atTop (𝓝 b.im) := by
      have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * b.im) atTop
          (𝓝 ((1 - 0) * b.im)) := (tendsto_const_nhds.sub hdiv0).mul_const b.im
      simpa using h1
    have hsum : Tendsto seq atTop (𝓝 ((b.re : ℂ) + (b.im : ℂ) * Complex.I)) :=
      tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const _)
    rwa [Complex.re_add_im] at hsum
  have htend_within : Tendsto seq atTop (𝓝[{z : ℂ | |z.im| ≤ 1 / 2}] b) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_seq
      (Eventually.of_forall hseq_cl)
  have hG_lim : Tendsto (fun n => G (seq n)) atTop (𝓝 (G b)) :=
    (hG_cont b hb).tendsto.comp htend_within
  have hH_lim : Tendsto (fun n => h8F a Φ N M j (seq n)) atTop (𝓝 (h8F a Φ N M j b)) :=
    (hH_cont b hb).tendsto.comp htend_within
  have hG_eq : (fun n => G (seq n)) = fun n => h8F a Φ N M j (seq n) :=
    funext fun n => hopen_eq (hseq_mem n)
  rw [hG_eq] at hG_lim
  exact tendsto_nhds_unique hG_lim hH_lim

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.chiC_ofReal_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.chiC_ofReal_nonneg

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.chiC_ofReal_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.chiC_ofReal_nonpos

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.h8F_eq_shift_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.h8F_eq_shift_real

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L0b_part2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L0b_part2

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eqOn_h8F_closedStrip_of_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eqOn_h8F_closedStrip_of_real

end FormalResearch.ModularBootstrap.Spin.SpinZ
