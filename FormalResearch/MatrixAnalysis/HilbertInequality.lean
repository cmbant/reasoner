module

public import Mathlib

/-!
# Hilbert's inequality, the Schur test, and separated inverse-gap kernels

Paper J (`Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, Lemma `lem:thb-hilbert`; proof in
`app_thmB.tex`, "Proof of Lemma lem:thb-hilbert", first paragraph): the unweighted case `β = 0`
and its two ingredients, as generic reusable lemmas.

* `hilbert_inequality`: for a finite `S ⊂ ℤ` and complex `a, b`,
  `|∑_{l ≠ n ∈ S} a_l conj(b_n)/(l - n)| ≤ π ‖a‖₂ ‖b‖₂`. Proved as in the paper: with
  `A(θ) = ∑ a_l e^{ilθ}` one has `∑_{l≠n} a_l conj(b_n)/(l-n) = (2πi)⁻¹ ∫_0^{2π} (π-θ) A conj(B) dθ`
  (the integral `∫_0^{2π} (π-θ) e^{ikθ} dθ = 2πi/k` is done by an explicit antiderivative), and then
  `|π-θ| ≤ π`, an AM-GM step with a rescaling `a ↦ ta`, `b ↦ b/t` in place of Cauchy-Schwarz, and
  Parseval `∫_0^{2π} |A|² = 2π ∑|a_l|²` by orthogonality of `e^{ilθ}` (finite computation, no
  `AddCircle`/`Lp` machinery).  `hilbForm_norm_le` is the same statement for an injective integer
  family `l : ι → ℤ` indexed by an arbitrary finite type, and `hilbMatrix_norm_le` is the operator
  form `‖(1/(l_j - l_k))_{j≠k}‖ ≤ π` for real matrices.
* `schur_test`: `‖A‖ ≤ √(R C)` from row and column `ℓ¹` bounds, for real `m × n` matrices with the
  `L²` operator norm (`Matrix.Norms.L2Operator`).
* `separated_inverse_gap_norm_of_injective`, `separated_inverse_gap_norm`: the case `β = 0` of the
  lemma, `‖(h/(X_j - X_k))_{j≠k}‖ ≤ (2π + 4)/c`.  The proof is the paper's: round
  `v_j = 2X_j/(c h)` to integers `l_j = round v_j`; these are distinct, `|l_j - l_k| ≥ |p_j - p_k|`,
  and `K = (2/c) · hilbMatrix l + E` with `|E_jk| ≤ 1/(c (p_j - p_k)²)`, whose row and column `ℓ¹`
  sums are at most `4/c` (`sum_inv_sq_int_le`, from Mathlib's `sum_Ioo_inv_sq_le`), so the Schur test
  applies.  The absolute constant is `C = 2π + 4`: `π` from Hilbert's inequality (times `2/c`) and
  `4 = 2 + 2` bounding the error sums via `∑_{d≥1} 1/d² ≤ 2`.

Scope. More general than the paper: the index set is an arbitrary finite type `ι` with an injective
integer position map `p : ι → ℤ` and the separation hypothesis `c h |p_j - p_k| ≤ |X_j - X_k|`
(restrictions to subsets, reversed or non-contiguous index sets, and non-monotone `X` are covered);
`separated_inverse_gap_norm` is the paper's form (`Fin (N+1)`, `X_j - X_{j+1} ≥ c h`).  Less general:
the weighted case `w_j = (1+j)^β`, index reversal, perturbed denominators and rectangular
(row/column-restricted) kernels are not part of this module.
-/

@[expose] public section

namespace FormalResearch.MatrixAnalysis

open MeasureTheory intervalIntegral Real
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ### Fourier integrals on `[0, 2π]` -/

lemma hilb_integral_exp (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, Complex.exp (Complex.I * k * θ) = if k = 0 then 2 * π else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (Complex.I * k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * k * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * k * ((2 * π : ℝ) : ℂ) = k * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [this]; simp

lemma hilb_integral_pi_sub_exp (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, ((π - θ : ℝ) : ℂ) * Complex.exp (Complex.I * k * θ)
      = if k = 0 then 0 else 2 * π * Complex.I / k := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [integral_ofReal]
    have : ∫ θ in (0 : ℝ)..2 * π, (π - θ) = 0 := by
      rw [intervalIntegral.integral_sub (by simp) (by simp)]; simp; ring
    rw [this]; simp
  · have hc : (Complex.I * k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    set c : ℂ := Complex.I * k with hcdef
    have hD : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun θ : ℝ => Complex.exp (c * θ) * (((π - θ : ℝ) : ℂ) / c + 1 / c ^ 2))
          (((π - x : ℝ) : ℂ) * Complex.exp (c * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun θ : ℝ => c * (θ : ℂ)) c x := by
        simpa using ((hasDerivAt_id (x : ℂ)).const_mul c).comp_ofReal
      have h2 : HasDerivAt (fun θ : ℝ => (((π - θ : ℝ) : ℂ) / c + 1 / c ^ 2)) (-1 / c) x := by
        have h3 : HasDerivAt (fun θ : ℝ => ((π - θ : ℝ) : ℂ)) (-1) x := by
          simpa using ((hasDerivAt_id (x : ℂ)).const_sub (π : ℂ)).comp_ofReal
        simpa using (h3.div_const c).add_const (1 / c ^ 2)
      have := h1.cexp.mul h2
      convert this using 1
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt hD (by apply Continuous.intervalIntegrable; fun_prop)]
    have : Complex.exp (c * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show c * ((2 * π : ℝ) : ℂ) = k * (2 * π * Complex.I) by rw [hcdef]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [this]
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [hcdef]
    simp only [one_mul]
    push_cast
    field_simp
    ring_nf
    simp
    ring

/-! ### Trigonometric polynomials and the Hilbert form -/

section Hilbert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trigonometric polynomial `θ ↦ ∑ x_j e^{i l_j θ}`. -/
def hilbTrig (l : ι → ℤ) (x : ι → ℂ) (θ : ℝ) : ℂ :=
  ∑ j, x j * Complex.exp (Complex.I * (l j : ℂ) * θ)

omit [DecidableEq ι] in
lemma continuous_hilbTrig (l : ι → ℤ) (x : ι → ℂ) : Continuous (hilbTrig l x) := by
  unfold hilbTrig
  fun_prop

/-- The Hilbert form `∑_{j ≠ k} x_j conj(y_k) / (l_j - l_k)`. -/
def hilbForm (l : ι → ℤ) (x y : ι → ℂ) : ℂ :=
  ∑ j, ∑ k, if j = k then 0 else x j * (starRingEnd ℂ) (y k) / ((l j - l k : ℤ) : ℂ)

omit [DecidableEq ι] in
lemma hilbTrig_mul_conj (l : ι → ℤ) (x y : ι → ℂ) (θ : ℝ) :
    hilbTrig l x θ * (starRingEnd ℂ) (hilbTrig l y θ)
      = ∑ j, ∑ k, x j * (starRingEnd ℂ) (y k)
          * Complex.exp (Complex.I * ((l j - l k : ℤ) : ℂ) * θ) := by
  unfold hilbTrig
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  rw [show x j * Complex.exp (Complex.I * ↑(l j) * ↑θ) *
      ((starRingEnd ℂ) (y k) * Complex.exp (-Complex.I * ↑(l k) * ↑θ))
    = x j * (starRingEnd ℂ) (y k) *
      (Complex.exp (Complex.I * ↑(l j) * ↑θ) * Complex.exp (-Complex.I * ↑(l k) * ↑θ)) by ring,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

omit [DecidableEq ι] in
/-- Orthogonality: `∫_0^{2π} A conj B = 2π ∑ x_j conj y_j` for distinct frequencies. -/
lemma hilb_integral_mul_conj {l : ι → ℤ} (hl : Function.Injective l) (x y : ι → ℂ) :
    ∫ θ in (0 : ℝ)..2 * π, hilbTrig l x θ * (starRingEnd ℂ) (hilbTrig l y θ)
      = 2 * π * ∑ j, x j * (starRingEnd ℂ) (y j) := by
  simp_rw [hilbTrig_mul_conj]
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun k _ => by apply Continuous.intervalIntegrable; fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, hilb_integral_exp]
  rw [Finset.sum_eq_single j]
  · simp; ring
  · intro k _ hk
    have : l j - l k ≠ 0 := sub_ne_zero.mpr fun h => hk (hl h).symm
    simp [this]
  · simp

/-- The kernel identity: `∫_0^{2π} (π - θ) A conj B = 2πi · Q`. -/
lemma hilb_integral_pi_sub {l : ι → ℤ} (hl : Function.Injective l) (x y : ι → ℂ) :
    ∫ θ in (0 : ℝ)..2 * π, ((π - θ : ℝ) : ℂ) * (hilbTrig l x θ * (starRingEnd ℂ) (hilbTrig l y θ))
      = 2 * π * Complex.I * hilbForm l x y := by
  simp_rw [hilbTrig_mul_conj, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  unfold hilbForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun k _ => by apply Continuous.intervalIntegrable; fun_prop)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (fun θ : ℝ => ((π - θ : ℝ) : ℂ) * (x j * (starRingEnd ℂ) (y k) *
        Complex.exp (Complex.I * ((l j - l k : ℤ) : ℂ) * θ)))
      = fun θ : ℝ => (x j * (starRingEnd ℂ) (y k)) *
        (((π - θ : ℝ) : ℂ) * Complex.exp (Complex.I * ((l j - l k : ℤ) : ℂ) * θ)) from
      funext fun θ => by ring,
    intervalIntegral.integral_const_mul, hilb_integral_pi_sub_exp]
  by_cases hjk : j = k
  · subst hjk; simp
  · have : l j - l k ≠ 0 := sub_ne_zero.mpr fun h => hjk (hl h)
    have h2 : ((l j - l k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr this
    simp only [this, hjk, ite_false]
    field_simp

omit [DecidableEq ι] in
/-- Parseval for trigonometric polynomials with distinct integer frequencies. -/
lemma hilb_integral_normSq {l : ι → ℤ} (hl : Function.Injective l) (x : ι → ℂ) :
    ∫ θ in (0 : ℝ)..2 * π, Complex.normSq (hilbTrig l x θ) = 2 * π * ∑ j, ‖x j‖ ^ 2 := by
  have h := hilb_integral_mul_conj hl x x
  simp_rw [Complex.mul_conj] at h
  rw [intervalIntegral.integral_ofReal] at h
  simp only [Complex.normSq_eq_norm_sq] at h ⊢
  exact_mod_cast h

/-- The basic form of Hilbert's inequality (AM-GM version):
`|∑_{j≠k} x_j conj(y_k)/(l_j - l_k)| ≤ (π/2)(‖x‖² + ‖y‖²)`. -/
lemma hilbForm_norm_le_add {l : ι → ℤ} (hl : Function.Injective l) (x y : ι → ℂ) :
    ‖hilbForm l x y‖ ≤ π / 2 * (∑ j, ‖x j‖ ^ 2 + ∑ j, ‖y j‖ ^ 2) := by
  set A := hilbTrig l x with hA
  set B := hilbTrig l y with hB
  have hcA : Continuous A := continuous_hilbTrig l x
  have hcB : Continuous B := continuous_hilbTrig l y
  have h1 := hilb_integral_pi_sub hl x y
  have h2 : ‖∫ θ in (0 : ℝ)..2 * π, ((π - θ : ℝ) : ℂ) * (A θ * (starRingEnd ℂ) (B θ))‖
      ≤ ∫ θ in (0 : ℝ)..2 * π, π / 2 * (Complex.normSq (A θ) + Complex.normSq (B θ)) := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by positivity)
    · refine Filter.Eventually.of_forall fun θ hθ => ?_
      rw [Set.mem_Ioc] at hθ
      have hpi : ‖((π - θ : ℝ) : ℂ)‖ ≤ π := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hθ.1, hθ.2]
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have hAB : ‖A θ‖ * ‖B θ‖ ≤ (Complex.normSq (A θ) + Complex.normSq (B θ)) / 2 := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        nlinarith only [sq_nonneg (‖A θ‖ - ‖B θ‖)]
      calc ‖((π - θ : ℝ) : ℂ)‖ * (‖A θ‖ * ‖B θ‖)
          ≤ π * ((Complex.normSq (A θ) + Complex.normSq (B θ)) / 2) :=
            mul_le_mul hpi hAB (by positivity) Real.pi_pos.le
        _ = _ := by ring
    · apply Continuous.intervalIntegrable
      fun_prop
  have h3 : ∫ θ in (0 : ℝ)..2 * π, π / 2 * (Complex.normSq (A θ) + Complex.normSq (B θ))
      = π / 2 * (2 * π * ∑ j, ‖x j‖ ^ 2 + 2 * π * ∑ j, ‖y j‖ ^ 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
      hA, hB, hilb_integral_normSq hl, hilb_integral_normSq hl]
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
  rw [h1, h3, norm_mul] at h2
  have h4 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I]; simp [abs_of_pos Real.pi_pos]
  rw [h4] at h2
  have hpi := Real.pi_pos
  nlinarith only [h2, hpi]

lemma hilbForm_smul (l : ι → ℤ) (x y : ι → ℂ) {t : ℝ} (ht : 0 < t) :
    hilbForm l (fun j => (t : ℂ) * x j) (fun j => ((t⁻¹ : ℝ) : ℂ) * y j) = hilbForm l x y := by
  unfold hilbForm
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rfl
  · have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    field_simp

/-- **Hilbert's inequality** for distinct integer frequencies indexed by a finite type:
`|∑_{j≠k} x_j conj(y_k)/(l_j - l_k)| ≤ π ‖x‖₂ ‖y‖₂`. -/
theorem hilbForm_norm_le {l : ι → ℤ} (hl : Function.Injective l) (x y : ι → ℂ) :
    ‖hilbForm l x y‖ ≤ π * √(∑ j, ‖x j‖ ^ 2) * √(∑ j, ‖y j‖ ^ 2) := by
  set α := ∑ j, ‖x j‖ ^ 2 with hα
  set β := ∑ j, ‖y j‖ ^ 2 with hβ
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun j _ => by positivity
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun j _ => by positivity
  by_cases hαz : α = 0
  · have : ∀ j, x j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hαz j (Finset.mem_univ j)
      simpa using this
    simp [hilbForm, this, hαz]
  by_cases hβz : β = 0
  · have : ∀ j, y j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hβz j (Finset.mem_univ j)
      simpa using this
    simp [hilbForm, this, hβz]
  have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
  have hβp : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβz)
  set u := √α with hu
  set v := √β with hv
  have hup : 0 < u := Real.sqrt_pos.mpr hαp
  have hvp : 0 < v := Real.sqrt_pos.mpr hβp
  have hu2 : u ^ 2 = α := Real.sq_sqrt hα0
  have hv2 : v ^ 2 = β := Real.sq_sqrt hβ0
  set t := √(v / u) with ht
  have htp : 0 < t := Real.sqrt_pos.mpr (div_pos hvp hup)
  have ht2 : t ^ 2 = v / u := Real.sq_sqrt (div_pos hvp hup).le
  have key := hilbForm_norm_le_add hl (fun j => (t : ℂ) * x j) (fun j => ((t⁻¹ : ℝ) : ℂ) * y j)
  rw [hilbForm_smul l x y htp] at key
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htp,
    abs_of_pos (inv_pos.mpr htp), mul_pow, ← Finset.mul_sum, ← hα, ← hβ, inv_pow, ht2] at key
  have e : (v / u) * α + (v / u)⁻¹ * β = 2 * (u * v) := by
    rw [← hu2, ← hv2]; field_simp; ring
  rw [e] at key
  calc _ ≤ _ := key
    _ = π * u * v := by ring

end Hilbert

/-! ### Hilbert's inequality for a finite set of integers -/

/-- **Hilbert's inequality** (discrete form; Paper J `lem:thb-hilbert`, ingredient): for a finite
set `S ⊂ ℤ` and complex `a, b`,
`|∑_{l ≠ n ∈ S} a_l conj(b_n)/(l - n)| ≤ π ‖a‖₂ ‖b‖₂`. -/
theorem hilbert_inequality (S : Finset ℤ) (a b : ℤ → ℂ) :
    ‖∑ l ∈ S, ∑ n ∈ S, if l = n then 0 else a l * (starRingEnd ℂ) (b n) / ((l - n : ℤ) : ℂ)‖
      ≤ π * √(∑ l ∈ S, ‖a l‖ ^ 2) * √(∑ n ∈ S, ‖b n‖ ^ 2) := by
  have h := hilbForm_norm_le (l := fun j : S => (j : ℤ)) Subtype.val_injective
    (fun j => a j) (fun j => b j)
  simp only [hilbForm, Subtype.ext_iff] at h
  have e : ∀ F : ℤ → ℤ → ℂ, ∑ j : S, ∑ k : S, F j k = ∑ l ∈ S, ∑ n ∈ S, F l n := fun F => by
    rw [Finset.sum_coe_sort S (fun l => ∑ k : S, F l k)]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_coe_sort S (F l)
  have e1 := e fun l n => if l = n then (0 : ℂ) else
    a l * (starRingEnd ℂ) (b n) / ((l - n : ℤ) : ℂ)
  have e2 := Finset.sum_coe_sort S fun l => ‖a l‖ ^ 2
  have e3 := Finset.sum_coe_sort S fun l => ‖b l‖ ^ 2
  beta_reduce at e1 e2 e3
  rw [← e1, ← e2, ← e3]
  exact h

/-! ### Operator norms of real matrices from vector inequalities -/

section Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
/-- A real matrix with `‖M x‖₂ ≤ B ‖x‖₂` for all `x` has `L²` operator norm at most `B`. -/
lemma l2_opNorm_le_of_mulVec (M : Matrix m n ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : n → ℝ, √(∑ i, (M.mulVec x) i ^ 2) ≤ B * √(∑ k, x k ^ 2)) : ‖M‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
  have := h x.ofLp
  simpa [EuclideanSpace.norm_eq, Matrix.toEuclideanCLM, sq_abs] using this

omit [DecidableEq m] [DecidableEq n] in
/-- A bilinear-form bound `∑ y_i (M x)_i ≤ B ‖x‖₂ ‖y‖₂` gives `‖M x‖₂ ≤ B ‖x‖₂`. -/
lemma sqrt_sumsq_mulVec_le_of_bilinear (M : Matrix m n ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (x : n → ℝ) (y : m → ℝ),
      ∑ i, y i * (M.mulVec x) i ≤ B * √(∑ k, x k ^ 2) * √(∑ i, y i ^ 2))
    (x : n → ℝ) : √(∑ i, (M.mulVec x) i ^ 2) ≤ B * √(∑ k, x k ^ 2) := by
  set y := M.mulVec x with hy
  have h1 := h x y
  have h2 : ∑ i, y i * y i = (√(∑ i, y i ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2] at h1
  rcases (Real.sqrt_nonneg (∑ i, y i ^ 2)).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith only [h1, hpos]

omit [DecidableEq m] in
/-- **Schur test.** A real matrix whose rows have `ℓ¹` norm at most `R` and whose columns have
`ℓ¹` norm at most `C` has `L²` operator norm at most `√(R C)`. -/
theorem schur_test (A : Matrix m n ℝ) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, |A i j| ≤ R) (hcol : ∀ j, ∑ i, |A i j| ≤ C) : ‖A‖ ≤ √(R * C) := by
  refine l2_opNorm_le_of_mulVec A (Real.sqrt_nonneg _) fun x => ?_
  rw [← Real.sqrt_mul (mul_nonneg hR hC)]
  apply Real.sqrt_le_sqrt
  have hrow2 : ∀ i, (A.mulVec x i) ^ 2 ≤ R * ∑ j, |A i j| * x j ^ 2 := fun i => by
    have h1 : |A.mulVec x i| ≤ ∑ j, |A i j| * |x j| := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (abs_mul _ _).le)
    have h2 : (∑ j, |A i j| * |x j|) ^ 2 ≤ (∑ j, |A i j|) * ∑ j, |A i j| * x j ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √|A i j|)
        (fun j => √|A i j| * |x j|)
      simp only [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs, ← mul_assoc,
        Real.mul_self_sqrt (abs_nonneg _)] at this
      exact this
    calc (A.mulVec x i) ^ 2 = |A.mulVec x i| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j, |A i j| * |x j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (∑ j, |A i j|) * ∑ j, |A i j| * x j ^ 2 := h2
      _ ≤ R * ∑ j, |A i j| * x j ^ 2 :=
        mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ => by positivity)
  calc ∑ i, (A.mulVec x i) ^ 2 ≤ ∑ i, R * ∑ j, |A i j| * x j ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow2 i
    _ = R * ∑ j, x j ^ 2 * ∑ i, |A i j| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ R * ∑ j, x j ^ 2 * C := by
        gcongr with j
        exact hcol j
    _ = R * C * ∑ j, x j ^ 2 := by rw [← Finset.sum_mul]; ring

end Operator

/-- Real Hilbert matrix `(1/(l_j - l_k))_{j ≠ k}` (zero diagonal) of integers `l_j`. -/
def hilbMatrix {ι : Type*} (l : ι → ℤ) [DecidableEq ι] : Matrix ι ι ℝ :=
  Matrix.of fun j k => if j = k then 0 else 1 / ((l j - l k : ℤ) : ℝ)

/-- **Hilbert's inequality, operator form**: for distinct integers `l_j` the matrix
`(1/(l_j - l_k))_{j ≠ k}` has `L²` operator norm at most `π`. -/
theorem hilbMatrix_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] {l : ι → ℤ}
    (hl : Function.Injective l) : ‖hilbMatrix l‖ ≤ π := by
  refine l2_opNorm_le_of_mulVec _ Real.pi_pos.le
    (sqrt_sumsq_mulVec_le_of_bilinear _ Real.pi_pos.le fun x y => ?_)
  have e : ((∑ i, y i * (hilbMatrix l).mulVec x i : ℝ) : ℂ)
      = hilbForm l (fun j => (y j : ℂ)) (fun k => (x k : ℂ)) := by
    simp only [hilbForm, Matrix.mulVec, dotProduct, hilbMatrix, Matrix.of_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · simp
    · simp only [Complex.conj_ofReal]; push_cast; ring
  have h := hilbForm_norm_le hl (fun j => (y j : ℂ)) (fun k => (x k : ℂ))
  rw [← e, Complex.norm_real, Real.norm_eq_abs] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  calc _ ≤ |∑ i, y i * (hilbMatrix l).mulVec x i| := le_abs_self _
    _ ≤ _ := h
    _ = _ := by ring

/-- Finite sums of `1/d²` over nonzero integers are at most `4`. -/
lemma sum_inv_sq_int_le (T : Finset ℤ) (hT : (0 : ℤ) ∉ T) :
    ∑ d ∈ T, 1 / (d : ℝ) ^ 2 ≤ 4 := by
  set N := T.sup Int.natAbs + 1 with hN
  have hsub : T ⊆ (Finset.Ioo 0 N).image (fun n : ℕ => (n : ℤ))
      ∪ (Finset.Ioo 0 N).image (fun n : ℕ => -(n : ℤ)) := by
    intro d hd
    have hd0 : d ≠ 0 := fun h => hT (h ▸ hd)
    have hlt : d.natAbs < N := Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hd)
    have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
    rcases Int.natAbs_eq d with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d.natAbs, Finset.mem_Ioo.mpr ⟨hpos, hlt⟩, h.symm⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨d.natAbs, Finset.mem_Ioo.mpr ⟨hpos, hlt⟩, by omega⟩)
  have hI : ∑ n ∈ Finset.Ioo 0 N, 1 / ((n : ℕ) : ℝ) ^ 2 ≤ 2 := by
    have := sum_Ioo_inv_sq_le (α := ℝ) 0 N
    simpa [one_div] using this
  have hnn : ∀ s : Finset ℤ, 0 ≤ ∑ d ∈ s, 1 / (d : ℝ) ^ 2 := fun s =>
    Finset.sum_nonneg fun d _ => by positivity
  calc ∑ d ∈ T, 1 / (d : ℝ) ^ 2
      ≤ ∑ d ∈ ((Finset.Ioo 0 N).image (fun n : ℕ => (n : ℤ))
        ∪ (Finset.Ioo 0 N).image (fun n : ℕ => -(n : ℤ))), 1 / (d : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by positivity
    _ ≤ ∑ d ∈ (Finset.Ioo 0 N).image (fun n : ℕ => (n : ℤ)), 1 / (d : ℝ) ^ 2
        + ∑ d ∈ (Finset.Ioo 0 N).image (fun n : ℕ => -(n : ℤ)), 1 / (d : ℝ) ^ 2 := by
        have := Finset.sum_union_inter (s₁ := (Finset.Ioo 0 N).image (fun n : ℕ => (n : ℤ)))
          (s₂ := (Finset.Ioo 0 N).image (fun n : ℕ => -(n : ℤ))) (f := fun d : ℤ => 1 / (d : ℝ) ^ 2)
        linarith only [this, hnn (((Finset.Ioo 0 N).image (fun n : ℕ => (n : ℤ))) ∩
          ((Finset.Ioo 0 N).image (fun n : ℕ => -(n : ℤ))))]
    _ ≤ 2 + 2 := by
        rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
          Finset.sum_image (fun a _ b _ h => by simpa using h)]
        simp only [Int.cast_natCast, Int.cast_neg, neg_sq]
        linarith only [hI]
    _ = 4 := by norm_num

/-- Row/column sums of `1/(p_j - p_k)²` over `k ≠ a` for distinct integers `p` are at most `4`. -/
lemma sum_inv_sq_injective_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℤ}
    (hp : Function.Injective p) (a : ι) :
    ∑ k, (if k = a then 0 else 1 / ((p k - p a : ℤ) : ℝ) ^ 2) ≤ 4 := by
  have h := sum_inv_sq_int_le ((Finset.univ.erase a).image fun k => p k - p a) (by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_and]
    intro k hk h
    exact hk (hp (sub_eq_zero.mp h)))
  rw [Finset.sum_image (fun i _ j _ h => hp (by simpa using h))] at h
  have e : ∑ k, (if k = a then (0 : ℝ) else 1 / ((p k - p a : ℤ) : ℝ) ^ 2)
      = ∑ k ∈ Finset.univ.erase a, 1 / ((p k - p a : ℤ) : ℝ) ^ 2 := by
    refine (Finset.sum_erase Finset.univ (a := a)
      (f := fun k => if k = a then (0 : ℝ) else 1 / ((p k - p a : ℤ) : ℝ) ^ 2) (by simp)).symm.trans ?_
    exact Finset.sum_congr rfl fun k hk => by simp only [Finset.ne_of_mem_erase hk, ↓reduceIte]
  rw [e]
  exact h

/-! ### Separated inverse-gap kernels -/

section Separated

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse-gap kernel `K_jk = h/(X_j - X_k)` for `j ≠ k`, `K_jj = 0`. -/
def inverseGapKernel (X : ι → ℝ) (h : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j k => if j = k then 0 else h / (X j - X k)

lemma abs_inv_sub_inv_le {u w d : ℝ} (hd : 1 ≤ d) (hu : 2 * d ≤ |u|) (hw : d ≤ |w|)
    (hr : |w - u| ≤ 1) : |1 / u - 1 / w| ≤ 1 / (2 * d ^ 2) := by
  have hu0 : 0 < |u| := by linarith only [hu, hd]
  have hw0 : 0 < |w| := by linarith only [hw, hd]
  have hu' : u ≠ 0 := abs_pos.mp hu0
  have hw' : w ≠ 0 := abs_pos.mp hw0
  rw [show 1 / u - 1 / w = (w - u) / (u * w) by field_simp, abs_div, abs_mul]
  have h2 : 2 * d ^ 2 ≤ |u| * |w| := by nlinarith only [hu, hw, hd]
  calc |w - u| / (|u| * |w|) ≤ 1 / (|u| * |w|) := by gcongr
    _ ≤ 1 / (2 * d ^ 2) := one_div_le_one_div_of_le (by positivity) h2

/-- **Separated inverse-gap kernels** (Paper J `lem:thb-hilbert`, case `β = 0`), general form.
Let `p : ι → ℤ` be injective ("positions") and `X : ι → ℝ` satisfy
`c h |p_j - p_k| ≤ |X_j - X_k|`. Then `‖(h/(X_j - X_k))_{j≠k}‖ ≤ (2π + 4)/c`. -/
theorem separated_inverse_gap_norm_of_injective {p : ι → ℤ} (hp : Function.Injective p)
    (X : ι → ℝ) {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hX : ∀ j k, c * h * |((p j : ℝ) - p k)| ≤ |X j - X k|) :
    ‖inverseGapKernel X h‖ ≤ (2 * π + 4) / c := by
  have hch : 0 < c * h := mul_pos hc hh
  set v : ι → ℝ := fun j => 2 * X j / (c * h) with hv
  set l : ι → ℤ := fun j => round (v j) with hl
  -- pairwise estimates for `j ≠ k`
  have hd1 : ∀ j k, j ≠ k → (1 : ℝ) ≤ |((p j : ℝ) - p k)| := fun j k hjk => by
    have : p j - p k ≠ 0 := sub_ne_zero.mpr fun h' => hjk (hp h')
    have := Int.one_le_abs this
    exact_mod_cast this
  have hvd : ∀ j k, 2 * |((p j : ℝ) - p k)| ≤ |v j - v k| := fun j k => by
    have e : v j - v k = 2 * (X j - X k) / (c * h) := by simp only [hv]; ring
    rw [e, abs_div, abs_mul, abs_of_pos hch, abs_two, le_div_iff₀ hch]
    nlinarith only [hX j k]
  have hlr : ∀ j k, |((l j - l k : ℤ) : ℝ) - (v j - v k)| ≤ 1 := fun j k => by
    have h1 := abs_sub_round (v j)
    have h2 := abs_sub_round (v k)
    rw [abs_le] at h1 h2 ⊢
    simp only [hl]; push_cast
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hld : ∀ j k, j ≠ k → |((p j : ℝ) - p k)| ≤ |((l j - l k : ℤ) : ℝ)| := fun j k hjk => by
    have h1 := hd1 j k hjk
    have h2 := hvd j k
    have h3 := hlr j k
    have h4 : |v j - v k| - 1 ≤ |((l j - l k : ℤ) : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (v j - v k) ((l j - l k : ℤ) : ℝ)
      rw [abs_sub_comm (v j - v k)] at this
      linarith only [this, h3]
    linarith only [h1, h2, h4]
  have hli : Function.Injective l := fun j k hjk => by
    by_contra hne
    have h2 := hld j k hne
    have h1 := hd1 j k hne
    have h3 : ((l j - l k : ℤ) : ℝ) = 0 := by rw [sub_eq_zero.mpr hjk]; simp
    rw [h3, abs_zero] at h2
    linarith only [h1, h2]
  -- the splitting `K = (2/c) L + E`
  set E : Matrix ι ι ℝ := inverseGapKernel X h - (2 / c) • hilbMatrix l with hE
  have hK : inverseGapKernel X h = (2 / c) • hilbMatrix l + E := by simp [hE]
  have hEb : ∀ j k, |E j k| ≤ if j = k then 0 else (1 / c) * (1 / ((p j - p k : ℤ) : ℝ) ^ 2) := by
    intro j k
    by_cases hjk : j = k
    · simp [hE, hjk, inverseGapKernel, hilbMatrix]
    · simp only [hjk, ↓reduceIte]
      have hX0 : X j - X k ≠ 0 := by
        have := hX j k
        have h1 := hd1 j k hjk
        intro h0
        rw [h0, abs_zero] at this
        nlinarith only [this, h1, hch]
      have hv0 : v j - v k ≠ 0 := by
        have := hvd j k
        have h1 := hd1 j k hjk
        intro h0; rw [h0, abs_zero] at this; linarith only [this, h1]
      have hEjk : E j k = (2 / c) * (1 / (v j - v k) - 1 / ((l j - l k : ℤ) : ℝ)) := by
        have e : v j - v k = 2 * (X j - X k) / (c * h) := by simp only [hv]; ring
        simp only [hE, inverseGapKernel, hilbMatrix, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.of_apply, hjk, ↓reduceIte, smul_eq_mul, e]
        field_simp
      rw [hEjk, abs_mul, abs_of_pos (by positivity : 0 < 2 / c)]
      have := abs_inv_sub_inv_le (hd1 j k hjk) (hvd j k) (hld j k hjk) (hlr j k)
      have hsq : ((p j - p k : ℤ) : ℝ) ^ 2 = |((p j : ℝ) - p k)| ^ 2 := by push_cast; rw [sq_abs]
      rw [hsq]
      calc 2 / c * |1 / (v j - v k) - 1 / ((l j - l k : ℤ) : ℝ)|
          ≤ 2 / c * (1 / (2 * |((p j : ℝ) - p k)| ^ 2)) := by gcongr
        _ = _ := by field_simp
  have hrow : ∀ j, ∑ k, |E j k| ≤ 4 / c := fun j => by
    calc ∑ k, |E j k| ≤ ∑ k, (if j = k then 0 else (1 / c) * (1 / ((p j - p k : ℤ) : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun k _ => hEb j k
      _ = (1 / c) * ∑ k, (if k = j then 0 else 1 / ((p k - p j : ℤ) : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkj : k = j
          · simp [hkj]
          · simp only [Ne.symm hkj, hkj, ↓reduceIte]
            have : ((p j - p k : ℤ) : ℝ) ^ 2 = ((p k - p j : ℤ) : ℝ) ^ 2 := by push_cast; ring
            rw [this]
      _ ≤ (1 / c) * 4 := by
          gcongr
          exact sum_inv_sq_injective_le hp j
      _ = 4 / c := by ring
  have hcol : ∀ k, ∑ j, |E j k| ≤ 4 / c := fun k => by
    calc ∑ j, |E j k| ≤ ∑ j, (if j = k then 0 else (1 / c) * (1 / ((p j - p k : ℤ) : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun j _ => hEb j k
      _ = (1 / c) * ∑ j, (if j = k then 0 else 1 / ((p j - p k : ℤ) : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjk : j = k
          · simp [hjk]
          · simp only [hjk, ↓reduceIte]
      _ ≤ (1 / c) * 4 := by
          gcongr
          exact sum_inv_sq_injective_le hp k
      _ = 4 / c := by ring
  have hEn : ‖E‖ ≤ 4 / c := by
    have := schur_test E (by positivity) (by positivity) hrow hcol
    rwa [← sq, Real.sqrt_sq (by positivity)] at this
  rw [hK]
  calc ‖(2 / c) • hilbMatrix l + E‖ ≤ ‖(2 / c) • hilbMatrix l‖ + ‖E‖ := norm_add_le _ _
    _ ≤ 2 / c * π + 4 / c := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        gcongr
        exact hilbMatrix_norm_le hli
    _ = (2 * π + 4) / c := by ring

/-- **Paper J `lem:thb-hilbert`, case `β = 0`.** Let `X_0 > ⋯ > X_N` with `X_j - X_{j+1} ≥ c h`,
where `c, h > 0`. Then the matrix `K_jk = h/(X_j - X_k)` (`j ≠ k`), `K_jj = 0`, satisfies
`‖K‖ ≤ (2π + 4)/c`. The gap hypothesis forces strict decrease. -/
theorem separated_inverse_gap_norm {N : ℕ} (X : Fin (N + 1) → ℝ) {c h : ℝ} (hc : 0 < c)
    (hh : 0 < h) (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) :
    ‖(Matrix.of fun j k : Fin (N + 1) => if j = k then 0 else h / (X j - X k) : Matrix _ _ ℝ)‖
      ≤ (2 * π + 4) / c := by
  have hanti : Antitone fun j : Fin (N + 1) => X j + c * h * (j : ℕ) := by
    rw [Fin.antitone_iff_succ_le]
    intro j
    have := hX j
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    linarith only [this]
  have hord : ∀ j k : Fin (N + 1), j ≤ k →
      c * h * |(((j : ℕ) : ℤ) : ℝ) - (((k : ℕ) : ℤ) : ℝ)| ≤ |X j - X k| := by
    intro j k hjk
    have h1 : X k + c * h * ((k : ℕ) : ℝ) ≤ X j + c * h * ((j : ℕ) : ℝ) := hanti hjk
    have h2 : ((j : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hjk
    have h3 : 0 ≤ c * h * (((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) :=
      mul_nonneg (mul_pos hc hh).le (by linarith only [h2])
    simp only [Int.cast_natCast]
    rw [abs_of_nonpos (by linarith only [h2]), abs_of_nonneg (by linarith only [h1, h3])]
    linarith only [h1]
  have := separated_inverse_gap_norm_of_injective (p := fun j : Fin (N + 1) => ((j : ℕ) : ℤ))
    (fun a b hab => Fin.ext (by simpa using hab)) X hc hh (fun j k => by
      rcases le_total j k with hjk | hjk
      · exact hord j k hjk
      · have := hord k j hjk
        rwa [abs_sub_comm (X k), abs_sub_comm] at this)
  exact this

end Separated

/-- info: 'FormalResearch.MatrixAnalysis.hilbert_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.hilbert_inequality

/-- info: 'FormalResearch.MatrixAnalysis.hilbForm_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.hilbForm_norm_le

/-- info: 'FormalResearch.MatrixAnalysis.hilbMatrix_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.hilbMatrix_norm_le

/-- info: 'FormalResearch.MatrixAnalysis.schur_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.schur_test

/-- info: 'FormalResearch.MatrixAnalysis.separated_inverse_gap_norm_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.separated_inverse_gap_norm_of_injective

/-- info: 'FormalResearch.MatrixAnalysis.separated_inverse_gap_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.separated_inverse_gap_norm

end

end FormalResearch.MatrixAnalysis
