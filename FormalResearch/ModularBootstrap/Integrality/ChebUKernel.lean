module

public import FormalResearch.ModularBootstrap.Integrality.ChebAtoms
public import FormalResearch.ModularBootstrap.Integrality.MidpointGrid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# A bounded density reproducing point evaluations of polynomials (the `U`-kernel)

Tool for `int:hb-integer` (`integrality.tex`, Theorem INT-3HB, proof, "A wide initial cell"): the
fractional parts of the masses at the prescribed Hermite--Biehler sites, which lie *outside* the
wide ray cell, are moved into the cell as a signed density with the same polynomial moments.

For `x₀ ∈ ℝ` and `M ∈ ℕ` the density on `[-1, 1]`
`uKernel M x₀ x = (2/π) √(1-x²) ∑_{k ≤ M} U_k(x₀) U_k(x)`
(Chebyshev polynomials of the second kind, orthogonal for the weight `√(1-x²)`) satisfies

* `integral_uKernel_poly`: `∫_{-1}^1 P · uKernel M x₀ = P(x₀)` for every polynomial `P` of degree `≤ M`;
* `abs_uKernel_le`: `|uKernel M x₀ x| ≤ (2/π) ∑_{k ≤ M} |U_k(x₀)|` on `[-1,1]` (the boundedness is
  the point of the weight `√(1-x²)`: the first-kind kernel has endpoint singularities);
* `abs_U_neg_cosh_le`: `|U_k(-cosh φ)| ≤ (k+1) e^{kφ}`, `φ ≥ 0`, the growth of the kernel at a site at
  hyperbolic distance `φ` outside the cell.

All statements are **proved**.
-/

@[expose] public section

open Real Finset MeasureTheory Polynomial

namespace FormalResearch.ModularBootstrap.Integrality

/-- `∫_0^π cos(kθ) dθ = π` for `k = 0` and `0` otherwise (`k ∈ ℤ`). -/
lemma integral_cos_int_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) = if k = 0 then π else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    simp only [hk, ↓reduceIte]
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hk', integral_cos]
    simp [sin_int_mul_pi]

/-- `∫_0^π sin(aθ) sin(bθ) dθ = π/2 · δ_{ab}` for positive integers `a, b`. -/
lemma integral_sin_nat_mul_sin_nat (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ θ in (0 : ℝ)..π, sin ((a : ℝ) * θ) * sin ((b : ℝ) * θ) = if a = b then π / 2 else 0 := by
  have hpt : ∀ θ : ℝ, sin ((a : ℝ) * θ) * sin ((b : ℝ) * θ) =
      (cos ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * θ) - cos ((((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * θ)) / 2 := by
    intro θ
    have h := cos_sub ((a : ℝ) * θ) ((b : ℝ) * θ)
    have h2 := cos_add ((a : ℝ) * θ) ((b : ℝ) * θ)
    push_cast
    rw [show ((a : ℝ) - b) * θ = (a : ℝ) * θ - (b : ℝ) * θ by ring,
      show ((a : ℝ) + b) * θ = (a : ℝ) * θ + (b : ℝ) * θ by ring, h, h2]
    ring
  simp_rw [hpt]
  have hi1 : IntervalIntegrable (fun θ : ℝ => cos ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * θ))
      MeasureTheory.volume 0 π := (by fun_prop : Continuous fun θ : ℝ =>
        cos ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * θ)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => cos ((((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * θ))
      MeasureTheory.volume 0 π := (by fun_prop : Continuous fun θ : ℝ =>
        cos ((((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * θ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2,
    integral_cos_int_mul, integral_cos_int_mul]
  have hne : ((a : ℤ) + (b : ℤ)) ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  by_cases hab : a = b
  · subst hab
    simp
  · have : ((a : ℤ) - (b : ℤ)) ≠ 0 := by omega
    simp [this, hab]

/-- `U_k(cos θ) sin θ = sin((k+1)θ)`. -/
lemma U_cos_mul_sin (k : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (cos θ) * sin θ = sin (((k : ℝ) + 1) * θ) := by
  have := Polynomial.Chebyshev.U_real_cos θ (k : ℤ)
  simp_all

/-- Orthogonality of `U_j, U_k` for the weight `√(1-x²)`. -/
lemma integral_U_mul_U_sqrt (j k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x * √(1 - x ^ 2) =
      if j = k then π / 2 else 0 := by
  rw [integral_comp_cos (g := fun x => (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x *
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x * √(1 - x ^ 2))
    (by have := (Polynomial.Chebyshev.U ℝ (j : ℤ)).continuous
        have := (Polynomial.Chebyshev.U ℝ (k : ℤ)).continuous
        fun_prop)]
  have hpt : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
      (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (cos θ) *
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (cos θ) * √(1 - cos θ ^ 2) * sin θ =
        sin (((j + 1 : ℕ) : ℝ) * θ) * sin (((k + 1 : ℕ) : ℝ) * θ) := by
    intro θ hθ
    rw [Set.uIcc_of_le pi_pos.le] at hθ
    have hs : √(1 - cos θ ^ 2) = sin θ := by
      rw [← sin_sq, Real.sqrt_sq (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
    rw [hs]
    have h1 := U_cos_mul_sin j θ
    have h2 := U_cos_mul_sin k θ
    push_cast
    calc _ = ((Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (cos θ) * sin θ) *
          ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (cos θ) * sin θ) := by ring
      _ = _ := by rw [h1, h2]
  rw [intervalIntegral.integral_congr hpt,
    integral_sin_nat_mul_sin_nat (j + 1) (k + 1) (by omega) (by omega)]
  simp

/-- The `U`-kernel density on `[-1,1]` reproducing point evaluation at `x₀` on polynomials of degree
`≤ M` for the Lebesgue measure. -/
noncomputable def uKernel (M : ℕ) (x₀ x : ℝ) : ℝ :=
  2 / π * √(1 - x ^ 2) *
    ∑ k ∈ range (M + 1), (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x₀ *
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x

lemma continuous_uKernel (M : ℕ) (x₀ : ℝ) : Continuous (uKernel M x₀) := by
  unfold uKernel
  have : ∀ k : ℕ, Continuous fun x : ℝ => (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x :=
    fun k => (Polynomial.Chebyshev.U ℝ (k : ℤ)).continuous
  fun_prop

/-- Reproduction of the `U`-basis: `∫_{-1}^1 U_j · uKernel M x₀ = U_j(x₀)` for `j ≤ M`. -/
lemma integral_U_uKernel {M j : ℕ} (hj : j ≤ M) (x₀ : ℝ) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x * uKernel M x₀ x =
      (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x₀ := by
  have hpt : ∀ x : ℝ, (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x * uKernel M x₀ x =
      ∑ k ∈ range (M + 1), (2 / π * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x₀) *
        ((Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x *
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x * √(1 - x ^ 2)) := by
    intro x
    unfold uKernel
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hpt]
  have hint : ∀ k ∈ range (M + 1), IntervalIntegrable (fun x : ℝ =>
      (2 / π * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x₀) *
        ((Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x *
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x * √(1 - x ^ 2))) MeasureTheory.volume (-1) 1 := by
    intro k _
    refine Continuous.intervalIntegrable ?_ _ _
    have := (Polynomial.Chebyshev.U ℝ (j : ℤ)).continuous
    have := (Polynomial.Chebyshev.U ℝ (k : ℤ)).continuous
    fun_prop
  rw [intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_const_mul, integral_U_mul_U_sqrt]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    field_simp
  · intro k _ hkj
    simp [Ne.symm hkj]
  · intro h
    exact absurd (mem_range.2 (by omega)) h


/-- `T_{m+2} = (U_{m+2} - U_m)/2`. -/
lemma T_eval_add_two (m : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ)).eval x =
      ((Polynomial.Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ)).eval x -
        (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x) / 2 := by
  have h := Polynomial.Chebyshev.U_eq_two_mul_T_add_U (R := ℝ) (m : ℤ)
  have h2 := congrArg (Polynomial.eval x) h
  simp only [eval_add, eval_mul, eval_ofNat] at h2
  push_cast
  linarith

/-- **Reproduction of point evaluations**: for a polynomial `P` of degree `≤ M`,
`∫_{-1}^1 P · uKernel M x₀ = P(x₀)`. -/
theorem integral_uKernel_poly {M : ℕ} (x₀ : ℝ) (P : ℝ[X]) (hP : P.degree ≤ M) :
    ∫ x in (-1 : ℝ)..1, P.eval x * uKernel M x₀ x = P.eval x₀ := by
  have hc : ∀ j : ℕ, Continuous fun x : ℝ =>
      (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x * uKernel M x₀ x := fun j =>
    ((Polynomial.Chebyshev.U ℝ (j : ℤ)).continuous).mul (continuous_uKernel M x₀)
  -- first the Chebyshev polynomials `T_m`, `m ≤ M`
  have hT : ∀ m : ℕ, m ≤ M →
      ∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x * uKernel M x₀ x =
        (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x₀ := by
    intro m hm
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · interval_cases m
      · simpa using integral_U_uKernel (Nat.zero_le _) x₀
      · have h1 := integral_U_uKernel (M := M) (j := 1) hm x₀
        have e : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval x * uKernel M x₀ x =
            ((Polynomial.Chebyshev.U ℝ ((1 : ℕ) : ℤ)).eval x * uKernel M x₀ x) / 2 := fun x => by
          simp [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.U_one]
          ring
        simp_rw [e]
        rw [intervalIntegral.integral_div, h1]
        simp [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.U_one]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have e : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ)).eval x * uKernel M x₀ x =
          ((Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ)).eval x * uKernel M x₀ x -
            (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x * uKernel M x₀ x) / 2 := fun x => by
        rw [T_eval_add_two]; ring
      simp_rw [e]
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_sub ((hc (k + 2)).intervalIntegrable _ _)
          ((hc k).intervalIntegrable _ _),
        integral_U_uKernel hm x₀, integral_U_uKernel (by omega) x₀, T_eval_add_two]
  obtain ⟨a, ha⟩ := exists_chebyshev_expansion M P hP
  rw [ha]
  simp only [eval_finsetSum, eval_mul, eval_C]
  simp_rw [Finset.sum_mul]
  have hint : ∀ m ∈ range (M + 1), IntervalIntegrable (fun x : ℝ =>
      a m * (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x * uKernel M x₀ x) MeasureTheory.volume (-1) 1 := by
    intro m _
    refine Continuous.intervalIntegrable ?_ _ _
    have := (Polynomial.Chebyshev.T ℝ (m : ℤ)).continuous
    have := continuous_uKernel M x₀
    fun_prop
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∀ x : ℝ, a m * (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x * uKernel M x₀ x =
      a m * ((Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x * uKernel M x₀ x) := fun x => by ring
  simp_rw [this, intervalIntegral.integral_const_mul]
  rw [hT m (by have := mem_range.1 hm; omega)]


/-- On `[-1,1]`, `√(1-x²) U_k(x)` is bounded by `1`. -/
lemma abs_sqrt_mul_U_le (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |√(1 - x ^ 2) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x| ≤ 1 := by
  have hx' := abs_le.1 hx
  have hcos : cos (arccos x) = x := cos_arccos hx'.1 hx'.2
  have hsin : sin (arccos x) = √(1 - x ^ 2) := sin_arccos x
  have h := U_cos_mul_sin k (arccos x)
  rw [hcos, hsin] at h
  rw [mul_comm, h]
  exact abs_sin_le_one _

/-- **The kernel is bounded** on `[-1,1]`: `|uKernel M x₀ x| ≤ (2/π) ∑_{k ≤ M} |U_k(x₀)|`. -/
lemma abs_uKernel_le (M : ℕ) (x₀ : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    |uKernel M x₀ x| ≤ 2 / π * ∑ k ∈ range (M + 1), |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x₀| := by
  have hpt : uKernel M x₀ x = 2 / π * ∑ k ∈ range (M + 1),
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x₀ *
        (√(1 - x ^ 2) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) := by
    unfold uKernel
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hpt, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  calc _ ≤ |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x₀| * 1 :=
        mul_le_mul_of_nonneg_left (abs_sqrt_mul_U_le k hx) (abs_nonneg _)
    _ = _ := mul_one _

lemma cosh_le_exp_of_nonneg {y : ℝ} (hy : 0 ≤ y) : cosh y ≤ exp y := by
  rw [cosh_eq]
  have : exp (-y) ≤ exp y := exp_le_exp.2 (by linarith)
  linarith

/-- `sinh((k+1)φ) ≤ (k+1) e^{kφ} sinh φ` for `φ ≥ 0`. -/
lemma sinh_succ_mul_le (k : ℕ) {φ : ℝ} (hφ : 0 ≤ φ) :
    sinh (((k : ℝ) + 1) * φ) ≤ ((k : ℝ) + 1) * exp ((k : ℝ) * φ) * sinh φ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : 0 ≤ sinh φ := sinh_nonneg_iff.2 hφ
    have hch : cosh φ ≤ exp φ := cosh_le_exp_of_nonneg hφ
    have hch2 : cosh (((k : ℝ) + 1) * φ) ≤ exp (((k : ℝ) + 1) * φ) :=
      cosh_le_exp_of_nonneg (by positivity)
    have hadd : sinh ((((k + 1 : ℕ) : ℝ) + 1) * φ) =
        sinh (((k : ℝ) + 1) * φ) * cosh φ + cosh (((k : ℝ) + 1) * φ) * sinh φ := by
      rw [← sinh_add]; congr 1; push_cast; ring
    have hexp1 : exp ((k : ℝ) * φ) * exp φ = exp (((k : ℝ) + 1) * φ) := by
      rw [← exp_add]; congr 1; ring
    have hcosh_nn : 0 ≤ cosh φ := (cosh_pos φ).le
    rw [hadd]
    push_cast
    calc sinh (((k : ℝ) + 1) * φ) * cosh φ + cosh (((k : ℝ) + 1) * φ) * sinh φ
        ≤ (((k : ℝ) + 1) * exp ((k : ℝ) * φ) * sinh φ) * exp φ +
          exp (((k : ℝ) + 1) * φ) * sinh φ := by
          gcongr
      _ = (((k : ℝ) + 1) + 1) * exp (((k : ℝ) + 1) * φ) * sinh φ := by
          rw [← hexp1]; ring

/-- **Growth of `U_k` outside `[-1,1]`**: `|U_k(-cosh φ)| ≤ (k+1) e^{kφ}` for `φ > 0`. -/
lemma abs_U_neg_cosh_le (k : ℕ) {φ : ℝ} (hφ : 0 < φ) :
    |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (-cosh φ)| ≤ ((k : ℝ) + 1) * exp ((k : ℝ) * φ) := by
  have hs : 0 < sinh φ := sinh_pos_iff.2 hφ
  have h := Polynomial.Chebyshev.U_real_cosh φ (k : ℤ)
  have hU : (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (cosh φ) =
      sinh (((k : ℝ) + 1) * φ) / sinh φ := by
    rw [eq_div_iff hs.ne']
    simp
  have hnn : 0 ≤ (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (cosh φ) := by
    rw [hU]; exact div_nonneg (sinh_nonneg_iff.2 (by positivity)) hs.le
  have habs : ∀ u : ℤˣ, |((u : ℤ) : ℝ)| = 1 := by
    intro u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hU1 : |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (-cosh φ)| =
      |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (cosh φ)| := by
    rw [Polynomial.Chebyshev.U_eval_neg, abs_mul]
    have := habs (k : ℤ).negOnePow
    rw [this, one_mul]
  rw [hU1, abs_of_nonneg hnn, hU, div_le_iff₀ hs]
  calc sinh (((k : ℝ) + 1) * φ) ≤ ((k : ℝ) + 1) * exp ((k : ℝ) * φ) * sinh φ :=
        sinh_succ_mul_le k hφ.le


/-- **Sup bound of the kernel at a site outside the cell**: for `x₀ = -cosh φ`, `φ > 0`, and
`|x| ≤ 1`, `|uKernel M x₀ x| ≤ (2/π)(M+1)² e^{Mφ}`. -/
theorem abs_uKernel_neg_cosh_le (M : ℕ) {φ : ℝ} (hφ : 0 < φ) {x : ℝ} (hx : |x| ≤ 1) :
    |uKernel M (-cosh φ) x| ≤ 2 / π * (((M : ℝ) + 1) ^ 2 * exp ((M : ℝ) * φ)) := by
  refine (abs_uKernel_le M _ hx).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ∑ k ∈ range (M + 1), |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (-cosh φ)|
      ≤ ∑ k ∈ range (M + 1), (((M : ℝ) + 1) * exp ((M : ℝ) * φ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkM : (k : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hk)
        refine (abs_U_neg_cosh_le k hφ).trans ?_
        gcongr
    _ = ((M : ℝ) + 1) ^ 2 * exp ((M : ℝ) * φ) := by
        simp; ring


/-- `cosh φ ≥ 1 + φ²/4` for `φ ≥ 0`. -/
lemma one_add_sq_div_four_le_cosh {φ : ℝ} (hφ : 0 ≤ φ) : 1 + φ ^ 2 / 4 ≤ cosh φ := by
  rw [cosh_eq]
  have h1 := Real.quadratic_le_exp_of_nonneg hφ
  have h2 : 1 - φ ≤ exp (-φ) := by linarith [Real.add_one_le_exp (-φ)]
  linarith

/-- `arcosh (1 + y) ≤ 2 √y` for `y ≥ 0`. -/
lemma arcosh_one_add_le {y : ℝ} (hy : 0 ≤ y) : arcosh (1 + y) ≤ 2 * √y := by
  have h1 : (1 : ℝ) ≤ 1 + y := by linarith
  have hφ0 := arcosh_nonneg h1
  have hc := cosh_arcosh h1
  have := one_add_sq_div_four_le_cosh hφ0
  rw [hc] at this
  have hsq : arcosh (1 + y) ^ 2 ≤ (2 * √y) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hy]; nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- The `U`-kernel density transported to a cell `[u, v]`. -/
noncomputable def cellKernel (M : ℕ) (u v z t : ℝ) : ℝ :=
  2 / (v - u) * uKernel M ((2 * z - (u + v)) / (v - u)) ((2 * t - (u + v)) / (v - u))

lemma continuous_cellKernel (M : ℕ) (u v z : ℝ) : Continuous (cellKernel M u v z) := by
  unfold cellKernel
  have := continuous_uKernel M ((2 * z - (u + v)) / (v - u))
  fun_prop

/-- **Reproduction of point evaluations on a cell**: for `u < v` and a polynomial `P` of degree `≤ M`,
`∫_u^v P(t) cellKernel M u v z t dt = P(z)`, for every `z ∈ ℝ`. -/
theorem integral_cellKernel_poly {M : ℕ} {u v : ℝ} (huv : u < v) (z : ℝ) (P : ℝ[X])
    (hP : P.degree ≤ M) :
    ∫ t in u..v, P.eval t * cellKernel M u v z t = P.eval z := by
  have hvu : v - u ≠ 0 := (sub_pos.2 huv).ne'
  set h : ℝ := (v - u) / 2 with hh
  set m : ℝ := (u + v) / 2 with hm
  have hh0 : 0 < h := by rw [hh]; linarith
  set Q : ℝ[X] := P.comp (C h * X + C m) with hQ
  have hQdeg : Q.degree ≤ M := by
    have h1 : P.natDegree ≤ M := natDegree_le_of_degree_le hP
    have h2 : (C h * X + C m : ℝ[X]).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (natDegree_C_mul_le _ _).trans (by simp)
    have h3 : Q.natDegree ≤ M := by
      rw [hQ]
      refine (natDegree_comp_le).trans ?_
      calc P.natDegree * (C h * X + C m : ℝ[X]).natDegree ≤ M * 1 := Nat.mul_le_mul h1 h2
        _ = M := mul_one M
    exact degree_le_of_natDegree_le h3
  set α : ℝ := 2 / (v - u) with hα
  set β : ℝ := -(u + v) / (v - u) with hβ
  have hα0 : α ≠ 0 := by rw [hα]; exact div_ne_zero two_ne_zero hvu
  have hx : ∀ t : ℝ, (2 * t - (u + v)) / (v - u) = α * t + β := fun t => by
    rw [hα, hβ]; field_simp; ring
  have hξ : (2 * z - (u + v)) / (v - u) = α * z + β := hx z
  have hP_eq : ∀ t : ℝ, P.eval t = Q.eval (α * t + β) := fun t => by
    rw [hQ, eval_comp]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    congr 1
    rw [hα, hβ, hh, hm]; field_simp; ring
  have hint : ∀ t : ℝ, P.eval t * cellKernel M u v z t =
      (fun x : ℝ => α * (Q.eval x * uKernel M (α * z + β) x)) (α * t + β) := fun t => by
    simp only [cellKernel, hx t, hξ, hP_eq t]
    rw [← hα]; ring
  rw [intervalIntegral.integral_congr (fun t _ => hint t),
    intervalIntegral.integral_comp_mul_add (f := fun x : ℝ => α * (Q.eval x * uKernel M (α * z + β) x)) hα0]
  have hl : α * u + β = -1 := by rw [hα, hβ]; field_simp; ring
  have hr : α * v + β = 1 := by rw [hα, hβ]; field_simp; ring
  rw [hl, hr, intervalIntegral.integral_const_mul, integral_uKernel_poly _ Q hQdeg, hP_eq z]
  simp only [smul_eq_mul]
  field_simp


/-- **Sup bound of the cell kernel at a site below the cell**: for `z < u < v` and `t ∈ [u, v]`,
`|cellKernel M u v z t| ≤ (2/(v-u)) (2/π) (M+1)² exp(2 M √(2(u-z)/(v-u)))`. -/
theorem abs_cellKernel_le (M : ℕ) {u v z : ℝ} (huv : u < v) (hz : z < u) {t : ℝ}
    (ht : t ∈ Set.Icc u v) :
    |cellKernel M u v z t| ≤ 2 / (v - u) * (2 / π * (((M : ℝ) + 1) ^ 2 *
      exp ((M : ℝ) * (2 * √(2 * (u - z) / (v - u)))))) := by
  have hvu : 0 < v - u := sub_pos.2 huv
  set y : ℝ := 2 * (u - z) / (v - u) with hy
  have hy0 : 0 < y := by rw [hy]; have : 0 < u - z := by linarith
                         positivity
  set φ : ℝ := arcosh (1 + y) with hφ
  have hφ0 : 0 < φ := arcosh_pos (by linarith)
  have hcosh : cosh φ = 1 + y := cosh_arcosh (by linarith)
  have hξ : (2 * z - (u + v)) / (v - u) = -cosh φ := by
    rw [hcosh, hy]; field_simp; ring
  have hx : |(2 * t - (u + v)) / (v - u)| ≤ 1 := by
    rw [abs_le, le_div_iff₀ hvu, div_le_iff₀ hvu]
    constructor <;> nlinarith [ht.1, ht.2]
  unfold cellKernel
  rw [hξ, abs_mul, abs_of_pos (by positivity : 0 < 2 / (v - u))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_uKernel_neg_cosh_le M hφ0 hx).trans ?_
  have hφle : φ ≤ 2 * √(2 * (u - z) / (v - u)) := by
    have := arcosh_one_add_le hy0.le
    exact this
  gcongr

/-- info: 'FormalResearch.ModularBootstrap.Integrality.integral_cellKernel_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_cellKernel_poly

/-- info: 'FormalResearch.ModularBootstrap.Integrality.abs_cellKernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_cellKernel_le

end FormalResearch.ModularBootstrap.Integrality
