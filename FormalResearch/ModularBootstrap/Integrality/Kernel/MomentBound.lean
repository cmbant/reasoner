module

public import FormalResearch.ModularBootstrap.Integrality.Kernel.BasicBound
public import FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra.CosineOrder
public import FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra.ExpTail
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Moment-decay bound `int:K-bound2` (Lemma INT-5A)

Paper: `CFT/modular_bootstrap/paper/integrality_lattice.tex`, Lemma INT-5A (`int:poinc`),
equation `int:K-bound2` (lines 68–71) and the second paragraph of *Bounds* (lines 94–100).

Reuses from `FiniteAlgebra`:
- `cosProductOrder` and `cosProductOrder_abs_le`,
- `exp_tail_le`.

Proved here:
1. **Cauchy-product identity for `cos A · cos D`** (`hasSum_cosProductOrder`):
   `HasSum (fun n => cosProductOrder n A D) (Real.cos A * Real.cos D)`.
2. **Polynomiality of the order-`n` kernel term** (`poincKernelOrderPoly`,
   `poincKernelOrderPoly_natDegree_le`, `poincKernelOrderPoly_eval`):
   for `|J| ≤ E` and `|J₀| ≤ E'`, `cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E')`
   equals `p.eval E'` for a real polynomial `p` of degree at most `n`.
3. **Cauchy–Schwarz argument bound** (`poincArgL_add_poincArgR_le`):
   `A_c(E') + D_c(E') ≤ 4π √(B E) / c` for `|J| ≤ E` and `|J₀| ≤ E' ≤ B`.
4. **Termwise integration of the cosine-product expansion** (`integral_poincKernel_eq_tsum`):
   commutation of `∫ · ∂η` and `∑' n` on compact a.e. support `[|J₀|, B]` via `integral_tsum`.
5. **Headline bound `int:K-bound2`** (`abs_poincOpSigned_le_moment`):
   if `η = ηp - ηm` is supported a.e. on `[|J₀|, B]` (`B ≥ 0`) and annihilates `(E')^j` for all
   `0 ≤ j < m` (`m ≥ 1`), then for `U > 0`, `r ≥ 1`, `|J| ≤ E`, `E ≤ U`,
   `|(K (ηp - ηm))(E, J)| ≤ 4 exp(4π r √(B U)) (r^{2m})⁻¹ (E / U)^m (ηp.real univ + ηm.real univ)`,
   together with corollaries for weighted measures `h · μ` (`abs_poincOpFunc_le_moment`) and
   two-piece measures `h · μ + g · ν` (`abs_poincOpAddFunc_le_moment`).
-/

@[expose] public section

open MeasureTheory Set Filter Finset Polynomial
open scoped BigOperators Real ENNReal Nat
open FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra

namespace FormalResearch.ModularBootstrap.Integrality.Kernel

/-! ## Cauchy-product identity for `cos A · cos D` -/

/-- Absolute summability of the Taylor series of `Real.cos x`. -/
lemma summable_norm_cos_term (x : ℝ) :
    Summable (fun n : ℕ => ‖(-1 : ℝ) ^ n * x ^ (2 * n) / ((2 * n) ! : ℝ)‖) := by
  have heq : (fun n : ℕ => ‖(-1 : ℝ) ^ n * x ^ (2 * n) / ((2 * n) ! : ℝ)‖) =
      fun n : ℕ => x ^ (2 * n) / ((2 * n) ! : ℝ) := by
    ext n
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, abs_pow, pow_mul, sq_abs, ← pow_mul]
  rw [heq]
  exact (Real.hasSum_cosh x).summable

/-- **Cauchy-product identity** (Lemma INT-5A, `int:poinc`, proof of `int:K-bound2`):
`∑_{n ≥ 0} cosProductOrder n A D = cos A · cos D`. -/
theorem hasSum_cosProductOrder (A D : ℝ) :
    HasSum (fun n : ℕ => cosProductOrder n A D) (Real.cos A * Real.cos D) := by
  have h := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_cos_term A) (summable_norm_cos_term D)
  rw [(Real.hasSum_cos A).tsum_eq, (Real.hasSum_cos D).tsum_eq] at h
  have hfun : (fun n : ℕ => ∑ a ∈ range (n + 1),
      ((-1 : ℝ) ^ a * A ^ (2 * a) / ((2 * a) ! : ℝ)) *
        ((-1 : ℝ) ^ (n - a) * D ^ (2 * (n - a)) / ((2 * (n - a)) ! : ℝ))) =
      fun n : ℕ => cosProductOrder n A D := by
    ext n
    unfold cosProductOrder
    apply Finset.sum_congr rfl
    intro a ha
    have hale : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hsign : (-1 : ℝ) ^ a * (-1 : ℝ) ^ (n - a) = (-1 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hale]
    calc ((-1 : ℝ) ^ a * A ^ (2 * a) / ((2 * a) ! : ℝ)) *
          ((-1 : ℝ) ^ (n - a) * D ^ (2 * (n - a)) / ((2 * (n - a)) ! : ℝ))
        = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ (n - a)) * (A ^ (2 * a) * D ^ (2 * (n - a))) /
            (((2 * a) ! : ℝ) * ((2 * (n - a)) ! : ℝ)) := by ring
      _ = (-1 : ℝ) ^ n * (A ^ (2 * a) * D ^ (2 * (n - a))) /
            (((2 * a) ! : ℝ) * ((2 * (n - a)) ! : ℝ)) := by rw [hsign]
  rwa [hfun] at h

/-- `cos A · cos D = ∑' n, cosProductOrder n A D`. -/
theorem cos_mul_cos_eq_tsum_cosProductOrder (A D : ℝ) :
    Real.cos A * Real.cos D = ∑' n : ℕ, cosProductOrder n A D :=
  (hasSum_cosProductOrder A D).tsum_eq.symm

/-! ## Polynomiality of the order-`n` kernel term in `E'` -/

/-- Explicit real polynomial representing the order-`n` part of `K_{c,E,J}(E')` in `E'`. -/
noncomputable def poincKernelOrderPoly (c : ℕ) (J0 : ℤ) (E : ℝ) (J : ℤ) (n : ℕ) : ℝ[X] :=
  ∑ a ∈ range (n + 1),
    Polynomial.C ((-1 : ℝ) ^ n / (((2 * a) ! : ℝ) * ((2 * (n - a)) ! : ℝ)) *
      ((2 * π / (c : ℝ)) ^ 2 * (E + (J : ℝ))) ^ a *
      ((2 * π / (c : ℝ)) ^ 2 * (E - (J : ℝ))) ^ (n - a)) *
    (Polynomial.X + Polynomial.C (J0 : ℝ)) ^ a *
    (Polynomial.X - Polynomial.C (J0 : ℝ)) ^ (n - a)

/-- The order-`n` polynomial has `natDegree ≤ n`. -/
theorem poincKernelOrderPoly_natDegree_le (c : ℕ) (J0 : ℤ) (E : ℝ) (J : ℤ) (n : ℕ) :
    (poincKernelOrderPoly c J0 E J n).natDegree ≤ n := by
  unfold poincKernelOrderPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
  have hale : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hdeg1 : ((Polynomial.X + Polynomial.C (J0 : ℝ)) ^ a).natDegree ≤ a := by
    calc ((Polynomial.X + Polynomial.C (J0 : ℝ)) ^ a).natDegree
        ≤ a * (Polynomial.X + Polynomial.C (J0 : ℝ)).natDegree := Polynomial.natDegree_pow_le
      _ = a * 1 := by rw [Polynomial.natDegree_X_add_C]
      _ = a := mul_one a
  have hdeg2 : ((Polynomial.X - Polynomial.C (J0 : ℝ)) ^ (n - a)).natDegree ≤ n - a := by
    calc ((Polynomial.X - Polynomial.C (J0 : ℝ)) ^ (n - a)).natDegree
        ≤ (n - a) * (Polynomial.X - Polynomial.C (J0 : ℝ)).natDegree := Polynomial.natDegree_pow_le
      _ = (n - a) * 1 := by rw [Polynomial.natDegree_X_sub_C]
      _ = n - a := mul_one (n - a)
  calc (Polynomial.C ((-1 : ℝ) ^ n / (((2 * a) ! : ℝ) * ((2 * (n - a)) ! : ℝ)) *
          ((2 * π / (c : ℝ)) ^ 2 * (E + (J : ℝ))) ^ a *
          ((2 * π / (c : ℝ)) ^ 2 * (E - (J : ℝ))) ^ (n - a)) *
        (Polynomial.X + Polynomial.C (J0 : ℝ)) ^ a *
        (Polynomial.X - Polynomial.C (J0 : ℝ)) ^ (n - a)).natDegree
      ≤ (Polynomial.C ((-1 : ℝ) ^ n / (((2 * a) ! : ℝ) * ((2 * (n - a)) ! : ℝ)) *
          ((2 * π / (c : ℝ)) ^ 2 * (E + (J : ℝ))) ^ a *
          ((2 * π / (c : ℝ)) ^ 2 * (E - (J : ℝ))) ^ (n - a)) *
        (Polynomial.X + Polynomial.C (J0 : ℝ)) ^ a).natDegree +
        ((Polynomial.X - Polynomial.C (J0 : ℝ)) ^ (n - a)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ (Polynomial.C ((-1 : ℝ) ^ n / (((2 * a) ! : ℝ) * ((2 * (n - a)) ! : ℝ)) *
          ((2 * π / (c : ℝ)) ^ 2 * (E + (J : ℝ))) ^ a *
          ((2 * π / (c : ℝ)) ^ 2 * (E - (J : ℝ))) ^ (n - a))).natDegree +
        ((Polynomial.X + Polynomial.C (J0 : ℝ)) ^ a).natDegree +
        ((Polynomial.X - Polynomial.C (J0 : ℝ)) ^ (n - a)).natDegree := by
        gcongr; exact Polynomial.natDegree_mul_le
    _ ≤ 0 + a + (n - a) := by
        rw [Polynomial.natDegree_C]; omega
    _ = n := by omega

/-- On `|J| ≤ E` and `|J₀| ≤ E'`, `poincKernelOrderPoly` evaluates to `cosProductOrder`. -/
theorem poincKernelOrderPoly_eval (c : ℕ) (J0 : ℤ) {E E' : ℝ} {J : ℤ}
    (hEJ : |(J : ℝ)| ≤ E) (hJ0 : |(J0 : ℝ)| ≤ E') (n : ℕ) :
    (poincKernelOrderPoly c J0 E J n).eval E' =
      cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') := by
  have hEJ_abs := abs_le.mp hEJ
  have hJ0_abs := abs_le.mp hJ0
  have hL_nn : 0 ≤ (E + (J : ℝ)) * (E' + (J0 : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hR_nn : 0 ≤ (E - (J : ℝ)) * (E' - (J0 : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hAsq : poincArgL c J0 E J E' ^ 2 =
      ((2 * π / (c : ℝ)) ^ 2 * (E + (J : ℝ))) * (E' + (J0 : ℝ)) := by
    unfold poincArgL
    rw [mul_pow, Real.sq_sqrt hL_nn]
    ring
  have hDsq : poincArgR c J0 E J E' ^ 2 =
      ((2 * π / (c : ℝ)) ^ 2 * (E - (J : ℝ))) * (E' - (J0 : ℝ)) := by
    unfold poincArgR
    rw [mul_pow, Real.sq_sqrt hR_nn]
    ring
  unfold poincKernelOrderPoly cosProductOrder
  change (Polynomial.evalRingHom E') _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hLpow : poincArgL c J0 E J E' ^ (2 * a) =
      ((2 * π / (c : ℝ)) ^ 2 * (E + (J : ℝ))) ^ a * (E' + (J0 : ℝ)) ^ a := by
    rw [pow_mul, hAsq, mul_pow]
  have hRpow : poincArgR c J0 E J E' ^ (2 * (n - a)) =
      ((2 * π / (c : ℝ)) ^ 2 * (E - (J : ℝ))) ^ (n - a) * (E' - (J0 : ℝ)) ^ (n - a) := by
    rw [pow_mul, hDsq, mul_pow]
  rw [hLpow, hRpow]
  ring

/-! ## Cauchy–Schwarz argument bound and termwise integration -/

/-- **Cauchy–Schwarz argument bound** (Lemma INT-5A, *Bounds*, line 96):
for `|J| ≤ E`, `|J₀| ≤ E' ≤ B`, and `c : ℕ+`,
`A_c(E') + D_c(E') ≤ 4π √(B E) / c`. -/
theorem poincArgL_add_poincArgR_le (c : ℕ+) (J0 J : ℤ) {E E' B : ℝ}
    (hEJ : |(J : ℝ)| ≤ E) (hJ0 : |(J0 : ℝ)| ≤ E') (hE'B : E' ≤ B) :
    poincArgL c J0 E J E' + poincArgR c J0 E J E' ≤
      4 * π * Real.sqrt (B * E) / ((c : ℕ) : ℝ) := by
  have hE_nn : 0 ≤ E := (abs_nonneg _).trans hEJ
  have hE'_nn : 0 ≤ E' := (abs_nonneg _).trans hJ0
  have hEJ_abs := abs_le.mp hEJ
  have hJ0_abs := abs_le.mp hJ0
  have ha : 0 ≤ E + (J : ℝ) := by linarith
  have hb : 0 ≤ E' + (J0 : ℝ) := by linarith
  have hd : 0 ≤ E - (J : ℝ) := by linarith
  have he : 0 ≤ E' - (J0 : ℝ) := by linarith
  -- Elementary 2-term Cauchy–Schwarz: `√(ab) + √(de) ≤ √((a+d)(b+e)) = 2√(E E')`.
  have hcs : Real.sqrt ((E + (J : ℝ)) * (E' + (J0 : ℝ))) +
      Real.sqrt ((E - (J : ℝ)) * (E' - (J0 : ℝ))) ≤ 2 * Real.sqrt (B * E) := by
    have hsq_le : (Real.sqrt ((E + (J : ℝ)) * (E' + (J0 : ℝ))) +
        Real.sqrt ((E - (J : ℝ)) * (E' - (J0 : ℝ)))) ^ 2 ≤ (2 * Real.sqrt (B * E)) ^ 2 := by
      have h1 := Real.sq_sqrt (mul_nonneg ha hb)
      have h2 := Real.sq_sqrt (mul_nonneg hd he)
      have h3 : Real.sqrt ((E + (J : ℝ)) * (E' + (J0 : ℝ))) *
          Real.sqrt ((E - (J : ℝ)) * (E' - (J0 : ℝ))) =
          Real.sqrt ((E + (J : ℝ)) * (E' - (J0 : ℝ))) *
          Real.sqrt ((E - (J : ℝ)) * (E' + (J0 : ℝ))) := by
        rw [← Real.sqrt_mul (mul_nonneg ha hb), ← Real.sqrt_mul (mul_nonneg ha he)]
        congr 1; ring
      have hamgm : 2 * (Real.sqrt ((E + (J : ℝ)) * (E' - (J0 : ℝ))) *
          Real.sqrt ((E - (J : ℝ)) * (E' + (J0 : ℝ)))) ≤
          (E + (J : ℝ)) * (E' - (J0 : ℝ)) + (E - (J : ℝ)) * (E' + (J0 : ℝ)) := by
        have hsq_nonneg : 0 ≤ (Real.sqrt ((E + (J : ℝ)) * (E' - (J0 : ℝ))) -
            Real.sqrt ((E - (J : ℝ)) * (E' + (J0 : ℝ)))) ^ 2 := sq_nonneg _
        have h4 := Real.sq_sqrt (mul_nonneg ha he)
        have h5 := Real.sq_sqrt (mul_nonneg hd hb)
        nlinarith
      have hBE : 0 ≤ B * E := mul_nonneg (hE'_nn.trans hE'B) hE_nn
      have h6 := Real.sq_sqrt hBE
      have hEE' : E * E' ≤ B * E := by nlinarith
      nlinarith
    have hrhs_nn : 0 ≤ 2 * Real.sqrt (B * E) := by positivity
    exact le_of_sq_le_sq hsq_le hrhs_nn
  unfold poincArgL poincArgR
  have hc_pos : (0 : ℝ) < ((c : ℕ) : ℝ) := by exact_mod_cast c.pos
  have hfac_nn : 0 ≤ 2 * π / ((c : ℕ) : ℝ) := by positivity
  calc (2 * π / ((c : ℕ) : ℝ)) * Real.sqrt ((E + (J : ℝ)) * (E' + (J0 : ℝ))) +
        (2 * π / ((c : ℕ) : ℝ)) * Real.sqrt ((E - (J : ℝ)) * (E' - (J0 : ℝ)))
      = (2 * π / ((c : ℕ) : ℝ)) *
          (Real.sqrt ((E + (J : ℝ)) * (E' + (J0 : ℝ))) +
            Real.sqrt ((E - (J : ℝ)) * (E' - (J0 : ℝ)))) := by ring
    _ ≤ (2 * π / ((c : ℕ) : ℝ)) * (2 * Real.sqrt (B * E)) :=
        mul_le_mul_of_nonneg_left hcs hfac_nn
    _ = 4 * π * Real.sqrt (B * E) / ((c : ℕ) : ℝ) := by ring

/-- Pointwise bound on the order-`n` term of `K_{c,E,J}(E')` (Lemma INT-5A, *Bounds*, line 96):
`|cosProductOrder n A_c D_c| ≤ (4π √(B E) / c)^{2n} / (2n)!`. -/
lemma abs_cosProductOrder_poincArg_le (c : ℕ+) (J0 J : ℤ) {E E' B : ℝ}
    (hEJ : |(J : ℝ)| ≤ E) (hJ0 : |(J0 : ℝ)| ≤ E') (hE'B : E' ≤ B) (n : ℕ) :
    |cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E')| ≤
      (4 * π * Real.sqrt (B * E) / ((c : ℕ) : ℝ)) ^ (2 * n) / ((2 * n) ! : ℝ) := by
  have h1 := cosProductOrder_abs_le n (poincArgL c J0 E J E') (poincArgR c J0 E J E')
  rw [abs_of_nonneg (poincArgL_nonneg _ _ _ _ _),
    abs_of_nonneg (poincArgR_nonneg _ _ _ _ _)] at h1
  have h2 := poincArgL_add_poincArgR_le c J0 J hEJ hJ0 hE'B
  have hsum_nn : 0 ≤ poincArgL c J0 E J E' + poincArgR c J0 E J E' :=
    add_nonneg (poincArgL_nonneg _ _ _ _ _) (poincArgR_nonneg _ _ _ _ _)
  exact h1.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hsum_nn h2 (2 * n)) (by positivity))

/-- Measurability of `E' ↦ cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E')`. -/
lemma measurable_cosProductOrder_poincArg (c : ℕ) (J0 : ℤ) (E : ℝ) (J : ℤ) (n : ℕ) :
    Measurable (fun E' => cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E')) := by
  have hL : Measurable (poincArgL c J0 E J) :=
    ((poincArgL_continuous_joint c J0 J).comp (continuous_const.prodMk continuous_id)).measurable
  have hR : Measurable (poincArgR c J0 E J) :=
    ((poincArgR_continuous_joint c J0 J).comp (continuous_const.prodMk continuous_id)).measurable
  unfold cosProductOrder
  refine Finset.measurable_sum _ fun a _ => ?_
  exact ((measurable_const.mul ((hL.pow_const _).mul (hR.pow_const _))).div_const _)

/-- **Commutation of expansion and integration** (Lemma INT-5A, *Bounds*, line 99):
for a finite measure `η` supported a.e. on `[|J₀|, B]` and `|J| ≤ E`,
`∫ E', poincKernel c J0 E J E' ∂η = ∑' n, ∫ E', cosProductOrder n A_c(E') D_c(E') ∂η`. -/
theorem integral_poincKernel_eq_tsum (c : ℕ+) (J0 : ℤ) {η : Measure ℝ} [IsFiniteMeasure η]
    {B : ℝ} (hsupp : ∀ᵐ E' ∂η, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    ∫ E', poincKernel c J0 E J E' ∂η =
      ∑' n : ℕ, ∫ E', cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') ∂η := by
  set M : ℕ → ℝ := fun n =>
    (4 * π * Real.sqrt (B * E) / ((c : ℕ) : ℝ)) ^ (2 * n) / ((2 * n) ! : ℝ) with hM
  have hM_nn : ∀ n, 0 ≤ M n := fun n => by
    simp only [hM]
    apply div_nonneg
    · rw [pow_mul]; positivity
    · positivity
  have hM_sum : Summable M :=
    (Real.hasSum_cosh (4 * π * Real.sqrt (B * E) / ((c : ℕ) : ℝ))).summable
  have hker : (fun E' => poincKernel c J0 E J E') =
      fun E' => ∑' n : ℕ, cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') := by
    ext E'
    exact cos_mul_cos_eq_tsum_cosProductOrder _ _
  rw [hker]
  refine integral_tsum
    (fun n => (measurable_cosProductOrder_poincArg c J0 E J n).aestronglyMeasurable) ?_
  have hbound : ∑' n : ℕ, ∫⁻ E', ‖cosProductOrder n (poincArgL c J0 E J E')
      (poincArgR c J0 E J E')‖ₑ ∂η ≤
      ENNReal.ofReal (∑' n : ℕ, M n) * η Set.univ := by
    calc ∑' n : ℕ, ∫⁻ E', ‖cosProductOrder n (poincArgL c J0 E J E')
            (poincArgR c J0 E J E')‖ₑ ∂η
        ≤ ∑' n : ℕ, (ENNReal.ofReal (M n) * η Set.univ) := by
          refine tsum_le_tsum fun n => ?_
          calc ∫⁻ E', ‖cosProductOrder n (poincArgL c J0 E J E')
                  (poincArgR c J0 E J E')‖ₑ ∂η
              ≤ ∫⁻ _E', ENNReal.ofReal (M n) ∂η := by
                refine lintegral_mono_ae ?_
                filter_upwards [hsupp] with E' hE'
                rw [← ofReal_norm, Real.norm_eq_abs]
                exact ENNReal.ofReal_le_ofReal
                  (abs_cosProductOrder_poincArg_le c J0 J hEJ hE'.1 hE'.2 n)
            _ = ENNReal.ofReal (M n) * η Set.univ := lintegral_const _
      _ = (∑' n : ℕ, ENNReal.ofReal (M n)) * η Set.univ := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' n : ℕ, M n) * η Set.univ := by
          rw [ENNReal.ofReal_tsum_of_nonneg hM_nn hM_sum]
  exact ne_of_lt (lt_of_le_of_lt hbound
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top η Set.univ)))

/-! ## Polynomial moment cancellation and the `c`-sum bound `∑ c^{-2m} ≤ 2` -/

private lemma integrable_finset_sum_aux {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum_aux {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_aux s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

/-- If `ηp, ηm` have bounded a.e. support `[|J₀|, B]` and equal power moments for `j < m`,
then `∫ p(E') ∂ηp = ∫ p(E') ∂ηm` for every real polynomial `p` with `p.natDegree < m`. -/
lemma integral_polynomial_eq_of_moments {ηp ηm : Measure ℝ}
    [IsFiniteMeasure ηp] [IsFiniteMeasure ηm] {J0 : ℤ} {B : ℝ}
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    (p : ℝ[X]) (hp : p.natDegree < m) :
    ∫ E', p.eval E' ∂ηp = ∫ E', p.eval E' ∂ηm := by
  have hint_pow : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B) → ∀ j : ℕ, Integrable (fun E' : ℝ => E' ^ j) η := by
    intro η _ hsupp j
    refine (integrable_const (|B| ^ j)).mono' (continuous_pow j).measurable.aestronglyMeasurable ?_
    filter_upwards [hsupp] with E' hE'
    rw [Real.norm_eq_abs, abs_pow]
    have hE'_nn : 0 ≤ E' := (abs_nonneg _).trans hE'.1
    have hE'_abs : |E'| ≤ |B| := by
      rw [abs_of_nonneg hE'_nn, abs_of_nonneg (hE'_nn.trans hE'.2)]
      exact hE'.2
    exact pow_le_pow_left₀ (abs_nonneg _) hE'_abs j
  have heval : (fun E' => p.eval E') =
      fun E' => ∑ j ∈ range (p.natDegree + 1), p.coeff j * E' ^ j := by
    ext E'; exact Polynomial.eval_eq_sum_range E'
  rw [heval, integral_finset_sum_aux _ _ (fun j _ => (hint_pow ηp hsp j).const_mul _),
    integral_finset_sum_aux _ _ (fun j _ => (hint_pow ηm hsm j).const_mul _)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_const_mul, integral_const_mul,
    hmom j (lt_of_lt_of_le (Finset.mem_range.mp hj) hp)]

/-- `∑_{c ≥ 1} (c^{2m})⁻¹ ≤ 2` for every `m ≥ 1` (Lemma INT-5A, *Bounds*, line 99). -/
theorem tsum_inv_pow_two_mul_le {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun c : ℕ+ => (((c : ℕ) : ℝ) ^ (2 * m))⁻¹) ∧
      ∑' c : ℕ+, (((c : ℕ) : ℝ) ^ (2 * m))⁻¹ ≤ 2 := by
  have hle : ∀ c : ℕ+, (((c : ℕ) : ℝ) ^ (2 * m))⁻¹ ≤ (((c : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro c
    have hc1 : (1 : ℝ) ≤ ((c : ℕ) : ℝ) := by exact_mod_cast c.pos
    have hc2_pos : (0 : ℝ) < ((c : ℕ) : ℝ) ^ 2 := by positivity
    exact inv_anti₀ hc2_pos (pow_le_pow_right₀ hc1 (by omega))
  have hs : Summable (fun c : ℕ+ => (((c : ℕ) : ℝ) ^ (2 * m))⁻¹) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle tsum_inv_sq_le_two.1
  exact ⟨hs, (hs.tsum_le_tsum hle tsum_inv_sq_le_two.1).trans tsum_inv_sq_le_two.2⟩

/-- `cosh x ≤ exp x` for `0 ≤ x`. -/
lemma cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have h : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

/-! ## Per-`c` moment bound and headline bound `int:K-bound2` -/

/-- Per-`c` moment-decay bound (Lemma INT-5A, *Bounds*, lines 94–99):
under moment cancellation through degree `m - 1`,
`|poincTermSigned c J0 ηp ηm E J| ≤
  2 · (c^{2m})⁻¹ · (E / U)^m · (r^{2m})⁻¹ · cosh(4π r √(B U)) · (ηp.real univ + ηm.real univ)`. -/
theorem abs_poincTermSigned_le_moment (c : ℕ+) (J0 : ℤ) {ηp ηm : Measure ℝ}
    [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    {B : ℝ} (hB : 0 ≤ B)
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    {U r E : ℝ} (hU : 0 < U) (hr : 1 ≤ r) {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) (hEU : E ≤ U) :
    |poincTermSigned c J0 ηp ηm E J| ≤
      2 * (((c : ℕ) : ℝ) ^ (2 * m))⁻¹ *
        ((E / U) ^ m * (r ^ (2 * m))⁻¹ * Real.cosh (4 * π * r * Real.sqrt (B * U))) *
        (ηp.real Set.univ + ηm.real Set.univ) := by
  have hE_nn : 0 ≤ E := (abs_nonneg _).trans hEJ
  have hc_ge1 : (1 : ℝ) ≤ ((c : ℕ) : ℝ) := by exact_mod_cast c.pos
  have hc_pos : (0 : ℝ) < ((c : ℕ) : ℝ) := by positivity
  have htv_nn : 0 ≤ ηp.real Set.univ + ηm.real Set.univ :=
    add_nonneg measureReal_nonneg measureReal_nonneg
  set S : ℝ := 4 * π * Real.sqrt (B * U) with hS
  set M : ℕ → ℝ := fun n =>
    (4 * π * Real.sqrt (B * E) / ((c : ℕ) : ℝ)) ^ (2 * n) / ((2 * n) ! : ℝ) with hM
  have hM_sum : Summable M :=
    (Real.hasSum_cosh (4 * π * Real.sqrt (B * E) / ((c : ℕ) : ℝ))).summable
  set d : ℕ → ℝ := fun n =>
    (∫ E', cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') ∂ηp) -
    (∫ E', cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') ∂ηm) with hd
  -- Bound each order-`n` integral on `ηp` and `ηm`.
  have hint_le : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B) → ∀ n : ℕ,
      |∫ E', cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') ∂η| ≤
        M n * η.real Set.univ := fun η _ hsupp n => by
    have hint : Integrable
        (fun E' => cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E')) η := by
      refine (integrable_const (M n)).mono'
        (measurable_cosProductOrder_poincArg c J0 E J n).aestronglyMeasurable ?_
      filter_upwards [hsupp] with E' hE'
      rw [Real.norm_eq_abs]
      exact abs_cosProductOrder_poincArg_le c J0 J hEJ hE'.1 hE'.2 n
    calc |∫ E', cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') ∂η|
        ≤ ∫ E', |cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E')| ∂η :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _E', M n ∂η := by
          refine integral_mono_ae hint.abs (integrable_const (M n)) ?_
          filter_upwards [hsupp] with E' hE'
          exact abs_cosProductOrder_poincArg_le c J0 J hEJ hE'.1 hE'.2 n
      _ = η.real Set.univ * M n := by rw [integral_const, smul_eq_mul]
      _ = M n * η.real Set.univ := mul_comm _ _
  have hsp_sum : Summable (fun n : ℕ =>
      ∫ E', cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') ∂ηp) := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (hint_le ηp hsp) (hM_sum.mul_right _))
  have hsm_sum : Summable (fun n : ℕ =>
      ∫ E', cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') ∂ηm) := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (hint_le ηm hsm) (hM_sum.mul_right _))
  -- Terms `n < m` vanish by polynomiality and moment cancellation.
  have hd_zero : ∀ n : ℕ, n < m → d n = 0 := by
    intro n hn
    have hpoly_p : ∫ E', cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') ∂ηp =
        ∫ E', (poincKernelOrderPoly c J0 E J n).eval E' ∂ηp := by
      refine integral_congr_ae ?_
      filter_upwards [hsp] with E' hE'
      exact (poincKernelOrderPoly_eval c J0 hEJ hE'.1 n).symm
    have hpoly_m : ∫ E', cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') ∂ηm =
        ∫ E', (poincKernelOrderPoly c J0 E J n).eval E' ∂ηm := by
      refine integral_congr_ae ?_
      filter_upwards [hsm] with E' hE'
      exact (poincKernelOrderPoly_eval c J0 hEJ hE'.1 n).symm
    have hdeg : (poincKernelOrderPoly c J0 E J n).natDegree < m :=
      lt_of_le_of_lt (poincKernelOrderPoly_natDegree_le c J0 E J n) hn
    simp only [hd, hpoly_p, hpoly_m]
    rw [integral_polynomial_eq_of_moments hsp hsm hmom _ hdeg, sub_self]
  -- Algebraic factorization of `M n` in terms of `c^{-2n}`, `(E/U)^n`, and `S^{2n}/(2n)!`.
  have hM_fac : ∀ n : ℕ,
      M n = (((c : ℕ) : ℝ) ^ (2 * n))⁻¹ * ((E / U) ^ n * S ^ (2 * n) / ((2 * n) ! : ℝ)) := by
    intro n
    simp only [hM, hS]
    have hsq1 : (4 * π * Real.sqrt (B * E) / ((c : ℕ) : ℝ)) ^ 2 =
        (((c : ℕ) : ℝ) ^ 2)⁻¹ * ((E / U) * (4 * π * Real.sqrt (B * U)) ^ 2) := by
      have hBE : 0 ≤ B * E := mul_nonneg hB hE_nn
      have hBU : 0 ≤ B * U := mul_nonneg hB hU.le
      have hsqL : (4 * π * Real.sqrt (B * E)) ^ 2 = 16 * π ^ 2 * (B * E) := by
        rw [mul_pow, Real.sq_sqrt hBE]; ring
      have hsqR : (4 * π * Real.sqrt (B * U)) ^ 2 = 16 * π ^ 2 * (B * U) := by
        rw [mul_pow, Real.sq_sqrt hBU]; ring
      rw [div_pow, hsqL, hsqR]
      have hU0 : U ≠ 0 := hU.ne'
      have hc0 : ((c : ℕ) : ℝ) ≠ 0 := hc_pos.ne'
      field_simp
    have hpow : (4 * π * Real.sqrt (B * E) / ((c : ℕ) : ℝ)) ^ (2 * n) =
        (((c : ℕ) : ℝ) ^ (2 * n))⁻¹ * ((E / U) ^ n * (4 * π * Real.sqrt (B * U)) ^ (2 * n)) := by
      rw [pow_mul, hsq1, mul_pow, mul_pow, ← inv_pow, ← pow_mul, ← pow_mul, inv_pow]
    rw [hpow]
    ring
  -- Dominate `|d n|` by the indicator tail of `exp_tail_le`.
  set tailTerm : ℕ → ℝ := fun n =>
    if m ≤ n then (E / U) ^ n * S ^ (2 * n) / ((2 * n) ! : ℝ) else 0 with htailTerm
  have htail_nn : ∀ n, 0 ≤ tailTerm n := fun n => by
    simp only [htailTerm]
    split_ifs
    · apply div_nonneg
      · apply mul_nonneg (pow_nonneg (div_nonneg hE_nn hU.le) n)
        rw [pow_mul]; positivity
      · positivity
    · exact le_refl 0
  have hd_le : ∀ n : ℕ, |d n| ≤
      ((((c : ℕ) : ℝ) ^ (2 * m))⁻¹ * (ηp.real Set.univ + ηm.real Set.univ)) * tailTerm n := by
    intro n
    by_cases hmn : m ≤ n
    · have h1 : |d n| ≤ M n * (ηp.real Set.univ + ηm.real Set.univ) := by
        simp only [hd]
        calc |(∫ E', cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') ∂ηp) -
              (∫ E', cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') ∂ηm)|
            ≤ |∫ E', cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') ∂ηp| +
              |∫ E', cosProductOrder n (poincArgL c J0 E J E') (poincArgR c J0 E J E') ∂ηm| :=
              abs_sub _ _
          _ ≤ M n * ηp.real Set.univ + M n * ηm.real Set.univ :=
              add_le_add (hint_le ηp hsp n) (hint_le ηm hsm n)
          _ = M n * (ηp.real Set.univ + ηm.real Set.univ) := by ring
      have hc_le : (((c : ℕ) : ℝ) ^ (2 * n))⁻¹ ≤ (((c : ℕ) : ℝ) ^ (2 * m))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hc_ge1 (by omega))
      have hterm_nn : 0 ≤ (E / U) ^ n * S ^ (2 * n) / ((2 * n) ! : ℝ) := by
        apply div_nonneg
        · apply mul_nonneg (pow_nonneg (div_nonneg hE_nn hU.le) n)
          rw [pow_mul]; positivity
        · positivity
      simp only [htailTerm, hmn, ↓reduceIte]
      rw [hM_fac n] at h1
      calc |d n|
          ≤ (((c : ℕ) : ℝ) ^ (2 * n))⁻¹ * ((E / U) ^ n * S ^ (2 * n) / ((2 * n) ! : ℝ)) *
              (ηp.real Set.univ + ηm.real Set.univ) := h1
        _ ≤ (((c : ℕ) : ℝ) ^ (2 * m))⁻¹ * ((E / U) ^ n * S ^ (2 * n) / ((2 * n) ! : ℝ)) *
              (ηp.real Set.univ + ηm.real Set.univ) := by gcongr
        _ = ((((c : ℕ) : ℝ) ^ (2 * m))⁻¹ * (ηp.real Set.univ + ηm.real Set.univ)) *
              ((E / U) ^ n * S ^ (2 * n) / ((2 * n) ! : ℝ)) := by ring
    · have hlt : n < m := Nat.lt_of_not_ge hmn
      simp only [hd_zero n hlt, abs_zero, htailTerm, hmn, ↓reduceIte, mul_zero, le_refl]
  have htail_sum : Summable tailTerm := by
    have hq1 : E / U ≤ 1 := (div_le_one hU).mpr hEU
    refine Summable.of_nonneg_of_le htail_nn (fun n => ?_) (Real.hasSum_cosh S).summable
    simp only [htailTerm]
    split_ifs
    · have hqn : (E / U) ^ n ≤ 1 := pow_le_one₀ (div_nonneg hE_nn hU.le) hq1
      have hS2 : 0 ≤ S ^ (2 * n) := by rw [pow_mul]; positivity
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    · apply div_nonneg
      · rw [pow_mul]; positivity
      · positivity
  have hd_abs_sum : Summable (fun n => |d n|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hd_le (htail_sum.mul_left _)
  -- Apply `exp_tail_le` to bound `|∫ K dηp - ∫ K dηm|`.
  have hdiff_eq : (∫ E', poincKernel c J0 E J E' ∂ηp) - (∫ E', poincKernel c J0 E J E' ∂ηm) =
      ∑' n : ℕ, d n := by
    rw [integral_poincKernel_eq_tsum c J0 hsp hEJ, integral_poincKernel_eq_tsum c J0 hsm hEJ,
      ← hsp_sum.tsum_sub hsm_sum]
  have hexp_tail := exp_tail_le (E / U) r S m (div_nonneg hE_nn hU.le) ((div_le_one hU).mpr hEU) hr
  have hdiff_le : |(∫ E', poincKernel c J0 E J E' ∂ηp) - (∫ E', poincKernel c J0 E J E' ∂ηm)| ≤
      (((c : ℕ) : ℝ) ^ (2 * m))⁻¹ *
        ((E / U) ^ m * (r ^ (2 * m))⁻¹ * Real.cosh (4 * π * r * Real.sqrt (B * U))) *
        (ηp.real Set.univ + ηm.real Set.univ) := by
    rw [hdiff_eq]
    have hrS : r * S = 4 * π * r * Real.sqrt (B * U) := by rw [hS]; ring
    rw [hrS] at hexp_tail
    calc |∑' n : ℕ, d n|
        = ‖∑' n : ℕ, d n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖d n‖ := norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hd_abs_sum)
      _ = ∑' n : ℕ, |d n| := by simp only [Real.norm_eq_abs]
      _ ≤ ∑' n : ℕ, ((((c : ℕ) : ℝ) ^ (2 * m))⁻¹ * (ηp.real Set.univ + ηm.real Set.univ)) *
            tailTerm n := hd_abs_sum.tsum_le_tsum hd_le (htail_sum.mul_left _)
      _ = ((((c : ℕ) : ℝ) ^ (2 * m))⁻¹ * (ηp.real Set.univ + ηm.real Set.univ)) *
            ∑' n : ℕ, tailTerm n := tsum_mul_left
      _ ≤ ((((c : ℕ) : ℝ) ^ (2 * m))⁻¹ * (ηp.real Set.univ + ηm.real Set.univ)) *
            ((E / U) ^ m * (r ^ (2 * m))⁻¹ * Real.cosh (4 * π * r * Real.sqrt (B * U))) :=
          mul_le_mul_of_nonneg_left hexp_tail (by positivity)
      _ = (((c : ℕ) : ℝ) ^ (2 * m))⁻¹ *
            ((E / U) ^ m * (r ^ (2 * m))⁻¹ * Real.cosh (4 * π * r * Real.sqrt (B * U))) *
            (ηp.real Set.univ + ηm.real Set.univ) := by ring
  unfold poincTermSigned
  rw [abs_mul]
  calc |2 * klooReal c J0 J / ((c : ℕ) : ℝ)| *
        |(∫ E', poincKernel c J0 E J E' ∂ηp) - (∫ E', poincKernel c J0 E J E' ∂ηm)|
      ≤ 2 * ((((c : ℕ) : ℝ) ^ (2 * m))⁻¹ *
          ((E / U) ^ m * (r ^ (2 * m))⁻¹ * Real.cosh (4 * π * r * Real.sqrt (B * U))) *
          (ηp.real Set.univ + ηm.real Set.univ)) :=
        mul_le_mul (abs_two_mul_klooReal_div_le c J0 J) hdiff_le (abs_nonneg _) (by norm_num)
    _ = 2 * (((c : ℕ) : ℝ) ^ (2 * m))⁻¹ *
          ((E / U) ^ m * (r ^ (2 * m))⁻¹ * Real.cosh (4 * π * r * Real.sqrt (B * U))) *
          (ηp.real Set.univ + ηm.real Set.univ) := by ring

/-- **Moment-decay bound `int:K-bound2`** (Lemma INT-5A, `int:poinc`(3)):
if `η = ηp - ηm` is supported a.e. on `[|J₀|, B]` (`B ≥ 0`) and annihilates `(E')^j` for
`0 ≤ j < m` (`m ≥ 1`), then for `U > 0`, `r ≥ 1`, `|J| ≤ E ≤ U`,
`|(K (ηp - ηm))(E, J)| ≤ 4 exp(4π r √(B U)) (r^{2m})⁻¹ (E / U)^m (ηp.real univ + ηm.real univ)`. -/
theorem abs_poincOpSigned_le_moment (J0 : ℤ) {ηp ηm : Measure ℝ}
    [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    {B : ℝ} (hB : 0 ≤ B)
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    {U r E : ℝ} (hU : 0 < U) (hr : 1 ≤ r) {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) (hEU : E ≤ U) :
    |poincOpSigned J0 ηp ηm E J| ≤
      4 * Real.exp (4 * π * r * Real.sqrt (B * U)) * (r ^ (2 * m))⁻¹ * (E / U) ^ m *
        (ηp.real Set.univ + ηm.real Set.univ) := by
  have hE_nn : 0 ≤ E := (abs_nonneg _).trans hEJ
  have htv_nn : 0 ≤ ηp.real Set.univ + ηm.real Set.univ :=
    add_nonneg measureReal_nonneg measureReal_nonneg
  have hcosh_nn : 0 ≤ Real.cosh (4 * π * r * Real.sqrt (B * U)) := Real.cosh_pos _ |>.le
  set K : ℝ := 2 * ((E / U) ^ m * (r ^ (2 * m))⁻¹ * Real.cosh (4 * π * r * Real.sqrt (B * U))) *
    (ηp.real Set.univ + ηm.real Set.univ) with hK
  have hK_nn : 0 ≤ K := by
    simp only [hK]
    have hq_nn : 0 ≤ E / U := div_nonneg hE_nn hU.le
    have hr_pos : 0 < r := by linarith
    positivity
  have hcsum := tsum_inv_pow_two_mul_le hm
  have hterm : ∀ c : ℕ+, |poincTermSigned c J0 ηp ηm E J| ≤ K * (((c : ℕ) : ℝ) ^ (2 * m))⁻¹ := by
    intro c
    have h := abs_poincTermSigned_le_moment c J0 hB hsp hsm hmom hU hr hEJ hEU
    simpa only [hK, mul_assoc, mul_left_comm, mul_comm] using h
  have habs_sum : Summable (fun c : ℕ+ => |poincTermSigned c J0 ηp ηm E J|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm (hcsum.1.mul_left K)
  have hcosh_le : Real.cosh (4 * π * r * Real.sqrt (B * U)) ≤
      Real.exp (4 * π * r * Real.sqrt (B * U)) :=
    cosh_le_exp_of_nonneg (by positivity)
  calc |poincOpSigned J0 ηp ηm E J|
      = ‖∑' c : ℕ+, poincTermSigned c J0 ηp ηm E J‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' c : ℕ+, ‖poincTermSigned c J0 ηp ηm E J‖ :=
        norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using habs_sum)
    _ = ∑' c : ℕ+, |poincTermSigned c J0 ηp ηm E J| := by simp only [Real.norm_eq_abs]
    _ ≤ ∑' c : ℕ+, (K * (((c : ℕ) : ℝ) ^ (2 * m))⁻¹) :=
        habs_sum.tsum_le_tsum hterm (hcsum.1.mul_left K)
    _ = K * ∑' c : ℕ+, (((c : ℕ) : ℝ) ^ (2 * m))⁻¹ := tsum_mul_left
    _ ≤ K * 2 := mul_le_mul_of_nonneg_left hcsum.2 hK_nn
    _ = 4 * Real.cosh (4 * π * r * Real.sqrt (B * U)) * (r ^ (2 * m))⁻¹ * (E / U) ^ m *
          (ηp.real Set.univ + ηm.real Set.univ) := by rw [hK]; ring
    _ ≤ 4 * Real.exp (4 * π * r * Real.sqrt (B * U)) * (r ^ (2 * m))⁻¹ * (E / U) ^ m *
          (ηp.real Set.univ + ηm.real Set.univ) := by
        have hq_nn : 0 ≤ E / U := div_nonneg hE_nn hU.le
        have hr_pos : 0 < r := by linarith
        gcongr

/-! ## Corollaries for weighted measures `h · μ` and two-piece measures `h · μ + g · ν` -/

/-- Helper: power-moment equality for `posPartMeasure μ h` and `negPartMeasure μ h` from
`∫ E', E'^j * h E' ∂μ = 0`. -/
private lemma moment_eq_of_func {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ)
    {J0 : ℤ} {B : ℝ} (hsupp : ∀ᵐ E' ∂μ, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {j : ℕ} (hj : ∫ E', E' ^ j * h E' ∂μ = 0) :
    ∫ E', E' ^ j ∂(posPartMeasure μ h) = ∫ E', E' ^ j ∂(negPartMeasure μ h) := by
  have hint : Integrable (fun E' : ℝ => E' ^ j * h E') μ := by
    refine (hh.abs.const_mul (|B| ^ j)).mono'
      ((continuous_pow j).measurable.aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
    filter_upwards [hsupp] with E' hE'
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hE'_nn : 0 ≤ E' := (abs_nonneg _).trans hE'.1
    have hE'_abs : |E'| ≤ |B| := by
      rw [abs_of_nonneg hE'_nn, abs_of_nonneg (hE'_nn.trans hE'.2)]
      exact hE'.2
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hE'_abs j) (abs_nonneg _)
  have hsub := integral_posPartMeasure_sub_negPartMeasure hh (continuous_pow j).measurable hint
  linarith

/-- **`int:K-bound2` for a weighted measure `h · μ`** (Lemma INT-5A, `int:poinc`(3)):
if `h ∈ L¹(μ)` is supported a.e. on `[|J₀|, B]` (`B ≥ 0`) and `∫ (E')^j h(E') ∂μ = 0` for
`0 ≤ j < m` (`m ≥ 1`), then for `U > 0`, `r ≥ 1`, `|J| ≤ E ≤ U`,
`|(K (h μ))(E, J)| ≤ 4 exp(4π r √(B U)) (r^{2m})⁻¹ (E / U)^m ∫ |h| ∂μ`. -/
theorem abs_poincOpFunc_le_moment (J0 : ℤ) {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ)
    {B : ℝ} (hB : 0 ≤ B) (hsupp : ∀ᵐ E' ∂μ, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m) (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j * h E' ∂μ = 0)
    {U r E : ℝ} (hU : 0 < U) (hr : 1 ≤ r) {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) (hEU : E ≤ U) :
    |poincOpFunc J0 μ h E J| ≤
      4 * Real.exp (4 * π * r * Real.sqrt (B * U)) * (r ^ (2 * m))⁻¹ * (E / U) ^ m *
        ∫ E', |h E'| ∂μ := by
  have := isFiniteMeasure_posPartMeasure hh
  have := isFiniteMeasure_negPartMeasure hh
  rw [poincOpFunc_eq_poincOpSigned J0 hh E J, ← tv_posPartMeasure_add_negPartMeasure hh]
  exact abs_poincOpSigned_le_moment J0 hB (ae_posPartMeasure hsupp) (ae_negPartMeasure hsupp)
    hm (fun j hj => moment_eq_of_func hh hsupp (hmom j hj)) hU hr hEJ hEU

/-- **`int:K-bound2` for a two-piece measure `h · μ + g · ν`** (Lemma INT-5A, `int:poinc`(3);
directly applicable to the buffered measure `R_B(h μ) = h · μ + (bufferDensityOfFunc B m μ h) · volume`
in Lemma INT-5C): if `h ∈ L¹(μ)`, `g ∈ L¹(ν)` are supported a.e. on `[|J₀|, B]` (`B ≥ 0`) and
`∫ (E')^j h(E') ∂μ + ∫ s^j g(s) ∂ν = 0` for `0 ≤ j < m` (`m ≥ 1`), then for `U > 0`, `r ≥ 1`,
`|J| ≤ E ≤ U`,
`|(K (h μ + g ν))(E, J)| ≤ 4 exp(4π r √(B U)) (r^{2m})⁻¹ (E / U)^m (∫ |h| ∂μ + ∫ |g| ∂ν)`. -/
theorem abs_poincOpAddFunc_le_moment (J0 : ℤ) {μ ν : Measure ℝ} {h g : ℝ → ℝ}
    (hh : Integrable h μ) (hg : Integrable g ν)
    {B : ℝ} (hB : 0 ≤ B)
    (hsh : ∀ᵐ E' ∂μ, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsg : ∀ᵐ s ∂ν, |(J0 : ℝ)| ≤ s ∧ s ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → (∫ E', E' ^ j * h E' ∂μ) + (∫ s, s ^ j * g s ∂ν) = 0)
    {U r E : ℝ} (hU : 0 < U) (hr : 1 ≤ r) {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) (hEU : E ≤ U) :
    |poincOpAddFunc J0 μ h ν g E J| ≤
      4 * Real.exp (4 * π * r * Real.sqrt (B * U)) * (r ^ (2 * m))⁻¹ * (E / U) ^ m *
        ((∫ E', |h E'| ∂μ) + (∫ s, |g s| ∂ν)) := by
  have := isFiniteMeasure_posPartMeasure hh
  have := isFiniteMeasure_negPartMeasure hh
  have := isFiniteMeasure_posPartMeasure hg
  have := isFiniteMeasure_negPartMeasure hg
  have hae_add : ∀ {α β : Measure ℝ} {p : ℝ → Prop},
      (∀ᵐ x ∂α, p x) → (∀ᵐ x ∂β, p x) → ∀ᵐ x ∂(α + β), p x := fun hα hβ => by
    rw [ae_iff, FunLike.coe_add, Pi.add_apply, ae_iff.mp hα, ae_iff.mp hβ, add_zero]
  have hsp : ∀ᵐ E' ∂(posPartMeasure μ h + posPartMeasure ν g), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B :=
    hae_add (ae_posPartMeasure hsh) (ae_posPartMeasure hsg)
  have hsm : ∀ᵐ E' ∂(negPartMeasure μ h + negPartMeasure ν g), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B :=
    hae_add (ae_negPartMeasure hsh) (ae_negPartMeasure hsg)
  have hint_pow : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B) → ∀ j : ℕ, Integrable (fun E' : ℝ => E' ^ j) η := by
    intro η _ hsupp j
    refine (integrable_const (|B| ^ j)).mono' (continuous_pow j).measurable.aestronglyMeasurable ?_
    filter_upwards [hsupp] with E' hE'
    rw [Real.norm_eq_abs, abs_pow]
    have hE'_nn : 0 ≤ E' := (abs_nonneg _).trans hE'.1
    have hE'_abs : |E'| ≤ |B| := by
      rw [abs_of_nonneg hE'_nn, abs_of_nonneg (hE'_nn.trans hE'.2)]
      exact hE'.2
    exact pow_le_pow_left₀ (abs_nonneg _) hE'_abs j
  have hint_mul : ∀ {η : Measure ℝ} {f : ℝ → ℝ}, Integrable f η →
      (∀ᵐ E' ∂η, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B) → ∀ j : ℕ,
      Integrable (fun E' : ℝ => E' ^ j * f E') η := fun hf hsupp j => by
    refine (hf.abs.const_mul (|B| ^ j)).mono'
      ((continuous_pow j).measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hsupp] with E' hE'
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hE'_nn : 0 ≤ E' := (abs_nonneg _).trans hE'.1
    have hE'_abs : |E'| ≤ |B| := by
      rw [abs_of_nonneg hE'_nn, abs_of_nonneg (hE'_nn.trans hE'.2)]
      exact hE'.2
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hE'_abs j) (abs_nonneg _)
  have hmom_signed : ∀ j : ℕ, j < m →
      ∫ E', E' ^ j ∂(posPartMeasure μ h + posPartMeasure ν g) =
      ∫ E', E' ^ j ∂(negPartMeasure μ h + negPartMeasure ν g) := by
    intro j hj
    rw [integral_add_measure (hint_pow _ (ae_posPartMeasure hsh) j)
          (hint_pow _ (ae_posPartMeasure hsg) j),
        integral_add_measure (hint_pow _ (ae_negPartMeasure hsh) j)
          (hint_pow _ (ae_negPartMeasure hsg) j)]
    have h1 := integral_posPartMeasure_sub_negPartMeasure hh (continuous_pow j).measurable
      (hint_mul hh hsh j)
    have h2 := integral_posPartMeasure_sub_negPartMeasure hg (continuous_pow j).measurable
      (hint_mul hg hsg j)
    have h0 := hmom j hj
    linarith
  have htv : (posPartMeasure μ h + posPartMeasure ν g).real Set.univ +
      (negPartMeasure μ h + negPartMeasure ν g).real Set.univ =
      (∫ E', |h E'| ∂μ) + (∫ s, |g s| ∂ν) := by
    simp only [Measure.real, FunLike.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have h1 := tv_posPartMeasure_add_negPartMeasure hh
    have h2 := tv_posPartMeasure_add_negPartMeasure hg
    simp only [Measure.real] at h1 h2
    linarith
  rw [poincOpAddFunc_eq_poincOpSigned J0 hh hg E J, ← htv]
  exact abs_poincOpSigned_le_moment J0 hB hsp hsm hm hmom_signed hU hr hEJ hEU

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.hasSum_cosProductOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.hasSum_cosProductOrder

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincKernelOrderPoly_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincKernelOrderPoly_eval

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincArgL_add_poincArgR_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincArgL_add_poincArgR_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.integral_poincKernel_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.integral_poincKernel_eq_tsum

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.abs_poincOpSigned_le_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.abs_poincOpSigned_le_moment

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.abs_poincOpFunc_le_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.abs_poincOpFunc_le_moment

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.abs_poincOpAddFunc_le_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.abs_poincOpAddFunc_le_moment

end FormalResearch.ModularBootstrap.Integrality.Kernel
