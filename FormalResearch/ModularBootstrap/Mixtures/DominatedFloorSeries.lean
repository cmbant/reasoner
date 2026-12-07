module

public import FormalResearch.ModularBootstrap.Mixtures.DominatedAmplitude
public import FormalResearch.ModularBootstrap.Mixtures.FloorSeries
public import FormalResearch.ModularBootstrap.Mixtures.FloorSmall

/-!
# Bessel-series expansion and Taylor vanishing order for compactly supported signed shift measures
(`positive_mixtures.tex`, Proposition PM-S0 `pmix:floor-criterion`)

For any finite real signed Borel measure `λ : SignedMeasure ℝ` supported on `[0, R]` (`0 ≤ R`,
`λ.totalVariation (Icc 0 R)ᶜ = 0`):

* `lamPos`, `lamNeg`, `lamTv`, `lamAmp`, `lamGfun`, `lamCardyV`, `lamMom`, `lamCoefU`, `lamU`:
  measure-level amplitude, Cardy weight, moments `∫ r^j dλ`, and Bessel-series coefficients
  `coefU a k = ∫ (a - r)^k dλ = a^k ∫ (1 - r/a)^k dλ`, definitionally compatible with
  `DominatedSource.{ampl, cardyVAt, tv}` and `CtuWeightMeasure`.
* **`lamCardyV_eq_tsum`**, **`lamCardyV_lower_of_coefU`**, **`lamCardyV_upper_of_coefU`**:
  `V_{w,λ}(a, t) = (2π t)^{w-1} ∑' k, b_k(t) coefU_λ(a, k)`, so coefficientwise bounds in
  `V(t)/t^{w-1}` give pointwise two-sided Cardy weight bounds on `t ≥ 0`.
* **`iteratedDeriv_lamAmp_zero`**, **`lamAmp_eq_tsum`**, **`exists_nonzero_lamMom`**,
  **`exists_vanishing_order_pos`**: entire Taylor expansion
  `A(x) = ∑' j, ((-4π x)^j / j!) ∫ r^j dλ(r)` and `A^{(j)}(0) = (-4π)^j ∫ r^j dλ(r)`; if
  `λ({0}) > 0` and `A(x) > 0` on `(0, ∞)`, `A` is not identically zero (since `A(x) → λ({0}) > 0`),
  so its order of vanishing `m` at `0` is finite with `b_m = (-1)^m ∫ r^m dλ > 0`,
  `A^{(m)}(0) = (4π)^m b_m > 0`, and `m = 0 ↔ A(0) > 0`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
open FormalResearch.ModularBootstrap.Mixtures

/-! ### 1. Measure-level objects on a compactly supported signed Borel measure `λ` -/

/-- Positive Jordan part `λ⁺`. -/
noncomputable def lamPos (lam : SignedMeasure ℝ) : Measure ℝ :=
  lam.toJordanDecomposition.posPart

/-- Negative Jordan part `λ⁻`. -/
noncomputable def lamNeg (lam : SignedMeasure ℝ) : Measure ℝ :=
  lam.toJordanDecomposition.negPart

instance (lam : SignedMeasure ℝ) : IsFiniteMeasure (lamPos lam) := by
  unfold lamPos; infer_instance

instance (lam : SignedMeasure ℝ) : IsFiniteMeasure (lamNeg lam) := by
  unfold lamNeg; infer_instance

/-- Total variation `‖λ‖_TV = |λ|(ℝ)`. -/
noncomputable def lamTv (lam : SignedMeasure ℝ) : ℝ :=
  (lam.totalVariation univ).toReal

/-- Cardy amplitude `A(x) = ∫ e^{-4π r x} dλ(r)`. -/
noncomputable def lamAmp (lam : SignedMeasure ℝ) (x : ℝ) : ℝ :=
  ampA (lamPos lam) (lamNeg lam) x

/-- Rescaled Laplace profile `g(y) = ∫ e^{-r y} dλ(r) = A(y / (4π))`. -/
noncomputable def lamGfun (lam : SignedMeasure ℝ) (y : ℝ) : ℝ :=
  sInt (lamPos lam) (lamNeg lam) fun r => Real.exp (-r * y)

/-- Cardy weight `V_{w,λ}(a, t) = ∫ K^{(w)}_{a - r}(t) dλ(r)`. -/
noncomputable def lamCardyV (w : ℕ) (lam : SignedMeasure ℝ) (a t : ℝ) : ℝ :=
  cardyVS w (lamPos lam) (lamNeg lam) a t

/-- `j`-th moment `∫ r^j dλ(r)`. -/
noncomputable def lamMom (lam : SignedMeasure ℝ) (j : ℕ) : ℝ :=
  sInt (lamPos lam) (lamNeg lam) fun r => r ^ j

/-- Unnormalised Bessel-series shift coefficient `∫ (a - r)^k dλ(r)`. -/
noncomputable def lamCoefU (lam : SignedMeasure ℝ) (a : ℝ) (k : ℕ) : ℝ :=
  sInt (lamPos lam) (lamNeg lam) fun r => (a - r) ^ k

/-- Normalised Bessel-series shift coefficient `U_{a,k} = ∫ (1 - r / a)^k dλ(r)`. -/
noncomputable def lamU (lam : SignedMeasure ℝ) (a : ℝ) (k : ℕ) : ℝ :=
  sInt (lamPos lam) (lamNeg lam) fun r => (1 - r / a) ^ k

lemma lamTv_eq (lam : SignedMeasure ℝ) :
    lamTv lam = (lamPos lam).real univ + (lamNeg lam).real univ := by
  unfold lamTv lamPos lamNeg Measure.real
  rw [SignedMeasure.totalVariation, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

lemma lamTv_nonneg (lam : SignedMeasure ℝ) : 0 ≤ lamTv lam :=
  ENNReal.toReal_nonneg

lemma lamSupp {R : ℝ} {lam : SignedMeasure ℝ} (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) :
    Supp R (lamPos lam) (lamNeg lam) := by
  rw [SignedMeasure.totalVariation, add_apply] at hsupp
  obtain ⟨hp0, hn0⟩ := add_eq_zero.mp hsupp
  refine ⟨?_, ?_⟩
  · exact (measure_eq_zero_iff_ae_notMem.1 hp0).mono fun r hr => Set.notMem_compl_iff.1 hr
  · exact (measure_eq_zero_iff_ae_notMem.1 hn0).mono fun r hr => Set.notMem_compl_iff.1 hr

lemma lamGfun_eq_lamAmp (lam : SignedMeasure ℝ) (y : ℝ) :
    lamGfun lam y = lamAmp lam (y / (4 * π)) := by
  unfold lamGfun lamAmp ampA
  congr 1; ext r; congr 1
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp

lemma lamAmp_eq_lamGfun (lam : SignedMeasure ℝ) (x : ℝ) :
    lamAmp lam x = lamGfun lam (4 * π * x) := by
  rw [lamGfun_eq_lamAmp]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  congr 1; field_simp

lemma abs_lamMom_le {R : ℝ} {lam : SignedMeasure ℝ} (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0)
    (j : ℕ) : |lamMom lam j| ≤ lamTv lam * R ^ j := by
  unfold lamMom
  have h := abs_sInt_le (lamSupp hsupp) (f := fun r => r ^ j) (ε := R ^ j) fun r hr => by
    rw [abs_pow, abs_of_nonneg hr.1]
    exact pow_le_pow_left₀ hr.1 hr.2 j
  rw [← lamTv_eq, mul_comm] at h
  exact h

lemma lamCoefU_eq_mul_lamU (lam : SignedMeasure ℝ) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    lamCoefU lam a k = a ^ k * lamU lam a k := by
  unfold lamCoefU lamU
  rw [← sInt_const_mul]
  congr 1; ext r
  have h1 : a - r = a * (1 - r / a) := by field_simp [ha.ne']
  rw [h1, mul_pow]

/-! ### 2. Bessel-series expansion of `V_{w,λ}` and coefficientwise comparison -/

private lemma integral_bessel_swap {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hμ : ∀ᵐ r ∂μ, r ∈ Icc 0 R) (w : ℕ) (a t : ℝ) :
    Summable (fun k => besselCoeff w t k * ∫ r, (a - r) ^ k ∂μ) ∧
      ∫ r, kernelK w (a - r) t ∂μ =
        (2 * π * t) ^ (w - 1) * ∑' k, besselCoeff w t k * ∫ r, (a - r) ^ k ∂μ := by
  let F : ℕ → ℝ → ℝ := fun k r => besselCoeff w t k * (a - r) ^ k
  set M : ℝ := 4 * π ^ 2 * |t| * (|a| + R)
  have hM_nn : 0 ≤ M := by positivity [Real.pi_pos, hR]
  let B : ℕ → ℝ := fun k => M ^ k / (k.factorial : ℝ)
  have hB_sum : Summable B := Real.summable_pow_div_factorial M
  have hF_int : ∀ k, Integrable (F k) μ := fun k =>
    integrable_of_cont hμ (by unfold F; fun_prop)
  have hF_bd : ∀ k, ∀ r ∈ Icc 0 R, ‖F k r‖ ≤ B k := fun k r hr => by
    dsimp only [F, B]
    unfold besselCoeff
    have hfac1 : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hfac2 : (1 : ℝ) ≤ ((k + w - 1).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    have hfac2_pos : (0 : ℝ) < ((k + w - 1).factorial : ℝ) := by linarith only [hfac2]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow,
      abs_of_pos (mul_pos hfac1 hfac2_pos)]
    have har : |a - r| ≤ |a| + R := by
      have h1 := abs_sub a r
      have h2 : |r| ≤ R := by rw [abs_of_nonneg hr.1]; exact hr.2
      linarith only [h1, h2]
    have hprod : |4 * π ^ 2 * t| * |a - r| ≤ M := by
      rw [abs_mul, abs_of_pos (by positivity [Real.pi_pos] : 0 < 4 * π ^ 2)]
      dsimp only [M]
      have h4t : 0 ≤ 4 * π ^ 2 * |t| := by positivity [Real.pi_pos]
      exact mul_le_mul_of_nonneg_left har h4t
    have hpow : |4 * π ^ 2 * t| ^ k * |a - r| ^ k ≤ M ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hprod k
    calc |4 * π ^ 2 * t| ^ k / ((k.factorial : ℝ) * ((k + w - 1).factorial : ℝ)) * |a - r| ^ k
        = (|4 * π ^ 2 * t| ^ k * |a - r| ^ k) /
            ((k.factorial : ℝ) * ((k + w - 1).factorial : ℝ)) := by ring
      _ ≤ M ^ k / ((k.factorial : ℝ) * ((k + w - 1).factorial : ℝ)) := by gcongr
      _ ≤ M ^ k / (k.factorial : ℝ) := by
          refine div_le_div_of_nonneg_left (pow_nonneg hM_nn k) hfac1 ?_
          nlinarith only [hfac1, hfac2]
  have hsum_norm : Summable fun k => ∫ r, ‖F k r‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) (hB_sum.mul_right (μ.real univ))
    have h1 := norm_integral_le_of_norm_le_const (f := fun r => ‖F k r‖) (C := B k)
      (by filter_upwards [hμ] with r hr; rw [norm_norm]; exact hF_bd k r hr)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h1
    exact h1
  have hswap := integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hF_pull : ∀ k, ∫ r, F k r ∂μ = besselCoeff w t k * ∫ r, (a - r) ^ k ∂μ :=
    fun k => integral_const_mul _ _
  have hsum_F : Summable fun k => besselCoeff w t k * ∫ r, (a - r) ^ k ∂μ := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_norm
    rw [← hF_pull k]
    exact norm_integral_le_integral_norm (F k)
  refine ⟨hsum_F, ?_⟩
  have hker : ∀ r, kernelK w (a - r) t = (2 * π * t) ^ (w - 1) * ∑' k, F k r := fun r => by
    unfold kernelK
    congr 1
    exact tsum_congr fun k => kernelKTerm_eq w (a - r) t k
  simp_rw [hker]
  rw [integral_const_mul, ← hswap]
  congr 1
  exact tsum_congr fun k => hF_pull k

lemma summable_lamCoefU_series {R : ℝ} (hR : 0 ≤ R) {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) (w : ℕ) (a t : ℝ) :
    Summable fun k => besselCoeff w t k * lamCoefU lam a k := by
  have hs := lamSupp hsupp
  obtain ⟨hp, -⟩ := integral_bessel_swap hR hs.p w a t
  obtain ⟨hn, -⟩ := integral_bessel_swap hR hs.n w a t
  exact (hp.sub hn).congr fun k => by unfold lamCoefU sInt; ring

/-- **Bessel-series moment expansion of `V_{w,λ}`** (`positive_mixtures.tex`, Proposition PM-S0
`pmix:floor-criterion`). -/
theorem lamCardyV_eq_tsum {R : ℝ} (hR : 0 ≤ R) {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) (w : ℕ) (a t : ℝ) :
    lamCardyV w lam a t =
      (2 * π * t) ^ (w - 1) * ∑' k, besselCoeff w t k * lamCoefU lam a k := by
  have hs := lamSupp hsupp
  obtain ⟨hp_s, hp_eq⟩ := integral_bessel_swap hR hs.p w a t
  obtain ⟨hn_s, hn_eq⟩ := integral_bessel_swap hR hs.n w a t
  unfold lamCardyV cardyVS sInt
  rw [hp_eq, hn_eq, ← mul_sub, ← hp_s.tsum_sub hn_s]
  congr 1
  exact tsum_congr fun k => by unfold lamCoefU sInt; ring

/-- Coefficientwise lower comparison in `V(t)/t^{w-1}` gives pointwise lower comparison on `t ≥ 0`. -/
theorem lamCardyV_lower_of_coefU {R R' : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R')
    {lam lam' : SignedMeasure ℝ} (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0)
    (hsupp' : lam'.totalVariation (Icc 0 R')ᶜ = 0) (w : ℕ) {a t d : ℝ} (ht : 0 ≤ t)
    (h : ∀ k, d * lamCoefU lam' a k ≤ lamCoefU lam a k) :
    d * lamCardyV w lam' a t ≤ lamCardyV w lam a t := by
  rw [lamCardyV_eq_tsum hR' hsupp' w a t, lamCardyV_eq_tsum hR hsupp w a t]
  have hC : 0 ≤ (2 * π * t) ^ (w - 1) := by positivity [Real.pi_pos, ht]
  have hs' : Summable fun k => besselCoeff w t k * (d * lamCoefU lam' a k) :=
    ((summable_lamCoefU_series hR' hsupp' w a t).mul_left d).congr fun k => by ring
  have hle : ∑' k, besselCoeff w t k * (d * lamCoefU lam' a k) ≤
      ∑' k, besselCoeff w t k * lamCoefU lam a k :=
    hs'.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (h k) (besselCoeff_nonneg w ht k))
      (summable_lamCoefU_series hR hsupp w a t)
  have heq : ∑' k, besselCoeff w t k * (d * lamCoefU lam' a k) =
      d * ∑' k, besselCoeff w t k * lamCoefU lam' a k := by
    rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring
  calc d * ((2 * π * t) ^ (w - 1) * ∑' k, besselCoeff w t k * lamCoefU lam' a k)
      = (2 * π * t) ^ (w - 1) * (d * ∑' k, besselCoeff w t k * lamCoefU lam' a k) := by ring
    _ ≤ (2 * π * t) ^ (w - 1) * ∑' k, besselCoeff w t k * lamCoefU lam a k := by
        rw [← heq]; exact mul_le_mul_of_nonneg_left hle hC

/-- Coefficientwise upper comparison in `V(t)/t^{w-1}` gives pointwise upper comparison on `t ≥ 0`. -/
theorem lamCardyV_upper_of_coefU {R R' : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R')
    {lam lam' : SignedMeasure ℝ} (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0)
    (hsupp' : lam'.totalVariation (Icc 0 R')ᶜ = 0) (w : ℕ) {a t D : ℝ} (ht : 0 ≤ t)
    (h : ∀ k, lamCoefU lam a k ≤ D * lamCoefU lam' a k) :
    lamCardyV w lam a t ≤ D * lamCardyV w lam' a t := by
  rw [lamCardyV_eq_tsum hR' hsupp' w a t, lamCardyV_eq_tsum hR hsupp w a t]
  have hC : 0 ≤ (2 * π * t) ^ (w - 1) := by positivity [Real.pi_pos, ht]
  have hs' : Summable fun k => besselCoeff w t k * (D * lamCoefU lam' a k) :=
    ((summable_lamCoefU_series hR' hsupp' w a t).mul_left D).congr fun k => by ring
  have hle : ∑' k, besselCoeff w t k * lamCoefU lam a k ≤
      ∑' k, besselCoeff w t k * (D * lamCoefU lam' a k) :=
    (summable_lamCoefU_series hR hsupp w a t).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (h k) (besselCoeff_nonneg w ht k)) hs'
  have heq : ∑' k, besselCoeff w t k * (D * lamCoefU lam' a k) =
      D * ∑' k, besselCoeff w t k * lamCoefU lam' a k := by
    rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring
  calc (2 * π * t) ^ (w - 1) * ∑' k, besselCoeff w t k * lamCoefU lam a k
      ≤ (2 * π * t) ^ (w - 1) * ∑' k, besselCoeff w t k * (D * lamCoefU lam' a k) :=
        mul_le_mul_of_nonneg_left hle hC
    _ = D * ((2 * π * t) ^ (w - 1) * ∑' k, besselCoeff w t k * lamCoefU lam' a k) := by
        rw [heq]; ring

/-! ### 3. Entire Taylor expansion of `A(x)` and finite vanishing order `m` at `0` -/

lemma iteratedDeriv_lamAmp_eq {R : ℝ} {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) (j : ℕ) :
    iteratedDeriv j (lamAmp lam) = fun x =>
      sInt (lamPos lam) (lamNeg lam) fun r => (-4 * π * r) ^ j * Real.exp (-4 * π * r * x) := by
  have hs := lamSupp hsupp
  induction j with
  | zero =>
      ext x
      simp only [iteratedDeriv_zero, pow_zero, one_mul]
      rfl
  | succ j ih =>
      ext x
      rw [iteratedDeriv_succ, ih]
      exact (hasDerivAt_sInt_exp hs j x).deriv

/-- `A^{(j)}(0) = (-4π)^j ∫ r^j dλ(r)` for every `j : ℕ`. -/
theorem iteratedDeriv_lamAmp_zero {R : ℝ} {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) (j : ℕ) :
    iteratedDeriv j (lamAmp lam) 0 = (-4 * π) ^ j * lamMom lam j := by
  rw [iteratedDeriv_lamAmp_eq hsupp j]
  unfold lamMom
  rw [← sInt_const_mul]
  dsimp only
  congr 1; funext r
  simp only [mul_zero, Real.exp_zero, mul_one, mul_pow]

private lemma integral_exp_tsum_swap {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} (_hR : 0 ≤ R)
    (hμ : ∀ᵐ r ∂μ, r ∈ Icc 0 R) (x : ℝ) :
    Summable (fun j : ℕ => ((-4 * π * x) ^ j / (j.factorial : ℝ)) * ∫ r, r ^ j ∂μ) ∧
      ∫ r, Real.exp (-4 * π * r * x) ∂μ =
        ∑' j : ℕ, ((-4 * π * x) ^ j / (j.factorial : ℝ)) * ∫ r, r ^ j ∂μ := by
  let F : ℕ → ℝ → ℝ := fun j r => ((-4 * π * x) ^ j / (j.factorial : ℝ)) * r ^ j
  set M : ℝ := 4 * π * |x| * R
  let B : ℕ → ℝ := fun j => M ^ j / (j.factorial : ℝ)
  have hB_sum : Summable B := Real.summable_pow_div_factorial M
  have hF_int : ∀ j, Integrable (F j) μ := fun j =>
    integrable_of_cont hμ (by unfold F; fun_prop)
  have hF_bd : ∀ j, ∀ r ∈ Icc 0 R, ‖F j r‖ ≤ B j := fun j r hr => by
    dsimp only [F, B, M]
    have hfac : (0 : ℝ) < (j.factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow, abs_of_pos hfac,
      abs_of_nonneg hr.1, show |-4 * π * x| = 4 * π * |x| by
        rw [show -4 * π * x = -(4 * π) * x by ring, abs_mul, abs_neg,
          abs_of_pos (by positivity [Real.pi_pos])],
      div_mul_eq_mul_div, ← mul_pow]
    have h4x : 0 ≤ 4 * π * |x| := by positivity [Real.pi_pos]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg h4x hr.1) (mul_le_mul_of_nonneg_left hr.2 h4x) j) hfac.le
  have hsum_norm : Summable fun j => ∫ r, ‖F j r‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun j => ?_) (hB_sum.mul_right (μ.real univ))
    have h1 := norm_integral_le_of_norm_le_const
      (f := fun r => ‖F j r‖) (C := B j)
      (by filter_upwards [hμ] with r hr; rw [norm_norm]; exact hF_bd j r hr)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h1
    exact h1
  have hswap := integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hpull : ∀ j, ∫ r, F j r ∂μ = ((-4 * π * x) ^ j / (j.factorial : ℝ)) * ∫ r, r ^ j ∂μ :=
    fun j => integral_const_mul _ _
  have hsum_F : Summable fun j => ((-4 * π * x) ^ j / (j.factorial : ℝ)) * ∫ r, r ^ j ∂μ := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hsum_norm
    rw [← hpull j]
    exact norm_integral_le_integral_norm (F j)
  refine ⟨hsum_F, ?_⟩
  have hexp : ∀ r, Real.exp (-4 * π * r * x) = ∑' j : ℕ, F j r := fun r => by
    rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp (-4 * π * r * x)).tsum_eq]
    refine tsum_congr fun j => ?_
    dsimp only [F]
    rw [show -4 * π * r * x = (-4 * π * x) * r by ring, mul_pow]
    ring
  simp_rw [hexp]
  rw [← hswap]
  exact tsum_congr fun j => hpull j

/-- **Entire Taylor series of `A(x)`** on `ℝ`:
`A(x) = ∑' j, ((-4π x)^j / j!) ∫ r^j dλ(r)`. -/
theorem lamAmp_eq_tsum {R : ℝ} (hR : 0 ≤ R) {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) (x : ℝ) :
    lamAmp lam x = ∑' j : ℕ, ((-4 * π * x) ^ j / (j.factorial : ℝ)) * lamMom lam j := by
  have hs := lamSupp hsupp
  obtain ⟨hp_s, hp_eq⟩ := integral_exp_tsum_swap hR hs.p x
  obtain ⟨hn_s, hn_eq⟩ := integral_exp_tsum_swap hR hs.n x
  unfold lamAmp ampA sInt
  rw [hp_eq, hn_eq, ← hp_s.tsum_sub hn_s]
  exact tsum_congr fun j => by unfold lamMom sInt; ring

/-- `A(x) → λ({0})` as `x → ∞` for any compactly supported signed Borel measure `λ` on `[0, R]`. -/
theorem tendsto_lamAmp_atTop {R : ℝ} {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) :
    Tendsto (lamAmp lam) atTop (𝓝 (lam {0})) := by
  have hs := lamSupp hsupp
  have hz : lam {0} = (lamPos lam).real {0} - (lamNeg lam).real {0} :=
    SignedMeasure.apply_eq_posPart_real_sub_negPart_real lam (measurableSet_singleton (0 : ℝ))
  have hint_tend : ∀ {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ r ∂μ, r ∈ Icc 0 R) →
      Tendsto (fun x : ℝ => ∫ r, Real.exp (-4 * π * r * x) ∂μ) atTop (𝓝 (μ.real {0})) := by
    intro μ _ hμ
    let ind : ℝ → ℝ := ({0} : Set ℝ).indicator fun _ => (1 : ℝ)
    have heq : ∫ r, ind r ∂μ = μ.real {0} := by
      simp only [ind, integral_indicator_const (1 : ℝ) (measurableSet_singleton (0 : ℝ)),
        smul_eq_mul, mul_one]
    rw [← heq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
      (integrable_const (1 : ℝ)) ?_
    · exact Eventually.of_forall fun x =>
        (by fun_prop : Continuous fun r : ℝ => Real.exp (-4 * π * r * x)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      filter_upwards [hμ] with r hr
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have hrx : 0 ≤ r * x := mul_nonneg hr.1 hx
      nlinarith only [Real.pi_pos, hrx]
    · filter_upwards [hμ] with r hr
      by_cases h0 : r = 0
      · subst h0
        simp only [ind, Set.mem_singleton_iff, Set.indicator_of_mem, mul_zero, zero_mul,
          Real.exp_zero]
        exact tendsto_const_nhds
      · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm h0)
        simp only [ind, Set.mem_singleton_iff, h0, not_false_eq_true, Set.indicator_of_notMem]
        have hneg : -4 * π * r < 0 := by
          have h1 := mul_pos Real.pi_pos hr_pos
          linarith only [h1]
        exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
  rw [hz]
  exact (hint_tend hs.p).sub (hint_tend hs.n)

/-- **Existence of a nonzero moment from `λ({0}) > 0`** (Borel replacement for
`FloorMoment.exists_nonzero_mom`): if all moments `∫ r^j dλ` vanished, the entire Taylor series
`lamAmp_eq_tsum` would give `A(x) ≡ 0`, forcing `λ({0}) = lim_{x → ∞} A(x) = 0`. -/
theorem exists_nonzero_lamMom {R : ℝ} (hR : 0 ≤ R) {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) (hZ : 0 < lam {0}) :
    ∃ j : ℕ, lamMom lam j ≠ 0 := by
  by_contra hall
  push Not at hall
  have hzero : lamAmp lam = fun _ => (0 : ℝ) := by
    ext x
    rw [lamAmp_eq_tsum hR hsupp x]
    simp [hall]
  have ht1 := tendsto_lamAmp_atTop hsupp
  rw [hzero] at ht1
  have heq : lam {0} = 0 := tendsto_nhds_unique ht1 tendsto_const_nhds
  linarith only [hZ, heq]

/-- Sign of the first nonzero moment: if `A(x) > 0` on `(0, ∞)` and `lamMom lam j = 0` for `j < m`,
then `0 ≤ (-1)^m * lamMom lam m`. -/
theorem first_lamMom_sign {R : ℝ} (hR : 0 ≤ R) {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) (hA : ∀ x : ℝ, 0 < x → 0 < lamAmp lam x)
    {m : ℕ} (hm : ∀ j < m, lamMom lam j = 0) :
    0 ≤ (-1 : ℝ) ^ m * lamMom lam m := by
  have hs := lamSupp hsupp
  by_contra hneg
  push Not at hneg
  set b : ℝ := (-1 : ℝ) ^ m * lamMom lam m
  set TV : ℝ := lamTv lam
  have hTV : 0 ≤ TV := lamTv_nonneg lam
  set κ : ℝ := 2 * TV * R ^ (m + 1)
  have hκ0 : 0 ≤ κ := by positivity
  set β : ℝ := -b / (m.factorial : ℝ)
  have hβ0 : 0 < β := div_pos (by linarith only [hneg]) (by positivity)
  set y : ℝ := min (1 / (R + 1)) (β / (κ + 1))
  have hy0 : 0 < y := lt_min (by positivity) (by positivity)
  have hy1 : y ≤ 1 / (R + 1) := min_le_left _ _
  have hy2 : y ≤ β / (κ + 1) := min_le_right _ _
  have hRy : R * y ≤ 1 := by
    have h1 : y * (R + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hy1
    nlinarith only [h1, hy0]
  have hrem : ∀ r ∈ Icc 0 R,
      |Real.exp (-r * y) - ∑ j ∈ range (m + 1), (-r * y) ^ j / (j.factorial : ℝ)| ≤
        2 * (R * y) ^ (m + 1) := by
    intro r hr
    have hru : r * y ≤ R * y := mul_le_mul_of_nonneg_right hr.2 hy0.le
    have hry_nn : 0 ≤ r * y := mul_nonneg hr.1 hy0.le
    have habs : |-r * y| ≤ 1 := by
      rw [abs_of_nonpos (by linarith only [hry_nn])]
      linarith only [hru, hRy]
    refine (Real.exp_bound habs (n := m + 1) (by omega)).trans ?_
    have hcoef : ((m + 1).succ : ℝ) / (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hf : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m + 1))
      have hs1 : ((m + 1).succ : ℝ) = (m : ℝ) + 2 := by push_cast [Nat.succ_eq_add_one]; ring
      rw [hs1]; push_cast
      have hm1_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hf hm1_nn
      linarith only [hmul, hm1_nn]
    have hpow : |-r * y| ^ (m + 1) ≤ (R * y) ^ (m + 1) := by
      rw [abs_of_nonpos (by linarith only [hry_nn])]
      exact pow_le_pow_left₀ (by linarith only [hry_nn]) (by linarith only [hru]) _
    calc |-r * y| ^ (m + 1) * (((m + 1).succ : ℝ) / (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ)))
        ≤ (R * y) ^ (m + 1) * 2 := mul_le_mul hpow hcoef (by positivity) (by positivity)
      _ = 2 * (R * y) ^ (m + 1) := by ring
  have hpoly_int : ∀ {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ r ∂μ, r ∈ Icc 0 R) →
      ∫ r, (∑ j ∈ range (m + 1), (-r * y) ^ j / (j.factorial : ℝ)) ∂μ =
        ∑ j ∈ range (m + 1), ((-y) ^ j / (j.factorial : ℝ)) * ∫ r, r ^ j ∂μ := by
    intro μ _ hμ
    rw [integral_finsetSum _ fun j _ => integrable_of_cont hμ (by fun_prop)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfun : (fun r : ℝ => (-r * y) ^ j / (j.factorial : ℝ)) =
        fun r : ℝ => ((-y) ^ j / (j.factorial : ℝ)) * r ^ j := by
      ext r; rw [show -r * y = (-y) * r by ring, mul_pow]; ring
    rw [hfun, integral_const_mul]
  have hmain : sInt (lamPos lam) (lamNeg lam)
      (fun r => ∑ j ∈ range (m + 1), (-r * y) ^ j / (j.factorial : ℝ)) =
      y ^ m * b / (m.factorial : ℝ) := by
    unfold sInt
    rw [hpoly_int hs.p, hpoly_int hs.n, ← Finset.sum_sub_distrib]
    have hsum : ∑ j ∈ range (m + 1), (((-y) ^ j / (j.factorial : ℝ)) * ∫ r, r ^ j ∂lamPos lam -
        ((-y) ^ j / (j.factorial : ℝ)) * ∫ r, r ^ j ∂lamNeg lam) =
        ∑ j ∈ range (m + 1), ((-y) ^ j / (j.factorial : ℝ)) * lamMom lam j :=
      Finset.sum_congr rfl fun j _ => by unfold lamMom sInt; ring
    rw [hsum, Finset.sum_range_succ]
    have h0 : ∑ j ∈ range m, ((-y) ^ j / (j.factorial : ℝ)) * lamMom lam j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hm j (Finset.mem_range.mp hj), mul_zero]
    rw [h0, zero_add]
    dsimp only [b]
    rw [neg_pow]; ring
  have hg_sub : |lamGfun lam y - y ^ m * b / (m.factorial : ℝ)| ≤ TV * (2 * (R * y) ^ (m + 1)) := by
    rw [← hmain]
    unfold lamGfun
    rw [← sInt_sub hs (by fun_prop) (by fun_prop)]
    have h1 := abs_sInt_le hs (ε := 2 * (R * y) ^ (m + 1)) hrem
    rw [← lamTv_eq, mul_comm] at h1
    exact h1
  have hg_pos : 0 < lamGfun lam y := by
    rw [lamGfun_eq_lamAmp]
    exact hA (y / (4 * π)) (by positivity [Real.pi_pos, hy0])
  have hg_up : lamGfun lam y ≤ y ^ m * b / (m.factorial : ℝ) + TV * (2 * (R * y) ^ (m + 1)) := by
    have h1 := (abs_le.mp hg_sub).2
    linarith only [h1]
  have hyR : TV * (2 * (R * y) ^ (m + 1)) = κ * y * y ^ m := by
    dsimp only [κ]; rw [mul_pow, pow_succ y m]; ring
  have hkey : 0 < y ^ m * (b / (m.factorial : ℝ) + κ * y) := by
    have hid : y ^ m * (b / (m.factorial : ℝ) + κ * y) =
        y ^ m * b / (m.factorial : ℝ) + κ * y * y ^ m := by ring
    rw [hid, ← hyR]
    linarith only [hg_pos, hg_up]
  have hlt : κ * y < β := by
    have h1 : κ * y ≤ κ * (β / (κ + 1)) := mul_le_mul_of_nonneg_left hy2 hκ0
    have h2 : κ * (β / (κ + 1)) < β := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith only [hβ0]
    linarith only [h1, h2]
  have hb2 : b / (m.factorial : ℝ) = -β := by dsimp only [β]; ring
  rw [hb2] at hkey
  have hpos_fac := (mul_pos_iff_of_pos_left (pow_pos hy0 m)).mp hkey
  linarith only [hpos_fac, hlt]

/-- **Finite vanishing order `m` of `A` at `0` and positive leading moment `b_m > 0`**
(`positive_mixtures.tex`, Proposition PM-S0 `pmix:floor-criterion`, lines 599–608, 621–626):
under `λ({0}) > 0` and `A(x) > 0` (`x > 0`), there exists `m : ℕ` such that
`∫ r^j dλ = 0` and `A^{(j)}(0) = 0` for `j < m`, `b_m = (-1)^m ∫ r^m dλ > 0`,
`A^{(m)}(0) > 0`, and `m = 0 ↔ A(0) > 0`. -/
theorem exists_vanishing_order_pos {R : ℝ} (hR : 0 ≤ R) {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0)
    (hZ : 0 < lam {0}) (hA : ∀ x : ℝ, 0 < x → 0 < lamAmp lam x) :
    ∃ m : ℕ,
      (∀ j < m, lamMom lam j = 0) ∧
      0 < (-1 : ℝ) ^ m * lamMom lam m ∧
      (∀ j < m, iteratedDeriv j (lamAmp lam) 0 = 0) ∧
      0 < iteratedDeriv m (lamAmp lam) 0 ∧
      (m = 0 ↔ 0 < lamAmp lam 0) := by
  classical
  have hex := exists_nonzero_lamMom hR hsupp hZ
  let m : ℕ := Nat.find hex
  have hm_lt : ∀ j < m, lamMom lam j = 0 := fun j hj => by
    have h1 := Nat.find_min hex hj
    push Not at h1
    exact h1
  have hm_ne : lamMom lam m ≠ 0 := Nat.find_spec hex
  have hbm_nn : 0 ≤ (-1 : ℝ) ^ m * lamMom lam m := first_lamMom_sign hR hsupp hA hm_lt
  have hbm_ne : (-1 : ℝ) ^ m * lamMom lam m ≠ 0 :=
    mul_ne_zero (pow_ne_zero m (by norm_num)) hm_ne
  have hbm_pos : 0 < (-1 : ℝ) ^ m * lamMom lam m := lt_of_le_of_ne hbm_nn hbm_ne.symm
  have hderiv_lt : ∀ j < m, iteratedDeriv j (lamAmp lam) 0 = 0 := fun j hj => by
    rw [iteratedDeriv_lamAmp_zero hsupp j, hm_lt j hj, mul_zero]
  have hderiv_m : 0 < iteratedDeriv m (lamAmp lam) 0 := by
    rw [iteratedDeriv_lamAmp_zero hsupp m]
    have hid : (-4 * π) ^ m * lamMom lam m = (4 * π) ^ m * ((-1 : ℝ) ^ m * lamMom lam m) := by
      rw [show (-4 * π : ℝ) = (4 * π) * (-1) by ring, mul_pow]
      ring
    rw [hid]
    exact mul_pos (pow_pos (by positivity [Real.pi_pos]) m) hbm_pos
  have hA0_eq : lamAmp lam 0 = iteratedDeriv 0 (lamAmp lam) 0 := rfl
  refine ⟨m, hm_lt, hbm_pos, hderiv_lt, hderiv_m, ?_⟩
  constructor
  · rintro h0
    rw [hA0_eq, ← h0]
    exact hderiv_m
  · intro hA0_pos
    by_contra hm_pos
    have h0_lt : 0 < m := Nat.pos_of_ne_zero hm_pos
    have hz := hderiv_lt 0 h0_lt
    rw [← hA0_eq] at hz
    linarith only [hA0_pos, hz]

end FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.lamCardyV_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.lamCardyV_eq_tsum

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.exists_vanishing_order_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.exists_vanishing_order_pos
