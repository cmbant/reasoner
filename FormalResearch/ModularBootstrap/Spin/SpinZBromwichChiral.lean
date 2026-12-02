module

public import FormalResearch.ModularBootstrap.Spin.SpinZChiralLaplace

/-!
# SPIN-Z: the chiral Bromwich identity `isl:eq-H20`

Paper II, `spinning_integer_multipliers.tex`, `isl:H1`(1) proof.  For `c > 0`, `t > 0`, `s in C`, `N >= 0`:
`pi sqrt(2 t) (1/(2 pi i)) int_{Re z = c} z^{-1/2} e^{2 pi t z - 2 pi s / z} (1 - e^{-2 pi N / z}) dz
  = C_1(s, t) - C_1(s + N, t)` (`bromwich_chiral`).
Proof: the function `f(tau) = 1_{tau > 0} e^{-2 pi c tau} (C_1(s,tau) - C_1(s+N,tau)) / (pi sqrt(2 tau))` is
continuous and integrable (`eq:F9` bound), its Fourier transform is computed by the chiral Laplace identity
(`integral_chiC_sq_gaussian` after `tau = r^2`) and is integrable (`O(|p|^{-3/2})`), so Fourier inversion applies.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real FourierTransform

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `cosSqrt z = sum_n (-1)^n z^n / (2n)!`, the entire function `cos(sqrt z)`. -/
noncomputable def cosSqrt (z : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * z ^ n / ((2 * n).factorial : ℂ)

lemma summable_pow_div_two_factorial (R : ℝ) :
    Summable fun n : ℕ => |R| ^ n / ((2 * n).factorial : ℝ) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial |R|)
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
    (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast Nat.factorial_le (by omega))

lemma continuous_cosSqrt : Continuous cosSqrt := by
  rw [continuous_iff_continuousAt]
  intro z0
  set R : ℝ := ‖z0‖ + 1 with hR
  have hcont : ContinuousOn cosSqrt (Metric.ball (0 : ℂ) R) := by
    refine continuousOn_tsum (u := fun n : ℕ => |R| ^ n / ((2 * n).factorial : ℝ))
      (fun n => by fun_prop) (summable_pow_div_two_factorial R) (fun n z hz => ?_)
    have hz' : ‖z‖ ≤ |R| := by
      have := mem_ball_zero_iff.mp hz
      exact this.le.trans (le_abs_self _)
    have hf : ((2 * n).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have : ‖((2 * n).factorial : ℂ)‖ = ((2 * n).factorial : ℝ) := by simp
    rw [this]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity)
  exact hcont.continuousAt (Metric.isOpen_ball.mem_nhds (by
    rw [mem_ball_zero_iff, hR]; linarith))

lemma cosSqrt_sq (x : ℂ) : cosSqrt (x ^ 2) = Complex.cos x := by
  unfold cosSqrt
  rw [← (Complex.hasSum_cos x).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← pow_mul]

lemma chiC_eq_cosSqrt (c : ℝ) (A t : ℂ) :
    chiC c A t = cosSqrt (((4 * π / c : ℝ) : ℂ) ^ 2 * A * t) := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r ^ 2 = A * t := ⟨(A * t) ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
  rw [chiC_eq_cos_of_sq hr, ← cosSqrt_sq, mul_pow, hr]
  ring_nf

lemma continuous_chiC_right (c : ℝ) (A : ℂ) : Continuous fun t : ℝ => chiC c A (t : ℂ) := by
  have : (fun t : ℝ => chiC c A (t : ℂ)) =
      fun t : ℝ => cosSqrt (((4 * π / c : ℝ) : ℂ) ^ 2 * A * (t : ℂ)) := by
    ext t; exact chiC_eq_cosSqrt c A t
  rw [this]
  exact continuous_cosSqrt.comp (by fun_prop)

/-- The function `f(tau) = 1_{tau>0} e^{-2 pi c tau} (C_1(s,tau) - C_1(s+N,tau)) / (pi sqrt(2 tau))`. -/
noncomputable def bromwichF (c N : ℝ) (s : ℂ) (τ : ℝ) : ℂ :=
  if 0 < τ then
    cexp (-(2 * π * c : ℝ) * τ) * (chiC 1 s (τ : ℂ) - chiC 1 (s + N) (τ : ℂ)) /
      ((π * Real.sqrt (2 * τ) : ℝ) : ℂ)
  else 0

/-- Quantitative bound: `|f(tau)| <= K sqrt(tau) e^{-pi c tau}`, from `eq:F9`. -/
lemma norm_bromwichF_le {c N : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (s : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, ‖bromwichF c N s τ‖ ≤ K * Real.sqrt τ * Real.exp (-(π * c) * τ) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, ρ ^ 2 = s := ⟨s ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow s 2⟩
  set m : ℝ := |ρ.im| with hm
  refine ⟨8 * π * N * Real.exp (4 * π * m ^ 2 / c), by positivity, fun τ => ?_⟩
  by_cases hτ : 0 < τ
  swap
  · simp [bromwichF, hτ]
    positivity
  have hF9 := norm_chiC_sub_le (a := 1 / 2) (c := 1) (N := N) (u := 2 * τ) (by norm_num)
    one_pos hN (by positivity) ρ
  have e1 : (2 : ℂ) * (((1 / 2 : ℝ)) : ℂ) * ρ ^ 2 = s := by rw [hρ]; push_cast; ring
  have e2 : (((2 * τ : ℝ) : ℂ) / 2) = (τ : ℂ) := by push_cast; ring
  rw [e1, e2] at hF9
  have hsq : Real.sqrt (1 / 2) * Real.sqrt (2 * τ) = Real.sqrt τ := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have hexp : Real.exp (4 * π * Real.sqrt (1 / 2) * |ρ.im| * Real.sqrt (2 * τ) / 1) =
      Real.exp (4 * π * m * Real.sqrt τ) := by
    congr 1; rw [← hsq, hm]; ring
  rw [hexp] at hF9
  have hmin : min 2 (4 * π ^ 2 * N * (2 * τ) / 1 ^ 2) ≤ 8 * π ^ 2 * N * τ := by
    refine (min_le_right _ _).trans (le_of_eq ?_); ring
  have hD : ‖chiC 1 s τ - chiC 1 (s + N) τ‖ ≤ 8 * π ^ 2 * N * τ * Real.exp (4 * π * m * Real.sqrt τ) :=
    hF9.trans (mul_le_mul_of_nonneg_right hmin (Real.exp_pos _).le)
  have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hs2 : Real.sqrt τ ≤ Real.sqrt (2 * τ) := Real.sqrt_le_sqrt (by linarith)
  simp only [bromwichF, hτ, ite_true]
  rw [norm_div, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ π * Real.sqrt (2 * τ))]
  have hre : (-(2 * π * c : ℝ) * (τ : ℂ) : ℂ).re = -(2 * π * c) * τ := by simp
  rw [hre]
  have hpos : 0 < π * Real.sqrt (2 * τ) := by positivity
  rw [div_le_iff₀ hpos]
  have hAMGM : -(2 * π * c) * τ + 4 * π * m * Real.sqrt τ ≤ -(π * c) * τ + 4 * π * m ^ 2 / c := by
    have h := sq_nonneg (Real.sqrt τ * c - 2 * m)
    have hτ2 : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
    have : 0 ≤ π * (Real.sqrt τ * c - 2 * m) ^ 2 / c := by positivity
    have e : π * (Real.sqrt τ * c - 2 * m) ^ 2 / c =
        π * c * τ - 4 * π * m * Real.sqrt τ + 4 * π * m ^ 2 / c := by
      rw [div_eq_iff hc.ne']
      have h3 : (Real.sqrt τ * c - 2 * m) ^ 2 =
          Real.sqrt τ ^ 2 * c ^ 2 - 4 * m * c * Real.sqrt τ + 4 * m ^ 2 := by ring
      rw [h3, hτ2]
      field_simp
    linarith
  have hE : Real.exp (-(2 * π * c) * τ) * Real.exp (4 * π * m * Real.sqrt τ) ≤
      Real.exp (-(π * c) * τ) * Real.exp (4 * π * m ^ 2 / c) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr hAMGM
  calc Real.exp (-(2 * π * c) * τ) * ‖chiC 1 s τ - chiC 1 (s + N) τ‖
      ≤ Real.exp (-(2 * π * c) * τ) * (8 * π ^ 2 * N * τ * Real.exp (4 * π * m * Real.sqrt τ)) :=
        mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le
    _ = 8 * π ^ 2 * N * τ * (Real.exp (-(2 * π * c) * τ) * Real.exp (4 * π * m * Real.sqrt τ)) := by ring
    _ ≤ 8 * π ^ 2 * N * τ * (Real.exp (-(π * c) * τ) * Real.exp (4 * π * m ^ 2 / c)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (8 * π ^ 2 * N * (Real.exp (-(π * c) * τ) * Real.exp (4 * π * m ^ 2 / c))) * τ := by ring
    _ ≤ (8 * π ^ 2 * N * (Real.exp (-(π * c) * τ) * Real.exp (4 * π * m ^ 2 / c))) *
          (Real.sqrt τ * Real.sqrt (2 * τ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc τ = Real.sqrt τ * Real.sqrt τ := (Real.mul_self_sqrt hτ.le).symm
          _ ≤ Real.sqrt τ * Real.sqrt (2 * τ) := mul_le_mul_of_nonneg_left hs2 hsτ.le
    _ = _ := by ring

lemma continuous_bromwichF {c N : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (s : ℂ) :
    Continuous (bromwichF c N s) := by
  obtain ⟨K, hK0, hK⟩ := norm_bromwichF_le hc hN s
  rw [continuous_iff_continuousAt]
  intro τ0
  rcases lt_trichotomy τ0 0 with h | h | h
  · have : bromwichF c N s =ᶠ[𝓝 τ0] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with τ hτ
      simp [bromwichF, not_lt.mpr (le_of_lt (mem_Iio.mp hτ))]
    exact (continuousAt_const).congr this.symm
  · subst h
    have h0 : bromwichF c N s 0 = 0 := by simp [bromwichF]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun τ => hK τ) ?_
    have : Continuous fun τ : ℝ => K * Real.sqrt τ * Real.exp (-(π * c) * τ) := by fun_prop
    simpa using this.tendsto 0
  · have hg : ContinuousAt (fun τ : ℝ =>
        cexp (-(2 * π * c : ℝ) * τ) * (chiC 1 s (τ : ℂ) - chiC 1 (s + N) (τ : ℂ)) /
          ((π * Real.sqrt (2 * τ) : ℝ) : ℂ)) τ0 := by
      refine ContinuousAt.div ?_ ?_ ?_
      · exact ((by fun_prop : Continuous fun τ : ℝ => cexp (-(2 * π * c : ℝ) * τ)).mul
          ((continuous_chiC_right 1 s).sub (continuous_chiC_right 1 (s + N)))).continuousAt
      · exact (by fun_prop : Continuous fun τ : ℝ => ((π * Real.sqrt (2 * τ) : ℝ) : ℂ)).continuousAt
      · have : 0 < π * Real.sqrt (2 * τ0) := by positivity
        exact_mod_cast this.ne'
    have : bromwichF c N s =ᶠ[𝓝 τ0] fun τ : ℝ =>
        cexp (-(2 * π * c : ℝ) * τ) * (chiC 1 s (τ : ℂ) - chiC 1 (s + N) (τ : ℂ)) /
          ((π * Real.sqrt (2 * τ) : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds h] with τ hτ
      simp [bromwichF, mem_Ioi.mp hτ]
    exact hg.congr this.symm

lemma integrable_bromwichF {c N : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (s : ℂ) :
    Integrable (bromwichF c N s) := by
  obtain ⟨K, hK0, hK⟩ := norm_bromwichF_le hc hN s
  have hint : Integrable (fun τ : ℝ => K * Real.sqrt τ * Real.exp (-(π * c) * τ)) := by
    have h1 : IntegrableOn (fun τ : ℝ => K * Real.sqrt τ * Real.exp (-(π * c) * τ)) (Ioi 0) := by
      have : IntegrableOn (fun x : ℝ => K * (x ^ (1 / 2 : ℝ) * Real.exp (-(π * c) * x ^ (1 : ℝ))))
          (Ioi 0) :=
        Integrable.const_mul (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1 / 2)
          (b := π * c) (by norm_num) one_pos (by positivity)) K
      refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
      simp only [Real.rpow_one, Real.sqrt_eq_rpow]
      ring
    have h2 : IntegrableOn (fun τ : ℝ => K * Real.sqrt τ * Real.exp (-(π * c) * τ)) (Iic 0) := by
      refine (integrableOn_zero).congr_fun (fun τ hτ => ?_) measurableSet_Iic
      simp [Real.sqrt_eq_zero_of_nonpos (mem_Iic.mp hτ)]
    have := h2.union h1
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  exact hint.mono' (continuous_bromwichF hc hN s).aestronglyMeasurable
    (Filter.Eventually.of_forall hK)

lemma norm_chiC_one_le (A : ℂ) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ τ : ℝ, 0 ≤ τ → ‖chiC 1 A (τ : ℂ)‖ ≤ Real.exp (4 * π * m * Real.sqrt τ) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, ρ ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  refine ⟨|ρ.im|, abs_nonneg _, fun τ hτ => ?_⟩
  have hs : (Real.sqrt τ : ℝ) ^ 2 = τ := Real.sq_sqrt hτ
  have h : (ρ * (Real.sqrt τ : ℝ)) ^ 2 = A * (τ : ℂ) := by
    rw [mul_pow, hρ]; congr 1; rw [← Complex.ofReal_pow, hs]
  rw [chiC_eq_cos_of_sq h]
  refine (norm_cos_le _).trans (le_of_eq ?_)
  congr 1
  have : (((4 * π / 1 : ℝ) : ℂ) * (ρ * (Real.sqrt τ : ℝ))).im = 4 * π * Real.sqrt τ * ρ.im := by
    simp; ring
  rw [this, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * π * Real.sqrt τ)]
  ring

lemma integrableOn_chiC_laplace {c : ℝ} (hc : 0 < c) (A p : ℂ) (hp : p.re = c) :
    IntegrableOn (fun τ : ℝ => chiC 1 A (τ : ℂ) * cexp (-(2 * π * p) * (τ : ℂ)) /
      ((Real.sqrt τ : ℝ) : ℂ)) (Ioi 0) := by
  obtain ⟨m, hm0, hm⟩ := norm_chiC_one_le A
  have hg : IntegrableOn (fun x : ℝ => Real.exp (4 * π * m ^ 2 / c) *
      (x ^ (-(1 / 2) : ℝ) * Real.exp (-(π * c) * x ^ (1 : ℝ)))) (Ioi 0) :=
    Integrable.const_mul (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2))
      (b := π * c) (by norm_num) one_pos (by positivity)) _
  refine hg.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuous_chiC_right 1 A).mul (by fun_prop)).continuousOn
    · exact (by fun_prop : Continuous fun τ : ℝ => ((Real.sqrt τ : ℝ) : ℂ)).continuousOn
    · intro τ hτ
      exact_mod_cast (Real.sqrt_pos.mpr (mem_Ioi.mp hτ)).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ' : 0 < τ := mem_Ioi.mp hτ
    have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ'
    rw [norm_div, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsτ]
    have hre : (-(2 * π * p) * (τ : ℂ)).re = -(2 * π * c) * τ := by
      simp [hp]
    rw [hre, Real.rpow_one, Real.rpow_neg hτ'.le, ← Real.sqrt_eq_rpow]
    have hAMGM : 4 * π * m * Real.sqrt τ + -(2 * π * c) * τ ≤ 4 * π * m ^ 2 / c + -(π * c) * τ := by
      have h := sq_nonneg (Real.sqrt τ * c - 2 * m)
      have hτ2 : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ'.le
      have : 0 ≤ π * (Real.sqrt τ * c - 2 * m) ^ 2 / c := by positivity
      have e : π * (Real.sqrt τ * c - 2 * m) ^ 2 / c =
          π * c * τ - 4 * π * m * Real.sqrt τ + 4 * π * m ^ 2 / c := by
        rw [div_eq_iff hc.ne']
        have h3 : (Real.sqrt τ * c - 2 * m) ^ 2 =
            Real.sqrt τ ^ 2 * c ^ 2 - 4 * m * c * Real.sqrt τ + 4 * m ^ 2 := by ring
        rw [h3, hτ2]
        field_simp
      linarith
    have hE : Real.exp (4 * π * m * Real.sqrt τ) * Real.exp (-(2 * π * c) * τ) ≤
        Real.exp (4 * π * m ^ 2 / c) * Real.exp (-(π * c) * τ) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr hAMGM
    calc ‖chiC 1 A (τ : ℂ)‖ * Real.exp (-(2 * π * c) * τ) / Real.sqrt τ
        ≤ Real.exp (4 * π * m * Real.sqrt τ) * Real.exp (-(2 * π * c) * τ) / Real.sqrt τ := by
          gcongr; exact hm τ hτ'.le
      _ ≤ Real.exp (4 * π * m ^ 2 / c) * Real.exp (-(π * c) * τ) / Real.sqrt τ := by
          gcongr
      _ = _ := by ring

/-- The chiral Laplace identity in the variable `tau = r^2`:
`int_0^infty C_1(A, tau) e^{-2 pi p tau} tau^{-1/2} dtau = (pi/(2 pi p))^{1/2} e^{-2 pi A/p}`. -/
theorem integral_Ioi_chiC_laplace {p : ℂ} (hp : 0 < p.re) (A : ℂ) :
    ∫ τ in Ioi (0 : ℝ), chiC 1 A (τ : ℂ) * cexp (-(2 * π * p) * (τ : ℂ)) /
      ((Real.sqrt τ : ℝ) : ℂ) =
      (π / (2 * π * p)) ^ (1 / 2 : ℂ) * cexp (-(2 * π * A) / p) := by
  set h : ℝ → ℂ := fun x => chiC 1 A ((x : ℂ) ^ 2) * cexp (-(2 * π * p) * (x : ℂ) ^ 2) with hh
  have hb : 0 < (2 * π * p).re := by
    have : (2 * π * p).re = 2 * π * p.re := by simp
    rw [this]; positivity
  have hint : Integrable h := by
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, ρ ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
    have e : ∀ r : ℝ, h r = (1 / 2) * (cexp (I * (4 * π * ρ) * r + 0) * cexp (-(2 * π * p) * (r : ℂ) ^ 2) +
        cexp (I * (-(4 * π * ρ)) * r + 0) * cexp (-(2 * π * p) * (r : ℂ) ^ 2)) := by
      intro r
      rw [hh]; simp only
      rw [chiC_one_sq hρ, Complex.cos]
      have h1 : I * (4 * π * ρ) * (r : ℂ) + 0 = (4 * π * (ρ * r)) * I := by ring
      have h2 : I * (-(4 * π * ρ)) * (r : ℂ) + 0 = -(4 * π * (ρ * r)) * I := by ring
      rw [h1, h2]; ring
    have i1 := integrable_cexp_quadratic hb (I * (4 * π * ρ)) 0
    have i2 := integrable_cexp_quadratic hb (I * (-(4 * π * ρ))) 0
    have : h = fun r : ℝ => (1 / 2 : ℂ) * (cexp (-(2 * π * p) * (r : ℂ) ^ 2 + I * (4 * π * ρ) * r + 0) +
        cexp (-(2 * π * p) * (r : ℂ) ^ 2 + I * (-(4 * π * ρ)) * r + 0)) := by
      ext r; rw [e r]; simp only [← Complex.exp_add]; congr 2 <;> congr 1 <;> ring
    rw [this]
    exact (i1.add i2).const_mul _
  have heven : ∀ x, h (-x) = h x := by
    intro x; simp [hh]
  have hR : ∫ x, h x = 2 * ∫ x in Ioi (0 : ℝ), h x := by
    rw [← integral_add_compl measurableSet_Iic hint, compl_Iic]
    have := integral_comp_neg_Iic (0 : ℝ) h
    simp only [heven, neg_zero] at this
    rw [this]; ring
  have hG := integral_chiC_sq_gaussian hp A
  have hsub := integral_comp_rpow_Ioi (fun τ : ℝ => chiC 1 A (τ : ℂ) * cexp (-(2 * π * p) * (τ : ℂ)) /
      ((Real.sqrt τ : ℝ) : ℂ)) (p := 2) (by norm_num)
  rw [← hsub]
  have hcongr : ∀ x ∈ Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) •
      (chiC 1 A (((x ^ (2 : ℝ) : ℝ)) : ℂ) * cexp (-(2 * π * p) * ((x ^ (2 : ℝ) : ℝ) : ℂ)) /
        ((Real.sqrt (x ^ (2 : ℝ)) : ℝ) : ℂ)) = (2 : ℂ) * h x := by
    intro x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have e1 : x ^ (2 : ℝ) = x ^ 2 := by exact_mod_cast Real.rpow_two x
    have e2 : Real.sqrt (x ^ 2) = x := Real.sqrt_sq hx0.le
    simp only [e1, e2, hh, Complex.real_smul]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, abs_two]
    push_cast
    have : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have : ∫ x, h x = (π / (2 * π * p)) ^ (1 / 2 : ℂ) * cexp (-(2 * π * A) / p) := hG
  rw [← this, hR]

lemma arg_ne_pi_of_re_pos {p : ℂ} (hp : 0 < p.re) : p.arg ≠ π := by
  intro h
  have := Complex.arg_eq_pi_iff.mp h
  linarith [this.1]

lemma theta_eq {p : ℂ} (hp : 0 < p.re) :
    (π / (2 * π * p)) ^ (1 / 2 : ℂ) = (((Real.sqrt 2 : ℝ)) : ℂ)⁻¹ * p ^ (-(1 / 2 : ℂ)) := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (π : ℂ) / (2 * π * p) = (((2 : ℝ) : ℂ) * p)⁻¹ := by push_cast; field_simp
  have h2p : (((2 : ℝ) : ℂ) * p) ≠ 0 := by
    have : (((2 : ℝ) : ℂ)) ≠ 0 := by norm_num
    exact mul_ne_zero this hp0
  have harg : (((2 : ℝ) : ℂ) * p).arg ≠ π := by
    rw [Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 2)]
    exact arg_ne_pi_of_re_pos hp
  rw [h1, Complex.cpow_def_of_ne_zero (inv_ne_zero h2p), Complex.log_inv _ harg,
    Complex.log_ofReal_mul (by norm_num) hp0, Complex.cpow_def_of_ne_zero hp0]
  have hs : (((Real.sqrt 2 : ℝ)) : ℂ)⁻¹ = cexp (-(1 / 2 : ℂ) * (Real.log 2 : ℂ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
    push_cast
    rw [← Complex.exp_neg]; congr 1; ring
  rw [hs, ← Complex.exp_add]
  congr 1; ring

/-- The integrand of the Bromwich integral, with `p = c + i xi`. -/
noncomputable def bromwichG (c N : ℝ) (s : ℂ) (ξ : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ((c : ℂ) + ξ * I) ^ (-(1 / 2 : ℂ)) *
    (cexp (-(2 * π * s) / ((c : ℂ) + ξ * I)) - cexp (-(2 * π * (s + N)) / ((c : ℂ) + ξ * I)))

/-- The Fourier transform of `bromwichF` is `bromwichG`. -/
theorem fourier_bromwichF {c N : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (s : ℂ) (ξ : ℝ) :
    𝓕 (bromwichF c N s) ξ = bromwichG c N s ξ := by
  set q : ℂ := (c : ℂ) + ξ * I with hq
  have hqre : q.re = c := by simp [hq]
  have hqpos : 0 < q.re := by rw [hqre]; exact hc
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hsupp : ∀ v ∈ (Ioi (0 : ℝ))ᶜ, Complex.exp (↑(-2 * π * v * ξ) * Complex.I) • bromwichF c N s v = 0 := by
    intro v hv
    have : ¬ 0 < v := by simpa using hv
    simp [bromwichF, this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hcongr : ∀ v ∈ Ioi (0 : ℝ), Complex.exp (↑(-2 * π * v * ξ) * Complex.I) • bromwichF c N s v =
      ((π : ℂ) * (Real.sqrt 2 : ℝ))⁻¹ *
        (chiC 1 s (v : ℂ) * cexp (-(2 * π * q) * (v : ℂ)) / ((Real.sqrt v : ℝ) : ℂ) -
         chiC 1 (s + N) (v : ℂ) * cexp (-(2 * π * q) * (v : ℂ)) / ((Real.sqrt v : ℝ) : ℂ)) := by
    intro v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    have hsv : (Real.sqrt v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv0).ne'
    have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : Real.sqrt (2 * v) = Real.sqrt 2 * Real.sqrt v := Real.sqrt_mul (by norm_num) v
    simp only [bromwichF, hv0, ite_true, smul_eq_mul]
    have hexp : cexp (↑(-2 * π * v * ξ) * I) * cexp (-(2 * π * c : ℝ) * (v : ℂ)) =
        cexp (-(2 * π * q) * (v : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; rw [hq]; push_cast; ring
    rw [hsq]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs2
    have h3 : ((Real.sqrt v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsv
    rw [← hexp]
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_sub (integrableOn_chiC_laplace hc s q hqre) (integrableOn_chiC_laplace hc (s + N) q hqre),
    integral_Ioi_chiC_laplace hqpos, integral_Ioi_chiC_laplace hqpos, theta_eq hqpos]
  unfold bromwichG
  rw [← hq]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h22 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  field_simp
  rw [h22]

lemma norm_exp_sub_one_le' (b : ℂ) : ‖cexp b - 1‖ ≤ 2 * ‖b‖ * Real.exp ‖b‖ := by
  by_cases hb : ‖b‖ ≤ 1
  · have := Complex.norm_exp_sub_one_le hb
    have h1 : 1 ≤ Real.exp ‖b‖ := Real.one_le_exp (norm_nonneg _)
    nlinarith [norm_nonneg b]
  · push_neg at hb
    have h1 : ‖cexp b‖ ≤ Real.exp ‖b‖ := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (Complex.re_le_norm b)
    have h2 : ‖cexp b - 1‖ ≤ ‖cexp b‖ + 1 := by simpa using norm_sub_le (cexp b) 1
    have h3 : 1 ≤ Real.exp ‖b‖ := Real.one_le_exp (norm_nonneg _)
    nlinarith [Real.exp_pos ‖b‖]

lemma norm_bromwichG_le {c N : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (s : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℝ, ‖bromwichG c N s ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) := by
  set κ : ℝ := min c 1 / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨(2 * π)⁻¹ * (2 * (2 * π * N) * Real.exp (2 * π * (‖s‖ + N) / c)) * κ ^ (-(3 / 2 : ℝ)),
    by positivity, fun ξ => ?_⟩
  set q : ℂ := (c : ℂ) + ξ * I with hq
  have hqre : q.re = c := by simp [hq]
  have hq0 : q ≠ 0 := by intro h; rw [h] at hqre; simp at hqre; linarith
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hqc : c ≤ ‖q‖ := hqre ▸ Complex.re_le_norm q
  have hqξ : |ξ| ≤ ‖q‖ := by
    have : q.im = ξ := by simp [hq]
    rw [← this]; exact Complex.abs_im_le_norm q
  have hq1 : κ * (1 + ‖ξ‖) ≤ ‖q‖ := by
    rw [Real.norm_eq_abs, hκ]
    have h1 : min c 1 ≤ c := min_le_left _ _
    have h2 : min c 1 ≤ 1 := min_le_right _ _
    have h3 : 0 < min c 1 := lt_min hc one_pos
    nlinarith [abs_nonneg ξ]
  have hpow : ‖q ^ (-(1 / 2 : ℂ))‖ = ‖q‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_of_ne_zero hq0]; simp
  have hπn : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul]; simp [abs_of_pos Real.pi_pos]
  have ha : ‖cexp (-(2 * π * s) / q)‖ ≤ Real.exp (2 * π * ‖s‖ / c) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    have : ‖-(2 * π * s) / q‖ = 2 * π * ‖s‖ / ‖q‖ := by
      rw [norm_div, norm_neg, norm_mul, hπn]
    rw [this]
    exact div_le_div_of_nonneg_left (by positivity) hc hqc
  set b : ℂ := -(2 * π * (N : ℂ)) / q with hb
  have hbn : ‖b‖ = 2 * π * N / ‖q‖ := by
    rw [hb, norm_div, norm_neg, norm_mul, hπn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hN]
  have hbc : ‖b‖ ≤ 2 * π * N / c := by
    rw [hbn]; exact div_le_div_of_nonneg_left (by positivity) hc hqc
  have hdiff : cexp (-(2 * π * s) / q) - cexp (-(2 * π * (s + N)) / q) =
      cexp (-(2 * π * s) / q) * (1 - cexp b) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, hb]
    congr 2; ring
  have hD : ‖cexp (-(2 * π * s) / q) - cexp (-(2 * π * (s + N)) / q)‖ ≤
      Real.exp (2 * π * ‖s‖ / c) * (2 * (2 * π * N / ‖q‖) * Real.exp (2 * π * N / c)) := by
    rw [hdiff, norm_mul, ← norm_neg (1 - cexp b), neg_sub]
    refine mul_le_mul ha ?_ (norm_nonneg _) (Real.exp_pos _).le
    refine (norm_exp_sub_one_le' b).trans ?_
    rw [hbn]
    gcongr
  have hq32 : ‖q‖ ^ (-(1 / 2 : ℝ)) * (1 / ‖q‖) = ‖q‖ ^ (-(3 / 2 : ℝ)) := by
    have h : (1 / ‖q‖) = ‖q‖ ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [h, ← Real.rpow_add hqn]; norm_num
  have hrp : ‖q‖ ^ (-(3 / 2 : ℝ)) ≤ κ ^ (-(3 / 2 : ℝ)) * (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.mul_rpow hκ0.le (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hq1 (by norm_num)
  unfold bromwichG
  rw [← hq, norm_mul, norm_mul, norm_inv, hπn, hpow]
  calc (2 * π)⁻¹ * ‖q‖ ^ (-(1 / 2 : ℝ)) *
        ‖cexp (-(2 * π * s) / q) - cexp (-(2 * π * (s + N)) / q)‖
      ≤ (2 * π)⁻¹ * ‖q‖ ^ (-(1 / 2 : ℝ)) *
        (Real.exp (2 * π * ‖s‖ / c) * (2 * (2 * π * N / ‖q‖) * Real.exp (2 * π * N / c))) := by
        gcongr
    _ = ((2 * π)⁻¹ * (2 * (2 * π * N) * Real.exp (2 * π * (‖s‖ + N) / c))) *
          (‖q‖ ^ (-(1 / 2 : ℝ)) * (1 / ‖q‖)) := by
        have : Real.exp (2 * π * (‖s‖ + N) / c) =
            Real.exp (2 * π * ‖s‖ / c) * Real.exp (2 * π * N / c) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; field_simp
    _ ≤ ((2 * π)⁻¹ * (2 * (2 * π * N) * Real.exp (2 * π * (‖s‖ + N) / c))) *
          (κ ^ (-(3 / 2 : ℝ)) * (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ))) := by
        rw [hq32]; gcongr
    _ = _ := by ring

lemma continuous_bromwichG {c N : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (s : ℂ) :
    Continuous (bromwichG c N s) := by
  have : bromwichG c N s = 𝓕 (bromwichF c N s) := by
    funext ξ; exact (fourier_bromwichF hc hN s ξ).symm
  rw [this]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (integrable_bromwichF hc hN s)

lemma integrable_bromwichG {c N : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (s : ℂ) :
    Integrable (bromwichG c N s) := by
  obtain ⟨K, hK0, hK⟩ := norm_bromwichG_le hc hN s
  have : Integrable (fun ξ : ℝ => K * (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (by norm_num)).const_mul K
  exact this.mono' (continuous_bromwichG hc hN s).aestronglyMeasurable
    (Filter.Eventually.of_forall hK)

/-- **`isl:eq-H20`**, the chiral Bromwich identity: for `c > 0`, `t > 0`, `s in C`, `N >= 0`,
`pi sqrt(2 t) (1/(2 pi i)) int_{Re z = c} z^{-1/2} e^{2 pi t z - 2 pi s/z} (1 - e^{-2 pi N/z}) dz
  = C_1(s,t) - C_1(s+N,t)`, with `z = c + i y`, `dz = i dy`. -/
theorem bromwich_chiral {c N : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ((π * Real.sqrt (2 * t) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ * ∫ y : ℝ,
      ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * s / ((c : ℂ) + y * I)) *
        (1 - cexp (-(2 * π * N) / ((c : ℂ) + y * I)))) =
      chiC 1 s (t : ℂ) - chiC 1 (s + N) (t : ℂ) := by
  have hinv := congrFun ((continuous_bromwichF hc hN s).fourierInv_fourier_eq
    (integrable_bromwichF hc hN s)
    (by
      have : 𝓕 (bromwichF c N s) = bromwichG c N s := by
        funext ξ; exact fourier_bromwichF hc hN s ξ
      rw [this]; exact integrable_bromwichG hc hN s)) t
  rw [Real.fourierInv_eq'] at hinv
  have hF : 𝓕 (bromwichF c N s) = bromwichG c N s := by
    funext ξ; exact fourier_bromwichF hc hN s ξ
  simp only [hF] at hinv
  have hft : bromwichF c N s t = cexp (-(2 * π * c : ℝ) * t) * (chiC 1 s (t : ℂ) - chiC 1 (s + N) (t : ℂ)) /
      ((π * Real.sqrt (2 * t) : ℝ) : ℂ) := by simp [bromwichF, ht]
  rw [hft] at hinv
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hin : ∀ v : ℝ, inner ℝ v t = t * v := by intro v; simp [real_inner_comm]
  simp only [hin, smul_eq_mul] at hinv
  have hint : ∀ y : ℝ, ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * s / ((c : ℂ) + y * I)) *
        (1 - cexp (-(2 * π * N) / ((c : ℂ) + y * I))) =
      (2 * π : ℂ) * cexp (2 * π * c * t) * (cexp (↑(2 * π * (t * y)) * I) * bromwichG c N s y) := by
    intro y
    set p : ℂ := (c : ℂ) + y * I with hp
    have e1 : cexp (2 * π * t * p - 2 * π * s / p) =
        cexp (2 * π * c * t) * cexp (↑(2 * π * (t * y)) * I) * cexp (-(2 * π * s) / p) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hp]; push_cast; ring
    have e2 : cexp (-(2 * π * s) / p) * (1 - cexp (-(2 * π * N) / p)) =
        cexp (-(2 * π * s) / p) - cexp (-(2 * π * (s + N)) / p) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
    unfold bromwichG
    rw [← hp, e1]
    have e3 : (2 * π : ℂ) * cexp (2 * π * c * t) * (cexp (↑(2 * π * (t * y)) * I) *
        ((2 * π : ℂ)⁻¹ * p ^ (-(1 / 2 : ℂ)) *
          (cexp (-(2 * π * s) / p) - cexp (-(2 * π * (s + N)) / p)))) =
        p ^ (-(1 / 2 : ℂ)) * (cexp (2 * π * c * t) * cexp (↑(2 * π * (t * y)) * I)) *
          (cexp (-(2 * π * s) / p) - cexp (-(2 * π * (s + N)) / p)) := by
      field_simp
    rw [e3, ← e2]; ring
  simp only [hint]
  rw [integral_const_mul]
  have e4 : ((π * Real.sqrt (2 * t) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < π * Real.sqrt (2 * t) := by positivity
    exact_mod_cast this.ne'
  have e5 : cexp (-↑(2 * π * c) * ↑t) * cexp (2 * π * c * t) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  have hmul : ∀ I0 : ℂ, (2 * π : ℂ)⁻¹ * ((2 * π : ℂ) * cexp (2 * π * c * t) * I0) =
      cexp (2 * π * c * t) * I0 := by
    intro I0; field_simp
  rw [hmul, hinv]
  have e6 : cexp (2 * π * c * t) * cexp (-↑(2 * π * c) * ↑t) = 1 := by rw [mul_comm]; exact e5
  calc ((π * Real.sqrt (2 * t) : ℝ) : ℂ) * (cexp (2 * π * c * t) *
        (cexp (-↑(2 * π * c) * ↑t) * (chiC 1 s ↑t - chiC 1 (s + ↑N) ↑t) /
          ((π * Real.sqrt (2 * t) : ℝ) : ℂ)))
      = (cexp (2 * π * c * t) * cexp (-↑(2 * π * c) * ↑t)) *
          (chiC 1 s ↑t - chiC 1 (s + ↑N) ↑t) *
          (((π * Real.sqrt (2 * t) : ℝ) : ℂ) / ((π * Real.sqrt (2 * t) : ℝ) : ℂ)) := by ring
    _ = _ := by rw [e6, div_self e4]; ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.bromwich_chiral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.bromwich_chiral

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.integral_Ioi_chiC_laplace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.integral_Ioi_chiC_laplace

end FormalResearch.ModularBootstrap.Spin.SpinZ
