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
open scoped Real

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

end FormalResearch.ModularBootstrap.Spin.SpinZ
