module

public import FormalResearch.ModularBootstrap.Poincare.ChiralLaplace
public import FormalResearch.ModularBootstrap.Integrality.Kernel.Defs

/-!
# Single-modulus common-shift Fourier inversion (package P3)

Paper II, `spinning_integer_poincare.tex`, `isl:F1`(1) proof (unfolding and chiral Laplace
inversion) and `integrality_lattice.tex`, Lemma INT-5A (`int:poinc`, *Unfolding* paragraph).
Design: `FormalResearch/ModularBootstrap/POINCARE_LAYER_DESIGN.md` (§1, §2 row P3, §3a).

For a single modulus `c > 0` (in particular `c ≥ 1`), real `y > 0`, arbitrary complex parameters
`A, B : ℂ` and real common shift `s ≥ 0`:

1. **Chiral kernels and common-shift convolution.** Define the zero-extended chiral kernel
   `k_{c,y,A}(t) = 1_{t>0} √(2/t) C_c(A, t) e^{-2πyt}` (`chiralKernel`) and its common-shift
   difference `k_{c,y,A} - k_{c,y,A+s}` (`chiralKernelDiff`). The difference is continuous,
   bounded, and `L¹` on `ℝ` (vanishing like `O(√t)` at `0`). Forming the difference before
   convolving gives
   `h_{c,y,A,B,s}(v) = ((k_A - k_{A+s}) ⋆ ǩ_B + k_{A+s} ⋆ (k_B - k_{B+s})̌)(v)`
   (`commonShiftConv`), which is continuous and `L¹` on all of `ℝ` (including `v = 0` and `v < 0`).
2. **Inverse Fourier transform, `O((y² + u²)⁻³/²)` decay, and pointwise inversion.**
   With `p = y - i u` and `p̄ = y + i u`, the inverse Fourier transform `𝓕⁻ h(u)` equals
   `commonShiftTransform c y A B s u = p⁻¹/² p̄⁻¹/² (exp(-2πA/(c²p) - 2πB/(c²p̄)) - exp(-2π(A+s)/(c²p) - 2π(B+s)/(c²p̄)))`.
   Because `1/p + 1/p̄ = 2y/(y² + u²)`, this decays as `O((y² + u²)⁻³/²)`, hence is integrable
   (and `O(|u|⁻³)` at infinity for Poisson summation). Pointwise Fourier inversion via
   `Continuous.fourier_fourierInv_eq` gives `𝓕 (commonShiftTransform c y A B s) v = h(v)` for
   every real `v` (in particular every integer `J : ℤ`, including `J = 0` and `J < 0`).
3. **Energy-spin change of variables, `poincKernel` bridge, and shared row estimate.**
   Setting `t_L = (E + v)/2`, `t_R = (E - v)/2` (`E = 2 t_L - v = 2 t_R + v`) transforms `h(v)`
   into
   `∫ E in Ioi |v|, (2 / √(E² - v²)) Δ_{c,A,B,s}(E, v) e^{-2πyE} dE`,
   where `Δ_{c,A,B,s}(E, v) = C_c(A, t_L) C_c(B, t_R) - C_c(A+s, t_L) C_c(B+s, t_R)`
   (`commonShiftDelta`). When `A = (B₀ + J₀)/2`, `B = (B₀ - J₀)/2`, `s = (E' - B₀)/2`,
   `Δ_{c,A,B,s}(E, J) = poincKernel c J₀ E J B₀ - poincKernel c J₀ E J E'`.
   Finally, we record the shared row bound (`POINCARE_LAYER_DESIGN.md` §3a) giving
   `‖h(v)‖ ≤ (32πs/(c²y)) exp(4πM²/(c²y)) exp(-πy|v|/2)` and hence summability of
   `J ↦ 𝓕 (commonShiftTransform c y A B s) (J : ℝ)` over `J : ℤ` for P4's Poisson summation.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real FourierTransform Convolution

namespace FormalResearch.ModularBootstrap.Poincare

open FormalResearch.ModularBootstrap.Spin.SpinZ
open FormalResearch.ModularBootstrap.Integrality.Kernel

/-! ## Section 1: Chiral kernels and the common-shift convolution -/

/-- One-variable chiral kernel `k_{c,y,A}(t) = 1_{t>0} √(2/t) C_c(A,t) e^{-2πyt}` (zero-extended
to `ℝ`), from `isl:F1`(1) (`spinning_integer_poincare.tex`) and `int:poinc`
(`integrality_lattice.tex`). -/
noncomputable def chiralKernel (c y : ℝ) (A : ℂ) (t : ℝ) : ℂ :=
  if 0 < t then
    ((Real.sqrt (2 / t) : ℝ) : ℂ) * chiC c A (t : ℂ) * cexp (-(2 * π * (y : ℂ)) * (t : ℂ))
  else 0

/-- Common-shift chiral kernel difference `k_{c,y,A}(t) - k_{c,y,A+s}(t)`. -/
noncomputable def chiralKernelDiff (c y : ℝ) (A : ℂ) (s t : ℝ) : ℂ :=
  chiralKernel c y A t - chiralKernel c y (A + s) t

/-- The zero-extended chiral kernel `k_{c,y,A}` is integrable on `ℝ` for `c > 0`, `y > 0`,
and any `A : ℂ`. -/
lemma integrable_chiralKernel {c y : ℝ} (_hc : 0 < c) (hy : 0 < y) (A : ℂ) :
    Integrable (chiralKernel c y A) := by
  have hbase := integrableOn_chiC_mod_laplace c (p := (y : ℂ)) (by simpa using hy) A
  have hIoi : IntegrableOn (chiralKernel c y A) (Ioi (0 : ℝ)) := by
    have hbase' : IntegrableOn
        (fun t : ℝ => ((Real.sqrt 2 : ℝ) : ℂ) *
          (chiC c A (t : ℂ) * cexp (-(2 * π * (y : ℂ)) * (t : ℂ)) / ((Real.sqrt t : ℝ) : ℂ)))
        (Ioi (0 : ℝ)) :=
      hbase.const_mul ((Real.sqrt 2 : ℝ) : ℂ)
    refine hbase'.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < t := mem_Ioi.mp ht
    simp only [chiralKernel, ht0, ite_true]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) t]
    push_cast
    ring
  have hIic : IntegrableOn (chiralKernel c y A) (Iic (0 : ℝ)) := by
    refine integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Iic
    have hnt : ¬ 0 < t := not_lt.mpr (mem_Iic.mp ht)
    simp [chiralKernel, hnt]
  have hu := hIic.union hIoi
  rwa [Iic_union_Ioi, integrableOn_univ] at hu

/-- Integrability of the reflected chiral kernel `t ↦ k_{c,y,B}(-t)`. -/
lemma integrable_chiralKernel_neg {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (B : ℂ) :
    Integrable (fun t : ℝ => chiralKernel c y B (-t)) :=
  (integrable_chiralKernel hc hy B).comp_neg

/-- Integrability of the common-shift difference `k_{c,y,A} - k_{c,y,A+s}` on `ℝ`. -/
lemma integrable_chiralKernelDiff {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A : ℂ) (s : ℝ) :
    Integrable (chiralKernelDiff c y A s) :=
  (integrable_chiralKernel hc hy A).sub (integrable_chiralKernel hc hy (A + s))

/-- Integrability of the reflected difference `t ↦ (k_{c,y,B} - k_{c,y,B+s})(-t)`. -/
lemma integrable_chiralKernelDiff_neg {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (B : ℂ) (s : ℝ) :
    Integrable (fun t : ℝ => chiralKernelDiff c y B s (-t)) :=
  (integrable_chiralKernelDiff hc hy B s).comp_neg

/-- Quantitative bound on `k_{c,y,A} - k_{c,y,A+s}` from `norm_chiC_mod_sub_le` (`isl:eq-F9`):
`‖chiralKernelDiff c y A s t‖ ≤ K √t exp(-π y t)` for all `t : ℝ`. -/
lemma norm_chiralKernelDiff_le {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      ‖chiralKernelDiff c y A s t‖ ≤ K * Real.sqrt t * Real.exp (-(π * y) * t) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, ρ ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  set m : ℝ := |ρ.im| with hm
  refine ⟨(8 * Real.sqrt 2 * π ^ 2 * s / c ^ 2) * Real.exp (4 * π * m ^ 2 / (c ^ 2 * y)),
    by positivity, fun t => ?_⟩
  by_cases ht : 0 < t
  swap
  · simp [chiralKernelDiff, chiralKernel, ht]
    positivity
  have hsub := norm_chiC_mod_sub_le hc hρ hs ht.le
  have hmin : min 2 (8 * π ^ 2 * s * t / c ^ 2) ≤ 8 * π ^ 2 * s * t / c ^ 2 := min_le_right _ _
  have hD : ‖chiC c A (t : ℂ) - chiC c (A + s) (t : ℂ)‖ ≤
      (8 * π ^ 2 * s * t / c ^ 2) * Real.exp (4 * π * m * Real.sqrt t / c) :=
    hsub.trans (mul_le_mul_of_nonneg_right hmin (Real.exp_pos _).le)
  have hdiff : chiralKernelDiff c y A s t =
      ((Real.sqrt (2 / t) : ℝ) : ℂ) * (chiC c A (t : ℂ) - chiC c (A + s) (t : ℂ)) *
        cexp (-(2 * π * (y : ℂ)) * (t : ℂ)) := by
    simp only [chiralKernelDiff, chiralKernel, ht, ite_true]
    ring
  rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  have hre : (-(2 * π * (y : ℂ)) * (t : ℂ)).re = -(2 * π * y) * t := by simp
  rw [hre]
  have hAMGM : 4 * π * m * Real.sqrt t / c + -(2 * π * y) * t ≤
      4 * π * m ^ 2 / (c ^ 2 * y) + -(π * y) * t := by
    have hsq : 0 ≤ π * (Real.sqrt t * y - 2 * m / c) ^ 2 / y := by positivity
    have ht2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hexp : π * (Real.sqrt t * y - 2 * m / c) ^ 2 / y =
        π * y * t - 4 * π * m * Real.sqrt t / c + 4 * π * m ^ 2 / (c ^ 2 * y) := by
      have hc0 : c ≠ 0 := hc.ne'
      have hy0 : y ≠ 0 := hy.ne'
      have h3 : (Real.sqrt t * y - 2 * m / c) ^ 2 =
          Real.sqrt t ^ 2 * y ^ 2 - 4 * m * y * Real.sqrt t / c + 4 * m ^ 2 / c ^ 2 := by ring
      rw [h3, ht2]
      field_simp
    linarith
  have hE : Real.exp (4 * π * m * Real.sqrt t / c) * Real.exp (-(2 * π * y) * t) ≤
      Real.exp (4 * π * m ^ 2 / (c ^ 2 * y)) * Real.exp (-(π * y) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hAMGM
  have hsqt : Real.sqrt (2 / t) * t = Real.sqrt 2 * Real.sqrt t := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) t]
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have ht2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    calc Real.sqrt 2 / Real.sqrt t * t
        = Real.sqrt 2 / Real.sqrt t * (Real.sqrt t * Real.sqrt t) := by rw [ht2]
      _ = Real.sqrt 2 * Real.sqrt t := by field_simp
  calc Real.sqrt (2 / t) * ‖chiC c A (t : ℂ) - chiC c (A + s) (t : ℂ)‖ *
        Real.exp (-(2 * π * y) * t)
      ≤ Real.sqrt (2 / t) *
        ((8 * π ^ 2 * s * t / c ^ 2) * Real.exp (4 * π * m * Real.sqrt t / c)) *
        Real.exp (-(2 * π * y) * t) := by gcongr
    _ = (8 * π ^ 2 * s / c ^ 2) * (Real.sqrt (2 / t) * t) *
        (Real.exp (4 * π * m * Real.sqrt t / c) * Real.exp (-(2 * π * y) * t)) := by ring
    _ ≤ (8 * π ^ 2 * s / c ^ 2) * (Real.sqrt 2 * Real.sqrt t) *
        (Real.exp (4 * π * m ^ 2 / (c ^ 2 * y)) * Real.exp (-(π * y) * t)) := by
        rw [hsqt]
        gcongr
    _ = _ := by ring

/-- Continuity of the common-shift chiral kernel difference on all of `ℝ` (vanishing at `0`). -/
lemma continuous_chiralKernelDiff {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A : ℂ) {s : ℝ}
    (hs : 0 ≤ s) : Continuous (chiralKernelDiff c y A s) := by
  obtain ⟨K, _, hK⟩ := norm_chiralKernelDiff_le hc hy A hs
  rw [continuous_iff_continuousAt]
  intro t0
  rcases lt_trichotomy t0 0 with h | rfl | h
  · have hev : chiralKernelDiff c y A s =ᶠ[𝓝 t0] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      simp [chiralKernelDiff, chiralKernel, not_lt.mpr (le_of_lt (mem_Iio.mp ht))]
    exact continuousAt_const.congr hev.symm
  · have h0 : chiralKernelDiff c y A s 0 = 0 := by simp [chiralKernelDiff, chiralKernel]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm hK ?_
    have hcont : Continuous fun t : ℝ => K * Real.sqrt t * Real.exp (-(π * y) * t) := by fun_prop
    simpa using hcont.tendsto 0
  · have hg : ContinuousAt (fun t : ℝ =>
        ((Real.sqrt (2 / t) : ℝ) : ℂ) * (chiC c A (t : ℂ) - chiC c (A + s) (t : ℂ)) *
          cexp (-(2 * π * (y : ℂ)) * (t : ℂ))) t0 := by
      have h1 : ContinuousAt (fun t : ℝ => ((Real.sqrt (2 / t) : ℝ) : ℂ)) t0 := by
        have : ContinuousAt (fun t : ℝ => Real.sqrt (2 / t)) t0 :=
          (continuousAt_const.div continuousAt_id h.ne').sqrt
        exact Complex.continuous_ofReal.continuousAt.comp this
      have h2 : ContinuousAt (fun t : ℝ => chiC c A (t : ℂ) - chiC c (A + s) (t : ℂ)) t0 :=
        ((continuous_chiC_right c A).sub (continuous_chiC_right c (A + s))).continuousAt
      have h3 : ContinuousAt (fun t : ℝ => cexp (-(2 * π * (y : ℂ)) * (t : ℂ))) t0 := by
        fun_prop
      exact (h1.mul h2).mul h3
    have hev : chiralKernelDiff c y A s =ᶠ[𝓝 t0] fun t : ℝ =>
        ((Real.sqrt (2 / t) : ℝ) : ℂ) * (chiC c A (t : ℂ) - chiC c (A + s) (t : ℂ)) *
          cexp (-(2 * π * (y : ℂ)) * (t : ℂ)) := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      simp only [chiralKernelDiff, chiralKernel, mem_Ioi.mp ht, ite_true]
      ring
    exact hg.congr hev.symm

/-- Uniform boundedness of `‖chiralKernelDiff c y A s t‖` on `ℝ`. -/
lemma bddAbove_norm_chiralKernelDiff {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A : ℂ) {s : ℝ}
    (hs : 0 ≤ s) : BddAbove (range fun t : ℝ => ‖chiralKernelDiff c y A s t‖) := by
  obtain ⟨K, hK0, hK⟩ := norm_chiralKernelDiff_le hc hy A hs
  refine ⟨K * (1 + (π * y)⁻¹), ?_⟩
  rintro _ ⟨t, rfl⟩
  refine (hK t).trans ?_
  by_cases ht : 0 ≤ t
  · have hsqrt : Real.sqrt t ≤ 1 + t := by
      rcases le_total t 1 with ht1 | ht1
      · calc Real.sqrt t ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ht1
          _ = 1 := Real.sqrt_one
          _ ≤ 1 + t := by linarith
      · have : Real.sqrt t ≤ t := by
          rw [Real.sqrt_le_iff]
          exact ⟨ht, by nlinarith⟩
        linarith
    have hpy : 0 < π * y := by positivity
    have hexp : Real.exp (-(π * y) * t) ≤ (1 + π * y * t)⁻¹ := by
      rw [show -(π * y) * t = -(π * y * t) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (π * y * t)])
    have hfrac : (1 + t) * (1 + π * y * t)⁻¹ ≤ 1 + (π * y)⁻¹ := by
      rw [mul_inv_le_iff₀ (by positivity)]
      have h1 : 0 ≤ (π * y)⁻¹ * 1 := by positivity
      have h2 : 0 ≤ π * y * t := by positivity
      have hcancel : (π * y)⁻¹ * (π * y * t) = t := by field_simp
      nlinarith
    calc K * Real.sqrt t * Real.exp (-(π * y) * t)
        ≤ K * (1 + t) * (1 + π * y * t)⁻¹ := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hsqrt hexp (Real.exp_pos _).le (by linarith)) hK0
      _ = K * ((1 + t) * (1 + π * y * t)⁻¹) := by ring
      _ ≤ K * (1 + (π * y)⁻¹) := mul_le_mul_of_nonneg_left hfrac hK0
  · push Not at ht
    rw [Real.sqrt_eq_zero_of_nonpos ht.le]
    simp only [mul_zero, zero_mul]
    positivity

/-- Uniform boundedness of the reflected difference `t ↦ ‖chiralKernelDiff c y B s (-t)‖`. -/
lemma bddAbove_norm_chiralKernelDiff_neg {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (B : ℂ) {s : ℝ}
    (hs : 0 ≤ s) : BddAbove (range fun t : ℝ => ‖chiralKernelDiff c y B s (-t)‖) := by
  obtain ⟨M, hM⟩ := bddAbove_norm_chiralKernelDiff hc hy B hs
  refine ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hM ⟨-t, rfl⟩

/-- The common-shift convolution (`isl:F1`(1), `int:poinc`, `POINCARE_LAYER_DESIGN.md` §2 P3):
`h_{c,y,A,B,s}(v) = ((k_A - k_{A+s}) ⋆ ǩ_B + k_{A+s} ⋆ (k_B - k_{B+s})̌)(v)`.
Forming the common-shift difference before convolving makes `h` continuous and `L¹` on all of `ℝ`,
including `v = 0` and `v < 0`. -/
noncomputable def commonShiftConv (c y : ℝ) (A B : ℂ) (s : ℝ) : ℝ → ℂ :=
  (chiralKernelDiff c y A s ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      fun t => chiralKernel c y B (-t)) +
    (chiralKernel c y (A + s) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      fun t => chiralKernelDiff c y B s (-t))

/-- Continuity of `commonShiftConv c y A B s` on all of `ℝ` (including `v = 0` and `v < 0`). -/
theorem continuous_commonShiftConv {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) {s : ℝ}
    (hs : 0 ≤ s) : Continuous (commonShiftConv c y A B s) := by
  unfold commonShiftConv
  have h1 : Continuous (chiralKernelDiff c y A s ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      fun t => chiralKernel c y B (-t)) :=
    (bddAbove_norm_chiralKernelDiff hc hy A hs).continuous_convolution_left_of_integrable
      (ContinuousLinearMap.mul ℂ ℂ) (continuous_chiralKernelDiff hc hy A hs)
      (integrable_chiralKernel_neg hc hy B)
  have h2 : Continuous (chiralKernel c y (A + s) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      fun t => chiralKernelDiff c y B s (-t)) :=
    (bddAbove_norm_chiralKernelDiff_neg hc hy B hs).continuous_convolution_right_of_integrable
      (ContinuousLinearMap.mul ℂ ℂ) (integrable_chiralKernel hc hy (A + s))
      ((continuous_chiralKernelDiff hc hy B hs).comp continuous_neg)
  exact h1.add h2

/-- Integrability of `commonShiftConv c y A B s` on `ℝ`. -/
theorem integrable_commonShiftConv {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) (s : ℝ) :
    Integrable (commonShiftConv c y A B s) := by
  unfold commonShiftConv
  exact ((integrable_chiralKernelDiff hc hy A s).integrable_convolution
      (ContinuousLinearMap.mul ℂ ℂ) (integrable_chiralKernel_neg hc hy B)).add
    ((integrable_chiralKernel hc hy (A + s)).integrable_convolution
      (ContinuousLinearMap.mul ℂ ℂ) (integrable_chiralKernelDiff_neg hc hy B s))

/-! ## Section 2: Fourier / inverse Fourier transform, decay, and pointwise inversion -/

/-- Forward Fourier transform of `k_{c,y,A}`:
`𝓕 (chiralKernel c y A) ξ = (y + i ξ)⁻¹/² exp(-2πA / (c² (y + i ξ)))`. -/
lemma fourier_chiralKernel {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A : ℂ) (ξ : ℝ) :
    𝓕 (chiralKernel c y A) ξ =
      ((y : ℂ) + (ξ : ℂ) * I) ^ (-(1 / 2 : ℂ)) *
        cexp (-(2 * π * A) / ((c : ℂ) ^ 2 * ((y : ℂ) + (ξ : ℂ) * I))) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hsupp : ∀ t ∈ (Ioi (0 : ℝ))ᶜ,
      cexp (↑(-2 * π * t * ξ) * I) • chiralKernel c y A t = 0 := by
    intro t ht
    have hnt : ¬ 0 < t := by simpa using ht
    simp [chiralKernel, hnt]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  set p : ℂ := (y : ℂ) + (ξ : ℂ) * I with hp
  have hpre : 0 < p.re := by simp [hp, hy]
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      cexp (↑(-2 * π * t * ξ) * I) • chiralKernel c y A t =
        ((Real.sqrt (2 / t) : ℝ) : ℂ) * chiC c A (t : ℂ) * cexp (-(2 * π * p) * (t : ℂ)) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    simp only [chiralKernel, ht0, ite_true, smul_eq_mul]
    have hexp : cexp (↑(-2 * π * t * ξ) * I) * cexp (-(2 * π * (y : ℂ)) * (t : ℂ)) =
        cexp (-(2 * π * p) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [hp]
      push_cast
      ring
    rw [← hexp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact integral_Ioi_chiC_laplace_mod hc hpre A

/-- Inverse Fourier transform of `k_{c,y,A}`:
`𝓕⁻ (chiralKernel c y A) u = (y - i u)⁻¹/² exp(-2πA / (c² (y - i u)))`. -/
lemma fourierInv_chiralKernel {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A : ℂ) (u : ℝ) :
    𝓕⁻ (chiralKernel c y A) u =
      ((y : ℂ) - (u : ℂ) * I) ^ (-(1 / 2 : ℂ)) *
        cexp (-(2 * π * A) / ((c : ℂ) ^ 2 * ((y : ℂ) - (u : ℂ) * I))) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_chiralKernel hc hy A (-u)]
  have h : (y : ℂ) + ((-u : ℝ) : ℂ) * I = (y : ℂ) - (u : ℂ) * I := by push_cast; ring
  rw [h]

/-- Forward Fourier transform of the reflected kernel `t ↦ k_{c,y,B}(-t)`:
`𝓕 (fun t => chiralKernel c y B (-t)) ξ = (y - i ξ)⁻¹/² exp(-2πB / (c² (y - i ξ)))`. -/
lemma fourier_chiralKernel_neg {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (B : ℂ) (ξ : ℝ) :
    𝓕 (fun t : ℝ => chiralKernel c y B (-t)) ξ =
      ((y : ℂ) - (ξ : ℂ) * I) ^ (-(1 / 2 : ℂ)) *
        cexp (-(2 * π * B) / ((c : ℂ) ^ 2 * ((y : ℂ) - (ξ : ℂ) * I))) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hneg : ∫ t : ℝ, cexp (↑(-2 * π * t * ξ) * I) • chiralKernel c y B (-t) =
      ∫ t : ℝ, cexp (↑(-2 * π * t * (-ξ)) * I) • chiralKernel c y B t := by
    have h1 := Measure.integral_comp_mul_left
      (fun t : ℝ => cexp (↑(-2 * π * t * (-ξ)) * I) • chiralKernel c y B t) (a := (-1 : ℝ))
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at h1
    rw [← h1]
    congr 1
    ext t
    have hmul : -2 * π * (-t) * (-ξ) = -2 * π * t * ξ := by ring
    rw [hmul]
  rw [hneg, ← Real.fourier_real_eq_integral_exp_smul, fourier_chiralKernel hc hy B (-ξ)]
  have h : (y : ℂ) + ((-ξ : ℝ) : ℂ) * I = (y : ℂ) - (ξ : ℂ) * I := by push_cast; ring
  rw [h]

/-- The `u`-space common-shift transform (`isl:F1`(1), `int:poinc`):
`p⁻¹/² p̄⁻¹/² (exp(-2πA/(c²p) - 2πB/(c²p̄)) - exp(-2π(A+s)/(c²p) - 2π(B+s)/(c²p̄)))`
with `p = y - i u`, `p̄ = y + i u`. -/
noncomputable def commonShiftTransform (c y : ℝ) (A B : ℂ) (s u : ℝ) : ℂ :=
  let p : ℂ := (y : ℂ) - (u : ℂ) * I
  let pbar : ℂ := (y : ℂ) + (u : ℂ) * I
  p ^ (-(1 / 2 : ℂ)) * pbar ^ (-(1 / 2 : ℂ)) *
    (cexp (-(2 * π * A) / ((c : ℂ) ^ 2 * p) - (2 * π * B) / ((c : ℂ) ^ 2 * pbar)) -
      cexp (-(2 * π * (A + s)) / ((c : ℂ) ^ 2 * p) - (2 * π * (B + s)) / ((c : ℂ) ^ 2 * pbar)))

/-- Product of conjugate principal inverse square roots on the right half-plane:
`(y - i u)⁻¹/² * (y + i u)⁻¹/² = (√(y² + u²))⁻¹` for `y > 0`, `u : ℝ`. -/
lemma cpow_neg_half_mul_conj {y : ℝ} (hy : 0 < y) (u : ℝ) :
    ((y : ℂ) - (u : ℂ) * I) ^ (-(1 / 2 : ℂ)) * ((y : ℂ) + (u : ℂ) * I) ^ (-(1 / 2 : ℂ)) =
      ((Real.sqrt (y ^ 2 + u ^ 2) : ℝ) : ℂ)⁻¹ := by
  set p : ℂ := (y : ℂ) - (u : ℂ) * I with hp
  have hpre : 0 < p.re := by simp [hp, hy]
  have hp0 : p ≠ 0 := by intro h; rw [h] at hpre; simp at hpre
  have hconj : (y : ℂ) + (u : ℂ) * I = starRingEnd ℂ p := by
    apply Complex.ext <;> simp [hp]
  have harg : p.arg ≠ π := arg_ne_pi_of_re_pos hpre
  have hpc0 : starRingEnd ℂ p ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hp0
  have hnorm : ‖p‖ = Real.sqrt (y ^ 2 + u ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [hp, sq]
  rw [hconj, Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hpc0,
    Complex.log_conj p harg, ← Complex.exp_add]
  have hsum : Complex.log p * (-(1 / 2 : ℂ)) + starRingEnd ℂ (Complex.log p) * (-(1 / 2 : ℂ)) =
      -((Real.log (Real.sqrt (y ^ 2 + u ^ 2)) : ℝ) : ℂ) := by
    have hre_log : (Complex.log p).re = Real.log (Real.sqrt (y ^ 2 + u ^ 2)) := by
      rw [Complex.log_re, hnorm]
    have hadd : Complex.log p + starRingEnd ℂ (Complex.log p) =
        ((2 * (Complex.log p).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    calc Complex.log p * (-(1 / 2 : ℂ)) + starRingEnd ℂ (Complex.log p) * (-(1 / 2 : ℂ))
        = (Complex.log p + starRingEnd ℂ (Complex.log p)) * (-(1 / 2 : ℂ)) := by ring
      _ = ((2 * Real.log (Real.sqrt (y ^ 2 + u ^ 2)) : ℝ) : ℂ) * (-(1 / 2 : ℂ)) := by
          rw [hadd, hre_log]
      _ = -((Real.log (Real.sqrt (y ^ 2 + u ^ 2)) : ℝ) : ℂ) := by push_cast; ring
  rw [hsum, Complex.exp_neg, ← Complex.ofReal_exp,
    Real.exp_log (Real.sqrt_pos.mpr (by positivity))]

private lemma fourier_add_eq {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (f + g) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  simp only [Real.fourier_real_eq_integral_exp_smul, Pi.add_apply, smul_add]
  refine integral_add ?_ ?_
  · refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact ((by fun_prop : Continuous fun v : ℝ => cexp (↑(-2 * π * v * ξ) * I)).aestronglyMeasurable).smul
        hf.aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · refine hg.norm.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact ((by fun_prop : Continuous fun v : ℝ => cexp (↑(-2 * π * v * ξ) * I)).aestronglyMeasurable).smul
        hg.aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma fourier_sub_eq {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun t => f t - g t) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_sub]
  refine integral_sub ?_ ?_
  · refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact ((by fun_prop : Continuous fun v : ℝ => cexp (↑(-2 * π * v * ξ) * I)).aestronglyMeasurable).smul
        hf.aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · refine hg.norm.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact ((by fun_prop : Continuous fun v : ℝ => cexp (↑(-2 * π * v * ξ) * I)).aestronglyMeasurable).smul
        hg.aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **`isl:F1`(1), `int:poinc` (inverse transform of `commonShiftConv`)**:
`𝓕⁻ (commonShiftConv c y A B s) u = commonShiftTransform c y A B s u`. -/
theorem fourierInv_commonShiftConv {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) (s u : ℝ) :
    𝓕⁻ (commonShiftConv c y A B s) u = commonShiftTransform c y A B s u := by
  rw [Real.fourierInv_eq_fourier_neg]
  unfold commonShiftConv
  have h1 := (integrable_chiralKernelDiff hc hy A s).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) (integrable_chiralKernel_neg hc hy B)
  have h2 := (integrable_chiralKernel hc hy (A + s)).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) (integrable_chiralKernelDiff_neg hc hy B s)
  rw [fourier_add_eq h1 h2 (-u),
    Real.fourier_mul_convolution_eq (integrable_chiralKernelDiff hc hy A s)
      (integrable_chiralKernel_neg hc hy B) (-u),
    Real.fourier_mul_convolution_eq (integrable_chiralKernel hc hy (A + s))
      (integrable_chiralKernelDiff_neg hc hy B s) (-u)]
  have hAdiff : 𝓕 (chiralKernelDiff c y A s) (-u) =
      𝓕 (chiralKernel c y A) (-u) - 𝓕 (chiralKernel c y (A + s)) (-u) :=
    fourier_sub_eq (integrable_chiralKernel hc hy A) (integrable_chiralKernel hc hy (A + s)) (-u)
  have hBdiff : 𝓕 (fun t => chiralKernelDiff c y B s (-t)) (-u) =
      𝓕 (fun t => chiralKernel c y B (-t)) (-u) -
        𝓕 (fun t => chiralKernel c y (B + s) (-t)) (-u) :=
    fourier_sub_eq (integrable_chiralKernel_neg hc hy B)
      (integrable_chiralKernel_neg hc hy (B + s)) (-u)
  rw [hAdiff, hBdiff]
  have htele :
      (𝓕 (chiralKernel c y A) (-u) - 𝓕 (chiralKernel c y (A + s)) (-u)) *
          𝓕 (fun t => chiralKernel c y B (-t)) (-u) +
        𝓕 (chiralKernel c y (A + s)) (-u) *
          (𝓕 (fun t => chiralKernel c y B (-t)) (-u) -
            𝓕 (fun t => chiralKernel c y (B + s) (-t)) (-u)) =
      𝓕 (chiralKernel c y A) (-u) * 𝓕 (fun t => chiralKernel c y B (-t)) (-u) -
        𝓕 (chiralKernel c y (A + s)) (-u) * 𝓕 (fun t => chiralKernel c y (B + s) (-t)) (-u) := by
    ring
  rw [htele, fourier_chiralKernel hc hy A (-u), fourier_chiralKernel hc hy (A + s) (-u),
    fourier_chiralKernel_neg hc hy B (-u), fourier_chiralKernel_neg hc hy (B + s) (-u)]
  have hm : (y : ℂ) + ((-u : ℝ) : ℂ) * I = (y : ℂ) - (u : ℂ) * I := by push_cast; ring
  have hp : (y : ℂ) - ((-u : ℝ) : ℂ) * I = (y : ℂ) + (u : ℂ) * I := by push_cast; ring
  rw [hm, hp]
  unfold commonShiftTransform
  simp only
  set p : ℂ := (y : ℂ) - (u : ℂ) * I
  set pbar : ℂ := (y : ℂ) + (u : ℂ) * I
  have he1 : cexp (-(2 * π * A) / ((c : ℂ) ^ 2 * p)) *
      cexp (-(2 * π * B) / ((c : ℂ) ^ 2 * pbar)) =
      cexp (-(2 * π * A) / ((c : ℂ) ^ 2 * p) - (2 * π * B) / ((c : ℂ) ^ 2 * pbar)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2 : cexp (-(2 * π * (A + s)) / ((c : ℂ) ^ 2 * p)) *
      cexp (-(2 * π * (B + s)) / ((c : ℂ) ^ 2 * pbar)) =
      cexp (-(2 * π * (A + s)) / ((c : ℂ) ^ 2 * p) - (2 * π * (B + s)) / ((c : ℂ) ^ 2 * pbar)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc p ^ (-(1 / 2 : ℂ)) * cexp (-(2 * π * A) / ((c : ℂ) ^ 2 * p)) *
        (pbar ^ (-(1 / 2 : ℂ)) * cexp (-(2 * π * B) / ((c : ℂ) ^ 2 * pbar))) -
      p ^ (-(1 / 2 : ℂ)) * cexp (-(2 * π * (A + s)) / ((c : ℂ) ^ 2 * p)) *
        (pbar ^ (-(1 / 2 : ℂ)) * cexp (-(2 * π * (B + s)) / ((c : ℂ) ^ 2 * pbar)))
      = p ^ (-(1 / 2 : ℂ)) * pbar ^ (-(1 / 2 : ℂ)) *
          (cexp (-(2 * π * A) / ((c : ℂ) ^ 2 * p)) * cexp (-(2 * π * B) / ((c : ℂ) ^ 2 * pbar)) -
            cexp (-(2 * π * (A + s)) / ((c : ℂ) ^ 2 * p)) *
              cexp (-(2 * π * (B + s)) / ((c : ℂ) ^ 2 * pbar))) := by ring
    _ = _ := by rw [he1, he2]

/-- Forward Fourier transform of `commonShiftConv`:
`𝓕 (commonShiftConv c y A B s) ξ = commonShiftTransform c y A B s (-ξ)`. -/
lemma fourier_commonShiftConv {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) (s ξ : ℝ) :
    𝓕 (commonShiftConv c y A B s) ξ = commonShiftTransform c y A B s (-ξ) := by
  have h := fourierInv_commonShiftConv hc hy A B s (-ξ)
  rwa [Real.fourierInv_eq_fourier_neg, neg_neg] at h

/-- Factorization of the common shift in `commonShiftTransform`:
`commonShiftTransform c y A B s u = (√(y² + u²))⁻¹ * exp(-2πA/(c²p) - 2πB/(c²p̄)) * (1 - exp(-4πsy/(c²(y²+u²))))`. -/
lemma commonShiftTransform_eq_factor {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) (s u : ℝ) :
    commonShiftTransform c y A B s u =
      ((Real.sqrt (y ^ 2 + u ^ 2) : ℝ) : ℂ)⁻¹ *
        cexp (-(2 * π * A) / ((c : ℂ) ^ 2 * ((y : ℂ) - (u : ℂ) * I)) -
          (2 * π * B) / ((c : ℂ) ^ 2 * ((y : ℂ) + (u : ℂ) * I))) *
        (((1 - Real.exp (-(4 * π * s * y / (c ^ 2 * (y ^ 2 + u ^ 2))))) : ℝ) : ℂ) := by
  unfold commonShiftTransform
  simp only
  rw [cpow_neg_half_mul_conj hy u]
  set p : ℂ := (y : ℂ) - (u : ℂ) * I with hp
  set pbar : ℂ := (y : ℂ) + (u : ℂ) * I with hpbar
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hp0 : p ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hp] at this
    linarith
  have hpbar0 : pbar ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hpbar] at this
    linarith
  have hppbar : p * pbar = (((y ^ 2 + u ^ 2 : ℝ)) : ℂ) := by
    rw [hp, hpbar]; push_cast
    calc ((y : ℂ) - (u : ℂ) * I) * ((y : ℂ) + (u : ℂ) * I)
        = (y : ℂ) ^ 2 - (u : ℂ) ^ 2 * I ^ 2 := by ring
      _ = (y : ℂ) ^ 2 + (u : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  have hppbar0 : (((y ^ 2 + u ^ 2 : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < y ^ 2 + u ^ 2 by positivity).ne'
  have hexp_diff :
      -(2 * π * (A + s)) / ((c : ℂ) ^ 2 * p) - (2 * π * (B + s)) / ((c : ℂ) ^ 2 * pbar) =
        (-(2 * π * A) / ((c : ℂ) ^ 2 * p) - (2 * π * B) / ((c : ℂ) ^ 2 * pbar)) +
          ((-(4 * π * s * y / (c ^ 2 * (y ^ 2 + u ^ 2))) : ℝ) : ℂ) := by
    have hinv : 1 / p + 1 / pbar = (2 * (y : ℂ)) / (((y ^ 2 + u ^ 2 : ℝ)) : ℂ) := by
      have hadd : p + pbar = 2 * (y : ℂ) := by rw [hp, hpbar]; ring
      rw [← hppbar, ← hadd]
      field_simp
      ring
    have hshift :
        -(2 * π * (s : ℂ)) / ((c : ℂ) ^ 2 * p) - (2 * π * (s : ℂ)) / ((c : ℂ) ^ 2 * pbar) =
          ((-(4 * π * s * y / (c ^ 2 * (y ^ 2 + u ^ 2))) : ℝ) : ℂ) := by
      calc -(2 * π * (s : ℂ)) / ((c : ℂ) ^ 2 * p) - (2 * π * (s : ℂ)) / ((c : ℂ) ^ 2 * pbar)
          = -(2 * π * (s : ℂ)) / (c : ℂ) ^ 2 * (1 / p + 1 / pbar) := by field_simp; ring
        _ = -(2 * π * (s : ℂ)) / (c : ℂ) ^ 2 * ((2 * (y : ℂ)) / (((y ^ 2 + u ^ 2 : ℝ)) : ℂ)) := by
            rw [hinv]
        _ = ((-(4 * π * s * y / (c ^ 2 * (y ^ 2 + u ^ 2))) : ℝ) : ℂ) := by
            push_cast; field_simp; ring
    calc -(2 * π * (A + s)) / ((c : ℂ) ^ 2 * p) - (2 * π * (B + s)) / ((c : ℂ) ^ 2 * pbar)
        = (-(2 * π * A) / ((c : ℂ) ^ 2 * p) - (2 * π * B) / ((c : ℂ) ^ 2 * pbar)) +
            (-(2 * π * (s : ℂ)) / ((c : ℂ) ^ 2 * p) - (2 * π * (s : ℂ)) / ((c : ℂ) ^ 2 * pbar)) := by
          ring
      _ = _ := by rw [hshift]
  rw [hexp_diff, Complex.exp_add, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
  ring

/-- **`O((y² + u²)⁻³/²)` bound** on `commonShiftTransform` (`isl:F1`(1), `int:poinc`,
`POINCARE_LAYER_DESIGN.md` §2 P3 & §3a):
`‖commonShiftTransform c y A B s u‖ ≤ (4πsy/c²) exp(2π(‖A‖+‖B‖)/(c²y)) (y² + u²)⁻³/²`. -/
theorem norm_commonShiftTransform_le {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) {s : ℝ}
    (hs : 0 ≤ s) (u : ℝ) :
    ‖commonShiftTransform c y A B s u‖ ≤
      (4 * π * s * y / c ^ 2) * Real.exp (2 * π * (‖A‖ + ‖B‖) / (c ^ 2 * y)) *
        (y ^ 2 + u ^ 2) ^ (-(3 / 2 : ℝ)) := by
  rw [commonShiftTransform_eq_factor hc hy A B s u, norm_mul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_real, Real.norm_eq_abs]
  set r : ℝ := 4 * π * s * y / (c ^ 2 * (y ^ 2 + u ^ 2)) with hr
  have hr0 : 0 ≤ r := by positivity
  have h1sub : |1 - Real.exp (-r)| ≤ r := by
    have hle1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonneg (by linarith)]
    linarith [Real.add_one_le_exp (-r)]
  set p : ℂ := (y : ℂ) - (u : ℂ) * I with hp
  set pbar : ℂ := (y : ℂ) + (u : ℂ) * I with hpbar
  have hpy : y ≤ ‖p‖ := by
    have : p.re = y := by simp [hp]
    exact this ▸ Complex.re_le_norm p
  have hpbary : y ≤ ‖pbar‖ := by
    have : pbar.re = y := by simp [hpbar]
    exact this ▸ Complex.re_le_norm pbar
  have hc2n : ‖(c : ℂ) ^ 2‖ = c ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hexp_bound :
      ‖cexp (-(2 * π * A) / ((c : ℂ) ^ 2 * p) - (2 * π * B) / ((c : ℂ) ^ 2 * pbar))‖ ≤
        Real.exp (2 * π * (‖A‖ + ‖B‖) / (c ^ 2 * y)) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    calc ‖-(2 * π * A) / ((c : ℂ) ^ 2 * p) - (2 * π * B) / ((c : ℂ) ^ 2 * pbar)‖
        ≤ ‖-(2 * π * A) / ((c : ℂ) ^ 2 * p)‖ + ‖(2 * π * B) / ((c : ℂ) ^ 2 * pbar)‖ :=
          norm_sub_le _ _
      _ = 2 * π * ‖A‖ / (c ^ 2 * ‖p‖) + 2 * π * ‖B‖ / (c ^ 2 * ‖pbar‖) := by
          simp only [norm_div, norm_neg, norm_mul, hc2n, norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      _ ≤ 2 * π * ‖A‖ / (c ^ 2 * y) + 2 * π * ‖B‖ / (c ^ 2 * y) := by
          gcongr
      _ = 2 * π * (‖A‖ + ‖B‖) / (c ^ 2 * y) := by ring
  have hpow : (Real.sqrt (y ^ 2 + u ^ 2))⁻¹ * (y ^ 2 + u ^ 2)⁻¹ =
      (y ^ 2 + u ^ 2) ^ (-(3 / 2 : ℝ)) := by
    have hpos : 0 < y ^ 2 + u ^ 2 := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, ← Real.rpow_neg_one, ← Real.rpow_add hpos]
    congr 1; norm_num
  calc (Real.sqrt (y ^ 2 + u ^ 2))⁻¹ *
        ‖cexp (-(2 * π * A) / ((c : ℂ) ^ 2 * p) - (2 * π * B) / ((c : ℂ) ^ 2 * pbar))‖ *
        |1 - Real.exp (-r)|
      ≤ (Real.sqrt (y ^ 2 + u ^ 2))⁻¹ * Real.exp (2 * π * (‖A‖ + ‖B‖) / (c ^ 2 * y)) * r := by
        gcongr
    _ = (4 * π * s * y / c ^ 2) * Real.exp (2 * π * (‖A‖ + ‖B‖) / (c ^ 2 * y)) *
        ((Real.sqrt (y ^ 2 + u ^ 2))⁻¹ * (y ^ 2 + u ^ 2)⁻¹) := by
        rw [hr]; field_simp
    _ = _ := by rw [hpow]

/-- Continuity of `commonShiftTransform c y A B s` on `ℝ`. -/
lemma continuous_commonShiftTransform {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) (s : ℝ) :
    Continuous (commonShiftTransform c y A B s) := by
  have h : commonShiftTransform c y A B s = 𝓕⁻ (commonShiftConv c y A B s) := by
    funext u; exact (fourierInv_commonShiftConv hc hy A B s u).symm
  rw [h]
  have hneg : 𝓕⁻ (commonShiftConv c y A B s) = fun u => 𝓕 (commonShiftConv c y A B s) (-u) := by
    funext u; exact Real.fourierInv_eq_fourier_neg _ u
  rw [hneg]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (integrable_commonShiftConv hc hy A B s)).comp continuous_neg

/-- Integrability of `commonShiftTransform c y A B s` on `ℝ` (from the `(y² + u²)⁻³/²` decay). -/
theorem integrable_commonShiftTransform {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) {s : ℝ}
    (hs : 0 ≤ s) : Integrable (commonShiftTransform c y A B s) := by
  set C : ℝ := (4 * π * s * y / c ^ 2) * Real.exp (2 * π * (‖A‖ + ‖B‖) / (c ^ 2 * y)) with hC
  set κ : ℝ := min y 1 / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have hint : Integrable (fun u : ℝ => (C * κ ^ (-(3 : ℝ))) * (1 + ‖u‖) ^ (-(3 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (by norm_num)).const_mul _
  refine hint.mono' (continuous_commonShiftTransform hc hy A B s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  refine (norm_commonShiftTransform_le hc hy A B hs u).trans ?_
  have hκle : κ ^ 2 * (1 + ‖u‖) ^ 2 ≤ y ^ 2 + u ^ 2 := by
    rw [Real.norm_eq_abs, hκ]
    have h1 : min y 1 ≤ y := min_le_left _ _
    have h2 : min y 1 ≤ 1 := min_le_right _ _
    have h3 : 0 < min y 1 := lt_min hy one_pos
    have h4 : (min y 1 / 2) * (1 + |u|) ≤ (y + |u|) / 2 := by nlinarith [abs_nonneg u]
    have h5 : ((y + |u|) / 2) ^ 2 ≤ y ^ 2 + u ^ 2 := by
      have : |u| ^ 2 = u ^ 2 := sq_abs u
      nlinarith [sq_nonneg (y - |u|)]
    calc (min y 1 / 2) ^ 2 * (1 + |u|) ^ 2
        = ((min y 1 / 2) * (1 + |u|)) ^ 2 := by ring
      _ ≤ ((y + |u|) / 2) ^ 2 := by gcongr
      _ ≤ y ^ 2 + u ^ 2 := h5
  have hpow : (y ^ 2 + u ^ 2) ^ (-(3 / 2 : ℝ)) ≤
      κ ^ (-(3 : ℝ)) * (1 + ‖u‖) ^ (-(3 : ℝ)) := by
    have h1 : (κ ^ 2 * (1 + ‖u‖) ^ 2) ^ (-(3 / 2 : ℝ)) =
        κ ^ (-(3 : ℝ)) * (1 + ‖u‖) ^ (-(3 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast κ 2, ← Real.rpow_mul hκ0.le,
        ← Real.rpow_natCast (1 + ‖u‖) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hκle (by norm_num)
  calc C * (y ^ 2 + u ^ 2) ^ (-(3 / 2 : ℝ))
      ≤ C * (κ ^ (-(3 : ℝ)) * (1 + ‖u‖) ^ (-(3 : ℝ))) := by gcongr
    _ = (C * κ ^ (-(3 : ℝ))) * (1 + ‖u‖) ^ (-(3 : ℝ)) := by ring

/-- `O(|u|⁻³)` decay of `commonShiftTransform` along `cocompact ℝ`, ready for
`Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable` in P4. -/
theorem isBigO_commonShiftTransform_rpow {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) {s : ℝ}
    (hs : 0 ≤ s) :
    commonShiftTransform c y A B s =O[cocompact ℝ] fun u : ℝ => |u| ^ (-(3 : ℝ)) := by
  set C : ℝ := (4 * π * s * y / c ^ 2) * Real.exp (2 * π * (‖A‖ + ‖B‖) / (c ^ 2 * y))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hmem : {u : ℝ | 1 ≤ |u|} ∈ cocompact ℝ := by
    rw [Filter.mem_cocompact]
    refine ⟨Metric.closedBall (0 : ℝ) 1, isCompact_closedBall _ _, fun u hu => ?_⟩
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hu
    exact hu.le
  filter_upwards [hmem] with u hu
  have hu0 : 0 < |u| := lt_of_lt_of_le one_pos hu
  refine (norm_commonShiftTransform_le hc hy A B hs u).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
  have hle : |u| ^ 2 ≤ y ^ 2 + u ^ 2 := by rw [sq_abs]; nlinarith
  have hpow : (y ^ 2 + u ^ 2) ^ (-(3 / 2 : ℝ)) ≤ |u| ^ (-(3 : ℝ)) := by
    have h1 : (|u| ^ 2) ^ (-(3 / 2 : ℝ)) = |u| ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_natCast |u| 2, ← Real.rpow_mul hu0.le]
      norm_num
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- **Pointwise Fourier inversion for `commonShiftConv`** (`isl:F1`(1), `int:poinc`):
for all `c > 0`, `y > 0`, `A, B : ℂ`, `s ≥ 0`, and every real `v : ℝ` (including `v = 0` and
`v < 0`), `𝓕 (commonShiftTransform c y A B s) v = commonShiftConv c y A B s v`. -/
theorem fourier_commonShiftTransform_eq {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) {s : ℝ}
    (hs : 0 ≤ s) (v : ℝ) :
    𝓕 (commonShiftTransform c y A B s) v = commonShiftConv c y A B s v := by
  have hinv_eq : 𝓕⁻ (commonShiftConv c y A B s) = commonShiftTransform c y A B s := by
    funext u; exact fourierInv_commonShiftConv hc hy A B s u
  have hF_int : Integrable (𝓕 (commonShiftConv c y A B s)) := by
    have h1 : 𝓕 (commonShiftConv c y A B s) = fun ξ => commonShiftTransform c y A B s (-ξ) := by
      funext ξ; exact fourier_commonShiftConv hc hy A B s ξ
    rw [h1]
    exact (integrable_commonShiftTransform hc hy A B hs).comp_neg
  have h := congrFun ((continuous_commonShiftConv hc hy A B hs).fourier_fourierInv_eq
    (integrable_commonShiftConv hc hy A B s) hF_int) v
  rwa [hinv_eq] at h

/-! ## Section 3: Energy-spin change of variables, `poincKernel` bridge, and row estimate -/

/-- Common-shift cosine-product difference (`isl:F1`(1), `eq:L4`):
`Δ_{c,A,B,s}(E, v) = C_c(A, (E+v)/2) C_c(B, (E-v)/2) - C_c(A+s, (E+v)/2) C_c(B+s, (E-v)/2)`. -/
noncomputable def commonShiftDelta (c : ℝ) (A B : ℂ) (s E v : ℝ) : ℂ :=
  chiC c A (((E + v) / 2 : ℝ) : ℂ) * chiC c B (((E - v) / 2 : ℝ) : ℂ) -
    chiC c (A + s) (((E + v) / 2 : ℝ) : ℂ) * chiC c (B + s) (((E - v) / 2 : ℝ) : ℂ)

private lemma integrable_conv_term1 {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) {s : ℝ}
    (hs : 0 ≤ s) (v : ℝ) :
    Integrable (fun t : ℝ => chiralKernelDiff c y A s t * chiralKernel c y B (t - v)) := by
  obtain ⟨M, hM⟩ := bddAbove_norm_chiralKernelDiff hc hy A hs
  have hB : Integrable (fun t : ℝ => chiralKernel c y B (t - v)) :=
    (integrable_chiralKernel hc hy B).comp_sub_right v
  refine (hB.norm.const_mul (max M 0)).mono'
    ((continuous_chiralKernelDiff hc hy A hs).aestronglyMeasurable.mul hB.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM ⟨t, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrable_conv_term2 {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) {s : ℝ}
    (hs : 0 ≤ s) (v : ℝ) :
    Integrable (fun t : ℝ => chiralKernel c y (A + s) t * chiralKernelDiff c y B s (t - v)) := by
  obtain ⟨M, hM⟩ := bddAbove_norm_chiralKernelDiff hc hy B hs
  have hA : Integrable (chiralKernel c y (A + s)) := integrable_chiralKernel hc hy (A + s)
  have hBc : Continuous (fun t : ℝ => chiralKernelDiff c y B s (t - v)) :=
    (continuous_chiralKernelDiff hc hy B hs).comp (continuous_id.sub continuous_const)
  refine (hA.norm.const_mul (max M 0)).mono'
    (hA.aestronglyMeasurable.mul hBc.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul, mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left ((hM ⟨t - v, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _)

/-- Combined single-integral form of `commonShiftConv`:
`commonShiftConv c y A B s v = ∫ t, (k_A(t) k_B(t - v) - k_{A+s}(t) k_{B+s}(t - v))`. -/
lemma commonShiftConv_eq_integral_sub {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) {s : ℝ}
    (hs : 0 ≤ s) (v : ℝ) :
    commonShiftConv c y A B s v =
      ∫ t : ℝ, (chiralKernel c y A t * chiralKernel c y B (t - v) -
        chiralKernel c y (A + s) t * chiralKernel c y (B + s) (t - v)) := by
  unfold commonShiftConv
  simp only [Pi.add_apply, convolution_def, ContinuousLinearMap.mul_apply', neg_sub]
  rw [← integral_add (integrable_conv_term1 hc hy A B hs v) (integrable_conv_term2 hc hy A B hs v)]
  congr 1
  ext t
  unfold chiralKernelDiff
  ring

private lemma integrand_comp_affine {c y : ℝ} (A B : ℂ) (s v E : ℝ) (hE : E ∈ Ioi |v|) :
    ((2 : ℝ)⁻¹ : ℂ) *
      (chiralKernel c y A ((E + v) / 2) * chiralKernel c y B ((E + v) / 2 - v) -
        chiralKernel c y (A + s) ((E + v) / 2) * chiralKernel c y (B + s) ((E + v) / 2 - v)) =
      ((2 / Real.sqrt (E ^ 2 - v ^ 2) : ℝ) : ℂ) *
        commonShiftDelta c A B s E v *
        cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) := by
  have hEv : |v| < E := mem_Ioi.mp hE
  have hL : 0 < (E + v) / 2 := by linarith [neg_le_abs v]
  have hR : 0 < (E - v) / 2 := by linarith [le_abs_self v]
  have hsub : (E + v) / 2 - v = (E - v) / 2 := by ring
  rw [hsub]
  simp only [chiralKernel, hL, hR, ite_true]
  have hsq : (2 : ℝ)⁻¹ * (Real.sqrt (2 / ((E + v) / 2)) * Real.sqrt (2 / ((E - v) / 2))) =
      2 / Real.sqrt (E ^ 2 - v ^ 2) := by
    have hE2 : 0 < E ^ 2 - v ^ 2 := by
      have : E ^ 2 - v ^ 2 = (E + v) * (E - v) := by ring
      rw [this]
      have : 0 < E + v := by linarith
      have : 0 < E - v := by linarith
      positivity
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : 2 / ((E + v) / 2) * (2 / ((E - v) / 2)) = 16 / (E ^ 2 - v ^ 2) := by
      have h1 : E + v ≠ 0 := by linarith
      have h2 : E - v ≠ 0 := by linarith
      field_simp
      ring
    rw [hprod, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16),
      show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hexp : cexp (-(2 * π * (y : ℂ)) * (((E + v) / 2 : ℝ) : ℂ)) *
      cexp (-(2 * π * (y : ℂ)) * (((E - v) / 2 : ℝ) : ℂ)) =
      cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  unfold commonShiftDelta
  calc ((2 : ℝ)⁻¹ : ℂ) *
        (((Real.sqrt (2 / ((E + v) / 2)) : ℝ) : ℂ) * chiC c A (((E + v) / 2 : ℝ) : ℂ) *
            cexp (-(2 * π * (y : ℂ)) * (((E + v) / 2 : ℝ) : ℂ)) *
          (((Real.sqrt (2 / ((E - v) / 2)) : ℝ) : ℂ) * chiC c B (((E - v) / 2 : ℝ) : ℂ) *
            cexp (-(2 * π * (y : ℂ)) * (((E - v) / 2 : ℝ) : ℂ))) -
        ((Real.sqrt (2 / ((E + v) / 2)) : ℝ) : ℂ) * chiC c (A + s) (((E + v) / 2 : ℝ) : ℂ) *
            cexp (-(2 * π * (y : ℂ)) * (((E + v) / 2 : ℝ) : ℂ)) *
          (((Real.sqrt (2 / ((E - v) / 2)) : ℝ) : ℂ) * chiC c (B + s) (((E - v) / 2 : ℝ) : ℂ) *
            cexp (-(2 * π * (y : ℂ)) * (((E - v) / 2 : ℝ) : ℂ))))
      = ((((2 : ℝ)⁻¹ * (Real.sqrt (2 / ((E + v) / 2)) * Real.sqrt (2 / ((E - v) / 2))) : ℝ)) : ℂ) *
          (chiC c A (((E + v) / 2 : ℝ) : ℂ) * chiC c B (((E - v) / 2 : ℝ) : ℂ) -
            chiC c (A + s) (((E + v) / 2 : ℝ) : ℂ) * chiC c (B + s) (((E - v) / 2 : ℝ) : ℂ)) *
          (cexp (-(2 * π * (y : ℂ)) * (((E + v) / 2 : ℝ) : ℂ)) *
            cexp (-(2 * π * (y : ℂ)) * (((E - v) / 2 : ℝ) : ℂ))) := by
        push_cast; ring
    _ = _ := by rw [hsq, hexp]

/-- Integrability of the `E`-space spectral integrand on `(|v|, ∞)` for every `v : ℝ`
(including `v = 0` and `v < 0`). -/
lemma integrableOn_commonShiftDelta_laplace {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ)
    {s : ℝ} (hs : 0 ≤ s) (v : ℝ) :
    IntegrableOn
      (fun E : ℝ =>
        ((2 / Real.sqrt (E ^ 2 - v ^ 2) : ℝ) : ℂ) *
          commonShiftDelta c A B s E v *
          cexp (-(2 * π * (y : ℂ)) * (E : ℂ)))
      (Ioi |v|) := by
  have hint_t : Integrable (fun t : ℝ =>
      chiralKernel c y A t * chiralKernel c y B (t - v) -
        chiralKernel c y (A + s) t * chiralKernel c y (B + s) (t - v)) := by
    have hsum := (integrable_conv_term1 hc hy A B hs v).add (integrable_conv_term2 hc hy A B hs v)
    refine hsum.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    unfold chiralKernelDiff; ring
  have hint_E : Integrable (fun E : ℝ =>
      ((2 : ℝ)⁻¹ : ℂ) *
        (chiralKernel c y A ((E + v) / 2) * chiralKernel c y B ((E + v) / 2 - v) -
          chiralKernel c y (A + s) ((E + v) / 2) * chiralKernel c y (B + s) ((E + v) / 2 - v))) := by
    have h1 := hint_t.comp_add_right (v / 2)
    have h2 := h1.comp_mul_left' (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)
    refine (h2.const_mul ((2 : ℝ)⁻¹ : ℂ)).congr (Filter.Eventually.of_forall fun E => ?_)
    have : (2 : ℝ)⁻¹ * E + v / 2 = (E + v) / 2 := by ring
    simp only [this]
  exact hint_E.integrableOn.congr_fun
    (fun E hE => integrand_comp_affine A B s v E hE) measurableSet_Ioi

/-- **Change of variables `E = 2 t_L - v = 2 t_R + v` (`t_L, t_R = (E ± v)/2`)**
(`isl:F1`(1), `int:poinc`): for all `c > 0`, `y > 0`, `A, B : ℂ`, `s ≥ 0`, and every real `v : ℝ`
(in particular every integer `J : ℤ`, including `J = 0` and `J < 0`),
`commonShiftConv c y A B s v = ∫ E in Ioi |v|, (2 / √(E² - v²)) Δ_{c,A,B,s}(E, v) e^{-2πyE} dE`. -/
theorem commonShiftConv_eq_integral_Ioi {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ) {s : ℝ}
    (hs : 0 ≤ s) (v : ℝ) :
    commonShiftConv c y A B s v =
      ∫ E in Ioi |v|,
        ((2 / Real.sqrt (E ^ 2 - v ^ 2) : ℝ) : ℂ) *
          commonShiftDelta c A B s E v *
          cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) := by
  rw [commonShiftConv_eq_integral_sub hc hy A B hs v]
  set F : ℝ → ℂ := fun t =>
    chiralKernel c y A t * chiralKernel c y B (t - v) -
      chiralKernel c y (A + s) t * chiralKernel c y (B + s) (t - v)
  have hshift : ∫ t : ℝ, F t = ∫ u : ℝ, F (u + v / 2) :=
    (integral_add_right_eq_self F (v / 2)).symm
  have hscale : ∫ u : ℝ, F (u + v / 2) =
      (2 : ℝ)⁻¹ • ∫ E : ℝ, F ((2 : ℝ)⁻¹ * E + v / 2) := by
    have h := Measure.integral_comp_mul_left (fun u : ℝ => F (u + v / 2)) (a := (2 : ℝ)⁻¹)
    simp only [inv_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    rw [h, smul_smul]
    norm_num
  rw [hshift, hscale, Complex.real_smul, ← integral_const_mul]
  have hsupp : ∀ E ∈ (Ioi |v|)ᶜ,
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) * F ((2 : ℝ)⁻¹ * E + v / 2) = 0 := by
    intro E hE
    have hle : E ≤ |v| := not_lt.mp hE
    have heq : (2 : ℝ)⁻¹ * E + v / 2 = (E + v) / 2 := by ring
    rw [heq]
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv] at hle
      have hnt : ¬ 0 < (E + v) / 2 - v := by linarith
      have hk1 : chiralKernel c y B ((E + v) / 2 - v) = 0 := by simp [chiralKernel, hnt]
      have hk2 : chiralKernel c y (B + s) ((E + v) / 2 - v) = 0 := by simp [chiralKernel, hnt]
      simp [F, hk1, hk2]
    · rw [abs_of_nonpos hv] at hle
      have hnt : ¬ 0 < (E + v) / 2 := by linarith
      have hk1 : chiralKernel c y A ((E + v) / 2) = 0 := by simp [chiralKernel, hnt]
      have hk2 : chiralKernel c y (A + s) ((E + v) / 2) = 0 := by simp [chiralKernel, hnt]
      simp [F, hk1, hk2]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  refine setIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
  have heq : (2 : ℝ)⁻¹ * E + v / 2 = (E + v) / 2 := by ring
  rw [heq]
  simpa only [Complex.ofReal_inv, Complex.ofReal_ofNat] using integrand_comp_affine A B s v E hE

/-- **Combined single-modulus common-shift Fourier inversion** (`isl:F1`(1), `int:poinc`):
for all `c > 0`, `y > 0`, `A, B : ℂ`, `s ≥ 0`, and every real `v : ℝ` (including `v = 0` and
`v < 0`),
`𝓕 (commonShiftTransform c y A B s) v = ∫ E in Ioi |v|, (2 / √(E² - v²)) Δ_{c,A,B,s}(E, v) e^{-2πyE} dE`. -/
theorem fourier_commonShiftTransform_eq_integral_Ioi {c y : ℝ} (hc : 0 < c) (hy : 0 < y)
    (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (v : ℝ) :
    𝓕 (commonShiftTransform c y A B s) v =
      ∫ E in Ioi |v|,
        ((2 / Real.sqrt (E ^ 2 - v ^ 2) : ℝ) : ℂ) *
          commonShiftDelta c A B s E v *
          cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) :=
  (fourier_commonShiftTransform_eq hc hy A B hs v).trans
    (commonShiftConv_eq_integral_Ioi hc hy A B hs v)

/-- Integer-spin specialization of `fourier_commonShiftTransform_eq_integral_Ioi` at `v = (J : ℝ)`. -/
theorem fourier_commonShiftTransform_int_eq_integral_Ioi {c y : ℝ} (hc : 0 < c) (hy : 0 < y)
    (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (J : ℤ) :
    𝓕 (commonShiftTransform c y A B s) (J : ℝ) =
      ∫ E in Ioi |(J : ℝ)|,
        ((2 / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ) *
          commonShiftDelta c A B s E (J : ℝ) *
          cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) :=
  fourier_commonShiftTransform_eq_integral_Ioi hc hy A B hs (J : ℝ)

/-- Zero-spin specialization (`J = 0`, `int:poinc`, no scalar atom): on `Ioi 0`,
`2 / √(E² - 0²) = 2 / E`, and the `O(E)` threshold cancellation in `Δ_{c,A,B,s}(E, 0)` makes the
integral converge absolutely with no atom at `(0, 0)`. -/
theorem fourier_commonShiftTransform_zero {c y : ℝ} (hc : 0 < c) (hy : 0 < y)
    (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    𝓕 (commonShiftTransform c y A B s) 0 =
      ∫ E in Ioi (0 : ℝ),
        ((2 / E : ℝ) : ℂ) *
          commonShiftDelta c A B s E 0 *
          cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) := by
  have h := fourier_commonShiftTransform_eq_integral_Ioi hc hy A B hs 0
  rw [abs_zero] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
  have hE0 : 0 < E := mem_Ioi.mp hE
  rw [show E ^ 2 - (0 : ℝ) ^ 2 = E ^ 2 by ring, Real.sqrt_sq hE0.le]

/-- Negative-spin specialization (`J < 0`): integrates over `Ioi (-(J : ℝ))` with
`t_L = (E + J)/2`, `t_R = (E - J)/2`. -/
theorem fourier_commonShiftTransform_neg_int {c y : ℝ} (hc : 0 < c) (hy : 0 < y)
    (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) {J : ℤ} (hJ : J < 0) :
    𝓕 (commonShiftTransform c y A B s) (J : ℝ) =
      ∫ E in Ioi (-(J : ℝ)),
        ((2 / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ) *
          commonShiftDelta c A B s E (J : ℝ) *
          cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) := by
  have h := fourier_commonShiftTransform_int_eq_integral_Ioi hc hy A B hs J
  have hJr : (J : ℝ) < 0 := by exact_mod_cast hJ
  rwa [abs_of_neg hJr] at h

/-! ### Bridge to `Integrality.Kernel.poincKernel` (`int:K-def`, Lemma INT-5A) -/

/-- Exact identification of `chiC` with the real cosine factors in `poincKernel`:
for real `A, t ≥ 0`, `C_c(A, t) = cos((4π/c) √(A t))`. -/
lemma chiC_ofReal_nonneg {c A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) :
    chiC c (A : ℂ) (t : ℂ) = ((Real.cos ((4 * π / c) * Real.sqrt (A * t)) : ℝ) : ℂ) := by
  have hsq : ((Real.sqrt (A * t) : ℝ) : ℂ) ^ 2 = (A : ℂ) * (t : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg hA ht), Complex.ofReal_mul]
  rw [chiC_eq_cos_of_sq hsq, ← Complex.ofReal_mul, Complex.ofReal_cos]

/-- **Bridge to `poincKernel`** (`Integrality/Kernel/Defs.lean`, `int:K-def`, Lemma INT-5A):
with `A = (B₀ + J₀)/2`, `B = (B₀ - J₀)/2`, `s = (E' - B₀)/2` (for `|J₀| ≤ B₀ ≤ E'`, `|J| ≤ E`),
`commonShiftDelta c A B s E J = poincKernel c J₀ E J B₀ - poincKernel c J₀ E J E'`.
Note the sign: `poincKernel c J₀ E J B₀ - poincKernel c J₀ E J E' = -(K_{c,E,J}(E') - K_{c,E,J}(B₀))`,
matching the negated seed `ψ_{B₀} - ψ_{E'} = ψ_{A,B,s}` (INT-5A integrates against `-dη(E')`). -/
theorem commonShiftDelta_eq_poincKernel_sub (c : ℕ) (J0 J : ℤ) {B0 E' E : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hE' : B0 ≤ E') (hE : |(J : ℝ)| ≤ E) :
    commonShiftDelta (c : ℝ)
        (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
        ((E' - B0) / 2) E (J : ℝ) =
      ((poincKernel c J0 E J B0 - poincKernel c J0 E J E' : ℝ) : ℂ) := by
  have hB0L : 0 ≤ (B0 + (J0 : ℝ)) / 2 := by linarith [neg_le_abs (J0 : ℝ)]
  have hB0R : 0 ≤ (B0 - (J0 : ℝ)) / 2 := by linarith [le_abs_self (J0 : ℝ)]
  have hE'L : 0 ≤ (E' + (J0 : ℝ)) / 2 := by linarith
  have hE'R : 0 ≤ (E' - (J0 : ℝ)) / 2 := by linarith
  have hEL : 0 ≤ (E + (J : ℝ)) / 2 := by linarith [neg_le_abs (J : ℝ)]
  have hER : 0 ≤ (E - (J : ℝ)) / 2 := by linarith [le_abs_self (J : ℝ)]
  have hAs : (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) + (((E' - B0) / 2 : ℝ) : ℂ) =
      (((E' + (J0 : ℝ)) / 2 : ℝ) : ℂ) := by push_cast; ring
  have hBs : (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) + (((E' - B0) / 2 : ℝ) : ℂ) =
      (((E' - (J0 : ℝ)) / 2 : ℝ) : ℂ) := by push_cast; ring
  have harg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (4 * π / (c : ℝ)) * Real.sqrt ((x / 2) * (y / 2)) =
        (2 * π / (c : ℝ)) * Real.sqrt (y * x) := by
    intro x y hx hy
    have : (x / 2) * (y / 2) = (y * x) / 4 := by ring
    rw [this, Real.sqrt_div (mul_nonneg hy hx),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  unfold commonShiftDelta poincKernel poincArgL poincArgR
  rw [hAs, hBs,
    chiC_ofReal_nonneg hB0L hEL, chiC_ofReal_nonneg hB0R hER,
    chiC_ofReal_nonneg hE'L hEL, chiC_ofReal_nonneg hE'R hER,
    harg (B0 + (J0 : ℝ)) (E + (J : ℝ)) (by linarith) (by linarith),
    harg (B0 - (J0 : ℝ)) (E - (J : ℝ)) (by linarith) (by linarith),
    harg (E' + (J0 : ℝ)) (E + (J : ℝ)) (by linarith) (by linarith),
    harg (E' - (J0 : ℝ)) (E - (J : ℝ)) (by linarith) (by linarith)]
  push_cast
  ring

/-! ### Shared row estimate (`POINCARE_LAYER_DESIGN.md` §3a, `isl:eq-F-common`) -/

/-- **Common-shift product bound** (`isl:eq-F-common` in `spinning_integer_poincare.tex`):
for `c > 0`, `ρA² = A`, `ρB² = B`, `s ≥ 0`, and `|v| ≤ E`,
`‖commonShiftDelta c A B s E v‖ ≤ min 2 (8π²sE/c²) * exp((4π/c)(|Im ρA|√((E+v)/2) + |Im ρB|√((E-v)/2)))`. -/
theorem norm_commonShiftDelta_le {c : ℝ} (hc : 0 < c) {A B ρA ρB : ℂ}
    (hρA : ρA ^ 2 = A) (hρB : ρB ^ 2 = B) {s E v : ℝ} (hs : 0 ≤ s) (hE : |v| ≤ E) :
    ‖commonShiftDelta c A B s E v‖ ≤
      min 2 (8 * π ^ 2 * s * E / c ^ 2) *
        Real.exp (4 * π / c * (|ρA.im| * Real.sqrt ((E + v) / 2) +
          |ρB.im| * Real.sqrt ((E - v) / 2))) := by
  have hL : 0 ≤ (E + v) / 2 := by linarith [neg_le_abs v]
  have hR : 0 ≤ (E - v) / 2 := by linarith [le_abs_self v]
  set tL : ℝ := (E + v) / 2
  set tR : ℝ := (E - v) / 2
  obtain ⟨ρAs, hρAs⟩ : ∃ w : ℂ, w ^ 2 = A + s :=
    ⟨(A + s) ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
  obtain ⟨ρBs, hρBs⟩ : ∃ w : ℂ, w ^ 2 = B + s :=
    ⟨(B + s) ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
  have hImA : |ρAs.im| ≤ |ρA.im| := abs_im_le_of_sq_add hs (hρAs.trans (by rw [hρA]))
  have hImB : |ρBs.im| ≤ |ρB.im| := abs_im_le_of_sq_add hs (hρBs.trans (by rw [hρB]))
  have hA := norm_chiC_mod_le hc hρA hL
  have hB := norm_chiC_mod_le hc hρB hR
  have hAs : ‖chiC c (A + s) (tL : ℂ)‖ ≤ Real.exp (4 * π * |ρA.im| * Real.sqrt tL / c) :=
    (norm_chiC_mod_le hc hρAs hL).trans (Real.exp_le_exp.mpr (by gcongr))
  have hBs : ‖chiC c (B + s) (tR : ℂ)‖ ≤ Real.exp (4 * π * |ρB.im| * Real.sqrt tR / c) :=
    (norm_chiC_mod_le hc hρBs hR).trans (Real.exp_le_exp.mpr (by gcongr))
  have hExp : Real.exp (4 * π * |ρA.im| * Real.sqrt tL / c) *
      Real.exp (4 * π * |ρB.im| * Real.sqrt tR / c) =
      Real.exp (4 * π / c * (|ρA.im| * Real.sqrt tL + |ρB.im| * Real.sqrt tR)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hbound2 : ‖commonShiftDelta c A B s E v‖ ≤
      2 * Real.exp (4 * π / c * (|ρA.im| * Real.sqrt tL + |ρB.im| * Real.sqrt tR)) := by
    unfold commonShiftDelta
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖chiC c A (tL : ℂ)‖ * ‖chiC c B (tR : ℂ)‖ ≤
        Real.exp (4 * π / c * (|ρA.im| * Real.sqrt tL + |ρB.im| * Real.sqrt tR)) := by
      rw [← hExp]
      exact mul_le_mul hA hB (norm_nonneg _) (Real.exp_pos _).le
    have h2 : ‖chiC c (A + s) (tL : ℂ)‖ * ‖chiC c (B + s) (tR : ℂ)‖ ≤
        Real.exp (4 * π / c * (|ρA.im| * Real.sqrt tL + |ρB.im| * Real.sqrt tR)) := by
      rw [← hExp]
      exact mul_le_mul hAs hBs (norm_nonneg _) (Real.exp_pos _).le
    linarith
  have hboundE : ‖commonShiftDelta c A B s E v‖ ≤
      (8 * π ^ 2 * s * E / c ^ 2) *
        Real.exp (4 * π / c * (|ρA.im| * Real.sqrt tL + |ρB.im| * Real.sqrt tR)) := by
    have hsplit : commonShiftDelta c A B s E v =
        (chiC c A (tL : ℂ) - chiC c (A + s) (tL : ℂ)) * chiC c B (tR : ℂ) +
          chiC c (A + s) (tL : ℂ) * (chiC c B (tR : ℂ) - chiC c (B + s) (tR : ℂ)) := by
      unfold commonShiftDelta; ring
    rw [hsplit]
    have hsubA : ‖chiC c A (tL : ℂ) - chiC c (A + s) (tL : ℂ)‖ ≤
        (8 * π ^ 2 * s * tL / c ^ 2) * Real.exp (4 * π * |ρA.im| * Real.sqrt tL / c) :=
      (norm_chiC_mod_sub_le hc hρA hs hL).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)
    have hsubB : ‖chiC c B (tR : ℂ) - chiC c (B + s) (tR : ℂ)‖ ≤
        (8 * π ^ 2 * s * tR / c ^ 2) * Real.exp (4 * π * |ρB.im| * Real.sqrt tR / c) :=
      (norm_chiC_mod_sub_le hc hρB hs hR).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖chiC c A (tL : ℂ) - chiC c (A + s) (tL : ℂ)‖ * ‖chiC c B (tR : ℂ)‖ ≤
        (8 * π ^ 2 * s * tL / c ^ 2) *
          Real.exp (4 * π / c * (|ρA.im| * Real.sqrt tL + |ρB.im| * Real.sqrt tR)) := by
      rw [← hExp]
      calc ‖chiC c A (tL : ℂ) - chiC c (A + s) (tL : ℂ)‖ * ‖chiC c B (tR : ℂ)‖
          ≤ ((8 * π ^ 2 * s * tL / c ^ 2) * Real.exp (4 * π * |ρA.im| * Real.sqrt tL / c)) *
              Real.exp (4 * π * |ρB.im| * Real.sqrt tR / c) :=
            mul_le_mul hsubA hB (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h2 : ‖chiC c (A + s) (tL : ℂ)‖ * ‖chiC c B (tR : ℂ) - chiC c (B + s) (tR : ℂ)‖ ≤
        (8 * π ^ 2 * s * tR / c ^ 2) *
          Real.exp (4 * π / c * (|ρA.im| * Real.sqrt tL + |ρB.im| * Real.sqrt tR)) := by
      rw [← hExp]
      calc ‖chiC c (A + s) (tL : ℂ)‖ * ‖chiC c B (tR : ℂ) - chiC c (B + s) (tR : ℂ)‖
          ≤ Real.exp (4 * π * |ρA.im| * Real.sqrt tL / c) *
              ((8 * π ^ 2 * s * tR / c ^ 2) * Real.exp (4 * π * |ρB.im| * Real.sqrt tR / c)) :=
            mul_le_mul hAs hsubB (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring
    have htLR : tL + tR = E := by simp [tL, tR]; ring
    calc ‖chiC c A (tL : ℂ) - chiC c (A + s) (tL : ℂ)‖ * ‖chiC c B (tR : ℂ)‖ +
          ‖chiC c (A + s) (tL : ℂ)‖ * ‖chiC c B (tR : ℂ) - chiC c (B + s) (tR : ℂ)‖
        ≤ (8 * π ^ 2 * s * tL / c ^ 2) *
            Real.exp (4 * π / c * (|ρA.im| * Real.sqrt tL + |ρB.im| * Real.sqrt tR)) +
          (8 * π ^ 2 * s * tR / c ^ 2) *
            Real.exp (4 * π / c * (|ρA.im| * Real.sqrt tL + |ρB.im| * Real.sqrt tR)) :=
          add_le_add h1 h2
      _ = (8 * π ^ 2 * s * (tL + tR) / c ^ 2) *
            Real.exp (4 * π / c * (|ρA.im| * Real.sqrt tL + |ρB.im| * Real.sqrt tR)) := by ring
      _ = _ := by rw [htLR]
  rcases le_total 2 (8 * π ^ 2 * s * E / c ^ 2) with h | h
  · rw [min_eq_left h]; exact hbound2
  · rw [min_eq_right h]; exact hboundE

private lemma hasDerivAt_rowAntideriv {lam : ℝ} (hlam : 0 < lam) (v : ℝ) {E : ℝ}
    (hE : E ∈ Ioi |v|) :
    HasDerivAt
      (fun x : ℝ => -(2 / lam) * Real.exp (-(lam / 2) * (|v| + Real.sqrt (x ^ 2 - v ^ 2))))
      ((E / Real.sqrt (E ^ 2 - v ^ 2)) *
        Real.exp (-(lam / 2) * (|v| + Real.sqrt (E ^ 2 - v ^ 2)))) E := by
  have hEv : |v| < E := mem_Ioi.mp hE
  have hpos : 0 < E ^ 2 - v ^ 2 := by
    have : E ^ 2 - v ^ 2 = (E + v) * (E - v) := by ring
    rw [this]
    have h1 : 0 < E + v := by linarith [neg_le_abs v]
    have h2 : 0 < E - v := by linarith [le_abs_self v]
    positivity
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - v ^ 2) (2 * E) E := by
    simpa using (hasDerivAt_pow 2 E).sub_const (v ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - v ^ 2))
      (2 * E / (2 * Real.sqrt (E ^ 2 - v ^ 2))) E :=
    h1.sqrt hpos.ne'
  have h3 : HasDerivAt (fun x : ℝ => -(lam / 2) * (|v| + Real.sqrt (x ^ 2 - v ^ 2)))
      (-(lam / 2) * (2 * E / (2 * Real.sqrt (E ^ 2 - v ^ 2)))) E := by
    simpa using (h2.const_add |v|).const_mul (-(lam / 2))
  have h4 := (h3.exp).const_mul (-(2 / lam))
  convert h4 using 1
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hsq0 : Real.sqrt (E ^ 2 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp

private lemma tendsto_rowAntideriv_atTop {lam : ℝ} (hlam : 0 < lam) (v : ℝ) :
    Tendsto
      (fun x : ℝ => -(2 / lam) * Real.exp (-(lam / 2) * (|v| + Real.sqrt (x ^ 2 - v ^ 2))))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => -(lam / 2) * (|v| + Real.sqrt (x ^ 2 - v ^ 2)))
      atTop atBot := by
    rw [tendsto_atBot]
    intro b
    refine Filter.eventually_atTop.mpr ⟨max (|v| + 1) (2 * max (-b) 0 / lam + |v| + 1),
      fun x hx => ?_⟩
    have hx1 : |v| + 1 ≤ x := (le_max_left _ _).trans hx
    have hx2 : 2 * max (-b) 0 / lam + |v| + 1 ≤ x := (le_max_right _ _).trans hx
    have hsq : x - |v| ≤ Real.sqrt (x ^ 2 - v ^ 2) := by
      have hge : 0 ≤ x - |v| := by linarith
      have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
      have hnonneg : 0 ≤ x ^ 2 - v ^ 2 := by nlinarith [abs_nonneg v]
      rw [Real.le_sqrt hge hnonneg]
      nlinarith [abs_nonneg v]
    have hsum : |v| + Real.sqrt (x ^ 2 - v ^ 2) ≥ x := by linarith
    have hmb : -b ≤ max (-b) 0 := le_max_left _ _
    have hlam0 : 0 < lam / 2 := by positivity
    have hx_ge : 2 * max (-b) 0 / lam ≤ x := by linarith [abs_nonneg v]
    have hmul : (lam / 2) * x ≥ max (-b) 0 := by
      have : (lam / 2) * (2 * max (-b) 0 / lam) = max (-b) 0 := by field_simp
      nlinarith
    nlinarith
  have h2 := Real.tendsto_exp_atBot.comp h1
  simpa using h2.const_mul (-(2 / lam))

/-- **Shared row majorant integral** (`POINCARE_LAYER_DESIGN.md` §3a):
for `λ > 0` and every `v : ℝ` (including `v = 0` and `v < 0`),
`E ↦ (E / √(E² - v²)) exp(-λ E)` is integrable on `(|v|, ∞)` and
`∫ E in Ioi |v|, (E / √(E² - v²)) exp(-λ E) ≤ (2 / λ) exp(-λ |v| / 2)`. -/
theorem integrableOn_and_integral_Ioi_row_le {lam : ℝ} (hlam : 0 < lam) (v : ℝ) :
    IntegrableOn (fun E : ℝ => (E / Real.sqrt (E ^ 2 - v ^ 2)) * Real.exp (-lam * E)) (Ioi |v|) ∧
      ∫ E in Ioi |v|, (E / Real.sqrt (E ^ 2 - v ^ 2)) * Real.exp (-lam * E) ≤
        (2 / lam) * Real.exp (-(lam * |v| / 2)) := by
  set F : ℝ → ℝ := fun x => -(2 / lam) * Real.exp (-(lam / 2) * (|v| + Real.sqrt (x ^ 2 - v ^ 2)))
  set g : ℝ → ℝ := fun x =>
    (x / Real.sqrt (x ^ 2 - v ^ 2)) * Real.exp (-(lam / 2) * (|v| + Real.sqrt (x ^ 2 - v ^ 2)))
  have hcontF : ContinuousWithinAt F (Ici |v|) |v| := by
    have : Continuous F := by fun_prop
    exact this.continuousWithinAt
  have hderivF : ∀ x ∈ Ioi |v|, HasDerivAt F (g x) x := fun x hx =>
    hasDerivAt_rowAntideriv hlam v hx
  have hg_nonneg : ∀ x ∈ Ioi |v|, 0 ≤ g x := fun x hx => by
    have : 0 ≤ x := (abs_nonneg v).trans (mem_Ioi.mp hx).le
    positivity
  have hFtop : Tendsto F atTop (𝓝 0) := tendsto_rowAntideriv_atTop hlam v
  have hg_int : IntegrableOn g (Ioi |v|) :=
    integrableOn_Ioi_deriv_of_nonneg hcontF hderivF hg_nonneg hFtop
  have hg_val : ∫ x in Ioi |v|, g x = (2 / lam) * Real.exp (-(lam * |v| / 2)) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcontF hderivF hg_nonneg hFtop]
    simp only [F, sq_abs, sub_self, Real.sqrt_zero, add_zero]
    rw [show -(lam / 2) * |v| = -(lam * |v| / 2) by ring]
    ring
  have hdom : ∀ x ∈ Ioi |v|,
      (x / Real.sqrt (x ^ 2 - v ^ 2)) * Real.exp (-lam * x) ≤ g x := by
    intro x hx
    have hxv : |v| < x := mem_Ioi.mp hx
    have hx0 : 0 ≤ x := (abs_nonneg v).trans hxv.le
    have hsq_le : Real.sqrt (x ^ 2 - v ^ 2) ≤ x := by
      rw [Real.sqrt_le_iff]
      exact ⟨hx0, by nlinarith [sq_nonneg v]⟩
    have hhalf : (|v| + Real.sqrt (x ^ 2 - v ^ 2)) / 2 ≤ x := by linarith
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith
  have hmeas : AEStronglyMeasurable
      (fun E : ℝ => (E / Real.sqrt (E ^ 2 - v ^ 2)) * Real.exp (-lam * E))
      (volume.restrict (Ioi |v|)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (ContinuousOn.div continuousOn_id ?_ ?_).mul (by fun_prop)
    · exact ((continuous_pow 2).sub continuous_const).sqrt.continuousOn
    · intro E hE
      have hEv : |v| < E := mem_Ioi.mp hE
      have hpos : 0 < E ^ 2 - v ^ 2 := by
        have : E ^ 2 - v ^ 2 = (E + v) * (E - v) := by ring
        rw [this]
        have : 0 < E + v := by linarith [neg_le_abs v]
        have : 0 < E - v := by linarith [le_abs_self v]
        positivity
      exact (Real.sqrt_pos.mpr hpos).ne'
  have hint : IntegrableOn
      (fun E : ℝ => (E / Real.sqrt (E ^ 2 - v ^ 2)) * Real.exp (-lam * E)) (Ioi |v|) := by
    refine hg_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hE0 : 0 ≤ E := (abs_nonneg v).trans (mem_Ioi.mp hE).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hdom E hE
  refine ⟨hint, ?_⟩
  rw [← hg_val]
  exact setIntegral_mono_on hint hg_int measurableSet_Ioi hdom

/-- **Explicit `c⁻² e^{-πy|v|/2}` row bound on `commonShiftConv`** (`POINCARE_LAYER_DESIGN.md` §3a):
for `c > 0`, `y > 0`, `ρA² = A`, `ρB² = B`, `s ≥ 0`, and every `v : ℝ` (including `v = 0` and
`v < 0`),
`‖commonShiftConv c y A B s v‖ ≤ (32πs/(c²y)) exp(4π(|Im ρA|+|Im ρB|)²/(c²y)) exp(-πy|v|/2)`. -/
theorem norm_commonShiftConv_le {c y : ℝ} (hc : 0 < c) (hy : 0 < y) {A B ρA ρB : ℂ}
    (hρA : ρA ^ 2 = A) (hρB : ρB ^ 2 = B) {s : ℝ} (hs : 0 ≤ s) (v : ℝ) :
    ‖commonShiftConv c y A B s v‖ ≤
      (32 * π * s / (c ^ 2 * y)) *
        Real.exp (4 * π * (|ρA.im| + |ρB.im|) ^ 2 / (c ^ 2 * y)) *
        Real.exp (-(π * y * |v| / 2)) := by
  rw [commonShiftConv_eq_integral_Ioi hc hy A B hs v]
  set M : ℝ := |ρA.im| + |ρB.im| with hM
  have hM0 : 0 ≤ M := by positivity
  set K : ℝ := (16 * π ^ 2 * s / c ^ 2) * Real.exp (4 * π * M ^ 2 / (c ^ 2 * y)) with hK
  have hrow := integrableOn_and_integral_Ioi_row_le (lam := π * y) (by positivity) v
  have hbound : ∀ E ∈ Ioi |v|,
      ‖((2 / Real.sqrt (E ^ 2 - v ^ 2) : ℝ) : ℂ) * commonShiftDelta c A B s E v *
          cexp (-(2 * π * (y : ℂ)) * (E : ℂ))‖ ≤
        K * ((E / Real.sqrt (E ^ 2 - v ^ 2)) * Real.exp (-(π * y) * E)) := by
    intro E hE
    have hEv : |v| < E := mem_Ioi.mp hE
    have hE0 : 0 ≤ E := (abs_nonneg v).trans hEv.le
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt (E ^ 2 - v ^ 2)), Complex.norm_exp]
    have hre : (-(2 * π * (y : ℂ)) * (E : ℂ)).re = -(2 * π * y) * E := by simp
    rw [hre]
    have hD := (norm_commonShiftDelta_le hc hρA hρB hs hEv.le).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)
    have hsqrtLR : |ρA.im| * Real.sqrt ((E + v) / 2) + |ρB.im| * Real.sqrt ((E - v) / 2) ≤
        M * Real.sqrt E := by
      have h1 : Real.sqrt ((E + v) / 2) ≤ Real.sqrt E :=
        Real.sqrt_le_sqrt (by linarith [le_abs_self v])
      have h2 : Real.sqrt ((E - v) / 2) ≤ Real.sqrt E :=
        Real.sqrt_le_sqrt (by linarith [neg_le_abs v])
      rw [hM, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    have hAMGM : 4 * π / c * (M * Real.sqrt E) + -(2 * π * y) * E ≤
        4 * π * M ^ 2 / (c ^ 2 * y) + -(π * y) * E := by
      have hsq : 0 ≤ π * (Real.sqrt E * y - 2 * M / c) ^ 2 / y := by positivity
      have hE2 : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE0
      have hexp : π * (Real.sqrt E * y - 2 * M / c) ^ 2 / y =
          π * y * E - 4 * π / c * (M * Real.sqrt E) + 4 * π * M ^ 2 / (c ^ 2 * y) := by
        have hc0 : c ≠ 0 := hc.ne'
        have hy0 : y ≠ 0 := hy.ne'
        have h3 : (Real.sqrt E * y - 2 * M / c) ^ 2 =
            Real.sqrt E ^ 2 * y ^ 2 - 4 * M * y * Real.sqrt E / c + 4 * M ^ 2 / c ^ 2 := by ring
        rw [h3, hE2]
        field_simp
      linarith
    have hExp : Real.exp (4 * π / c * (|ρA.im| * Real.sqrt ((E + v) / 2) +
          |ρB.im| * Real.sqrt ((E - v) / 2))) * Real.exp (-(2 * π * y) * E) ≤
        Real.exp (4 * π * M ^ 2 / (c ^ 2 * y)) * Real.exp (-(π * y) * E) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : 4 * π / c * (|ρA.im| * Real.sqrt ((E + v) / 2) +
          |ρB.im| * Real.sqrt ((E - v) / 2)) ≤ 4 * π / c * (M * Real.sqrt E) := by gcongr
      linarith
    calc 2 / Real.sqrt (E ^ 2 - v ^ 2) * ‖commonShiftDelta c A B s E v‖ *
          Real.exp (-(2 * π * y) * E)
        ≤ 2 / Real.sqrt (E ^ 2 - v ^ 2) *
          ((8 * π ^ 2 * s * E / c ^ 2) *
            Real.exp (4 * π / c * (|ρA.im| * Real.sqrt ((E + v) / 2) +
              |ρB.im| * Real.sqrt ((E - v) / 2)))) *
          Real.exp (-(2 * π * y) * E) := by gcongr
      _ = (16 * π ^ 2 * s / c ^ 2) * (E / Real.sqrt (E ^ 2 - v ^ 2)) *
          (Real.exp (4 * π / c * (|ρA.im| * Real.sqrt ((E + v) / 2) +
              |ρB.im| * Real.sqrt ((E - v) / 2))) * Real.exp (-(2 * π * y) * E)) := by ring
      _ ≤ (16 * π ^ 2 * s / c ^ 2) * (E / Real.sqrt (E ^ 2 - v ^ 2)) *
          (Real.exp (4 * π * M ^ 2 / (c ^ 2 * y)) * Real.exp (-(π * y) * E)) := by gcongr
      _ = K * ((E / Real.sqrt (E ^ 2 - v ^ 2)) * Real.exp (-(π * y) * E)) := by rw [hK]; ring
  calc ‖∫ E in Ioi |v|,
          ((2 / Real.sqrt (E ^ 2 - v ^ 2) : ℝ) : ℂ) * commonShiftDelta c A B s E v *
            cexp (-(2 * π * (y : ℂ)) * (E : ℂ))‖
      ≤ ∫ E in Ioi |v|,
          ‖((2 / Real.sqrt (E ^ 2 - v ^ 2) : ℝ) : ℂ) * commonShiftDelta c A B s E v *
            cexp (-(2 * π * (y : ℂ)) * (E : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ E in Ioi |v|, K * ((E / Real.sqrt (E ^ 2 - v ^ 2)) * Real.exp (-(π * y) * E)) :=
        setIntegral_mono_on (integrableOn_commonShiftDelta_laplace hc hy A B hs v).norm
          (hrow.1.const_mul K) measurableSet_Ioi hbound
    _ = K * ∫ E in Ioi |v|, (E / Real.sqrt (E ^ 2 - v ^ 2)) * Real.exp (-(π * y) * E) :=
        integral_const_mul _ _
    _ ≤ K * ((2 / (π * y)) * Real.exp (-(π * y * |v| / 2))) :=
        mul_le_mul_of_nonneg_left hrow.2 (by positivity)
    _ = (32 * π * s / (c ^ 2 * y)) *
        Real.exp (4 * π * M ^ 2 / (c ^ 2 * y)) *
        Real.exp (-(π * y * |v| / 2)) := by
      rw [hK]
      have hπ0 : π ≠ 0 := Real.pi_ne_zero
      have hy0 : y ≠ 0 := hy.ne'
      have hc0 : c ≠ 0 := hc.ne'
      field_simp
      ring

/-- Summability of `J ↦ ‖commonShiftConv c y A B s (J : ℝ)‖` over `J : ℤ`. -/
theorem summable_norm_commonShiftConv_int {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ)
    {s : ℝ} (hs : 0 ≤ s) :
    Summable fun J : ℤ => ‖commonShiftConv c y A B s (J : ℝ)‖ := by
  obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = B := ⟨B ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow B 2⟩
  set C : ℝ := (32 * π * s / (c ^ 2 * y)) *
    Real.exp (4 * π * (|ρA.im| + |ρB.im|) ^ 2 / (c ^ 2 * y))
  set r : ℝ := Real.exp (-(π * y / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [show (0 : ℝ) < π * y / 2 by positivity])
  have hgeom : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0 hr1
  have hnat : Summable fun J : ℤ => Real.exp (-(π * y * |(J : ℝ)| / 2)) := by
    have hcomp : (fun J : ℤ => Real.exp (-(π * y * |(J : ℝ)| / 2))) =
        fun J : ℤ => r ^ J.natAbs := by
      ext J
      rw [← Real.exp_nat_mul]
      congr 1
      have hna : (J.natAbs : ℝ) = |(J : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        rfl
      rw [hna]
      ring
    rw [hcomp, summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hgeom, by simpa using hgeom⟩
  exact (hnat.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun J => norm_commonShiftConv_le hc hy hρA hρB hs (J : ℝ))

/-- Summability of `J ↦ 𝓕 (commonShiftTransform c y A B s) (J : ℝ)` over `J : ℤ`,
directly feeding `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable` in P4. -/
theorem summable_fourier_commonShiftTransform_int {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (A B : ℂ)
    {s : ℝ} (hs : 0 ≤ s) :
    Summable fun J : ℤ => 𝓕 (commonShiftTransform c y A B s) (J : ℝ) := by
  refine Summable.of_norm ?_
  have h : (fun J : ℤ => ‖𝓕 (commonShiftTransform c y A B s) (J : ℝ)‖) =
      fun J : ℤ => ‖commonShiftConv c y A B s (J : ℝ)‖ := by
    ext J; rw [fourier_commonShiftTransform_eq hc hy A B hs (J : ℝ)]
  rw [h]
  exact summable_norm_commonShiftConv_int hc hy A B hs

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Poincare.continuous_commonShiftConv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.continuous_commonShiftConv

/-- info: 'FormalResearch.ModularBootstrap.Poincare.integrable_commonShiftConv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.integrable_commonShiftConv

/-- info: 'FormalResearch.ModularBootstrap.Poincare.fourierInv_commonShiftConv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.fourierInv_commonShiftConv

/-- info: 'FormalResearch.ModularBootstrap.Poincare.norm_commonShiftTransform_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.norm_commonShiftTransform_le

/-- info: 'FormalResearch.ModularBootstrap.Poincare.integrable_commonShiftTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.integrable_commonShiftTransform

/-- info: 'FormalResearch.ModularBootstrap.Poincare.fourier_commonShiftTransform_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.fourier_commonShiftTransform_eq

/-- info: 'FormalResearch.ModularBootstrap.Poincare.commonShiftConv_eq_integral_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.commonShiftConv_eq_integral_Ioi

/-- info: 'FormalResearch.ModularBootstrap.Poincare.fourier_commonShiftTransform_eq_integral_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.fourier_commonShiftTransform_eq_integral_Ioi

/-- info: 'FormalResearch.ModularBootstrap.Poincare.fourier_commonShiftTransform_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.fourier_commonShiftTransform_zero

/-- info: 'FormalResearch.ModularBootstrap.Poincare.fourier_commonShiftTransform_neg_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.fourier_commonShiftTransform_neg_int

/-- info: 'FormalResearch.ModularBootstrap.Poincare.commonShiftDelta_eq_poincKernel_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.commonShiftDelta_eq_poincKernel_sub

/-- info: 'FormalResearch.ModularBootstrap.Poincare.norm_commonShiftDelta_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.norm_commonShiftDelta_le

/-- info: 'FormalResearch.ModularBootstrap.Poincare.integrableOn_and_integral_Ioi_row_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.integrableOn_and_integral_Ioi_row_le

/-- info: 'FormalResearch.ModularBootstrap.Poincare.norm_commonShiftConv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.norm_commonShiftConv_le

/-- info: 'FormalResearch.ModularBootstrap.Poincare.summable_fourier_commonShiftTransform_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.summable_fourier_commonShiftTransform_int

end FormalResearch.ModularBootstrap.Poincare
