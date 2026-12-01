/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.UctCeBandFarRef
public import FormalResearch.SignUncertainty.FctEdgeIbp
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Exact Gaussian-Abel transform of the regularised branch `(λ + iτ)^{-1/2}` (`fct:edge-ibp` with `λ = c⁻¹`, `fct:hhat-mac`)

`hhatMoment j lam ω ε = ∫_ℝ τ^j (lam + iτ)^{-1/2} e^{iωτ - ετ²} dτ`.  For `lam, ω > 0` and `ε → 0+`:

* `hhatMoment_zero_tendsto`: `hhatMoment 0 → 2 √π ω^{-1/2} e^{-lam ω}` (Laplace representation of `z^{-1/2}`, Fubini, the Gaussian Fourier
  transform and the peak-function lemma `tendsto_integral_comp_smul_smul_of_integrable'`).
* `hhatMoment_rec`: the fixed-`ε` recurrence from one integration by parts; `hhatLim_rec`: its `ε → 0+` limit
  `ω L_{k+1} = i(k+1/2+ω lam) L_k + k lam L_{k-1}`; `hhatLim_bound`: `‖L_k‖ ≤ B_k ω^{-1/2-k}(1+ω lam)^k`.
* `hhatMoment_split`, `hhatCutMoment_eq` (E1): the moments converge, and
  `∫ ψ₀(τ/r) τ^j (lam+iτ)^{-1/2} e^{iωτ} dτ = L_j - I` with `‖I‖ ≤ C ω^{-n} r^{j+1/2-n}` (via `fct_edge_ibp_cutoff`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.SignUncertainty

/-- The Gaussian-damped moment `∫ τ^j (lam + iτ)^{-1/2} e^{iωτ - ετ²} dτ`. -/
noncomputable def hhatMoment (j : ℕ) (lam ω ε : ℝ) : ℂ :=
  ∫ τ : ℝ, ((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * (τ : ℂ) ^ j *
    Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ))

/-- Laplace representation of the regularised branch. -/
lemma regSqrt_laplace {lam : ℝ} (hl : 0 < lam) (τ : ℝ) :
    regSqrt lam τ = (1 / (√π : ℂ)) * ∫ s in Ioi (0 : ℝ), ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-((lam : ℂ) + (τ : ℂ) * Complex.I) * (s : ℂ)) := by
  have hz : 0 < ((lam : ℂ) + (τ : ℂ) * Complex.I).re := by simpa using hl
  rw [integral_rpow_neg_half_mul_exp_neg hz]
  have : (√π : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √π := Real.sqrt_pos.mpr Real.pi_pos
    exact_mod_cast this.ne'
  unfold regSqrt
  field_simp

/-- The Gaussian transform of the Laplace weight: `∫ e^{-ετ² + i v τ} dτ = √(π/ε) e^{-v²/(4ε)}`. -/
lemma gauss_fourier_real {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    ∫ τ : ℝ, Complex.exp (-((ε : ℂ)) * (τ : ℂ) ^ 2 + Complex.I * (v : ℂ) * (τ : ℂ)) =
      (((Real.sqrt (π / ε) * Real.exp (-(v ^ 2 / (4 * ε))) : ℝ)) : ℂ) := by
  have hb : 0 < (ε : ℂ).re := by simpa using hε
  have h := fourierIntegral_gaussian hb (v : ℂ)
  have e1 : ∀ τ : ℝ, Complex.exp (-((ε : ℂ)) * (τ : ℂ) ^ 2 + Complex.I * (v : ℂ) * (τ : ℂ)) =
      Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * Complex.exp (-(ε : ℂ) * (τ : ℂ) ^ 2) := fun τ => by
    rw [← Complex.exp_add]; ring_nf
  simp only [e1]
  rw [h]
  have hπ : ((π : ℂ) / (ε : ℂ)) = ((π / ε : ℝ) : ℂ) := by push_cast; rfl
  have : ((π / ε : ℝ) ^ (1 / 2 : ℝ)) = Real.sqrt (π / ε) := (Real.sqrt_eq_rpow _).symm
  rw [hπ, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow (by positivity), this]
  rw [show (-(v : ℂ) ^ 2 / (4 * (ε : ℂ))) = ((-(v ^ 2 / (4 * ε)) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]

/-- The Laplace weight `s^{-1/2} e^{-lam s}` is integrable on `(0, ∞)`. -/
lemma integrableOn_laplaceWeight {lam : ℝ} (hl : 0 < lam) :
    IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s))) (Ioi (0 : ℝ)) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2 : ℝ)) (b := lam) (by norm_num) one_pos hl
  refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul]

/-- **Laplace-Fubini formula** for the damped transform: for `lam, ε > 0`,
`∫ (lam + iτ)^{-1/2} e^{iωτ - ετ²} dτ = ε^{-1/2} ∫₀^∞ s^{-1/2} e^{-lam s} e^{-(ω-s)²/(4ε)} ds`. -/
lemma hhatMoment_zero_eq {lam ω ε : ℝ} (hl : 0 < lam) (hε : 0 < ε) :
    hhatMoment 0 lam ω ε = ((ε ^ (-(1 / 2 : ℝ)) * ∫ s in Ioi (0 : ℝ),
      s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s)) * Real.exp (-((ω - s) ^ 2 / (4 * ε))) : ℝ) : ℂ) := by
  set G : ℝ → ℝ → ℂ := fun τ s => ((s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s)) : ℝ) : ℂ) *
      Complex.exp (-((ε : ℂ)) * (τ : ℂ) ^ 2 + Complex.I * ((ω - s : ℝ) : ℂ) * (τ : ℂ)) with hG
  have hpt : ∀ τ : ℝ, ((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * (τ : ℂ) ^ 0 *
      Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ)) =
      (1 / (√π : ℂ)) * ∫ s in Ioi (0 : ℝ), G τ s := by
    intro τ
    have h1 := regSqrt_laplace hl τ
    unfold regSqrt at h1
    rw [h1, pow_zero, mul_one, mul_assoc, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hG]
    have e : Complex.exp (-((lam : ℂ) + (τ : ℂ) * Complex.I) * (s : ℂ)) *
        Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ)) =
        Complex.exp (((-(lam * s) : ℝ) : ℂ)) *
          Complex.exp (-((ε : ℂ)) * (τ : ℂ) ^ 2 + Complex.I * ((ω - s : ℝ) : ℂ) * (τ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hr : ((s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s)) : ℝ) : ℂ) =
        ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (((-(lam * s) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hr]
    linear_combination (((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * e
  have hint : Integrable (Function.uncurry G) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h1 : Integrable (fun p : ℝ × ℝ => Real.exp (-ε * p.1 ^ 2) * (p.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * p.2))))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (integrable_exp_neg_mul_sq hε).mul_prod (integrableOn_laplaceWeight hl)
    refine h1.mono' ?_ ?_
    · have : Measurable (Function.uncurry G) := by
        simp only [hG]
        fun_prop
      exact this.aestronglyMeasurable
    · rw [show (volume.prod (volume.restrict (Ioi (0 : ℝ)))) = (volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ)) by
        rw [← Measure.prod_restrict, Measure.restrict_univ]]
      refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)).mpr (Eventually.of_forall fun p hp => ?_)
      have hs : 0 < p.2 := hp.2
      show ‖G p.1 p.2‖ ≤ _
      have hexp : ‖Complex.exp (-((ε : ℂ)) * (p.1 : ℂ) ^ 2 + Complex.I * ((ω - p.2 : ℝ) : ℂ) * (p.1 : ℂ))‖ =
          Real.exp (-ε * p.1 ^ 2) := by
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.add_re, Complex.mul_re, Complex.mul_im, pow_two]
      simp only [hG]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
      rw [mul_comm]
  unfold hhatMoment
  simp only [hpt]
  rw [integral_const_mul, integral_integral_swap hint]
  have hin : ∀ s ∈ Ioi (0 : ℝ), ∫ τ : ℝ, G τ s =
      ((s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s)) * (Real.sqrt (π / ε) * Real.exp (-((ω - s) ^ 2 / (4 * ε)))) : ℝ) : ℂ) := by
    intro s _
    simp only [hG]
    rw [integral_const_mul, gauss_fourier_real hε (ω - s), ← Complex.ofReal_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_complex_ofReal]
  have hsq : (1 / (√π : ℂ)) * ((∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s)) *
      (Real.sqrt (π / ε) * Real.exp (-((ω - s) ^ 2 / (4 * ε)))) : ℝ) : ℂ) =
      ((ε ^ (-(1 / 2 : ℝ)) * ∫ s in Ioi (0 : ℝ),
        s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s)) * Real.exp (-((ω - s) ^ 2 / (4 * ε))) : ℝ) : ℂ) := by
    have hI : (∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s)) *
        (Real.sqrt (π / ε) * Real.exp (-((ω - s) ^ 2 / (4 * ε)))) =
        Real.sqrt (π / ε) * ∫ s in Ioi (0 : ℝ),
        s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s)) * Real.exp (-((ω - s) ^ 2 / (4 * ε)))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only
      ring
    rw [hI]
    have hπ : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    have hc : (1 / √π) * Real.sqrt (π / ε) = ε ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow]
      field_simp
    have : (1 / (√π : ℂ)) = (((1 / √π : ℝ)) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_mul, ← mul_assoc, hc]
  exact hsq

/-- **Exact Abel value, `j = 0`**: `∫ (lam + iτ)^{-1/2} e^{iωτ - ετ²} dτ → 2 √π ω^{-1/2} e^{-lam ω}` as `ε → 0+`
(`lam, ω > 0`). -/
theorem hhatMoment_zero_tendsto {lam ω : ℝ} (hl : 0 < lam) (hω : 0 < ω) :
    Tendsto (fun ε : ℝ => hhatMoment 0 lam ω ε) (𝓝[>] (0 : ℝ))
      (𝓝 (((2 * √π * (ω ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * ω))) : ℝ) : ℂ))) := by
  set f : ℝ → ℂ := fun s => (((Ioi (0 : ℝ)).indicator
    (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s))) s : ℝ) : ℂ) with hf
  have hfint : Integrable f := by
    have := (integrableOn_laplaceWeight hl).integrable_indicator measurableSet_Ioi
    exact this.ofReal
  have hfcont : ContinuousAt f ω := by
    have hev : f =ᶠ[𝓝 ω] fun s : ℝ => (((s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s)) : ℝ)) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hω] with s hs
      simp only [hf, indicator_of_mem hs]
    refine ContinuousAt.congr ?_ hev.symm
    have h1 : ContinuousAt (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) ω := Real.continuousAt_rpow_const _ _ (Or.inl hω.ne')
    have h2 : ContinuousAt (fun s : ℝ => Real.exp (-(lam * s))) ω := by fun_prop
    exact Complex.continuous_ofReal.continuousAt.comp (h1.mul h2)
  have hlim := Real.tendsto_integral_gaussian_smul' (V := ℝ) hfint hfcont
  have hc : Tendsto (fun ε : ℝ => 1 / (4 * π ^ 2 * ε)) (𝓝[>] (0 : ℝ)) atTop := by
    have h := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    have := h.const_mul_atTop (show 0 < 1 / (4 * π ^ 2) by positivity)
    refine this.congr (fun ε => ?_)
    field_simp
  have hcomp := (hlim.comp hc).const_mul ((2 * √π : ℝ) : ℂ)
  have hfω : f ω = ((ω ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * ω)) : ℝ) : ℂ) := by
    simp only [hf, indicator_of_mem (mem_Ioi.mpr hω)]
  rw [hfω, ← Complex.ofReal_mul] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hcoef : ∀ w : ℝ, ((π : ℂ) * (((1 / (4 * π ^ 2 * ε) : ℝ)) : ℂ)) ^ ((Module.finrank ℝ ℝ : ℂ) / 2) *
      Complex.exp (-(π : ℂ) ^ 2 * (((1 / (4 * π ^ 2 * ε) : ℝ)) : ℂ) * ((‖ω - w‖ : ℝ) : ℂ) ^ 2) =
      (((ε ^ (-(1 / 2 : ℝ)) / (2 * √π) * Real.exp (-((ω - w) ^ 2 / (4 * ε))) : ℝ)) : ℂ) := by
    intro w
    have hpos : 0 < 1 / (4 * π * ε) := by positivity
    have h1 : (π : ℂ) * (((1 / (4 * π ^ 2 * ε) : ℝ)) : ℂ) = ((1 / (4 * π * ε) : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [h1, Module.finrank_self, Nat.cast_one, show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hpos.le]
    have h2 : (1 / (4 * π * ε)) ^ ((1 : ℝ) / 2) = ε ^ (-(1 / 2 : ℝ)) / (2 * √π) := by
      rw [← Real.sqrt_eq_rpow, Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow]
      have hs : Real.sqrt (4 * π * ε) = 2 * √π * Real.sqrt ε := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, hs]
      have : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
      have : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      field_simp
    rw [h2]
    have h3 : (-(π : ℂ) ^ 2 * (((1 / (4 * π ^ 2 * ε) : ℝ)) : ℂ) * ((‖ω - w‖ : ℝ) : ℂ) ^ 2) =
        (((-((ω - w) ^ 2 / (4 * ε)) : ℝ)) : ℂ) := by
      rw [Real.norm_eq_abs]
      have hab : ((|ω - w| : ℝ) : ℂ) ^ 2 = ((ω - w : ℝ) : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
      rw [hab]
      push_cast
      field_simp
    rw [h3, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [hhatMoment_zero_eq hl hε]
  simp only [Function.comp_apply]
  have key : ∀ w : ℝ, (((π : ℂ) * (((1 / (4 * π ^ 2 * ε) : ℝ)) : ℂ)) ^ ((Module.finrank ℝ ℝ : ℂ) / 2) *
      Complex.exp (-(π : ℂ) ^ 2 * (((1 / (4 * π ^ 2 * ε) : ℝ)) : ℂ) * ((‖ω - w‖ : ℝ) : ℂ) ^ 2)) • f w =
      (((ε ^ (-(1 / 2 : ℝ)) / (2 * √π) * Real.exp (-((ω - w) ^ 2 / (4 * ε))) *
        (Ioi (0 : ℝ)).indicator (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s))) w : ℝ)) : ℂ) := by
    intro w
    rw [smul_eq_mul, hcoef w, hf]
    simp only [Complex.ofReal_mul]
  simp only [key]
  rw [integral_complex_ofReal]
  have hind : (∫ w : ℝ, ε ^ (-(1 / 2 : ℝ)) / (2 * √π) * Real.exp (-((ω - w) ^ 2 / (4 * ε))) *
      (Ioi (0 : ℝ)).indicator (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s))) w) =
      ε ^ (-(1 / 2 : ℝ)) / (2 * √π) * ∫ s in Ioi (0 : ℝ),
        s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s)) * Real.exp (-((ω - s) ^ 2 / (4 * ε))) := by
    rw [← integral_const_mul]
    have : (fun w : ℝ => ε ^ (-(1 / 2 : ℝ)) / (2 * √π) * Real.exp (-((ω - w) ^ 2 / (4 * ε))) *
        (Ioi (0 : ℝ)).indicator (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * s))) w) =
        (Ioi (0 : ℝ)).indicator (fun w : ℝ => ε ^ (-(1 / 2 : ℝ)) / (2 * √π) *
          (w ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * w)) * Real.exp (-((ω - w) ^ 2 / (4 * ε))))) := by
      funext w
      by_cases hw : w ∈ Ioi (0 : ℝ)
      · simp only [indicator_of_mem hw]; ring
      · simp only [indicator_of_notMem hw]; ring
    rw [this, integral_indicator measurableSet_Ioi]
  rw [hind, ← Complex.ofReal_mul]
  congr 1
  have : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

/-! ### The moment recurrence at fixed `ε > 0` -/

lemma hasDerivAt_wpow {lam : ℝ} (hlam : 0 < lam) (p : ℂ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => ((lam : ℂ) + (t : ℂ) * Complex.I) ^ p)
      (p * Complex.I * ((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (p - 1)) τ := by
  have hlin : HasDerivAt (fun t : ℝ => (lam : ℂ) + (t : ℂ) * Complex.I) Complex.I τ := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) τ :=
      (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const Complex.I
    exact (h1.const_add (lam : ℂ)).congr_deriv (one_mul Complex.I)
  have hslit : (lam : ℂ) + (τ : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inl (by simp [hlam])
  have hcp := ((hasDerivAt_id ((lam : ℂ) + (τ : ℂ) * Complex.I)).cpow_const hslit (c := p)).comp τ hlin
  exact hcp.congr_deriv (by simp [id_eq]; ring)

/-- The damped moment integrand. -/
noncomputable def hhatMomInt (m : ℕ) (lam ω ε τ : ℝ) : ℂ :=
  ((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * (τ : ℂ) ^ m *
    Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ))

lemma hhatMoment_eq_integral (j : ℕ) (lam ω ε : ℝ) :
    hhatMoment j lam ω ε = ∫ τ : ℝ, hhatMomInt j lam ω ε τ := rfl

lemma norm_wpow_neg_half_le {lam : ℝ} (hl : 0 < lam) (τ : ℝ) :
    ‖((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ ≤ lam ^ (-(1 / 2 : ℝ)) := by
  have h := norm_regSqrt_eq hl τ
  unfold regSqrt at h
  rw [h]
  have h1 : lam ^ 2 ≤ lam ^ 2 + τ ^ 2 := by nlinarith [sq_nonneg τ]
  have h2 : (lam ^ 2 + τ ^ 2) ^ (-(1 / 4 : ℝ)) ≤ (lam ^ 2) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
  refine h2.trans_eq ?_
  rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul hl.le]; norm_num

lemma norm_exp_gauss (ω ε τ : ℝ) :
    ‖Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ))‖ = Real.exp (-(ε * τ ^ 2)) := by
  rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
  have : (Complex.I * ((ω * τ : ℝ) : ℂ)).re = 0 := by simp
  rw [this, zero_sub]

lemma integrable_hhatMomInt {lam ω ε : ℝ} (hl : 0 < lam) (hε : 0 < ε) (m : ℕ) :
    Integrable (hhatMomInt m lam ω ε) := by
  have hmaj : Integrable (fun τ : ℝ => lam ^ (-(1 / 2 : ℝ)) * ‖τ ^ m * Real.exp (-ε * τ ^ 2)‖) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hε (s := (m : ℝ)) (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)
    simp only [Real.rpow_natCast] at this
    exact this.norm.const_mul _
  refine hmaj.mono' ?_ (Eventually.of_forall fun τ => ?_)
  · have : Continuous (hhatMomInt m lam ω ε) := by
      unfold hhatMomInt
      have h1 : Continuous (regSqrt lam) := (contDiff_regSqrt hl).continuous
      unfold regSqrt at h1
      fun_prop
    exact this.aestronglyMeasurable
  · unfold hhatMomInt
    rw [norm_mul, norm_mul, norm_exp_gauss, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hb := norm_wpow_neg_half_le hl τ
    have hR : ‖(τ ^ m * Real.exp (-ε * τ ^ 2) : ℝ)‖ = |τ| ^ m * Real.exp (-(ε * τ ^ 2)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      congr 2; ring
    rw [hR]
    have h0 : 0 ≤ |τ| ^ m * Real.exp (-(ε * τ ^ 2)) := by positivity
    calc ‖((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ * |τ| ^ m * Real.exp (-(ε * τ ^ 2))
        = ‖((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ * (|τ| ^ m * Real.exp (-(ε * τ ^ 2))) := by ring
      _ ≤ lam ^ (-(1 / 2 : ℝ)) * (|τ| ^ m * Real.exp (-(ε * τ ^ 2))) := mul_le_mul_of_nonneg_right hb h0


lemma hasDerivAt_gaussPhase (ω ε τ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ) - ((ε * t ^ 2 : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ)) *
        (Complex.I * (ω : ℂ) - 2 * (ε : ℂ) * (τ : ℂ))) τ := by
  have h1 : HasDerivAt (fun t : ℝ => ((ω * t : ℝ) : ℂ)) (ω : ℂ) τ := by
    have := ((hasDerivAt_id τ).const_mul ω).ofReal_comp
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => ((ε * t ^ 2 : ℝ) : ℂ)) (2 * (ε : ℂ) * (τ : ℂ)) τ := by
    have := (((hasDerivAt_id τ).pow 2).const_mul ε).ofReal_comp
    refine this.congr_deriv ?_
    simp only [id_eq]; push_cast; ring
  have h3 := ((h1.const_mul Complex.I).sub h2).cexp
  refine h3.congr_deriv ?_
  simp only [Pi.sub_apply]


/-- Integrability of `τ^k (lam + iτ)^{1/2} e^{iωτ - ετ²}`. -/
lemma integrable_wpow_half {lam ω ε : ℝ} (hl : 0 < lam) (hε : 0 < ε) (k : ℕ) :
    Integrable (fun τ : ℝ => ((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ) * (τ : ℂ) ^ k *
      Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ))) := by
  have hmaj : Integrable (fun τ : ℝ => (1 + lam) * ‖τ ^ k * Real.exp (-ε * τ ^ 2)‖ +
      ‖τ ^ (k + 1) * Real.exp (-ε * τ ^ 2)‖) := by
    have h1 := integrable_rpow_mul_exp_neg_mul_sq hε (s := (k : ℝ)) (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith)
    have h2 := integrable_rpow_mul_exp_neg_mul_sq hε (s := ((k + 1 : ℕ) : ℝ)) (by
      have : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
      linarith)
    simp only [Real.rpow_natCast] at h1 h2
    exact (h1.norm.const_mul _).add h2.norm
  refine hmaj.mono' ?_ (Eventually.of_forall fun τ => ?_)
  · have : Continuous (fun τ : ℝ => ((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ) * (τ : ℂ) ^ k *
        Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ))) := by
      have hc : Continuous (fun τ : ℝ => ((lam : ℂ) + (τ : ℂ) * Complex.I)) := by fun_prop
      have h1 : Continuous (fun τ : ℝ => ((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ)) :=
        hc.cpow continuous_const (fun τ => Or.inl (by simp [hl]))
      fun_prop
    exact this.aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_exp_gauss, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hR1 : ‖(τ ^ k * Real.exp (-ε * τ ^ 2) : ℝ)‖ = |τ| ^ k * Real.exp (-(ε * τ ^ 2)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      congr 2; ring
    have hR2 : ‖(τ ^ (k + 1) * Real.exp (-ε * τ ^ 2) : ℝ)‖ = |τ| ^ (k + 1) * Real.exp (-(ε * τ ^ 2)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      congr 2; ring
    rw [hR1, hR2]
    -- `‖(lam + iτ)^{1/2}‖ ≤ 1 + lam + |τ|`
    have hn : ‖((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖ ≤ 1 + lam + |τ| := by
      have hz : (lam : ℂ) + (τ : ℂ) * Complex.I ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      rw [Complex.norm_cpow_of_ne_zero hz]
      have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
      have him : ((1 / 2 : ℂ)).im = 0 := by norm_num
      rw [hre, him, mul_zero, Real.exp_zero, div_one]
      have hw : ‖(lam : ℂ) + (τ : ℂ) * Complex.I‖ ≤ lam + |τ| := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hl]
      have h0 : 0 ≤ ‖(lam : ℂ) + (τ : ℂ) * Complex.I‖ := norm_nonneg _
      calc ‖(lam : ℂ) + (τ : ℂ) * Complex.I‖ ^ (1 / 2 : ℝ) ≤ (lam + |τ|) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow h0 hw (by norm_num)
        _ ≤ 1 + lam + |τ| := by
          have hx : 0 ≤ lam + |τ| := by positivity
          rcases le_total (lam + |τ|) 1 with h | h
          · calc (lam + |τ|) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hx h (by norm_num)
              _ ≤ 1 + lam + |τ| := by linarith [abs_nonneg τ]
          · calc (lam + |τ|) ^ (1 / 2 : ℝ) ≤ (lam + |τ|) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
              _ = lam + |τ| := Real.rpow_one _
              _ ≤ 1 + lam + |τ| := by linarith
    have hs0 : 0 ≤ Real.exp (-(ε * τ ^ 2)) := (Real.exp_pos _).le
    calc ‖((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖ * |τ| ^ k * Real.exp (-(ε * τ ^ 2))
        ≤ (1 + lam + |τ|) * |τ| ^ k * Real.exp (-(ε * τ ^ 2)) := by gcongr
      _ = (1 + lam) * (|τ| ^ k * Real.exp (-(ε * τ ^ 2))) + |τ| ^ (k + 1) * Real.exp (-(ε * τ ^ 2)) := by ring


/-- **The moment recurrence** at fixed `ε > 0` (integrate `d/dτ[(lam + iτ)^{1/2} τ^k e^{iωτ - ετ²}] = 0`):
`(ω + 2 ε lam) Θ_{k+1} = i (k + 1/2 + ω lam) Θ_k + k lam Θ_{k-1} - 2 i ε Θ_{k+2}`. -/
lemma hhatMoment_rec {lam ω ε : ℝ} (hl : 0 < lam) (hε : 0 < ε) (k : ℕ) :
    ((ω : ℂ) + 2 * ε * lam) * hhatMoment (k + 1) lam ω ε =
      Complex.I * ((k : ℂ) + 1 / 2 + ω * lam) * hhatMoment k lam ω ε +
        (k : ℂ) * lam * hhatMoment (k - 1) lam ω ε - 2 * Complex.I * ε * hhatMoment (k + 2) lam ω ε := by
  set H : ℝ → ℂ := fun τ => ((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ) * (τ : ℂ) ^ k *
      Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ)) with hH
  set H' : ℝ → ℂ := fun τ => (Complex.I * ((k : ℂ) + 1 / 2 + ω * lam)) * hhatMomInt k lam ω ε τ +
      ((k : ℂ) * lam) * hhatMomInt (k - 1) lam ω ε τ - ((ω : ℂ) + 2 * ε * lam) * hhatMomInt (k + 1) lam ω ε τ -
      (2 * Complex.I * ε) * hhatMomInt (k + 2) lam ω ε τ with hH'
  have hderiv : ∀ τ : ℝ, HasDerivAt H (H' τ) τ := by
    intro τ
    have hA := hasDerivAt_wpow hl (1 / 2 : ℂ) τ
    have hP : HasDerivAt (fun t : ℝ => (t : ℂ) ^ k) ((k : ℂ) * (τ : ℂ) ^ (k - 1)) τ := by
      have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt (x := τ)
      exact (hid.pow k).congr_deriv (by simp)
    have hE := hasDerivAt_gaussPhase ω ε τ
    refine ((hA.mul hP).mul hE).congr_deriv ?_
    have hz : (lam : ℂ) + (τ : ℂ) * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have ha : ((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ) =
        ((lam : ℂ) + (τ : ℂ) * Complex.I) * ((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) := by
      have e : (1 / 2 : ℂ) = 1 + -(1 / 2 : ℂ) := by ring
      conv_lhs => rw [e]
      rw [Complex.cpow_add _ _ hz, Complex.cpow_one]
    have h12 : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by ring
    simp only [hH', hhatMomInt, h12, Pi.mul_apply]
    rw [ha]
    set f := ((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) with hf
    set E := Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ)) with hE'
    rcases k with _ | m
    · simp only [Nat.cast_zero, pow_zero, zero_mul, mul_zero, add_zero, zero_add, mul_one]
      linear_combination ((ω : ℂ) * (τ : ℂ) * f * (τ : ℂ) ^ 0 * E) * Complex.I_sq
    · push_cast
      linear_combination ((ω : ℂ) * (τ : ℂ) * f * (τ : ℂ) ^ (m + 1) * E) * Complex.I_sq
  have hI1 : Integrable H' := by
    have i0 := integrable_hhatMomInt (ω := ω) hl hε k
    have i1 := integrable_hhatMomInt (ω := ω) hl hε (k - 1)
    have i2 := integrable_hhatMomInt (ω := ω) hl hε (k + 1)
    have i3 := integrable_hhatMomInt (ω := ω) hl hε (k + 2)
    exact (((i0.const_mul _).add (i1.const_mul _)).sub (i2.const_mul _)).sub (i3.const_mul _)
  have hIH : Integrable H := integrable_wpow_half hl hε k
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hI1 hIH
  have i0 := integrable_hhatMomInt (ω := ω) hl hε k
  have i1 := integrable_hhatMomInt (ω := ω) hl hε (k - 1)
  have i2 := integrable_hhatMomInt (ω := ω) hl hε (k + 1)
  have i3 := integrable_hhatMomInt (ω := ω) hl hε (k + 2)
  have e1 : ∫ τ : ℝ, H' τ = Complex.I * ((k : ℂ) + 1 / 2 + ω * lam) * hhatMoment k lam ω ε +
        (k : ℂ) * lam * hhatMoment (k - 1) lam ω ε - ((ω : ℂ) + 2 * ε * lam) * hhatMoment (k + 1) lam ω ε -
        2 * Complex.I * ε * hhatMoment (k + 2) lam ω ε := by
    set a0 : ℂ := Complex.I * ((k : ℂ) + 1 / 2 + ω * lam)
    set a1 : ℂ := (k : ℂ) * lam
    set a2 : ℂ := (ω : ℂ) + 2 * ε * lam
    set a3 : ℂ := 2 * Complex.I * ε
    have j0 : Integrable (fun τ => a0 * hhatMomInt k lam ω ε τ) := i0.const_mul _
    have j1 : Integrable (fun τ => a1 * hhatMomInt (k - 1) lam ω ε τ) := i1.const_mul _
    have j2 : Integrable (fun τ => a2 * hhatMomInt (k + 1) lam ω ε τ) := i2.const_mul _
    have j3 : Integrable (fun τ => a3 * hhatMomInt (k + 2) lam ω ε τ) := i3.const_mul _
    have j01 : Integrable (fun τ => a0 * hhatMomInt k lam ω ε τ + a1 * hhatMomInt (k - 1) lam ω ε τ) := j0.add j1
    have j012 : Integrable (fun τ => a0 * hhatMomInt k lam ω ε τ + a1 * hhatMomInt (k - 1) lam ω ε τ -
        a2 * hhatMomInt (k + 1) lam ω ε τ) := j01.sub j2
    simp only [hH']
    rw [integral_sub j012 j3, integral_sub j01 j2, integral_add j0 j1, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    rfl
  rw [e1] at h0
  linear_combination -h0


/-! ### Limits of the damped moments -/

/-- The unregularised cutoff moment `∫ ψ(τ/r) τ^j (lam + iτ)^{-1/2} e^{iωτ} dτ`. -/
noncomputable def hhatCutMoment (ψ : ℝ → ℝ) (r : ℝ) (j : ℕ) (lam ω : ℝ) : ℂ :=
  ∫ τ : ℝ, ((ψ (τ / r) : ℝ) : ℂ) * hhatMomInt j lam ω 0 τ

lemma tendsto_cut_part {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψ1 : ∀ t, |ψ t| ≤ 1) (hψ0 : ∀ t, 2 ≤ |t| → ψ t = 0)
    {lam ω r : ℝ} (hl : 0 < lam) (hr : 0 < r) (j : ℕ) :
    Tendsto (fun ε : ℝ => ∫ τ : ℝ, ((ψ (τ / r) : ℝ) : ℂ) * hhatMomInt j lam ω ε τ) (𝓝[>] (0 : ℝ))
      (𝓝 (hhatCutMoment ψ r j lam ω)) := by
  have hcont : ∀ ε : ℝ, Continuous (fun τ : ℝ => ((ψ (τ / r) : ℝ) : ℂ) * hhatMomInt j lam ω ε τ) := by
    intro ε
    unfold hhatMomInt
    have h1 : Continuous (regSqrt lam) := by
      have : ContDiff ℝ 2 (regSqrt lam) := contDiff_regSqrt hl
      exact this.continuous
    unfold regSqrt at h1
    have h2 : Continuous (fun τ : ℝ => ((ψ (τ / r) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hψc.comp (continuous_id.div_const r))
    fun_prop
  have hnorm : ∀ ε : ℝ, 0 ≤ ε → ∀ τ : ℝ,
      ‖((ψ (τ / r) : ℝ) : ℂ) * hhatMomInt j lam ω ε τ‖ ≤
        (Icc (-(2 * r)) (2 * r)).indicator (fun _ => lam ^ (-(1 / 2 : ℝ)) * (2 * r) ^ j) τ := by
    intro ε hε τ
    by_cases hτ : τ ∈ Icc (-(2 * r)) (2 * r)
    · rw [indicator_of_mem hτ]
      have hτ' : |τ| ≤ 2 * r := abs_le.mpr ⟨hτ.1, hτ.2⟩
      unfold hhatMomInt
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      have hb := norm_wpow_neg_half_le hl τ
      have he : ‖Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
        rw [norm_exp_gauss]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg τ])
      have hp : |τ| ^ j ≤ (2 * r) ^ j := pow_le_pow_left₀ (abs_nonneg _) hτ' j
      have h1 := hψ1 (τ / r)
      have hC : 0 ≤ lam ^ (-(1 / 2 : ℝ)) := by positivity
      calc |ψ (τ / r)| * (‖((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ * |τ| ^ j *
            ‖Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ))‖)
          ≤ 1 * (lam ^ (-(1 / 2 : ℝ)) * (2 * r) ^ j * 1) := by
            apply mul_le_mul h1 _ (by positivity) zero_le_one
            apply mul_le_mul (mul_le_mul hb hp (by positivity) hC) he (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [indicator_of_notMem hτ]
      have : ψ (τ / r) = 0 := by
        apply hψ0
        rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]
        by_contra hc
        rw [not_le] at hc
        exact hτ ⟨by linarith [(abs_lt.mp hc).1], by linarith [(abs_lt.mp hc).2]⟩
      simp [this]
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun τ : ℝ => (Icc (-(2 * r)) (2 * r)).indicator (fun _ => lam ^ (-(1 / 2 : ℝ)) * (2 * r) ^ j) τ)
    (Eventually.of_forall fun ε => (hcont ε).aestronglyMeasurable) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Eventually.of_forall fun τ => hnorm ε (le_of_lt hε) τ
  · exact (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (measure_Icc_lt_top.ne) eNorm_ne_top)
  · refine Eventually.of_forall fun τ => ?_
    have hc : Continuous (fun ε : ℝ => ((ψ (τ / r) : ℝ) : ℂ) * hhatMomInt j lam ω ε τ) := by
      unfold hhatMomInt; fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds


/-- The edge cutoff `ψ₀(t) = smoothCutoff0 (t/2)`: `1` on `|t| ≤ 1`, `0` for `|t| ≥ 2`. -/
noncomputable def hhatPsi0 (t : ℝ) : ℝ := smoothCutoff0 (t / 2)

lemma hhatPsi0_contDiff : ContDiff ℝ (⊤ : ℕ∞) hhatPsi0 :=
  contDiff_smoothCutoff0.comp (contDiff_id.div_const 2)

lemma hhatPsi0_one {t : ℝ} (ht : |t| ≤ 1) : hhatPsi0 t = 1 :=
  smoothCutoff0_eq_one (by rw [abs_div, abs_two]; linarith)

lemma hhatPsi0_zero {t : ℝ} (ht : 2 ≤ |t|) : hhatPsi0 t = 0 :=
  smoothCutoff0_eq_zero (by rw [abs_div, abs_two]; linarith)

lemma hhatPsi0_abs_le (t : ℝ) : |hhatPsi0 t| ≤ 1 := by
  unfold hhatPsi0
  rw [abs_of_nonneg (smoothCutoff0_nonneg _)]; exact smoothCutoff0_le_one _

lemma hhatPsi0_continuous : Continuous hhatPsi0 := hhatPsi0_contDiff.continuous

/-- **Cutoff splitting of the damped moments.**  For `j < n`, with `C` independent of `lam, ω, r`: for every
`0 < r ≤ 1` the damped moment `hhatMoment j lam ω ε` converges as `ε → 0+` to `I + ∫ ψ₀(τ/r) τ^j (lam+iτ)^{-1/2} e^{iωτ} dτ`
with `‖I‖ ≤ C ω^{-n} r^{j+1/2-n}` (`fct:edge-ibp` Part (1) for the singular part, dominated convergence for the
cutoff part). -/
theorem hhatMoment_split {n : ℕ} (j : ℕ) (hjn : j < n) :
    ∃ C ≥ 0, ∀ {lam ω r : ℝ}, 0 < lam → 0 < ω → 0 < r → r ≤ 1 →
      ∃ I : ℂ, Tendsto (hhatMoment j lam ω) (𝓝[>] (0 : ℝ)) (𝓝 (I + hhatCutMoment hhatPsi0 r j lam ω)) ∧
        ‖I‖ ≤ C * (ω ^ n)⁻¹ * r ^ ((j : ℝ) + 1 / 2 - (n : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := FctEdgeIbp.fct_edge_ibp_cutoff (n := n) (j := j) (by omega) hjn
    hhatPsi0_contDiff (fun t ht => hhatPsi0_one ht) (fun t ht => hhatPsi0_zero ht)
  refine ⟨C, hC0, fun {lam ω r} hl hω hr hr1 => ?_⟩
  obtain ⟨I, hI, hIb⟩ := hC (c := ω) (u := 1) (r := r) (lam := lam) hω one_pos hr hr1 hl.le
  have hP := tendsto_cut_part hhatPsi0_continuous hhatPsi0_abs_le (fun t ht => hhatPsi0_zero ht)
    (ω := ω) hl hr j
  refine ⟨I, ?_, by simpa using hIb⟩
  have hsum := hI.add hP
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hint := integrable_hhatMomInt (ω := ω) hl hε j
  have hcut : Integrable (fun τ : ℝ => ((hhatPsi0 (τ / r) : ℝ) : ℂ) * hhatMomInt j lam ω ε τ) := by
    refine hint.norm.mono' ?_ (Eventually.of_forall fun τ => ?_)
    · have : Continuous (fun τ : ℝ => ((hhatPsi0 (τ / r) : ℝ) : ℂ) * hhatMomInt j lam ω ε τ) := by
        unfold hhatMomInt
        have h1 : Continuous (regSqrt lam) := (contDiff_regSqrt hl : ContDiff ℝ 2 (regSqrt lam)).continuous
        unfold regSqrt at h1
        have h2 : Continuous (fun τ : ℝ => ((hhatPsi0 (τ / r) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (hhatPsi0_continuous.comp (continuous_id.div_const r))
        fun_prop
      exact this.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |hhatPsi0 (τ / r)| * ‖hhatMomInt j lam ω ε τ‖ ≤ 1 * ‖hhatMomInt j lam ω ε τ‖ :=
            mul_le_mul_of_nonneg_right (hhatPsi0_abs_le _) (norm_nonneg _)
        _ = _ := one_mul _
  have e : ∀ τ : ℝ, ((1 - hhatPsi0 (τ / r) : ℝ) : ℂ) * ((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) *
      (τ : ℂ) ^ j * Complex.exp (Complex.I * ((ω * 1 * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ)) =
      hhatMomInt j lam ω ε τ - ((hhatPsi0 (τ / r) : ℝ) : ℂ) * hhatMomInt j lam ω ε τ := by
    intro τ; unfold hhatMomInt; push_cast; ring_nf
  rw [hhatMoment_eq_integral, show (fun τ : ℝ => ((1 - hhatPsi0 (τ / r) : ℝ) : ℂ) *
      ((lam : ℂ) + (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * (τ : ℂ) ^ j *
      Complex.exp (Complex.I * ((ω * 1 * τ : ℝ) : ℂ) - ((ε * τ ^ 2 : ℝ) : ℂ))) =
      fun τ => hhatMomInt j lam ω ε τ - ((hhatPsi0 (τ / r) : ℝ) : ℂ) * hhatMomInt j lam ω ε τ from funext e,
    integral_sub hint hcut]
  exact sub_add_cancel _ _

/-- Every damped moment converges as `ε → 0+`. -/
theorem hhatMoment_limit_exists {lam ω : ℝ} (hl : 0 < lam) (hω : 0 < ω) (j : ℕ) :
    ∃ L : ℂ, Tendsto (hhatMoment j lam ω) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨C, -, hC⟩ := hhatMoment_split (n := j + 1) j (by omega)
  obtain ⟨I, hI, -⟩ := hC hl hω one_pos le_rfl
  exact ⟨_, hI⟩

/-- The `ε → 0+` limit of the damped moment. -/
noncomputable def hhatLim (j : ℕ) (lam ω : ℝ) : ℂ := limUnder (𝓝[>] (0 : ℝ)) (hhatMoment j lam ω)

lemma hhatLim_tendsto {lam ω : ℝ} (hl : 0 < lam) (hω : 0 < ω) (j : ℕ) :
    Tendsto (hhatMoment j lam ω) (𝓝[>] (0 : ℝ)) (𝓝 (hhatLim j lam ω)) := by
  obtain ⟨L, hL⟩ := hhatMoment_limit_exists hl hω j
  rw [hhatLim, hL.limUnder_eq]; exact hL

lemma hhatLim_zero {lam ω : ℝ} (hl : 0 < lam) (hω : 0 < ω) :
    hhatLim 0 lam ω = ((2 * Real.sqrt π * (ω ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * ω)) : ℝ) : ℂ) := by
  exact tendsto_nhds_unique (hhatLim_tendsto hl hω 0) (by simpa using hhatMoment_zero_tendsto hl hω)


/-- **Recurrence for the limits.**  `ω L_{k+1} = i (k + 1/2 + ω lam) L_k + k lam L_{k-1}`. -/
theorem hhatLim_rec {lam ω : ℝ} (hl : 0 < lam) (hω : 0 < ω) (k : ℕ) :
    (ω : ℂ) * hhatLim (k + 1) lam ω =
      Complex.I * ((k : ℂ) + 1 / 2 + ω * lam) * hhatLim k lam ω + (k : ℂ) * lam * hhatLim (k - 1) lam ω := by
  have t0 := hhatLim_tendsto hl hω k
  have t1 := hhatLim_tendsto hl hω (k + 1)
  have t2 := hhatLim_tendsto hl hω (k + 2)
  have tm := hhatLim_tendsto hl hω (k - 1)
  have hε : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have ta : Tendsto (fun ε : ℝ => (ω : ℂ) + 2 * (ε : ℂ) * lam) (𝓝[>] (0 : ℝ)) (𝓝 (ω : ℂ)) := by
    have := (tendsto_const_nhds (x := (ω : ℂ))).add ((hε.const_mul (2 : ℂ)).mul_const (lam : ℂ))
    simpa using this
  have lhs := ta.mul t1
  have rhs := (((tendsto_const_nhds (x := Complex.I * ((k : ℂ) + 1 / 2 + ω * lam))).mul t0).add
    ((tendsto_const_nhds (x := (k : ℂ) * lam)).mul tm)).sub ((hε.const_mul (2 * Complex.I)).mul t2)
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ((ω : ℂ) + 2 * (ε : ℂ) * lam) * hhatMoment (k + 1) lam ω ε =
      Complex.I * ((k : ℂ) + 1 / 2 + ω * lam) * hhatMoment k lam ω ε +
        (k : ℂ) * lam * hhatMoment (k - 1) lam ω ε -
        2 * Complex.I * (ε : ℂ) * hhatMoment (k + 2) lam ω ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε'
    have := hhatMoment_rec hl hε' (ω := ω) k
    simpa [mul_assoc] using this
  have := tendsto_nhds_unique (lhs.congr' (heq.mono fun ε he => he)) rhs
  simpa using this


/-- Constants of the moment bound: `B 0 = 2√π`, `B 1 = B 0`, `B (k+2) = (k+2) B (k+1) + (k+1) B k`. -/
noncomputable def hhatB : ℕ → ℝ
  | 0 => 2 * Real.sqrt π
  | 1 => 2 * Real.sqrt π
  | (k + 2) => ((k : ℝ) + 2) * hhatB (k + 1) + ((k : ℝ) + 1) * hhatB k

lemma hhatB_nonneg : ∀ k, 0 ≤ hhatB k
  | 0 => by unfold hhatB; positivity
  | 1 => by unfold hhatB; positivity
  | (k + 2) => by
    have h1 := hhatB_nonneg (k + 1)
    have h0 := hhatB_nonneg k
    unfold hhatB; positivity

/-- The scale of the `k`-th moment: `ω^{-1/2-k} (1 + ω lam)^k`. -/
noncomputable def hhatW (k : ℕ) (lam ω : ℝ) : ℝ := ω ^ (-(1 / 2 : ℝ)) * (ω ^ k)⁻¹ * (1 + ω * lam) ^ k

lemma hhatW_pos {lam ω : ℝ} (hl : 0 < lam) (hω : 0 < ω) (k : ℕ) : 0 < hhatW k lam ω := by
  unfold hhatW; positivity

lemma hhatW_succ {lam ω : ℝ} (hω : 0 < ω) (k : ℕ) :
    hhatW (k + 1) lam ω = hhatW k lam ω * ((1 + ω * lam) / ω) := by
  unfold hhatW; rw [pow_succ, pow_succ]; field_simp

/-- **Bound for the limits** `L_k = hhatLim k lam ω`: `‖L_k‖ ≤ B_k ω^{-1/2-k} (1 + ω lam)^k`. -/
theorem hhatLim_bound {lam ω : ℝ} (hl : 0 < lam) (hω : 0 < ω) (k : ℕ) :
    ‖hhatLim k lam ω‖ ≤ hhatB k * hhatW k lam ω := by
  have key : ∀ k : ℕ, ‖hhatLim k lam ω‖ ≤ hhatB k * hhatW k lam ω ∧
      ‖hhatLim (k + 1) lam ω‖ ≤ hhatB (k + 1) * hhatW (k + 1) lam ω := by
    intro k
    induction k with
    | zero =>
      have h0 : ‖hhatLim 0 lam ω‖ ≤ hhatB 0 * hhatW 0 lam ω := by
        rw [hhatLim_zero hl hω, Complex.norm_real, Real.norm_eq_abs]
        unfold hhatB hhatW
        simp only [pow_zero, inv_one, mul_one]
        rw [abs_of_nonneg (by positivity)]
        have : Real.exp (-lam * ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc 2 * √π * (ω ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * ω)) ≤ 2 * √π * (ω ^ (-(1 / 2 : ℝ)) * 1) := by
              gcongr
          _ = _ := by ring
      refine ⟨h0, ?_⟩
      have hr := hhatLim_rec hl hω 0
      simp only [Nat.cast_zero, zero_add, zero_mul, add_zero] at hr
      have hr' : hhatLim 1 lam ω = (Complex.I * (1 / 2 + ω * lam) * hhatLim 0 lam ω) / ω := by
        rw [eq_div_iff (by exact_mod_cast hω.ne' : (ω : ℂ) ≠ 0)]; linear_combination hr
      rw [hr', norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω]
      have hs : ‖(1 / 2 + (ω : ℂ) * lam)‖ = 1 / 2 + ω * lam := by
        have : (1 / 2 + (ω : ℂ) * lam) = ((1 / 2 + ω * lam : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [hs, hhatW_succ hω]
      have hB : hhatB 1 = hhatB 0 := rfl
      rw [hB, one_mul]
      have hW0 := hhatW_pos hl hω 0
      calc (1 / 2 + ω * lam) * ‖hhatLim 0 lam ω‖ / ω
          ≤ (1 + ω * lam) * (hhatB 0 * hhatW 0 lam ω) / ω := by
            gcongr
            · nlinarith
        _ = hhatB 0 * (hhatW 0 lam ω * ((1 + ω * lam) / ω)) := by ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hr := hhatLim_rec hl hω (k + 1)
      have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
      have hr' : hhatLim (k + 2) lam ω = (Complex.I * (((k + 1 : ℕ) : ℂ) + 1 / 2 + ω * lam) * hhatLim (k + 1) lam ω +
          ((k + 1 : ℕ) : ℂ) * lam * hhatLim k lam ω) / ω := by
        rw [eq_div_iff hω']; simp only [Nat.add_sub_cancel] at hr; linear_combination hr
      rw [hr', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω]
      have hs : ‖(Complex.I * (((k + 1 : ℕ) : ℂ) + 1 / 2 + ω * lam))‖ = (k + 1 : ℝ) + 1 / 2 + ω * lam := by
        have : (Complex.I * (((k + 1 : ℕ) : ℂ) + 1 / 2 + ω * lam)) =
            Complex.I * (((k + 1 + 1 / 2 + ω * lam : ℝ)) : ℂ) := by push_cast; ring
        rw [this, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hk : ‖(((k + 1 : ℕ) : ℂ) * lam)‖ = (k + 1 : ℝ) * lam := by
        have : (((k + 1 : ℕ) : ℂ) * lam) = (((k + 1 : ℝ) * lam : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 := ih.2
      have h0 := ih.1
      have hW1 := hhatW_pos hl hω (k + 1)
      have hWs : hhatW (k + 2) lam ω = hhatW (k + 1) lam ω * ((1 + ω * lam) / ω) := hhatW_succ hω (k + 1)
      have hWk : hhatW (k + 1) lam ω = hhatW k lam ω * ((1 + ω * lam) / ω) := hhatW_succ hω k
      have hB2 : hhatB (k + 2) = ((k : ℝ) + 2) * hhatB (k + 1) + ((k : ℝ) + 1) * hhatB k := rfl
      have hnn := hhatB_nonneg k
      have hnn1 := hhatB_nonneg (k + 1)
      have hs0 : (0 : ℝ) ≤ ω * lam := by positivity
      calc ‖Complex.I * (((k + 1 : ℕ) : ℂ) + 1 / 2 + ω * lam) * hhatLim (k + 1) lam ω +
            ((k + 1 : ℕ) : ℂ) * lam * hhatLim k lam ω‖ / ω
          ≤ (((k + 1 : ℝ) + 1 / 2 + ω * lam) * (hhatB (k + 1) * hhatW (k + 1) lam ω) +
              (k + 1 : ℝ) * lam * (hhatB k * hhatW k lam ω)) / ω := by
            gcongr
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, hs]; gcongr
            · rw [norm_mul, hk]; gcongr
        _ ≤ _ := by
            rw [hB2, hWs]
            have hWk' : hhatW k lam ω = hhatW (k + 1) lam ω * (ω / (1 + ω * lam)) := by
              rw [hWk]; field_simp
            rw [hWk']
            rw [div_le_iff₀ hω]
            have hB1 := hhatB_nonneg (k + 1)
            set w := hhatW (k + 1) lam ω
            set s := ω * lam with hsdef
            have hp : (0 : ℝ) < 1 + s := by linarith
            have hlam : lam * ω = s := by rw [hsdef]; ring
            have : ((k + 1 : ℝ) + 1 / 2 + s) * (hhatB (k + 1) * w) +
                (k + 1 : ℝ) * lam * (hhatB k * (w * (ω / (1 + s)))) ≤
                (((k : ℝ) + 2) * hhatB (k + 1) + ((k : ℝ) + 1) * hhatB k) * (w * ((1 + s) / ω)) * ω := by
              have e1 : (((k : ℝ) + 2) * hhatB (k + 1) + ((k : ℝ) + 1) * hhatB k) * (w * ((1 + s) / ω)) * ω =
                  (((k : ℝ) + 2) * hhatB (k + 1) + ((k : ℝ) + 1) * hhatB k) * (w * (1 + s)) := by
                field_simp
              have e2 : (k + 1 : ℝ) * lam * (hhatB k * (w * (ω / (1 + s)))) =
                  (k + 1 : ℝ) * hhatB k * w * (s / (1 + s)) := by
                rw [← hlam]; field_simp
              rw [e1, e2]
              have hq : s / (1 + s) ≤ 1 + s := by
                rw [div_le_iff₀ hp]; nlinarith
              have hwk : 0 ≤ (k + 1 : ℝ) * hhatB k * w := by positivity
              nlinarith [mul_le_mul_of_nonneg_left hq hwk, mul_nonneg hB1 hW1.le, mul_nonneg hs0 (mul_nonneg hB1 hW1.le)]
            exact this
  exact (key k).1


/-- **Exact cutoff comparison (E1).**  For `j < n` there is `C ≥ 0` such that, uniformly in `lam, ω > 0` and `0 < r ≤ 1`,
`∫ ψ₀(τ/r) τ^j (lam + iτ)^{-1/2} e^{iωτ} dτ = L_j - I` with `L_j = hhatLim j lam ω` (given by the recurrence
`hhatLim_rec` from `L_0 = 2√π ω^{-1/2} e^{-lam ω}`, bounded by `hhatLim_bound`) and
`‖I‖ ≤ C ω^{-n} r^{j+1/2-n}`. -/
theorem hhatCutMoment_eq {n : ℕ} (j : ℕ) (hjn : j < n) :
    ∃ C ≥ 0, ∀ {lam ω r : ℝ}, 0 < lam → 0 < ω → 0 < r → r ≤ 1 →
      ∃ I : ℂ, hhatCutMoment hhatPsi0 r j lam ω = hhatLim j lam ω - I ∧
        ‖I‖ ≤ C * (ω ^ n)⁻¹ * r ^ ((j : ℝ) + 1 / 2 - (n : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := hhatMoment_split (n := n) j hjn
  refine ⟨C, hC0, fun {lam ω r} hl hω hr hr1 => ?_⟩
  obtain ⟨I, hI, hIb⟩ := hC hl hω hr hr1
  refine ⟨I, ?_, hIb⟩
  have := tendsto_nhds_unique (hhatLim_tendsto hl hω j) hI
  rw [this]; ring

/-- info: 'FormalResearch.SignUncertainty.hhatMoment_zero_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatMoment_zero_tendsto

/-- info: 'FormalResearch.SignUncertainty.hhatLim_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatLim_rec

/-- info: 'FormalResearch.SignUncertainty.hhatLim_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatLim_bound

/-- info: 'FormalResearch.SignUncertainty.hhatCutMoment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatCutMoment_eq

end FormalResearch.SignUncertainty
