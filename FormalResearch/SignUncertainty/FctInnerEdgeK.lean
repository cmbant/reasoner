/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctConcreteCfu
public import FormalResearch.SignUncertainty.FctInnerCoord
public import FormalResearch.SignUncertainty.FctInnerB1
public import FormalResearch.SignUncertainty.FctWarpZeroK
public import FormalResearch.SignUncertainty.FctWarpAdmiss
public import FormalResearch.SignUncertainty.FctLeftEdgeBound
public import FormalResearch.SignUncertainty.CtBoasFreeze
public import FormalResearch.SignUncertainty.UctSeedEdgeKW
public import FormalResearch.SignUncertainty.FctKernelEdge

/-!
# Kind-indexed edge factorization of the warp integrand (`fct:K0A-edge`, `fct:inner-symbols` (b))

Paper I, `constant_terms_five.tex`, Section 3. For `kindEps kind ε` and `τ > 0`,
`K₀(iτ, ξ₁) A^{(H_0)}_ε(iτ) = exp(i(c Φ̃(τ; L₁, α) - π/4)) · concreteEdgeAmpK kind K4 c L₁ α τ`, where the kernel enters only
through the modulus `‖H_0(iτ)‖` (in `concreteEdgeAmpK`) and through the compensator `vTotal kind`.

**Proved here.**
* `edgeS_eq_neg_exp_mul` (moved from `FctInnerPhase`, unchanged).
* `ctHGk_edge`: the edge expansion of `ctHGk kind ε` (`ctHG_edge` for every kind).
* `concreteEdgeAmpK`, and `fctWarpIntegrandK_eq_edge`: the kind-generic edge factorization (the proof of the former
  `fctWarpIntegrand_eq_edge`, in place). `FctInnerPhase.fctWarpIntegrand_eq_edge` and `concreteEdgeAmp` are its `.star` instances.

Class: proved, unconditional.
-/
@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctPhiKill
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

lemma edgeS_eq_neg_exp_mul {τ : ℝ} (hτ : 0 < τ) :
    edgeS τ = -((τ ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp ((-(π / 4 : ℝ) : ℂ) * Complex.I) := by
  rw [edgeS_eq]
  have harg : (((τ : ℂ) * Complex.I)).arg = π / 2 :=
    Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp, by simpa using hτ⟩
  have hne : (τ : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ.ne') Complex.I_ne_zero
  have hnorm : ‖(τ : ℂ) * Complex.I‖ = τ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  have hlogc : Complex.log ((τ : ℂ) * Complex.I) = ((Real.log τ : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, harg]
  have hcpow : ((τ : ℂ) * Complex.I) ^ (5 / 2 : ℂ) =
      ((τ ^ (5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((5 * π / 4 : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hne, hlogc]
    have hadd : (↑(Real.log τ) + ↑(π / 2) * Complex.I) * (5 / 2 : ℂ) =
        ((Real.log τ * (5 / 2 : ℝ) : ℝ) : ℂ) + Complex.I * ((5 * π / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hadd, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hτ]
  have hexp5 : Complex.exp (Complex.I * ((5 * π / 4 : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) := by
    rw [show Complex.I * ((5 * π / 4 : ℝ) : ℂ) = Complex.I * ((π / 4 : ℝ) : ℂ) + (π : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hcpow, hexp5, Real.rpow_neg hτ.le]
  have hexp_inv : (Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)))⁻¹ =
      Complex.exp ((-(π / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [mul_neg, inv_neg, mul_inv, hexp_inv]
  push_cast
  ring

/-- The edge expansion of the kernel factor `ctHGk kind ε` at `τ i` (the kind-generic `ctHG_edge`). -/
lemma ctHGk_edge (kind : StripKernelChoice) (ε τ : ℝ) :
    ctHGk kind ε ((τ : ℂ) * Complex.I) =
      (ctZK kind ε ((τ : ℂ) * Complex.I) * Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) * edgeR τ * edgeS τ := by
  rw [edgeR_eq, edgeS_eq]; unfold ctHGk; ring

/-- Exact edge amplitude `a^{(H_0)}(τ)` on `τ > 0`, the kind-indexed `concreteEdgeAmp`. -/
noncomputable def concreteEdgeAmpK (kind : StripKernelChoice) (K4 c L1 α τ : ℝ) : ℂ :=
  let v := vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))
  Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ)) + (v τ : ℂ)) *
    ((uctM τ * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ / Real.sqrt (6 / π ^ 2 * uctMderiv τ) : ℝ) : ℂ) *
    ((1 : ℂ) - (L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ))

/-- **`(fct:K0A-edge)` / `(fct:inner-symbols)` (b)**, kind-generic: exact imaginary-axis factorization of `fctWarpIntegrandK`. -/
theorem fctWarpIntegrandK_eq_edge (kind : StripKernelChoice) {K4 ε c L1 α τ : ℝ} (hkε : kindEps kind ε)
    (hc : 0 < c) (hτ : 0 < τ) :
    fctWarpIntegrandK kind K4 ε c L1 α τ =
      Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (L1, α) - π / 4 : ℝ) : ℂ)) *
        concreteEdgeAmpK kind K4 c L1 α τ := by
  set a := c ^ (-(1 / 12 : ℝ))
  set v := vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))
  have hξ : 0 < fctXi1 L1 := by unfold fctXi1; positivity
  have hlog : Real.log (π ^ 2 * fctXi1 L1) = L1 := by
    unfold fctXi1
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 Real.pi_ne_zero), Real.log_exp]
  have hm_ne : (uctM τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (uctM_pos hτ).ne'
  have hsg : stripG ((τ : ℂ) * Complex.I) + (L1 : ℂ) * phiKill a ((τ : ℂ) * Complex.I) =
      -((uctM τ : ℂ)) * ((1 : ℂ) - (L1 : ℂ) * phiKill a ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)) := by
    rw [stripG_imag_eq_neg_m hτ.ne', abs_of_pos hτ]
    have hm_eq : hankelEdgeM τ = uctM τ := rfl
    rw [hm_eq]; field_simp [hm_ne]; ring
  have h1sub_pos : (1 : ℂ) - Complex.I * (τ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  have hR_cancel : (1 - Complex.I * (τ : ℂ)) ^ (5 / 2 : ℂ) * edgeR τ = 1 := by
    rw [edgeR_eq]
    have hpow0 : (1 - (τ : ℂ) * Complex.I) ^ (5 / 2 : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      rintro ⟨h, -⟩; apply h1sub_pos; linear_combination h
    rw [show Complex.I * (τ : ℂ) = (τ : ℂ) * Complex.I by ring]
    exact mul_inv_cancel₀ hpow0
  have hK : mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L1) =
      ((1 - Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ)))) *
        Complex.exp (Complex.I * ((c * concretePhiPh τ L1 : ℝ) : ℂ)) := by
    rw [mellinK0_imag_outer c (fctXi1 L1) τ hξ, hlog]
    have hphi_eq : edgePhi L1 τ = concretePhiPh τ L1 := by
      unfold edgePhi concretePhiPh hankelEdgeM ceEll
      rw [sub_eq_add_neg, ← intervalIntegral.integral_neg]
      congr 2; ext u
      by_cases hu : u = 0
      · simp [hu]
      · have hpi := Real.pi_pos
        have hpiu : π * u / 2 ≠ 0 := by positivity
        rw [← Real.log_inv, inv_div]
    rw [hphi_eq]
    unfold outerK
    congr 2
    congr 1
    norm_num
  have hD : fctDcompAtK kind K4 c α ((τ : ℂ) * Complex.I) =
      Complex.exp ((v τ : ℂ) + Complex.I * (fctThetaD v τ : ℂ)) := by
    unfold fctDcompAtK
    rw [stripCompGExt_left]
  have hmPrime : mPrime τ = uctMderiv τ := by
    unfold uctMderiv uctEllDeriv mPrime
    rw [show 2 * (π * τ / 2) = π * τ by ring]
    have := Real.pi_pos
    field_simp
  have hAstar : (τ ^ (-(5 / 2 : ℝ)) : ℝ) * ctAK kind τ =
      ‖stripH0 kind (Complex.I * (τ : ℂ))‖ / Real.sqrt (6 / π ^ 2 * uctMderiv τ) := by
    unfold ctAK
    rw [hmPrime]
    have hpow0 : τ ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
    rw [Real.rpow_neg hτ.le]; field_simp
  have hcore := ctZK_edge_core kind hkε hτ
  have hphase : Complex.exp (Complex.I * ((c * concretePhiPh τ L1 : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * (outerTheta ε τ : ℂ))) *
      Complex.exp (Complex.I * (fctThetaD v τ : ℂ)) *
      Complex.exp ((-(π / 4 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (L1, α) - π / 4 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [concretePhiTildeK, concretePhiLambdaK, concretePhiPh]
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    dsimp only [v]
    push_cast
    field_simp
    ring
  unfold fctWarpIntegrandK fctWarpAK concreteEdgeAmpK
  rw [hK, ctHGk_edge, hD, hsg, edgeS_eq_neg_exp_mul hτ]
  have hmul_comm : ((τ : ℂ) * Complex.I) = Complex.I * (τ : ℂ) := mul_comm _ _
  calc (((1 - Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ)) *
          Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ)))) *
        Complex.exp (Complex.I * ((c * concretePhiPh τ L1 : ℝ) : ℂ))) *
        ((-(uctM τ : ℂ) * ((1 : ℂ) - (L1 : ℂ) * phiKill a ((τ : ℂ) * Complex.I) / (uctM τ : ℂ))) *
          Complex.exp ((v τ : ℂ) + Complex.I * (fctThetaD v τ : ℂ)) *
          (ctZK kind ε ((τ : ℂ) * Complex.I) * Complex.exp (-outerHbar ((τ : ℂ) * Complex.I)) *
            edgeR τ * (-((τ ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp ((-(π / 4 : ℝ) : ℂ) * Complex.I))))
      = (Complex.exp (Complex.I * ((c * concretePhiPh τ L1 : ℝ) : ℂ)) *
          ((1 - Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ)) *
            (ctZK kind ε (Complex.I * (τ : ℂ)) * Complex.exp (-outerHbar (Complex.I * (τ : ℂ))))) * edgeR τ) *
        (Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) *
          Complex.exp ((v τ : ℂ) + Complex.I * (fctThetaD v τ : ℂ)) *
          Complex.exp ((-(π / 4 : ℝ) : ℂ) * Complex.I)) *
        ((uctM τ : ℂ) * ((τ ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ)) *
        ((1 : ℂ) - (L1 : ℂ) * phiKill a ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)) := by
          rw [← hmul_comm]; ring
    _ = (Complex.exp (Complex.I * ((c * concretePhiPh τ L1 : ℝ) : ℂ)) *
          (Complex.exp (-(Complex.I * (outerTheta ε τ : ℂ))) *
            ((1 - Complex.I * (τ : ℂ)) ^ (5 / 2 : ℂ) * edgeR τ) * (ctAK kind τ : ℂ))) *
        (Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) *
          (Complex.exp (v τ : ℂ) * Complex.exp (Complex.I * (fctThetaD v τ : ℂ))) *
          Complex.exp ((-(π / 4 : ℝ) : ℂ) * Complex.I)) *
        ((uctM τ : ℂ) * ((τ ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ)) *
        ((1 : ℂ) - (L1 : ℂ) * phiKill a ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)) := by
          rw [hcore, Complex.exp_add]; ring_nf
    _ = (Complex.exp (Complex.I * ((c * concretePhiPh τ L1 : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * (outerTheta ε τ : ℂ))) *
          Complex.exp (Complex.I * (fctThetaD v τ : ℂ)) *
          Complex.exp ((-(π / 4 : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ)) + (v τ : ℂ)) *
          ((uctM τ * ((τ ^ (-(5 / 2 : ℝ)) : ℝ) * ctAK kind τ) : ℝ) : ℂ) *
          ((1 : ℂ) - (L1 : ℂ) * phiKill a ((τ : ℂ) * Complex.I) / (uctM τ : ℂ))) := by
          rw [hR_cancel, Complex.exp_add]; push_cast; ring
    _ = _ := by rw [hphase, hAstar]; push_cast; ring
lemma uctAlphaFl_div_osc :
    uctAlphaFl / (uctAlphaOsc * Real.sqrt (6 / π ^ 2)) = π ^ 2 / (12 * Real.sqrt 2) := by
  have hpi : 0 < π := Real.pi_pos
  have hfl : 0 < uctAlphaFl := uctAlphaFl_pos
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  rw [uctAlphaOsc_eq, Real.sqrt_div (by norm_num), Real.sqrt_sq hpi.le, h6]
  have h32 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [h32]
  norm_num

/-- Inner simplification of `concreteEdgeAmpK kind` on `0 < τ ≤ 2 τ₁` (matching `(fct:inner-symbols)` (b3)). -/
theorem concreteEdgeAmpK_inner (kind : StripKernelChoice) {K4 c L1 α τ : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose)
    (hα : |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2) (hτ0 : 0 < τ)
    (hτ2 : τ ≤ 2 * c ^ (-(1 / 4 : ℝ))) :
    concreteEdgeAmpK kind K4 c L1 α τ =
      (((π ^ 2 / 12) * Real.sqrt (uctMderiv τ / (2 * uctM τ)) : ℝ) : ℂ) *
        Complex.exp (-((K4 * τ ^ 4 : ℝ) : ℂ) + (v1 kind K4 c (c ^ (-(1 / 4 : ℝ))) τ : ℂ) +
          ((α * τ ^ 2 : ℝ) : ℂ) + FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) *
        ((1 : ℂ) - (L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)) := by
  set τ₁ := c ^ (-(1 / 4 : ℝ))
  have hτ₁_pos : 0 < τ₁ := Real.rpow_pos_of_pos hc _
  have hcτ : τ₁ ^ 4 * c = 1 := by
    have : τ₁ ^ 4 = c⁻¹ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num [Real.rpow_neg_one]
    rw [this]; field_simp
  obtain ⟨hτD_pos, hτD_le, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmain⟩ :=
    (fct_comp_D_part1 kind).choose_spec
  have hb := hmain hK4 hc hτ₁_pos hτ₁ hcτ hα
  have hv_inner := (hb.2.2.2.2.2.1 τ (by rw [abs_of_pos hτ0]; exact hτ2)).2.2.2.2.2 hτ0.ne'
  have hm_pos : 0 < uctM τ := uctM_pos hτ0
  have hmp_pos : 0 < uctMderiv τ := uctMderiv_pos hτ0
  have hτ20 : τ < 1 / 4 := by
    have : τ₁ ≤ 1 / 20 := hτ₁.trans hτD_le
    linarith
  have hr0_pos : 0 < stripR0 kind τ := by
    rw [← r0Smooth_eq_stripR0 (by rw [abs_of_pos hτ0]; exact hτ20)]
    exact r0Smooth_pos (by rw [abs_of_pos hτ0]; exact hτ20)
  have hsr0 : stripR0 kind τ =
      stripIosc kind (uctM τ) / uctIfl (uctM τ) :=
    stripR0_eq_div hτ0
  have hveq : vTotal kind K4 c α τ₁ τ =
      -Real.log (stripR0 kind τ) - K4 * τ ^ 4 +
        v1 kind K4 c τ₁ τ + α * τ ^ 2 := by
    have h1 := hv_inner.2.2
    have h3 := hv_inner.2.1
    rw [← hsr0] at h1
    linarith only [h1, h3]
  have hexp_v : Real.exp (vTotal kind K4 c α τ₁ τ) =
      (stripR0 kind τ)⁻¹ *
        Real.exp (-K4 * τ ^ 4 + v1 kind K4 c τ₁ τ + α * τ ^ 2) := by
    have heq : vTotal kind K4 c α τ₁ τ =
        -Real.log (stripR0 kind τ) + (-K4 * τ ^ 4 + v1 kind K4 c τ₁ τ + α * τ ^ 2) := by
      linarith only [hveq]
    rw [heq, Real.exp_add, Real.exp_neg, Real.exp_log hr0_pos]
  have hr_factor : (stripR0 kind τ)⁻¹ *
      (uctM τ * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ / Real.sqrt (6 / π ^ 2 * uctMderiv τ)) =
      (π ^ 2 / 12) * Real.sqrt (uctMderiv τ / (2 * uctM τ)) := by
    unfold stripR0
    rw [ite_eq_right_iff.mpr fun h => absurd h hτ0.ne', abs_of_pos hτ0]
    have hH_pos : 0 < ‖stripH0 kind ((τ : ℂ) * Complex.I)‖ := by
      rw [mul_comm]; exact stripH0_norm_pos kind hτ0
    have hH_eq : ‖stripH0 kind ((τ : ℂ) * Complex.I)‖ =
        ‖stripH0 kind (Complex.I * (τ : ℂ))‖ := by
      rw [mul_comm]
    have hm32 : uctM τ ^ (3 / 2 : ℝ) = uctM τ * Real.sqrt (uctM τ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have hs1 : Real.sqrt (uctMderiv τ / (2 * uctM τ)) =
        Real.sqrt (uctMderiv τ) / (Real.sqrt 2 * Real.sqrt (uctM τ)) := by
      rw [Real.sqrt_div hmp_pos.le, Real.sqrt_mul (by norm_num)]
    have hs2 : Real.sqrt (6 / π ^ 2 * uctMderiv τ) =
        Real.sqrt (6 / π ^ 2) * Real.sqrt (uctMderiv τ) :=
      Real.sqrt_mul (by positivity) _
    rw [hH_eq, hm32, hs1, hs2]
    have hsq : Real.sqrt (uctMderiv τ) ^ 2 = uctMderiv τ := Real.sq_sqrt hmp_pos.le
    have h6p : 0 < Real.sqrt (6 / π ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [inv_div]
    calc uctAlphaFl * uctMderiv τ / (uctAlphaOsc * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ * (uctM τ * Real.sqrt (uctM τ))) *
          (uctM τ * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ / (Real.sqrt (6 / π ^ 2) * Real.sqrt (uctMderiv τ)))
        = (uctAlphaFl / (uctAlphaOsc * Real.sqrt (6 / π ^ 2))) *
            ((uctMderiv τ / Real.sqrt (uctMderiv τ)) / Real.sqrt (uctM τ)) := by
          have hs_hm := (Real.sqrt_pos.mpr hm_pos).ne'
          have hs_hmp := (Real.sqrt_pos.mpr hmp_pos).ne'
          have hHu := (hH_eq ▸ hH_pos).ne'
          field_simp [hHu, hm_pos.ne', hs_hm, hs_hmp, uctAlphaOsc_pos.ne', h6p.ne']
      _ = (π ^ 2 / (12 * Real.sqrt 2)) * (Real.sqrt (uctMderiv τ) / Real.sqrt (uctM τ)) := by
          rw [uctAlphaFl_div_osc]
          have hdiv_sq : uctMderiv τ / Real.sqrt (uctMderiv τ) = Real.sqrt (uctMderiv τ) :=
            (div_eq_iff (Real.sqrt_pos.mpr hmp_pos).ne').mpr (by nlinarith only [hsq])
          rw [hdiv_sq]
      _ = (π ^ 2 / 12) * (Real.sqrt (uctMderiv τ) / (Real.sqrt 2 * Real.sqrt (uctM τ))) := by ring
  unfold concreteEdgeAmpK
  dsimp only []
  rw [Complex.exp_add, ← Complex.ofReal_exp, hexp_v]
  have hrC := congrArg (fun r : ℝ => (r : ℂ)) hr_factor
  calc (Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) *
          (((stripR0 kind τ)⁻¹ *
            Real.exp (-K4 * τ ^ 4 + v1 kind K4 c τ₁ τ + α * τ ^ 2) : ℝ) : ℂ)) *
        ((uctM τ * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ / Real.sqrt (6 / π ^ 2 * uctMderiv τ) : ℝ) : ℂ) *
        ((1 : ℂ) - (L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ))
      = (((stripR0 kind τ)⁻¹ *
            (uctM τ * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ / Real.sqrt (6 / π ^ 2 * uctMderiv τ)) : ℝ) : ℂ) *
          (Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) *
            ((Real.exp (-K4 * τ ^ 4 + v1 kind K4 c τ₁ τ + α * τ ^ 2) : ℝ) : ℂ)) *
          ((1 : ℂ) - (L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)) := by
          push_cast; ring
    _ = _ := by
          rw [hrC, Complex.ofReal_exp, ← Complex.exp_add, add_comm (FormalResearch.Asymptotics.binetDiff _ _)]
          push_cast; ring_nf

/-- info: 'FormalResearch.SignUncertainty.ctHGk_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctHGk_edge

/-- info: 'FormalResearch.SignUncertainty.fctWarpIntegrandK_eq_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpIntegrandK_eq_edge

/-- info: 'FormalResearch.SignUncertainty.concreteEdgeAmpK_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEdgeAmpK_inner

/-- info: 'FormalResearch.SignUncertainty.uctAlphaFl_div_osc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uctAlphaFl_div_osc

end FormalResearch.SignUncertainty
