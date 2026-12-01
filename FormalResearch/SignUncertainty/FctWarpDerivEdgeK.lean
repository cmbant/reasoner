/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpIntegrand
public import FormalResearch.SignUncertainty.FctInnerEdgeK

/-!
# Kind-indexed edge factorizations of the partial-derivative integrands (`fct:K0A-edge`, `fct:inner-symbols` (b))

For `kindEps kind ε` and `τ > 0`, the `L₁`- and `α`-derivatives of the kind-indexed integrand factor through the
edge expansion `fctWarpIntegrandK_eq_edge` (`FctInnerEdgeK`). The statements are the `.star` instances of the kind-indexed
ones; `fctWarpIntegrandDerivL_eq_edge`, `fctWarpIntegrandDerivAlpha_eq_edge` (in `FctWarpIntegrand`'s former position) are
recovered as wrappers here with the same statements.

Class: proved, unconditional.
-/
@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real ContDiff Interval
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

/-- The kind-indexed base amplitude `concreteEdgeAmpBaseK kind` (`.star` = `concreteEdgeAmpBase`). -/
noncomputable def concreteEdgeAmpBaseK (kind : StripKernelChoice) (K4 c α τ : ℝ) : ℂ :=
  let v := vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))
  Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ)) + (v τ : ℂ)) *
    ((uctM τ * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ / Real.sqrt (6 / π ^ 2 * uctMderiv τ) : ℝ) : ℂ)

/-- `concreteEdgeAmpK kind = concreteEdgeAmpBaseK kind · (1 - L₁ φ_kill / m)` (the kind-indexed `concreteEdgeAmp_eq_base_mul`). -/
lemma concreteEdgeAmpK_eq_base_mul (kind : StripKernelChoice) (K4 c L1 α τ : ℝ) :
    concreteEdgeAmpK kind K4 c L1 α τ =
      concreteEdgeAmpBaseK kind K4 c α τ *
        ((1 : ℂ) - (L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)) :=
  rfl

lemma fctWarpIntegrandDerivLK_eq_edge (kind : StripKernelChoice) {K4 ε c L1 α τ : ℝ} (hkε : kindEps kind ε) (hc : 0 < c) (hτ : 0 < τ) :
    fctWarpIntegrandDerivLK kind K4 ε c L1 α τ =
      Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (L1, α) - π / 4 : ℝ) : ℂ)) *
        concreteEdgeAmpBaseK kind K4 c α τ *
        (Complex.I * ((c * τ : ℝ) : ℂ) *
            ((1 : ℂ) - (L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)) -
          FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)) := by
  have h1 := fctWarpIntegrandK_eq_edge kind (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) (τ := τ) hkε hc hτ
  have hdiff := fctWarpIntegrandK_eq_edge kind (K4 := K4) (ε := ε) (c := c) (L1 := L1 - 1) (α := α) (τ := τ) hkε hc hτ
  --Wait: let's relate the `φ_kill` term directly via `L1 = 0` vs `L1 = 1` difference!
  have h0 := fctWarpIntegrandK_eq_edge kind (K4 := K4) (ε := ε) (c := c) (L1 := 0) (α := α) (τ := τ) hkε hc hτ
  have hξ0 : 0 < fctXi1 0 := by unfold fctXi1; positivity
  have hξL : 0 < fctXi1 L1 := by unfold fctXi1; positivity
  have hrat_K : mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L1) =
      Complex.exp (Complex.I * ((c * L1 * τ : ℝ) : ℂ)) * mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 0) := by
    rw [FormalResearch.CohnElkies.mellinK0_imag_eq c (fctXi1 L1) τ hξL,
      FormalResearch.CohnElkies.mellinK0_imag_eq c (fctXi1 0) τ hξ0]
    have hlogL : Real.log (π ^ 2 * fctXi1 L1) = L1 := by
      unfold fctXi1; rw [mul_div_cancel₀ _ (pow_ne_zero 2 Real.pi_ne_zero), Real.log_exp]
    have hlog0 : Real.log (π ^ 2 * fctXi1 0) = 0 := by
      unfold fctXi1; rw [Real.exp_zero, mul_div_cancel₀ _ (pow_ne_zero 2 Real.pi_ne_zero), Real.log_one]
    rw [hlogL, hlog0]
    have hex : Complex.I * (c : ℂ) * ((L1 * τ - π ^ 2 / 36 * τ ^ 3 + FormalResearch.CohnElkies.edgeR τ : ℝ) : ℂ) =
        Complex.I * ((c * L1 * τ : ℝ) : ℂ) +
          Complex.I * (c : ℂ) * ((0 * τ - π ^ 2 / 36 * τ ^ 3 + FormalResearch.CohnElkies.edgeR τ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hex, Complex.exp_add]; ring
  have hrat_Phi : concretePhiTildeK kind K4 ε c τ (L1, α) =
      concretePhiTildeK kind K4 ε c τ (0, α) + L1 * τ := by
    simp only [concretePhiTildeK, concretePhiLambdaK, concretePhiPh]; ring
  have h0_sub : fctWarpIntegrandK kind K4 ε c 0 α τ - fctWarpIntegrandK kind K4 ε c L1 α τ =
      mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 0) * (stripG ((τ : ℂ) * Complex.I) *
        fctDcompAtK kind K4 c α ((τ : ℂ) * Complex.I) * ctHGk kind ε ((τ : ℂ) * Complex.I)) -
      fctWarpIntegrandK kind K4 ε c L1 α τ := by
    unfold fctWarpIntegrandK fctWarpAK; simp
  -- Direct factor comparison via `L1 = 0` vs `L1 = 1` at `ξ₁(0)`
  have hdiff1 := fctWarpIntegrandK_eq_edge kind (K4 := K4) (ε := ε) (c := c) (L1 := 1) (α := α) (τ := τ) hkε hc hτ
  have h_pk_0 : mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 0) *
      FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) *
      fctDcompAtK kind K4 c α ((τ : ℂ) * Complex.I) * ctHGk kind ε ((τ : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (0, α) - π / 4 : ℝ) : ℂ)) *
        concreteEdgeAmpBaseK kind K4 c α τ *
        (-(FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ))) := by
    have hrat1 : mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 1) =
        Complex.exp (Complex.I * ((c * 1 * τ : ℝ) : ℂ)) * mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 0) := by
      rw [FormalResearch.CohnElkies.mellinK0_imag_eq c (fctXi1 1) τ (by unfold fctXi1; positivity),
        FormalResearch.CohnElkies.mellinK0_imag_eq c (fctXi1 0) τ hξ0]
      have hlog1 : Real.log (π ^ 2 * fctXi1 1) = 1 := by
        unfold fctXi1; rw [mul_div_cancel₀ _ (pow_ne_zero 2 Real.pi_ne_zero), Real.log_exp]
      have hlog0 : Real.log (π ^ 2 * fctXi1 0) = 0 := by
        unfold fctXi1; rw [Real.exp_zero, mul_div_cancel₀ _ (pow_ne_zero 2 Real.pi_ne_zero), Real.log_one]
      rw [hlog1, hlog0]
      have hex : Complex.I * (c : ℂ) * ((1 * τ - π ^ 2 / 36 * τ ^ 3 + FormalResearch.CohnElkies.edgeR τ : ℝ) : ℂ) =
          Complex.I * ((c * 1 * τ : ℝ) : ℂ) +
            Complex.I * (c : ℂ) * ((0 * τ - π ^ 2 / 36 * τ ^ 3 + FormalResearch.CohnElkies.edgeR τ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hex, Complex.exp_add]; ring
    have hPhi1 : concretePhiTildeK kind K4 ε c τ (1, α) = concretePhiTildeK kind K4 ε c τ (0, α) + 1 * τ := by
      simp only [concretePhiTildeK, concretePhiLambdaK, concretePhiPh]; ring
    have hexp1 : Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (1, α) - π / 4 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((c * 1 * τ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (0, α) - π / 4 : ℝ) : ℂ)) := by
      rw [hPhi1, ← Complex.exp_add]; congr 1; push_cast; ring
    have hne : Complex.exp (Complex.I * ((c * 1 * τ : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hs1 : fctWarpIntegrandK kind K4 ε c 1 α τ =
        Complex.exp (Complex.I * ((c * 1 * τ : ℝ) : ℂ)) *
          (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 0) *
            (stripG ((τ : ℂ) * Complex.I) + (1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I)) *
            fctDcompAtK kind K4 c α ((τ : ℂ) * Complex.I) * ctHGk kind ε ((τ : ℂ) * Complex.I)) := by
      unfold fctWarpIntegrandK fctWarpAK; rw [hrat1]; simp only [Complex.ofReal_one]; ring
    have hs0 : fctWarpIntegrandK kind K4 ε c 0 α τ =
        mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 0) * stripG ((τ : ℂ) * Complex.I) *
          fctDcompAtK kind K4 c α ((τ : ℂ) * Complex.I) * ctHGk kind ε ((τ : ℂ) * Complex.I) := by
      unfold fctWarpIntegrandK fctWarpAK; simp [mul_assoc]
    have hdiff_id : mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 0) *
        FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) *
        fctDcompAtK kind K4 c α ((τ : ℂ) * Complex.I) * ctHGk kind ε ((τ : ℂ) * Complex.I) =
        Complex.exp (-(Complex.I * ((c * 1 * τ : ℝ) : ℂ))) * fctWarpIntegrandK kind K4 ε c 1 α τ -
          fctWarpIntegrandK kind K4 ε c 0 α τ := by
      rw [hs1, hs0, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      ring
    rw [hdiff_id, hdiff1, h0, hexp1]
    have hcancel : Complex.exp (-(Complex.I * ((c * 1 * τ : ℝ) : ℂ))) *
        (Complex.exp (Complex.I * ((c * 1 * τ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (0, α) - π / 4 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (0, α) - π / 4 : ℝ) : ℂ)) := by
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    calc Complex.exp (-(Complex.I * ((c * 1 * τ : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((c * 1 * τ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (0, α) - π / 4 : ℝ) : ℂ)) *
            concreteEdgeAmpK kind K4 c 1 α τ) -
          Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (0, α) - π / 4 : ℝ) : ℂ)) *
            concreteEdgeAmpK kind K4 c 0 α τ
        = Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (0, α) - π / 4 : ℝ) : ℂ)) *
            concreteEdgeAmpK kind K4 c 1 α τ -
          Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (0, α) - π / 4 : ℝ) : ℂ)) *
            concreteEdgeAmpK kind K4 c 0 α τ := by
              rw [← mul_assoc, hcancel]
      _ = Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (0, α) - π / 4 : ℝ) : ℂ)) *
            (concreteEdgeAmpK kind K4 c 1 α τ - concreteEdgeAmpK kind K4 c 0 α τ) := by ring
      _ = _ := by
            rw [concreteEdgeAmpK_eq_base_mul, concreteEdgeAmpK_eq_base_mul]
            simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, zero_div, sub_zero, mul_one]
            ring
  have hexpL : Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (L1, α) - π / 4 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((c * L1 * τ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (0, α) - π / 4 : ℝ) : ℂ)) := by
    rw [hrat_Phi, ← Complex.exp_add]; congr 1; push_cast; ring
  have h_pk_L : mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L1) *
      FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) *
      fctDcompAtK kind K4 c α ((τ : ℂ) * Complex.I) * ctHGk kind ε ((τ : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (L1, α) - π / 4 : ℝ) : ℂ)) *
        concreteEdgeAmpBaseK kind K4 c α τ *
        (-(FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ))) := by
    rw [hrat_K]
    calc Complex.exp (Complex.I * ((c * L1 * τ : ℝ) : ℂ)) * mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 0) *
          FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) *
          fctDcompAtK kind K4 c α ((τ : ℂ) * Complex.I) * ctHGk kind ε ((τ : ℂ) * Complex.I)
        = Complex.exp (Complex.I * ((c * L1 * τ : ℝ) : ℂ)) *
            (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 0) *
              FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) *
              fctDcompAtK kind K4 c α ((τ : ℂ) * Complex.I) * ctHGk kind ε ((τ : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [h_pk_0, hexpL]; ring
  unfold fctWarpIntegrandDerivLK
  rw [h1, h_pk_L, concreteEdgeAmpK_eq_base_mul]
  ring

lemma fctWarpIntegrandDerivAlphaK_eq_edge (kind : StripKernelChoice) {K4 ε c L1 α τ : ℝ} (hkε : kindEps kind ε) (hc : 0 < c) (hτ : 0 < τ) :
    fctWarpIntegrandDerivAlphaK kind K4 ε c L1 α τ =
      Complex.exp (Complex.I * ((c * concretePhiTildeK kind K4 ε c τ (L1, α) - π / 4 : ℝ) : ℂ)) *
        concreteEdgeAmpK kind K4 c L1 α τ *
        (((vAlpha 1 (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ) +
          Complex.I * ((fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ)) := by
  unfold fctWarpIntegrandDerivAlphaK
  rw [fctWarpIntegrandK_eq_edge kind hkε hc hτ]

/-- `(fct:K0A-edge)`: the `.star` instance of `fctWarpIntegrandDerivLK_eq_edge`. -/
lemma fctWarpIntegrandDerivL_eq_edge {K4 ε c L1 α τ : ℝ} (hε : ε = 1 ∨ ε = -1) (hc : 0 < c) (hτ : 0 < τ) :
    fctWarpIntegrandDerivL K4 ε c L1 α τ =
      Complex.exp (Complex.I * ((c * concretePhiTilde K4 ε c τ (L1, α) - π / 4 : ℝ) : ℂ)) *
        concreteEdgeAmpBase K4 c α τ *
        (Complex.I * ((c * τ : ℝ) : ℂ) *
            ((1 : ℂ) - (L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)) -
          FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)) :=
  fctWarpIntegrandDerivLK_eq_edge .star hε hc hτ

/-- `(fct:K0A-edge)`: the `.star` instance of `fctWarpIntegrandDerivAlphaK_eq_edge`. -/
lemma fctWarpIntegrandDerivAlpha_eq_edge {K4 ε c L1 α τ : ℝ} (hε : ε = 1 ∨ ε = -1) (hc : 0 < c) (hτ : 0 < τ) :
    fctWarpIntegrandDerivAlpha K4 ε c L1 α τ =
      Complex.exp (Complex.I * ((c * concretePhiTilde K4 ε c τ (L1, α) - π / 4 : ℝ) : ℂ)) *
        concreteEdgeAmp K4 c L1 α τ *
        (((vAlpha 1 (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ) +
          Complex.I * ((fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ)) :=
  fctWarpIntegrandDerivAlphaK_eq_edge .star hε hc hτ

end FormalResearch.SignUncertainty
