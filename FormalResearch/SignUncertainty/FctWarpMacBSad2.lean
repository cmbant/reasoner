/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacBSad1
public import FormalResearch.SignUncertainty.FctWarpMacBIbp

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the saddle piece (abstract form)

`saddle_piece_abs`: for a phase `Φ` with `Φ' = L - R` on `[s/2, 3s/2]`, `R(s) = L`, `q/τ ≤ R' ≤ 2/τ`, `|R''| ≤ K₂ τ⁻²`, `|R'''| ≤ K₃ τ⁻³`, an amplitude `a`
in the shoulder class (`‖a^{(k)}‖ ≤ A_a edgeW^{-k} τ^{-1/2} (1+τ)^{-2}`, `k ≤ 2`) and a cutoff `ρ` supported in `|τ - s| < θ s/2` with `ρ(s) = 1`:
`‖∫₀^∞ ρ a e^{icΦ}‖ ≤ √(2π/(c R'(s))) ‖a(s)‖ + (error of the stationary-phase core `piece1_loc`)`.
The proof conjugates (`ϕ = -Φ` has `ϕ' = R - R(s)`), checks the amplitude weights of `piece1_loc` on the support, and applies it.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.CtOsc

namespace FormalResearch.SignUncertainty

/-- The three weights of the amplitude class, written with the shoulder weight `τ^{-1/2}(1+τ)^{-2}`. -/
lemma weight_ids {τ : ℝ} (hτ : 0 < τ) :
    τ ^ (1 / 2 : ℝ) / (1 + τ) = (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * (τ * (1 + τ)) ∧
    τ ^ (-1 / 2 : ℝ) / (1 + τ) = (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * (1 + τ) ∧
    τ ^ (-3 / 2 : ℝ) / (1 + τ) = (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * ((1 + τ) / τ) := by
  have h1 : τ ^ (1 / 2 : ℝ) = τ ^ (-(1 / 2 : ℝ)) * τ := by
    rw [← Real.rpow_add_one hτ.ne']; norm_num
  have h2 : τ ^ (-1 / 2 : ℝ) = τ ^ (-(1 / 2 : ℝ)) := by norm_num
  have h3 : τ ^ (-3 / 2 : ℝ) = τ ^ (-(1 / 2 : ℝ)) * τ⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hτ]; norm_num
  have h4 : ((1 + τ) ^ (-2 : ℤ)) = ((1 + τ) ^ 2)⁻¹ := by simp [zpow_neg]
  have hp : 0 < 1 + τ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h4]; field_simp
  · rw [h2, h4]; field_simp
  · rw [h3, h4]; field_simp

/-- Derivatives of a `C²` amplitude on `(0, ∞)`. -/
lemma amp2_derivs {a : ℝ → ℂ} (ha : ContDiffOn ℝ (2 : ℕ) a (Ioi 0)) :
    (∀ τ : ℝ, 0 < τ → HasDerivAt a (iteratedDeriv 1 a τ) τ) ∧
    (∀ τ : ℝ, 0 < τ → HasDerivAt (iteratedDeriv 1 a) (iteratedDeriv 2 a τ) τ) ∧
    ContinuousOn (iteratedDeriv 2 a) (Ioi 0) := by
  have h1 : ContDiffOn ℝ (1 : ℕ) (deriv a) (Ioi 0) := ha.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h0 : ContDiffOn ℝ (0 : ℕ) (deriv (deriv a)) (Ioi 0) := h1.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have e1 : iteratedDeriv 1 a = deriv a := iteratedDeriv_one
  have e2 : iteratedDeriv 2 a = deriv (deriv a) := by rw [iteratedDeriv_succ, e1]
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, ?_⟩
  · rw [e1]
    exact ((ha.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hτ)).hasDerivAt
  · rw [e1, e2]
    exact ((h1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hτ)).hasDerivAt
  · rw [e2]; exact h0.continuousOn

/-- The conjugated cut-off amplitude `B = conj (ρ a)` and its two derivatives (formulas of the product rule). -/
noncomputable def conjAmp (ρ : ℝ → ℝ) (a : ℝ → ℂ) (τ : ℝ) : ℂ := ((ρ τ : ℝ) : ℂ) * (starRingEnd ℂ) (a τ)

noncomputable def conjAmp1 (ρ : ℝ → ℝ) (a : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ((deriv ρ τ : ℝ) : ℂ) * (starRingEnd ℂ) (a τ) + ((ρ τ : ℝ) : ℂ) * (starRingEnd ℂ) (iteratedDeriv 1 a τ)

noncomputable def conjAmp2 (ρ : ℝ → ℝ) (a : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ((deriv (deriv ρ) τ : ℝ) : ℂ) * (starRingEnd ℂ) (a τ) + ((deriv ρ τ : ℝ) : ℂ) * (starRingEnd ℂ) (iteratedDeriv 1 a τ) +
    (((deriv ρ τ : ℝ) : ℂ) * (starRingEnd ℂ) (iteratedDeriv 1 a τ) + ((ρ τ : ℝ) : ℂ) * (starRingEnd ℂ) (iteratedDeriv 2 a τ))

lemma conjAmp_derivs {ρ : ℝ → ℝ} {a : ℝ → ℂ} (hρ : ContDiff ℝ ∞ ρ) (ha : ContDiffOn ℝ (2 : ℕ) a (Ioi 0)) :
    (∀ τ : ℝ, 0 < τ → HasDerivAt (conjAmp ρ a) (conjAmp1 ρ a τ) τ) ∧
    (∀ τ : ℝ, 0 < τ → HasDerivAt (conjAmp1 ρ a) (conjAmp2 ρ a τ) τ) ∧
    ContinuousOn (conjAmp2 ρ a) (Ioi 0) := by
  obtain ⟨hd1, hd2, hc2⟩ := amp2_derivs ha
  have hρ1 : ∀ τ : ℝ, HasDerivAt ρ (deriv ρ τ) τ := fun τ =>
    ((hρ.differentiable (by simp)) τ).hasDerivAt
  have hρ2 : ∀ τ : ℝ, HasDerivAt (deriv ρ) (deriv (deriv ρ) τ) τ := fun τ =>
    (((contDiff_infty_iff_deriv.mp hρ).2.differentiable (by simp)) τ).hasDerivAt
  have hρc : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.mp hρ).2
  have hρcc : ContDiff ℝ ∞ (deriv (deriv ρ)) := (contDiff_infty_iff_deriv.mp hρc).2
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, ?_⟩
  · have h1 := (hρ1 τ).ofReal_comp
    have h2 : HasDerivAt (fun x => (starRingEnd ℂ) (a x)) ((starRingEnd ℂ) (iteratedDeriv 1 a τ)) τ := by
      simpa using (hd1 τ hτ).star
    exact (h1.mul h2).congr_deriv (by simp [conjAmp1])
  · have h1 := (hρ1 τ).ofReal_comp
    have h2 : HasDerivAt (fun x => (starRingEnd ℂ) (a x)) ((starRingEnd ℂ) (iteratedDeriv 1 a τ)) τ := by
      simpa using (hd1 τ hτ).star
    have h3 : HasDerivAt (fun x => (starRingEnd ℂ) (iteratedDeriv 1 a x))
        ((starRingEnd ℂ) (iteratedDeriv 2 a τ)) τ := by
      simpa using (hd2 τ hτ).star
    have hA := ((hρ2 τ).ofReal_comp.mul h2).add (h1.mul h3)
    exact hA.congr_deriv (by simp [conjAmp2])
  · intro τ hτ
    have hτ' : 0 < τ := hτ
    have c1 : ContinuousAt (fun x => (starRingEnd ℂ) (a x)) τ :=
      Complex.continuous_conj.continuousAt.comp (hd1 τ hτ').continuousAt
    have c2 : ContinuousAt (fun x => (starRingEnd ℂ) (iteratedDeriv 1 a x)) τ :=
      Complex.continuous_conj.continuousAt.comp (hd2 τ hτ').continuousAt
    have c3 : ContinuousAt (fun x => (starRingEnd ℂ) (iteratedDeriv 2 a x)) τ :=
      Complex.continuous_conj.continuousAt.comp (hc2.continuousAt (isOpen_Ioi.mem_nhds hτ))
    have cρ : ContinuousAt (fun x => ((ρ x : ℝ) : ℂ)) τ := (Complex.continuous_ofReal.comp hρ.continuous).continuousAt
    have cρ1 : ContinuousAt (fun x => ((deriv ρ x : ℝ) : ℂ)) τ :=
      (Complex.continuous_ofReal.comp hρc.continuous).continuousAt
    have cρ2 : ContinuousAt (fun x => ((deriv (deriv ρ) x : ℝ) : ℂ)) τ :=
      (Complex.continuous_ofReal.comp hρcc.continuous).continuousAt
    exact (((cρ2.mul c1).add (cρ1.mul c2)).add ((cρ1.mul c2).add (cρ.mul c3))).continuousWithinAt

/-- The amplitude weights of `piece1_loc` for `B = conj (ρ a)`, requiring the symbol bound only on `s / 2 ≤ τ`. -/
lemma conjAmp_weights_loc {τa : ℝ} (hτa : 0 < τa) (hτa8 : τa ≤ 1 / 8) {θ s Aa Kρ1 Kρ2 KB : ℝ} {ρ : ℝ → ℝ} {a : ℝ → ℂ}
    (hθ1 : θ < 1) (hs : τa ≤ s) (hAa : 0 ≤ Aa) (hK1 : 0 ≤ Kρ1) (hK2 : 0 ≤ Kρ2)
    (hKB : Aa * (8 + 5 * Kρ1 + Kρ2) * (1 / τa) ^ 2 ≤ KB)
    (hρ01 : ∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) (hθ0 : 0 < θ)
    (hρ0 : ∀ τ, θ * s / 2 ≤ |τ - s| → ρ τ = 0)
    (hρ1 : ∀ τ, |deriv ρ τ| ≤ Kρ1 / s) (hρ2 : ∀ τ, |deriv (deriv ρ) τ| ≤ Kρ2 / s ^ 2)
    (ha_bd : ∀ k ≤ 2, ∀ τ : ℝ, s / 2 ≤ τ →
      ‖iteratedDeriv k a τ‖ ≤ Aa * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) :
    ∀ τ : ℝ, 0 < τ → ‖conjAmp ρ a τ‖ ≤ KB * τ ^ (1 / 2 : ℝ) / (1 + τ) ∧
      ‖conjAmp1 ρ a τ‖ ≤ KB * τ ^ (-1 / 2 : ℝ) / (1 + τ) ∧ ‖conjAmp2 ρ a τ‖ ≤ KB * τ ^ (-3 / 2 : ℝ) / (1 + τ) := by
  intro τ hτ
  have hs0 : 0 < s := lt_of_lt_of_le hτa hs
  obtain ⟨w0, w1, w2⟩ := weight_ids hτ
  have hp : 0 < 1 + τ := by linarith
  have hE : 0 < τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by positivity
  set E := τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) with hEd
  have hKB0 : 0 ≤ KB := by
    have : 0 ≤ Aa * (8 + 5 * Kρ1 + Kρ2) * (1 / τa) ^ 2 := by positivity
    linarith only [this, hKB]
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, w0, w1, w2]
  have hnn0 : 0 ≤ KB * (E * (τ * (1 + τ))) := by positivity
  have hnn1 : 0 ≤ KB * (E * (1 + τ)) := by positivity
  have hnn2 : 0 ≤ KB * (E * ((1 + τ) / τ)) := by positivity
  by_cases hS : θ * s / 2 < |τ - s|
  · -- outside the support
    have hU : IsOpen {x : ℝ | θ * s / 2 < |x - s|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hρev : ρ =ᶠ[𝓝 τ] fun _ => (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hS] with x hx
      exact hρ0 x hx.le
    have hρτ : ρ τ = 0 := hρ0 τ hS.le
    have hd1 : deriv ρ τ = 0 := by rw [hρev.deriv_eq]; simp
    have hd2 : deriv (deriv ρ) τ = 0 := by
      have : deriv ρ =ᶠ[𝓝 τ] fun _ => (0 : ℝ) := by
        have := hρev.deriv
        simpa using this
      rw [this.deriv_eq]; simp
    have e0 : conjAmp ρ a τ = 0 := by simp [conjAmp, hρτ]
    have e1 : conjAmp1 ρ a τ = 0 := by simp [conjAmp1, hρτ, hd1]
    have e2 : conjAmp2 ρ a τ = 0 := by simp [conjAmp2, hρτ, hd1, hd2]
    rw [e0, e1, e2, norm_zero]
    exact ⟨hnn0, hnn1, hnn2⟩
  · push Not at hS
    have hlo : s * (1 - θ / 2) ≤ τ := by
      have := (abs_le.mp hS).1; nlinarith only [this, hs0, hθ0]
    have hs2 : s / 2 ≤ τ := by nlinarith only [hlo, hs0, hθ1]
    have hτlow : τa / 2 ≤ τ := by nlinarith only [hlo, hs, hθ1, hs0, hθ0, hτa]
    have hew : τa / 2 ≤ edgeW τ :=
      edgeW_ge_r (by linarith only [hτa8, hτa]) (by rw [abs_of_pos hτ]; exact hτlow)
    have hew0 : 0 < edgeW τ := lt_of_lt_of_le (by positivity) hew
    set u : ℝ := 1 / τa with hu
    have hu8 : 8 ≤ u := by rw [hu, le_div_iff₀ hτa]; linarith only [hτa8]
    have huτ : u * τa = 1 := by rw [hu]; field_simp
    have hu0 : 0 < u := by linarith only [hu8]
    -- the bounds on the derivatives of `a`
    have a0 : ‖a τ‖ ≤ Aa * E := by
      have := ha_bd 0 (by norm_num) τ hs2
      simpa [hEd, mul_assoc] using this
    have hinv1 : (edgeW τ) ^ (-(1 : ℕ) : ℤ) ≤ 2 * u := by
      simp only [Nat.cast_one, zpow_neg, zpow_one]
      rw [inv_le_comm₀ hew0 (by positivity)]
      calc (2 * u)⁻¹ = τa / 2 := by field_simp; nlinarith only [huτ]
        _ ≤ edgeW τ := hew
    have hinv2 : (edgeW τ) ^ (-(2 : ℕ) : ℤ) ≤ 4 * u ^ 2 := by
      simp only [zpow_neg, Nat.cast_ofNat]
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      calc (4 * u ^ 2)⁻¹ = (τa / 2) ^ 2 := by field_simp; nlinarith only [huτ]
        _ ≤ edgeW τ ^ 2 := by
            have : 0 ≤ τa / 2 := by positivity
            have := pow_le_pow_left₀ this hew 2
            simpa using this
    have a1 : ‖iteratedDeriv 1 a τ‖ ≤ Aa * (2 * u) * E := by
      have h := ha_bd 1 (by norm_num) τ hs2
      refine h.trans ?_
      have : Aa * edgeW τ ^ (-((1 : ℕ) : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) =
          Aa * edgeW τ ^ (-((1 : ℕ) : ℤ)) * E := by rw [hEd]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa using hinv1) hAa) hE.le
    have a2 : ‖iteratedDeriv 2 a τ‖ ≤ Aa * (4 * u ^ 2) * E := by
      have h := ha_bd 2 (by norm_num) τ hs2
      refine h.trans ?_
      have : Aa * edgeW τ ^ (-((2 : ℕ) : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) =
          Aa * edgeW τ ^ (-((2 : ℕ) : ℤ)) * E := by rw [hEd]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa using hinv2) hAa) hE.le
    have r0 := hρ01 τ
    have r1 : |deriv ρ τ| ≤ Kρ1 * u := by
      refine (hρ1 τ).trans ?_
      rw [div_eq_mul_inv]
      have : s⁻¹ ≤ u := by
        rw [hu, one_div]; exact inv_anti₀ hτa hs
      exact mul_le_mul_of_nonneg_left this hK1
    have r2 : |deriv (deriv ρ) τ| ≤ Kρ2 * u ^ 2 := by
      refine (hρ2 τ).trans ?_
      rw [div_eq_mul_inv, ← inv_pow]
      have : s⁻¹ ≤ u := by
        rw [hu, one_div]; exact inv_anti₀ hτa hs
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hs0.le) this 2) hK2
    -- norms of the pieces
    have n0 : ‖conjAmp ρ a τ‖ ≤ Aa * E := by
      simp only [conjAmp, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, abs_of_nonneg r0.1]
      calc ρ τ * ‖a τ‖ ≤ 1 * (Aa * E) := mul_le_mul r0.2 a0 (norm_nonneg _) zero_le_one
        _ = Aa * E := one_mul _
    have n1 : ‖conjAmp1 ρ a τ‖ ≤ Aa * ((Kρ1 + 2) * u) * E := by
      have t1 : ‖((deriv ρ τ : ℝ) : ℂ) * (starRingEnd ℂ) (a τ)‖ ≤ (Kρ1 * u) * (Aa * E) := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
        exact mul_le_mul r1 a0 (norm_nonneg _) (by positivity)
      have t2 : ‖((ρ τ : ℝ) : ℂ) * (starRingEnd ℂ) (iteratedDeriv 1 a τ)‖ ≤ 1 * (Aa * (2 * u) * E) := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, abs_of_nonneg r0.1]
        exact mul_le_mul r0.2 a1 (norm_nonneg _) zero_le_one
      have := (norm_add_le _ _).trans (add_le_add t1 t2)
      unfold conjAmp1
      nlinarith only [this]
    have n2 : ‖conjAmp2 ρ a τ‖ ≤ Aa * ((Kρ2 + 4 * Kρ1 + 4) * u ^ 2) * E := by
      have ta : ‖((deriv (deriv ρ) τ : ℝ) : ℂ) * (starRingEnd ℂ) (a τ)‖ ≤ (Kρ2 * u ^ 2) * (Aa * E) := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
        exact mul_le_mul r2 a0 (norm_nonneg _) (by positivity)
      have tb : ‖((deriv ρ τ : ℝ) : ℂ) * (starRingEnd ℂ) (iteratedDeriv 1 a τ)‖ ≤ (Kρ1 * u) * (Aa * (2 * u) * E) := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
        exact mul_le_mul r1 a1 (norm_nonneg _) (by positivity)
      have td : ‖((ρ τ : ℝ) : ℂ) * (starRingEnd ℂ) (iteratedDeriv 2 a τ)‖ ≤ 1 * (Aa * (4 * u ^ 2) * E) := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, abs_of_nonneg r0.1]
        exact mul_le_mul r0.2 a2 (norm_nonneg _) zero_le_one
      have h1 : ‖conjAmp2 ρ a τ‖ ≤ ‖((deriv (deriv ρ) τ : ℝ) : ℂ) * (starRingEnd ℂ) (a τ)‖ +
          ‖((deriv ρ τ : ℝ) : ℂ) * (starRingEnd ℂ) (iteratedDeriv 1 a τ)‖ +
          (‖((deriv ρ τ : ℝ) : ℂ) * (starRingEnd ℂ) (iteratedDeriv 1 a τ)‖ +
            ‖((ρ τ : ℝ) : ℂ) * (starRingEnd ℂ) (iteratedDeriv 2 a τ)‖) := by
        unfold conjAmp2
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      nlinarith only [h1, ta, tb, td]
    -- comparison with `KB`
    have hKB1 : Aa * (8 + 5 * Kρ1 + Kρ2) * u ^ 2 ≤ KB := by simpa [hu] using hKB
    have hu1 : 1 ≤ u := by linarith only [hu8]
    have hu2 : u ≤ u ^ 2 := by nlinarith only [hu1]
    have hAu : 0 ≤ Aa * u ^ 2 := by positivity
    have c0 : Aa ≤ KB * (τ * (1 + τ)) := by
      have h2 : τa / 2 ≤ τ * (1 + τ) := by nlinarith only [hτlow, hτ]
      have h3 : Aa * 8 * u ^ 2 ≤ KB := by
        have : Aa * 8 * u ^ 2 ≤ Aa * (8 + 5 * Kρ1 + Kρ2) * u ^ 2 := by
          have : 0 ≤ Aa * u ^ 2 := hAu
          nlinarith only [this, hK1, hK2]
        linarith only [this, hKB1]
      calc Aa ≤ Aa * 8 * u ^ 2 * (τa / 2) := by
            have : Aa * 8 * u ^ 2 * (τa / 2) = 4 * Aa * u * (u * τa) := by ring
            rw [this, huτ]; nlinarith only [hAa, hu8]
        _ ≤ KB * (τ * (1 + τ)) := mul_le_mul h3 h2 (by positivity) hKB0
    have c1 : Aa * ((Kρ1 + 2) * u) ≤ KB := by
      have : Aa * ((Kρ1 + 2) * u) ≤ Aa * (8 + 5 * Kρ1 + Kρ2) * u ^ 2 := by
        have h4 : (Kρ1 + 2) * u ≤ (8 + 5 * Kρ1 + Kρ2) * u ^ 2 := by
          nlinarith only [hu1, hu2, hK1, hK2, mul_nonneg hK1 (sub_nonneg.2 hu2), mul_nonneg hK2 (sq_nonneg u),
            mul_nonneg hK1 (sq_nonneg u)]
        calc Aa * ((Kρ1 + 2) * u) ≤ Aa * ((8 + 5 * Kρ1 + Kρ2) * u ^ 2) := mul_le_mul_of_nonneg_left h4 hAa
          _ = _ := by ring
      linarith only [this, hKB1]
    have c2 : Aa * ((Kρ2 + 4 * Kρ1 + 4) * u ^ 2) ≤ KB := by
      have : Aa * ((Kρ2 + 4 * Kρ1 + 4) * u ^ 2) ≤ Aa * (8 + 5 * Kρ1 + Kρ2) * u ^ 2 := by
        have : (Kρ2 + 4 * Kρ1 + 4) ≤ (8 + 5 * Kρ1 + Kρ2) := by linarith only [hK1]
        calc Aa * ((Kρ2 + 4 * Kρ1 + 4) * u ^ 2) = Aa * u ^ 2 * (Kρ2 + 4 * Kρ1 + 4) := by ring
          _ ≤ Aa * u ^ 2 * (8 + 5 * Kρ1 + Kρ2) := mul_le_mul_of_nonneg_left this hAu
          _ = _ := by ring
      linarith only [this, hKB1]
    refine ⟨?_, ?_, ?_⟩
    · calc ‖conjAmp ρ a τ‖ ≤ Aa * E := n0
        _ ≤ KB * (τ * (1 + τ)) * E := mul_le_mul_of_nonneg_right c0 hE.le
        _ = KB * (E * (τ * (1 + τ))) := by ring
    · calc ‖conjAmp1 ρ a τ‖ ≤ Aa * ((Kρ1 + 2) * u) * E := n1
        _ ≤ KB * E := mul_le_mul_of_nonneg_right c1 hE.le
        _ ≤ KB * E * (1 + τ) := le_mul_of_one_le_right (by positivity) (by linarith only [hτ])
        _ = KB * (E * (1 + τ)) := by ring
    · have h1τ : 1 ≤ (1 + τ) / τ := by rw [le_div_iff₀ hτ]; linarith only
      calc ‖conjAmp2 ρ a τ‖ ≤ Aa * ((Kρ2 + 4 * Kρ1 + 4) * u ^ 2) * E := n2
        _ ≤ KB * E := mul_le_mul_of_nonneg_right c2 hE.le
        _ ≤ KB * E * ((1 + τ) / τ) := le_mul_of_one_le_right (by positivity) h1τ
        _ = KB * (E * ((1 + τ) / τ)) := by ring

/-- The amplitude weights of `piece1_loc` for `B = conj (ρ a)`. -/
lemma conjAmp_weights {τa : ℝ} (hτa : 0 < τa) (hτa8 : τa ≤ 1 / 8) {θ s Aa Kρ1 Kρ2 KB : ℝ} {ρ : ℝ → ℝ} {a : ℝ → ℂ}
    (hθ1 : θ < 1) (hs : τa ≤ s) (hAa : 0 ≤ Aa) (hK1 : 0 ≤ Kρ1) (hK2 : 0 ≤ Kρ2)
    (hKB : Aa * (8 + 5 * Kρ1 + Kρ2) * (1 / τa) ^ 2 ≤ KB)
    (hρ01 : ∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) (hθ0 : 0 < θ)
    (hρ0 : ∀ τ, θ * s / 2 ≤ |τ - s| → ρ τ = 0)
    (hρ1 : ∀ τ, |deriv ρ τ| ≤ Kρ1 / s) (hρ2 : ∀ τ, |deriv (deriv ρ) τ| ≤ Kρ2 / s ^ 2)
    (ha_bd : ∀ k ≤ 2, ∀ τ : ℝ, 0 < τ →
      ‖iteratedDeriv k a τ‖ ≤ Aa * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) :
    ∀ τ : ℝ, 0 < τ → ‖conjAmp ρ a τ‖ ≤ KB * τ ^ (1 / 2 : ℝ) / (1 + τ) ∧
      ‖conjAmp1 ρ a τ‖ ≤ KB * τ ^ (-1 / 2 : ℝ) / (1 + τ) ∧ ‖conjAmp2 ρ a τ‖ ≤ KB * τ ^ (-3 / 2 : ℝ) / (1 + τ) :=
  conjAmp_weights_loc hτa hτa8 hθ1 hs hAa hK1 hK2 hKB hρ01 hθ0 hρ0 hρ1 hρ2 fun k hk τ hτ =>
    ha_bd k hk τ (lt_of_lt_of_le (by linarith only [hτa, hs]) hτ)

/-- The window data of `R` give `LocM`. -/
lemma locM_of_window {τa : ℝ} (hτa : 0 < τa) {q K2 K3 s : ℝ} {R R1 R2 R3 : ℝ → ℝ} (hq : 0 < q) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3)
    (hs : τa ≤ s)
    (d0 : ∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 → HasDerivAt R (R1 τ) τ)
    (d1 : ∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 → HasDerivAt R1 (R2 τ) τ)
    (d2 : ∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 → HasDerivAt R2 (R3 τ) τ)
    (c3 : ContinuousOn R3 (Icc (s / 2) (3 * s / 2)))
    (hb : ∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 →
      q / τ ≤ R1 τ ∧ R1 τ ≤ 2 / τ ∧ |R2 τ| ≤ K2 / τ ^ 2 ∧ |R3 τ| ≤ K3 / τ ^ 3) :
    LocM q (max (2 * (1 + 4 / τa ^ 2)) (max (K2 * (1 + 2 / τa) ^ 2) (K3 * (1 + 2 / τa) ^ 3))) s R R1 R2 R3 := by
  set C0 := max (2 * (1 + 4 / τa ^ 2)) (max (K2 * (1 + 2 / τa) ^ 2) (K3 * (1 + 2 / τa) ^ 3)) with hC0
  have hs0 : 0 < s := lt_of_lt_of_le hτa hs
  have h1 : 2 * (1 + 4 / τa ^ 2) ≤ C0 := le_max_left _ _
  have h2 : K2 * (1 + 2 / τa) ^ 2 ≤ C0 := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : K3 * (1 + 2 / τa) ^ 3 ≤ C0 := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hq, d0, d1, d2, c3, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  all_goals
    have hτlo : τa / 2 ≤ τ := by linarith only [hτ.1, hs]
    have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτlo
    obtain ⟨b0, b1, b2, b3⟩ := hb τ hτ.1 hτ.2
    have hinv : 1 / τ ≤ 2 / τa := by
      rw [div_le_div_iff₀ hτ0 hτa]; linarith only [hτlo]
  · -- lo
    have : τ / (1 + τ ^ 2) ≤ 1 / τ := by
      rw [div_le_div_iff₀ (by positivity) hτ0]; nlinarith only [hτ0]
    calc q * (τ / (1 + τ ^ 2)) ≤ q * (1 / τ) := mul_le_mul_of_nonneg_left this hq.le
      _ = q / τ := by ring
      _ ≤ R1 τ := b0
  · -- hi
    refine b1.trans ?_
    have e : 2 / τ = 2 * (1 + 1 / τ ^ 2) * (τ / (1 + τ ^ 2)) := by field_simp; ring
    have h4 : 1 / τ ^ 2 ≤ 4 / τa ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hinv 2
      calc 1 / τ ^ 2 = (1 / τ) ^ 2 := by ring
        _ ≤ (2 / τa) ^ 2 := this
        _ = 4 / τa ^ 2 := by ring
    rw [e]
    have hx : 0 ≤ τ / (1 + τ ^ 2) := by positivity
    calc 2 * (1 + 1 / τ ^ 2) * (τ / (1 + τ ^ 2)) ≤ (2 * (1 + 4 / τa ^ 2)) * (τ / (1 + τ ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith only [h4]) hx
      _ ≤ C0 * (τ / (1 + τ ^ 2)) := mul_le_mul_of_nonneg_right h1 hx
  · -- b2
    refine b2.trans ?_
    have e : K2 / τ ^ 2 = K2 * (1 + 1 / τ) ^ 2 / (1 + τ) ^ 2 := by field_simp; ring
    rw [e]
    have : (1 + 1 / τ) ^ 2 ≤ (1 + 2 / τa) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hinv]) 2
    rw [div_le_div_iff_of_pos_right (by positivity)]
    calc K2 * (1 + 1 / τ) ^ 2 ≤ K2 * (1 + 2 / τa) ^ 2 := mul_le_mul_of_nonneg_left this hK2
      _ ≤ C0 := h2
  · -- b3
    refine b3.trans ?_
    have e : K3 / τ ^ 3 = K3 * (1 + 1 / τ) ^ 3 / (1 + τ) ^ 3 := by field_simp; ring
    rw [e]
    have : (1 + 1 / τ) ^ 3 ≤ (1 + 2 / τa) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hinv]) 3
    rw [div_le_div_iff_of_pos_right (by positivity)]
    calc K3 * (1 + 1 / τ) ^ 3 ≤ K3 * (1 + 2 / τa) ^ 3 := mul_le_mul_of_nonneg_left this hK3
      _ ≤ C0 := h3

/-- **The saddle piece (abstract form, local amplitude bound on `s / 2 ≤ τ`).** -/
theorem saddle_piece_abs_loc {τa : ℝ} (hτa : 0 < τa) (hτa8 : τa ≤ 1 / 8) {q K2 K3 : ℝ} (hq : 0 < q) (hK2 : 0 ≤ K2)
    (hK3 : 0 ≤ K3) :
    ∃ θ K : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ K ∧
      ∀ {R R1 R2 R3 Φ ρ : ℝ → ℝ} {a : ℝ → ℂ} {s c L Aa Kρ1 Kρ2 : ℝ},
        τa ≤ s → 0 < c → 0 ≤ Aa → 0 ≤ Kρ1 → 0 ≤ Kρ2 →
        1 ≤ c * (s ^ 2 * R1 s / 4) →
        (∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 → HasDerivAt R (R1 τ) τ) →
        (∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 → HasDerivAt R1 (R2 τ) τ) →
        (∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 → HasDerivAt R2 (R3 τ) τ) →
        ContinuousOn R3 (Icc (s / 2) (3 * s / 2)) →
        (∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 →
          q / τ ≤ R1 τ ∧ R1 τ ≤ 2 / τ ∧ |R2 τ| ≤ K2 / τ ^ 2 ∧ |R3 τ| ≤ K3 / τ ^ 3) →
        (∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 → HasDerivAt Φ (L - R τ) τ) → R s = L →
        ContDiffOn ℝ (2 : ℕ) a (Ioi 0) →
        (∀ k ≤ 2, ∀ τ : ℝ, s / 2 ≤ τ →
          ‖iteratedDeriv k a τ‖ ≤ Aa * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) →
        ContDiff ℝ ∞ ρ → (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) → ρ s = 1 → (∀ τ, θ * s / 2 ≤ |τ - s| → ρ τ = 0) →
        (∀ τ, |deriv ρ τ| ≤ Kρ1 / s) → (∀ τ, |deriv (deriv ρ) τ| ≤ Kρ2 / s ^ 2) →
        ‖∫ τ in Ioi (0 : ℝ), ((ρ τ : ℝ) : ℂ) * a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ))‖ ≤
          Real.sqrt (2 * π / (c * R1 s)) * ‖a s‖ +
            s / 2 * Nn s * K * (4 * (Aa * (8 + 5 * Kρ1 + Kρ2) * (1 / τa) ^ 2)) /
              ((c * (s ^ 2 * R1 s / 4)) * Real.sqrt (c * (s ^ 2 * R1 s / 4))) := by
  set C0 := max (2 * (1 + 4 / τa ^ 2)) (max (K2 * (1 + 2 / τa) ^ 2) (K3 * (1 + 2 / τa) ^ 3)) with hC0
  have hC0pos : 0 < C0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨θ, K, hθ0, hθ1, hK0, H⟩ := piece1_loc q C0 hq hC0pos
  refine ⟨θ, K, hθ0, hθ1, hK0, ?_⟩
  intro R R1 R2 R3 Φ ρ a s c L Aa Kρ1 Kρ2 hs hc hAa hK1 hK2' hlam d0 d1 d2 c3 hb hΦ hRs ha_cd ha_bd hρcd hρ01 hρs
    hρ0 hρ1 hρ2
  have hs0 : 0 < s := lt_of_lt_of_le hτa hs
  have hM := locM_of_window hτa hq hK2 hK3 hs d0 d1 d2 c3 hb
  set KB : ℝ := Aa * (8 + 5 * Kρ1 + Kρ2) * (1 / τa) ^ 2 with hKBd
  have hKB0 : 0 ≤ KB := by positivity
  obtain ⟨hB, hB1, hB2c⟩ := conjAmp_derivs hρcd ha_cd
  have hw := conjAmp_weights_loc hτa hτa8 hθ1 hs hAa hK1 hK2' (le_of_eq hKBd.symm) hρ01 hθ0 hρ0 hρ1 hρ2 ha_bd
  have hsupp : ∀ t : ℝ, θ ≤ |t| → conjAmp ρ a (tt s t) = 0 := by
    intro t ht
    have : ρ (tt s t) = 0 := by
      apply hρ0
      have : tt s t - s = s * t / 2 := by unfold tt; ring
      rw [this, abs_div, abs_mul, abs_of_pos hs0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [ht, hs0]
    simp [conjAmp, this]
  have hB0 : ∀ τ : ℝ, τ ≤ 0 ∨ 2 * s ≤ τ → conjAmp ρ a τ = 0 := by
    intro τ hτ
    have : ρ τ = 0 := by
      apply hρ0
      rcases hτ with h | h
      · rw [abs_of_neg (by linarith only [h, hs0])]; nlinarith only [h, hs0, hθ1]
      · rw [abs_of_nonneg (by linarith only [h, hs0])]; nlinarith only [h, hs0, hθ1]
    simp [conjAmp, this]
  have hϕ : ∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 → HasDerivAt (fun τ => -Φ τ) (R τ - R s) τ := by
    intro τ h1 h2
    have := (hΦ τ h1 h2).neg
    rw [hRs]
    convert this using 1; ring
  have key := H hM hs0 hc (by positivity : (0 : ℝ) < 2 * s) hKB0 hlam hϕ hB hB1 hB2c
    (fun τ hτ => (hw τ hτ).1) (fun τ hτ => (hw τ hτ).2.1) (fun τ hτ => (hw τ hτ).2.2) hsupp hB0
  -- the integral
  set f : ℝ → ℂ := fun τ => ((ρ τ : ℝ) : ℂ) * a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) with hf
  set g : ℝ → ℂ := fun τ => conjAmp ρ a τ * Complex.exp (Complex.I * (c : ℂ) * (((fun τ => -Φ τ) τ : ℝ) : ℂ)) with hg
  have hconj : ∀ τ, (starRingEnd ℂ) (f τ) = g τ := by
    intro τ
    simp only [hf, hg, conjAmp, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp
    ring
  have hg0 : ∀ τ, τ ∈ (Ioi (0 : ℝ))ᶜ → g τ = 0 := by
    intro τ hτ
    have : τ ≤ 0 := not_lt.mp hτ
    simp [hg, hB0 τ (Or.inl this)]
  have hg1 : ∀ τ : ℝ, τ ∈ (Ioc (0 : ℝ) (2 * s))ᶜ → g τ = 0 := by
    intro τ hτ
    have : τ ≤ 0 ∨ 2 * s ≤ τ := by
      by_contra hcon
      push Not at hcon
      exact hτ ⟨hcon.1, hcon.2.le⟩
    simp [hg, hB0 τ this]
  have hJ : ∫ τ in (0 : ℝ)..(2 * s), g τ = ∫ τ in Ioi (0 : ℝ), g τ := by
    rw [intervalIntegral.integral_of_le (by linarith only [hs0]),
      setIntegral_eq_integral_of_forall_compl_eq_zero hg1, setIntegral_eq_integral_of_forall_compl_eq_zero hg0]
  have hI0 : (starRingEnd ℂ) (∫ τ in Ioi (0 : ℝ), f τ) = ∫ τ in Ioi (0 : ℝ), g τ := by
    rw [← integral_conj]; exact integral_congr_ae (Eventually.of_forall fun τ => hconj τ)
  have hnorm : ‖∫ τ in Ioi (0 : ℝ), f τ‖ = ‖∫ τ in (0 : ℝ)..(2 * s), g τ‖ := by
    rw [hJ, ← hI0, Complex.norm_conj]
  have hmain : ‖Complex.exp ((π : ℂ) / 4 * Complex.I) * ((Real.sqrt (2 * π / (c * R1 s)) : ℝ) : ℂ) * conjAmp ρ a s *
      Complex.exp (Complex.I * (c : ℂ) * (((fun τ => -Φ τ) s : ℝ) : ℂ))‖ = Real.sqrt (2 * π / (c * R1 s)) * ‖a s‖ := by
    have e1 : ‖Complex.exp ((π : ℂ) / 4 * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have e2 : ‖Complex.exp (Complex.I * (c : ℂ) * (((fun τ => -Φ τ) s : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have e3 : ‖conjAmp ρ a s‖ = ‖a s‖ := by simp [conjAmp, hρs]
    rw [norm_mul, norm_mul, norm_mul, e1, e2, e3, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  rw [hnorm]
  have := norm_le_norm_add_norm_sub' (∫ τ in (0 : ℝ)..(2 * s), g τ)
    (Complex.exp ((π : ℂ) / 4 * Complex.I) * ((Real.sqrt (2 * π / (c * R1 s)) : ℝ) : ℂ) * conjAmp ρ a s *
      Complex.exp (Complex.I * (c : ℂ) * (((fun τ => -Φ τ) s : ℝ) : ℂ)))
  calc _ ≤ _ := this
    _ = Real.sqrt (2 * π / (c * R1 s)) * ‖a s‖ + ‖(∫ τ in (0 : ℝ)..(2 * s), g τ) -
        Complex.exp ((π : ℂ) / 4 * Complex.I) * ((Real.sqrt (2 * π / (c * R1 s)) : ℝ) : ℂ) * conjAmp ρ a s *
          Complex.exp (Complex.I * (c : ℂ) * (((fun τ => -Φ τ) s : ℝ) : ℂ))‖ := by rw [hmain]
    _ ≤ _ := add_le_add le_rfl key

/-- **The saddle piece (abstract form).** -/
theorem saddle_piece_abs {τa : ℝ} (hτa : 0 < τa) (hτa8 : τa ≤ 1 / 8) {q K2 K3 : ℝ} (hq : 0 < q) (hK2 : 0 ≤ K2)
    (hK3 : 0 ≤ K3) :
    ∃ θ K : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ K ∧
      ∀ {R R1 R2 R3 Φ ρ : ℝ → ℝ} {a : ℝ → ℂ} {s c L Aa Kρ1 Kρ2 : ℝ},
        τa ≤ s → 0 < c → 0 ≤ Aa → 0 ≤ Kρ1 → 0 ≤ Kρ2 →
        1 ≤ c * (s ^ 2 * R1 s / 4) →
        (∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 → HasDerivAt R (R1 τ) τ) →
        (∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 → HasDerivAt R1 (R2 τ) τ) →
        (∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 → HasDerivAt R2 (R3 τ) τ) →
        ContinuousOn R3 (Icc (s / 2) (3 * s / 2)) →
        (∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 →
          q / τ ≤ R1 τ ∧ R1 τ ≤ 2 / τ ∧ |R2 τ| ≤ K2 / τ ^ 2 ∧ |R3 τ| ≤ K3 / τ ^ 3) →
        (∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 → HasDerivAt Φ (L - R τ) τ) → R s = L →
        ContDiffOn ℝ (2 : ℕ) a (Ioi 0) →
        (∀ k ≤ 2, ∀ τ : ℝ, 0 < τ →
          ‖iteratedDeriv k a τ‖ ≤ Aa * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) →
        ContDiff ℝ ∞ ρ → (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) → ρ s = 1 → (∀ τ, θ * s / 2 ≤ |τ - s| → ρ τ = 0) →
        (∀ τ, |deriv ρ τ| ≤ Kρ1 / s) → (∀ τ, |deriv (deriv ρ) τ| ≤ Kρ2 / s ^ 2) →
        ‖∫ τ in Ioi (0 : ℝ), ((ρ τ : ℝ) : ℂ) * a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ))‖ ≤
          Real.sqrt (2 * π / (c * R1 s)) * ‖a s‖ +
            s / 2 * Nn s * K * (4 * (Aa * (8 + 5 * Kρ1 + Kρ2) * (1 / τa) ^ 2)) /
              ((c * (s ^ 2 * R1 s / 4)) * Real.sqrt (c * (s ^ 2 * R1 s / 4))) := by
  obtain ⟨θ, K, hθ0, hθ1, hK0, H⟩ := saddle_piece_abs_loc hτa hτa8 hq hK2 hK3
  refine ⟨θ, K, hθ0, hθ1, hK0, fun hs hc hAa hK1 hK2' hlam d0 d1 d2 c3 hb hΦ hRs ha_cd ha_bd hρcd hρ01 hρs hρ0 hρ1 hρ2 =>
    H hs hc hAa hK1 hK2' hlam d0 d1 d2 c3 hb hΦ hRs ha_cd
      (fun k hk τ hτ => ha_bd k hk τ (lt_of_lt_of_le (by linarith only [hτa, hs]) hτ)) hρcd hρ01 hρs hρ0 hρ1 hρ2⟩

/-- info: 'FormalResearch.SignUncertainty.saddle_piece_abs_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_piece_abs_loc

/-- info: 'FormalResearch.SignUncertainty.saddle_piece_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_piece_abs

end FormalResearch.SignUncertainty
