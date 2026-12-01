/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCauchyEdgeDeriv
public import FormalResearch.SignUncertainty.FctSplittingCauchyK

/-!
# Uniform Cauchy-integral trace bounds for the kernel `kind` (`fct:splitting` (2), `(fct:Eminus-edge)`)

Kind-generic form (`[KernelBandFacts kind]`) of `fctCauchy_line_deriv_bounds`; the star lemma is unchanged.  Class: proved.
-/
@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **Uniform `C⁰`, `C¹`, `C²` Cauchy-integral bounds along `Re ζ = σ_ζ`** (`3/8 ≤ σ ≤ 7/16`, `|σ_ζ - σ| ≥ 3/8`, `-1/4 ≤ σ_ζ ≤ 2`).
Proves `|C_σ(σ_ζ + iη)| ≤ K₀ B (1 + |η|)`, `|C_σ'(σ_ζ + iη)| ≤ K₁ B`, `|C_σ''(σ_ζ + iη)| ≤ K₂ B`
with absolute constants independent of `c, η, B`. -/
theorem fctCauchy_line_deriv_boundsK (kind : StripKernelChoice) [KernelBandFacts kind] {σ σζ : ℝ} (hσ : 3 / 8 ≤ σ) (hσ' : σ ≤ 7 / 16)
    (hσζ0 : -1 / 4 ≤ σζ) (hσζ2 : |σζ| ≤ 2) (hsep : 3 / 8 ≤ |σζ - σ|) :
    ∃ K0 K1 K2 : ℝ, 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧
      ∀ K4 ε c L1 α B : ℝ, 0 < c → ContinuousOn (fctDcompAtK kind K4 c α) closedStrip → 0 ≤ B →
        (∀ y : ℝ, ‖fctFintK kind K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B) →
        ∀ η : ℝ,
          let w0 : ℂ := (σζ : ℂ) + (η : ℂ) * Complex.I
          ‖fctCauchyK kind K4 ε c L1 α σ w0‖ ≤ K0 * B * (1 + |η|) ∧
          ‖deriv (fctCauchyK kind K4 ε c L1 α σ) w0‖ ≤ K1 * B ∧
          ‖deriv (deriv (fctCauchyK kind K4 ε c L1 α σ)) w0‖ ≤ K2 * B := by
  set I2 : ℝ := ∫ y : ℝ, 1 / (1 + |y|) ^ 2
  have hI2 : 0 ≤ I2 := integral_nonneg fun _ => by positivity
  set C0 : ℝ := (10 ^ 7 : ℝ)
  set C1 : ℝ := (2 * 10 ^ 7 : ℝ)
  set C2 : ℝ := (10 ^ 9 : ℝ)
  refine ⟨1 / (2 * π) * C0 * (2 * I2), 1 / (2 * π) * C1 * (2 * I2), 1 / (2 * π) * C2 * (2 * I2),
    by positivity, by positivity, by positivity, ?_⟩
  intro K4 ε c L1 α B hc hDc hB hF η w0
  have hmF : Measurable (fun y : ℝ => fctFintK kind K4 ε c L1 α ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
    fctFint_line_measurableK kind hc hDc (by linarith) (by linarith)
  set Φ0 : ℂ → ℝ → ℂ := fun w y => fctCauchyIntegrandK kind K4 ε c L1 α σ w y
  set Φ1 : ℂ → ℝ → ℂ := fun w y =>
    cauchyK1 ((σ : ℂ) + (y : ℂ) * Complex.I) w * fctFintK kind K4 ε c L1 α ((σ : ℂ) + (y : ℂ) * Complex.I)
  set Φ2 : ℂ → ℝ → ℂ := fun w y =>
    cauchyK2 ((σ : ℂ) + (y : ℂ) * Complex.I) w * fctFintK kind K4 ε c L1 α ((σ : ℂ) + (y : ℂ) * Complex.I)
  have hm0 : ∀ w : ℂ, AEStronglyMeasurable (Φ0 w) volume := fun w =>
    (fctCauchyIntegrand_measurableK kind hc hDc (by linarith) (by linarith) w).aestronglyMeasurable
  have hm1 : ∀ w : ℂ, AEStronglyMeasurable (Φ1 w) volume := fun w => by
    have hK1 : Measurable (fun y : ℝ => cauchyK1 ((σ : ℂ) + (y : ℂ) * Complex.I) w) := by
      unfold cauchyK1 cauchyP cauchyP1 cauchyQ cauchyQ1
      fun_prop
    exact (hK1.mul hmF).aestronglyMeasurable
  have hm2 : ∀ w : ℂ, AEStronglyMeasurable (Φ2 w) volume := fun w => by
    have hK2 : Measurable (fun y : ℝ => cauchyK2 ((σ : ℂ) + (y : ℂ) * Complex.I) w) := by
      unfold cauchyK2 cauchyP cauchyP1 cauchyP2 cauchyQ cauchyQ1 cauchyQ2
      fun_prop
    exact (hK2.mul hmF).aestronglyMeasurable
  have hball_ne : ∀ z ∈ ball w0 (1 / 8), z.re ≠ σ := by
    intro z hz heq
    have hdist : ‖z - w0‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hre_diff : |z.re - σζ| < 1 / 8 := by
      have : |z.re - σζ| = |(z - w0).re| := by simp [w0]
      rw [this]; exact (Complex.abs_re_le_norm _).trans_lt hdist
    rw [heq, abs_sub_comm σ σζ] at hre_diff
    linarith [hsep, hre_diff]
  have hloc1 : ∀ w ∈ ball w0 (1 / 8), ∀ y : ℝ,
      ‖Φ1 w y‖ ≤ (C1 * B) * (1 / (1 + |y|) ^ 2 + 1 / (1 + |y - η|) ^ 2) := by
    intro w hw y
    dsimp only [Φ1]
    rw [norm_mul]
    calc ‖cauchyK1 _ w‖ * ‖fctFintK kind K4 ε c L1 α _‖
        ≤ (C1 * (1 / (1 + |y|) ^ 2 + 1 / (1 + |y - η|) ^ 2)) * B :=
          mul_le_mul (norm_cauchyK1_le hσ hσ' hσζ0 hσζ2 hsep hw y) (hF y) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hloc2 : ∀ w ∈ ball w0 (1 / 8), ∀ y : ℝ,
      ‖Φ2 w y‖ ≤ (C2 * B) * (1 / (1 + |y|) ^ 2 + 1 / (1 + |y - η|) ^ 2) := by
    intro w hw y
    dsimp only [Φ2]
    rw [norm_mul]
    calc ‖cauchyK2 _ w‖ * ‖fctFintK kind K4 ε c L1 α _‖
        ≤ (C2 * (1 / (1 + |y|) ^ 2 + 1 / (1 + |y - η|) ^ 2)) * B :=
          mul_le_mul (norm_cauchyK2_le hσ hσ' hσζ0 hσζ2 hsep hw y) (hF y) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h0int : ∀ w ∈ ball w0 (1 / 8), Integrable (Φ0 w) volume := fun w hw =>
    fctCauchyIntegrand_integrableK kind hc hDc hσ hσ' (hball_ne w hw) hF
  have h1int : ∀ w ∈ ball w0 (1 / 8), Integrable (Φ1 w) volume := fun w hw =>
    ((integrable_inv_sq_shift η).const_mul (C1 * B)).mono' (hm1 w) (ae_of_all _ (hloc1 w hw))
  have hd01 : ∀ w ∈ ball w0 (1 / 8), HasDerivAt (fun z => ∫ y : ℝ, Φ0 z y) (∫ y : ℝ, Φ1 w y) w := by
    intro w hw
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
      (F := Φ0) (F' := Φ1) (x₀ := w) (s := ball w0 (1 / 8)) (Metric.isOpen_ball.mem_nhds hw)
      (Eventually.of_forall fun z => hm0 z)
      (h0int w hw)
      (hm1 w)
      (ae_of_all _ fun y z hz => hloc1 z hz y)
      ((integrable_inv_sq_shift η).const_mul (C1 * B))
      (ae_of_all _ fun y z hz => by
        obtain ⟨hw1_58, _, _, htw_14, _, _, _, _⟩ := line_ball_bounds hσ hσ' hσζ0 hσζ2 hsep hz y
        set t : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
        have ht0 : t ≠ 0 := by intro h; have := congrArg Complex.re h; simp [t] at this; linarith
        have hw1 : z + 1 ≠ 0 := norm_pos_iff.mp (by linarith)
        have htw : t - z ≠ 0 := norm_pos_iff.mp (by linarith)
        have hder : HasDerivAt (fun u => ((t + 1) ^ 2 / t ^ 3) * (cauchyP u * cauchyQ t u) *
            fctFintK kind K4 ε c L1 α t) (Φ1 z y) z := by
          have hpq := (hasDerivAt_cauchyP hw1).mul (hasDerivAt_cauchyQ t htw)
          exact ((hpq.const_mul _).mul_const _).congr_deriv (by
            dsimp only [Φ1, cauchyK1])
        have hevf : (fun u : ℂ => Φ0 u y) =ᶠ[𝓝 z] fun u => ((t + 1) ^ 2 / t ^ 3) * (cauchyP u * cauchyQ t u) *
            fctFintK kind K4 ε c L1 α t := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
          obtain ⟨hu1_58, _, _, htu_14, _, _, _, _⟩ := line_ball_bounds hσ hσ' hσζ0 hσζ2 hsep hu y
          have hu1 : u + 1 ≠ 0 := norm_pos_iff.mp (by linarith)
          have htu : t - u ≠ 0 := norm_pos_iff.mp (by linarith)
          dsimp only [Φ0, fctCauchyIntegrandK]
          rw [mul_div_right_comm, fctKsp_div_eq ht0 hu1 htu]
        exact hder.congr_of_eventuallyEq hevf)
    exact h.2
  have hd12 : HasDerivAt (fun z => ∫ y : ℝ, Φ1 z y) (∫ y : ℝ, Φ2 w0 y) w0 := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
      (F := Φ1) (F' := Φ2) (x₀ := w0) (s := ball w0 (1 / 8))
      (Metric.isOpen_ball.mem_nhds (mem_ball_self (x := w0) (by norm_num)))
      (Eventually.of_forall fun z => hm1 z)
      (h1int w0 (mem_ball_self (x := w0) (by norm_num)))
      (hm2 w0)
      (ae_of_all _ fun y z hz => hloc2 z hz y)
      ((integrable_inv_sq_shift η).const_mul (C2 * B))
      (ae_of_all _ fun y z hz => by
        obtain ⟨hw1_58, _, _, htw_14, _, _, _, _⟩ := line_ball_bounds hσ hσ' hσζ0 hσζ2 hsep hz y
        set t : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
        have hw1 : z + 1 ≠ 0 := norm_pos_iff.mp (by linarith)
        have htw : t - z ≠ 0 := norm_pos_iff.mp (by linarith)
        have hpq1 : HasDerivAt (fun u => cauchyP1 u * cauchyQ t u + cauchyP u * cauchyQ1 t u)
            (cauchyP2 z * cauchyQ t z + 2 * (cauchyP1 z * cauchyQ1 t z) + cauchyP z * cauchyQ2 t z) z := by
          have ha := (hasDerivAt_cauchyP1 hw1).mul (hasDerivAt_cauchyQ t htw)
          have hb := (hasDerivAt_cauchyP hw1).mul (hasDerivAt_cauchyQ1 t htw)
          refine (ha.add hb).congr_deriv ?_
          ring
        exact ((hpq1.const_mul _).mul_const _).congr_deriv (by
          dsimp only [Φ1, Φ2, cauchyK1, cauchyK2]))
    exact h.2
  have hpref_pos : (0 : ℝ) ≤ 1 / (2 * π) := by positivity
  have hC0_norm : ‖fctCauchyK kind K4 ε c L1 α σ w0‖ ≤ 1 / (2 * π) * C0 * (2 * I2) * B * (1 + |η|) := by
    unfold fctCauchyK
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpref_pos]
    have hint : ‖∫ y : ℝ, Φ0 w0 y‖ ≤ ∫ y : ℝ, C0 * B * (1 + |η|) * (1 / (1 + |y|) ^ 2 + 1 / (1 + |y - η|) ^ 2) := by
      refine norm_integral_le_of_norm_le ((integrable_inv_sq_shift η).const_mul (C0 * B * (1 + |η|)))
        (ae_of_all _ fun y => ?_)
      dsimp only [Φ0, fctCauchyIntegrandK]
      rw [mul_div_right_comm, norm_mul]
      calc ‖fctKsp ((σ : ℂ) + (y : ℂ) * Complex.I) w0 / (((σ : ℂ) + (y : ℂ) * Complex.I) - w0)‖ *
            ‖fctFintK kind K4 ε c L1 α _‖
          ≤ (C0 * (1 + |η|) * (1 / (1 + |y|) ^ 2 + 1 / (1 + |y - η|) ^ 2)) * B :=
            mul_le_mul (norm_cauchyK0_le hσ hσ' hσζ0 hσζ2 hsep y) (hF y) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    rw [integral_const_mul, integral_inv_sq_shift] at hint
    calc 1 / (2 * π) * ‖∫ y : ℝ, Φ0 w0 y‖
        ≤ 1 / (2 * π) * (C0 * B * (1 + |η|) * (2 * I2)) := mul_le_mul_of_nonneg_left hint hpref_pos
      _ = _ := by ring
  have hd_eq : ∀ w ∈ ball w0 (1 / 8),
      deriv (fctCauchyK kind K4 ε c L1 α σ) w = ((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, Φ1 w y := by
    intro w hw
    have hc_eq : fctCauchyK kind K4 ε c L1 α σ = fun z => ((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, Φ0 z y := rfl
    rw [hc_eq]
    exact ((hd01 w hw).const_mul _).deriv
  have hC1_norm : ‖deriv (fctCauchyK kind K4 ε c L1 α σ) w0‖ ≤ 1 / (2 * π) * C1 * (2 * I2) * B := by
    rw [hd_eq w0 (mem_ball_self (x := w0) (by norm_num)), norm_mul, Complex.norm_real, Real.norm_of_nonneg hpref_pos]
    have hint : ‖∫ y : ℝ, Φ1 w0 y‖ ≤ ∫ y : ℝ, (C1 * B) * (1 / (1 + |y|) ^ 2 + 1 / (1 + |y - η|) ^ 2) :=
      norm_integral_le_of_norm_le ((integrable_inv_sq_shift η).const_mul (C1 * B))
        (ae_of_all _ (hloc1 w0 (mem_ball_self (x := w0) (by norm_num))))
    rw [integral_const_mul, integral_inv_sq_shift] at hint
    calc 1 / (2 * π) * ‖∫ y : ℝ, Φ1 w0 y‖
        ≤ 1 / (2 * π) * (C1 * B * (2 * I2)) := mul_le_mul_of_nonneg_left hint hpref_pos
      _ = _ := by ring
  have hC2_norm : ‖deriv (deriv (fctCauchyK kind K4 ε c L1 α σ)) w0‖ ≤ 1 / (2 * π) * C2 * (2 * I2) * B := by
    have hev : deriv (fctCauchyK kind K4 ε c L1 α σ) =ᶠ[𝓝 w0]
        fun w => ((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, Φ1 w y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show w0 ∈ ball w0 (1 / 8) from mem_ball_self (by norm_num))] with w hw using hd_eq w hw
    rw [hev.deriv_eq, (hd12.const_mul _).deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpref_pos]
    have hint : ‖∫ y : ℝ, Φ2 w0 y‖ ≤ ∫ y : ℝ, (C2 * B) * (1 / (1 + |y|) ^ 2 + 1 / (1 + |y - η|) ^ 2) :=
      norm_integral_le_of_norm_le ((integrable_inv_sq_shift η).const_mul (C2 * B))
        (ae_of_all _ (hloc2 w0 (mem_ball_self (x := w0) (by norm_num))))
    rw [integral_const_mul, integral_inv_sq_shift] at hint
    calc 1 / (2 * π) * ‖∫ y : ℝ, Φ2 w0 y‖
        ≤ 1 / (2 * π) * (C2 * B * (2 * I2)) := mul_le_mul_of_nonneg_left hint hpref_pos
      _ = _ := by ring
  exact ⟨hC0_norm, hC1_norm, hC2_norm⟩

/-! ### Explicit bounds on `q₁` and its first two derivatives on `{Re ζ ≥ 0}` -/

end FormalResearch.SignUncertainty
