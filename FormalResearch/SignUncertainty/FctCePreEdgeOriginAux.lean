/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCePreEdgeSaddle
public import FormalResearch.SignUncertainty.UctGenPreedge
public import FormalResearch.SignUncertainty.UctCePreedgeAux
public import FormalResearch.SignUncertainty.UctFloorAdmiss
public import FormalResearch.SignUncertainty.CeGenOrigin
public import FormalResearch.CohnElkies.PreEdgeCriterion
public import FormalResearch.CohnElkies.OriginMellinAndS0
public import FormalResearch.SignUncertainty.FctWarpAdmissCE

/-!
# Auxiliary origin-interval bounds for Proposition FCT.9 (`fct:ce-preedge` Step 2)

Provides all term-by-term origin-axis bounds needed to prove `fct_ce_preedge_origin_pos`:
* `gamma_weighted_lo_integral_bound`: `∫_ℝ ‖Φ y‖ dy ≤ C_g * A` for `‖Φ y‖ ≤ ‖Γ(iy)‖ * A * (|y|^{1/2} + |y|^2)`.
* `ceOriginE_sub_one_bound`: `‖ceOriginE c (iy) - 1‖ ≤ 2 C_H |y|^2 / c` on `|y| ≤ (8/π) log(c^{1/3})`.
* `ceT3m_origin_exact_floor`: exact Fubini + `pe3_mellin_identity` inversion of `T₃⁻`, giving the
  strictly positive floor `((3/1280) * uctIfl 2 * exp(-(4 * exp 2 * Δ₁))) * c^{-1/3}` on `(0, Δ₁]`.
* `ceT4_origin_bounds`: global uniform and origin variation bounds for `T₄⁺, T₄⁻`.
* `ceT1_origin_global_bound`: uniform `O_{K₄}(1)` bound on `ceT1 h c (1 - iy/c)` for all `y ∈ ℝ`.
* `ceT1_origin_leading_expansion`: leading `(iy)^{1/2}` expansion of `ceT1 h c (1 - iy/c)` on
  `0 < |y| ≤ (8/π) log(c^{1/3})` with real strictly positive leading coefficient `ceT1LeadCoef h c`.

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctPhiKill FormalResearch.Asymptotics

namespace FormalResearch.SignUncertainty

/-- Exact factorisation `mellinK0 c t ξ = (1 - t)^{-1/2} * exp(binetDiff c t) * exp(c * mellinPhi t ξ)`. -/
private lemma mellinK0_eq_factor'' (c : ℝ) (t : ℂ) (ξ : ℝ) :
    mellinK0 c t ξ = (1 - t) ^ (-(1 / 2 : ℂ)) * Complex.exp (binetDiff c t) *
      Complex.exp ((c : ℂ) * mellinPhi t ξ) := by
  unfold mellinK0 binetDiff mellinPhi; rfl

/-- Positive real scaling of complex powers: `((r : ℝ) : ℂ) * z` raised to `p`. -/
private lemma mul_cpow_of_pos_real {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (p : ℂ) :
    ((r : ℂ) * z) ^ p = (r : ℂ) ^ p * z ^ p := by
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hz), Complex.cpow_def_of_ne_zero hr_ne,
    Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, ← add_mul]
  congr 2
  have harg : (r : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hr.le
  exact Complex.log_mul hr_ne hz (by rw [harg, zero_add]; exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩)

/-! ### 1. Gamma-weighted integral and origin phase helpers -/

/-- Conjugation symmetry `‖Γ(-i y)‖ = ‖Γ(i y)‖`. -/
lemma norm_gamma_imag_neg (y : ℝ) :
    ‖Complex.Gamma (((-y : ℝ) : ℂ) * Complex.I)‖ = ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ := by
  have h1 : ((-y : ℝ) : ℂ) * Complex.I = starRingEnd ℂ ((y : ℂ) * Complex.I) := by
    simp [Complex.conj_ofReal]
  rw [h1, Complex.Gamma_conj, Complex.norm_conj]

/-- Two-sided small-`y` bound `‖Γ(i y)‖ ≤ 1 / |y|` for `0 < |y| ≤ 1`. -/
lemma norm_gamma_imag_abs_small {y : ℝ} (hy0 : y ≠ 0) (hy1 : |y| ≤ 1) :
    ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ≤ 1 / |y| := by
  rcases lt_or_gt_of_ne hy0 with hlt | hgt
  · have h1 := norm_gamma_pure_imag_le_small (y := -y) (neg_pos.mpr hlt) (by rwa [abs_of_neg hlt] at hy1)
    rw [norm_gamma_imag_neg] at h1
    rwa [abs_of_neg hlt]
  · rw [abs_of_pos hgt]
    exact norm_gamma_pure_imag_le_small hgt (by rwa [abs_of_pos hgt] at hy1)

/-- Two-sided large-`y` bound `‖Γ(i y)‖ ≤ √(3π) |y|^{-1/2} exp(-(π/2) |y|)` for `1 ≤ |y|`. -/
lemma norm_gamma_imag_abs_large {y : ℝ} (hy1 : 1 ≤ |y|) :
    ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ≤
      Real.sqrt (3 * π) * |y| ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 2) * |y|) := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy] at hy1 ⊢
    exact norm_gamma_pure_imag_le_large hy1
  · have h1 := norm_gamma_pure_imag_le_large (y := -y) (by rwa [abs_of_neg hy] at hy1)
    rw [norm_gamma_imag_neg] at h1
    rwa [abs_of_neg hy]

/-- Elementary bound `y^2 * exp(-(π/2) y) ≤ 16 * exp(-(π/4) y)` for `y ≥ 1`. -/
private lemma sq_mul_exp_neg_half_pi {y : ℝ} (hy : 1 ≤ y) :
    y ^ 2 * Real.exp (-(π / 2) * y) ≤ 16 * Real.exp (-(π / 4) * y) := by
  have h1 : y ≤ 4 * Real.exp ((π / 8) * y) := by
    have he := Real.add_one_le_exp ((π / 8) * y)
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    nlinarith only [he, hpi, hy]
  have hsq : y ^ 2 ≤ 16 * Real.exp ((π / 4) * y) := by
    have h2 := pow_le_pow_left₀ (by linarith only [hy]) h1 2
    rw [mul_pow, ← Real.exp_nat_mul] at h2
    push_cast at h2
    have e16 : (4 : ℝ) ^ 2 = 16 := by norm_num
    have ee : (2 : ℝ) * (π / 8 * y) = π / 4 * y := by ring
    rw [e16, ee] at h2; exact h2
  calc y ^ 2 * Real.exp (-(π / 2) * y)
      ≤ (16 * Real.exp ((π / 4) * y)) * Real.exp (-(π / 2) * y) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = 16 * (Real.exp ((π / 4) * y) * Real.exp (-(π / 2) * y)) := by ring
    _ = 16 * Real.exp (-(π / 4) * y) := by rw [← Real.exp_add]; congr 2; ring

/-- Integrable bound on `∫_ℝ ‖Φ y‖ dy` when `‖Φ y‖ ≤ ‖Γ(i y)‖ * A * (|y|^{1/2} + |y|^2)` on `y ≠ 0`. -/
lemma gamma_weighted_lo_integral_bound {Φ : ℝ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hΦ_meas : AEStronglyMeasurable Φ volume)
    (hΦ_bd : ∀ y : ℝ, y ≠ 0 → ‖Φ y‖ ≤ ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ * (A * (|y| ^ (1 / 2 : ℝ) + |y| ^ 2))) :
    Integrable Φ ∧ ∫ y : ℝ, ‖Φ y‖ ≤ (2 * (4 + 2 * Real.sqrt (3 * π) * 16 * (4 / π))) * A := by
  have hhalf : ∀ {Ψ : ℝ → ℂ}, AEStronglyMeasurable Ψ volume →
      (∀ y : ℝ, 0 < y → ‖Ψ y‖ ≤ ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ * (A * (y ^ (1 / 2 : ℝ) + y ^ 2))) →
      IntegrableOn Ψ (Ioi 0) ∧ ∫ y in Ioi (0 : ℝ), ‖Ψ y‖ ≤ (4 + 2 * Real.sqrt (3 * π) * 16 * (4 / π)) * A := by
    intro Ψ hΨm hΨ
    have hint1 : IntegrableOn (fun y : ℝ => (2 * A) * y ^ (-(1 / 2 : ℝ))) (Ioc 0 1) := by
      have hi : IntervalIntegrable (fun y : ℝ => y ^ (-(1 / 2 : ℝ))) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact (hi.1.const_mul (2 * A))
    have hval1 : ∫ y in Ioc (0 : ℝ) 1, (2 * A) * y ^ (-(1 / 2 : ℝ)) = 4 * A := by
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
        Real.one_rpow, Real.zero_rpow (by norm_num), sub_zero]
      norm_num; ring
    have hpt1 : ∀ y ∈ Ioc (0 : ℝ) 1, ‖Ψ y‖ ≤ (2 * A) * y ^ (-(1 / 2 : ℝ)) := fun y hy => by
      have hy0 : 0 < y := hy.1
      have hy1 : y ≤ 1 := hy.2
      have hG := norm_gamma_pure_imag_le_small hy0 hy1
      have hy2 : y ^ 2 ≤ y ^ (1 / 2 : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by norm_num : (1 / 2 : ℝ) ≤ 2)
        simpa [Real.rpow_two] using h
      have hpow : (1 / y) * y ^ (1 / 2 : ℝ) = y ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hy0]; congr 1; norm_num
      calc ‖Ψ y‖ ≤ (1 / y) * (A * (y ^ (1 / 2 : ℝ) + y ^ 2)) :=
            (hΨ y hy0).trans (mul_le_mul_of_nonneg_right hG (by positivity))
        _ ≤ (1 / y) * (A * (2 * y ^ (1 / 2 : ℝ))) := by gcongr; linarith only [hy2]
        _ = (2 * A) * ((1 / y) * y ^ (1 / 2 : ℝ)) := by ring
        _ = (2 * A) * y ^ (-(1 / 2 : ℝ)) := by rw [hpow]
    have hΨ_Ioc : IntegrableOn Ψ (Ioc 0 1) :=
      hint1.mono' hΨm.restrict (ae_restrict_of_forall_mem measurableSet_Ioc hpt1)
    have hbd1 : ∫ y in Ioc (0 : ℝ) 1, ‖Ψ y‖ ≤ 4 * A :=
      (setIntegral_mono_on hΨ_Ioc.norm hint1 measurableSet_Ioc hpt1).trans_eq hval1
    set C2 : ℝ := 2 * Real.sqrt (3 * π) * 16 * A
    have hint2 : IntegrableOn (fun y : ℝ => C2 * Real.exp (-(π / 4) * y)) (Ioi 1) :=
      (integrableOn_exp_mul_Ioi (by linarith only [Real.pi_pos] : -(π / 4) < 0) 1).const_mul C2
    have hval2 : ∫ y in Ioi (1 : ℝ), C2 * Real.exp (-(π / 4) * y) ≤ (2 * Real.sqrt (3 * π) * 16 * (4 / π)) * A := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith only [Real.pi_pos] : -(π / 4) < 0) 1]
      have hexp1 : Real.exp (-(π / 4) * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [Real.pi_pos])
      have hneg : -Real.exp (-(π / 4) * 1) / -(π / 4) = Real.exp (-(π / 4) * 1) * (4 / π) := by
        field_simp [Real.pi_ne_zero]
      rw [hneg]
      calc C2 * (Real.exp (-(π / 4) * 1) * (4 / π))
          ≤ C2 * (1 * (4 / π)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp1 (by positivity)) (by positivity)
        _ = (2 * Real.sqrt (3 * π) * 16 * (4 / π)) * A := by dsimp only [C2]; ring
    have hpt2 : ∀ y ∈ Ioi (1 : ℝ), ‖Ψ y‖ ≤ C2 * Real.exp (-(π / 4) * y) := fun y hy => by
      have hy1 : 1 ≤ y := le_of_lt hy
      have hy0 : 0 < y := by linarith only [hy1]
      have hG := norm_gamma_pure_imag_le_large hy1
      have hy_m12 : y ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
      have hy12 : y ^ (1 / 2 : ℝ) ≤ y ^ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num : (1 / 2 : ℝ) ≤ 2)
        simpa [Real.rpow_two] using h
      have hsqe := sq_mul_exp_neg_half_pi hy1
      calc ‖Ψ y‖ ≤ (Real.sqrt (3 * π) * y ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 2) * y)) * (A * (y ^ (1 / 2 : ℝ) + y ^ 2)) :=
            (hΨ y hy0).trans (mul_le_mul_of_nonneg_right hG (by positivity))
        _ ≤ (Real.sqrt (3 * π) * 1 * Real.exp (-(π / 2) * y)) * (A * (2 * y ^ 2)) := by
            gcongr; linarith only [hy12]
        _ = (2 * Real.sqrt (3 * π) * A) * (y ^ 2 * Real.exp (-(π / 2) * y)) := by ring
        _ ≤ (2 * Real.sqrt (3 * π) * A) * (16 * Real.exp (-(π / 4) * y)) :=
            mul_le_mul_of_nonneg_left hsqe (by positivity)
        _ = C2 * Real.exp (-(π / 4) * y) := by dsimp only [C2]; ring
    have hΨ_Ioi1 : IntegrableOn Ψ (Ioi 1) :=
      hint2.mono' hΨm.restrict (ae_restrict_of_forall_mem measurableSet_Ioi hpt2)
    have hbd2 : ∫ y in Ioi (1 : ℝ), ‖Ψ y‖ ≤ (2 * Real.sqrt (3 * π) * 16 * (4 / π)) * A :=
      (setIntegral_mono_on hΨ_Ioi1.norm hint2 measurableSet_Ioi hpt2).trans hval2
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    refine ⟨by rw [hunion]; exact hΨ_Ioc.union hΨ_Ioi1, ?_⟩
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hΨ_Ioc.norm hΨ_Ioi1.norm]
    linarith only [hbd1, hbd2]
  have hpos := hhalf hΦ_meas fun y hy => by
    simpa [abs_of_pos hy] using hΦ_bd y hy.ne'
  have hneg := hhalf
    (hΦ_meas.comp_quasiMeasurePreserving (Measure.measurePreserving_neg _).quasiMeasurePreserving)
    fun y hy => by
      have h1 := hΦ_bd (-y) (neg_ne_zero.mpr hy.ne')
      rw [norm_gamma_imag_neg, abs_neg, abs_of_pos hy] at h1
      exact h1
  have h_Iio : IntegrableOn Φ (Iio 0) := by simpa [Set.neg_Ioi] using IntegrableOn.comp_neg hneg.1
  have h_Iio_val : ∫ y in Iio (0 : ℝ), ‖Φ y‖ = ∫ y in Ioi (0 : ℝ), ‖Φ (-y)‖ := by
    rw [← integral_Iic_eq_integral_Iio,
      show (∫ y in Iic (0 : ℝ), ‖Φ y‖) = ∫ y in Iic (0 : ℝ), ‖Φ (-(-y))‖ by simp,
      integral_comp_neg_Iic 0 (fun y => ‖Φ (-y)‖), neg_zero]
  have h0 : IntegrableOn Φ ({(0 : ℝ)} : Set ℝ) := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr (by simp)]; exact integrable_zero_measure
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, show (univ : Set ℝ) = Iio 0 ∪ ({0} ∪ Ioi 0) by
      ext y; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]; exact lt_trichotomy y 0]
    exact h_Iio.union (h0.union hpos.1)
  · rw [← setIntegral_univ, ← Iio_union_Ici (a := (0 : ℝ)),
      setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici h_Iio.norm
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hpos.1.norm),
      integral_Ici_eq_integral_Ioi, h_Iio_val]
    dsimp only [Function.comp] at hneg
    linarith only [hpos.2, hneg.2]

/-- Elementary bound `(8 / π) * log(c^{1/3}) ≤ 4 * c^{1/4}` for `c ≥ 1`. -/
lemma originTy_le_four_rpow_quarter {c : ℝ} (hc1 : 1 ≤ c) :
    (8 / π) * Real.log (c ^ (1 / 3 : ℝ)) ≤ 4 * c ^ (1 / 4 : ℝ) := by
  have hc0 : 0 < c := by linarith only [hc1]
  have hlog : Real.log (c ^ (1 / 3 : ℝ)) = (1 / 3 : ℝ) * Real.log c := Real.log_rpow hc0 _
  have hlog_c : Real.log c ≤ 4 * c ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hc0 (1 / 4 : ℝ))
    rw [Real.log_rpow hc0] at h1
    linarith only [h1]
  have h8pi : 8 / π ≤ 3 := by rw [div_le_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_three]
  have hnn : 0 ≤ Real.log c := Real.log_nonneg hc1
  calc (8 / π) * Real.log (c ^ (1 / 3 : ℝ))
      = (8 / π) * ((1 / 3 : ℝ) * Real.log c) := by rw [hlog]
    _ ≤ 3 * ((1 / 3 : ℝ) * (4 * c ^ (1 / 4 : ℝ))) := by gcongr
    _ = 4 * c ^ (1 / 4 : ℝ) := by ring

/-- Bound `‖ceOriginE c (i y) - 1‖ ≤ 2 * C_H * |y|^2 / c` on `|y| ≤ T_y = (8/π) log(c^{1/3})` for large `c`. -/
lemma ceOriginE_sub_one_bound :
    ∃ C_H c₀ : ℝ, 0 < C_H ∧ 64 ≤ c₀ ∧ ∀ {c y : ℝ}, c₀ ≤ c →
      |y| ≤ (8 / π) * Real.log (c ^ (1 / 3 : ℝ)) →
      ‖ceOriginE c ((y : ℂ) * Complex.I) - 1‖ ≤ 2 * C_H * |y| ^ 2 / c := by
  obtain ⟨C_H, hCH, hquad⟩ := ceOrigin_phase_quad_bound
  obtain ⟨c1, _, hc1⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2) (η := 1 / (16 * C_H + 1)) (by norm_num) (by positivity)
  refine ⟨C_H, max c1 64, hCH, le_max_right _ _, fun {c y} hc hyT => ?_⟩
  have hc64 : 64 ≤ c := (le_max_right _ _).trans hc
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc64]
  have hTy_le : (8 / π) * Real.log (c ^ (1 / 3 : ℝ)) ≤ 4 * c ^ (1 / 4 : ℝ) :=
    originTy_le_four_rpow_quarter (by linarith only [hc64])
  have hy_le4 : |y| ≤ 4 * c ^ (1 / 4 : ℝ) := hyT.trans hTy_le
  have hy_le_c2 : |y| ≤ c / 2 := by
    have h8 : (8 : ℝ) ≤ c ^ (3 / 4 : ℝ) := by
      have h64 : (64 : ℝ) ^ (3 / 4 : ℝ) ≥ 8 := by
        have h1 : (8 : ℝ) ^ (4 / 3 : ℝ) ≤ 64 := by
          have : (8 : ℝ) ^ (4 / 3 : ℝ) = 16 := by
            rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith only [this]
        have hr := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.rpow_mul (by norm_num)] at hr; norm_num at hr; exact hr
      exact h64.trans (Real.rpow_le_rpow (by norm_num) hc64 (by norm_num))
    have hmul := mul_le_mul_of_nonneg_right h8 (Real.rpow_pos_of_pos hc0 (1 / 4 : ℝ)).le
    rw [← Real.rpow_add hc0, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one] at hmul
    linarith only [hy_le4, hmul]
  have hz_norm : ‖(y : ℂ) * Complex.I‖ = |y| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hq := hquad hc0 (z := (y : ℂ) * Complex.I) (by simp) (by rwa [hz_norm])
  rw [hz_norm] at hq
  have hq_le1 : C_H * |y| ^ 2 / c ≤ 1 := by
    have hsq : |y| ^ 2 ≤ 16 * c ^ (1 / 2 : ℝ) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg y) hy_le4 2
      rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hc0.le] at h1
      norm_num at h1; rwa [sq_abs]
    have hpow : c ^ (1 / 2 : ℝ) / c = c ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc0]; congr 1; norm_num
    calc C_H * |y| ^ 2 / c
        ≤ C_H * (16 * c ^ (1 / 2 : ℝ)) / c := by gcongr
      _ = (16 * C_H) * (c ^ (1 / 2 : ℝ) / c) := by ring
      _ = (16 * C_H) * c ^ (-(1 / 2 : ℝ)) := by rw [hpow]
      _ ≤ (16 * C_H) * (1 / (16 * C_H + 1)) := mul_le_mul_of_nonneg_left (hc1 c hc1') (by positivity)
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith only [hCH])]; linarith only [hCH]
  unfold ceOriginE
  have hexp := Complex.norm_exp_sub_one_le (hq.trans hq_le1)
  calc ‖Complex.exp ((c : ℂ) * stripH ((y : ℂ) * Complex.I / (c : ℂ)) - (y : ℂ) * Complex.I * ((Real.log (π / 2) : ℝ) : ℂ)) - 1‖
      ≤ 2 * ‖(c : ℂ) * stripH ((y : ℂ) * Complex.I / (c : ℂ)) - (y : ℂ) * Complex.I * ((Real.log (π / 2) : ℝ) : ℂ)‖ := hexp
    _ ≤ 2 * (C_H * |y| ^ 2 / c) := mul_le_mul_of_nonneg_left hq (by norm_num)
    _ = 2 * C_H * |y| ^ 2 / c := by ring

/-! ### 2. Exact `T₃⁻` origin Mellin floor via `pe3_mellin_identity` + Fubini -/

/-- Elementary bound `‖1 - exp(-i θ)‖ ≤ min |θ| 2 ≤ 2 * |θ|^{1/4}` for all `θ : ℝ`. -/
private lemma norm_one_sub_exp_neg_I_mul_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-((θ : ℂ) * Complex.I))‖ ≤ 2 * |θ| ^ (1 / 4 : ℝ) := by
  have hnorm_sq : ‖(1 : ℂ) - Complex.exp (-((θ : ℂ) * Complex.I))‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    have heq : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im,
      Complex.sub_im, Complex.one_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
      mul_zero, sub_zero, add_zero, zero_sub, mul_one, Real.cos_neg, Real.sin_neg]
    have hcs : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith only [h, hsc]
    have hsc2 := Real.sin_sq_add_cos_sq θ
    nlinarith only [hcs, hsc2]
  have hle_abs : ‖(1 : ℂ) - Complex.exp (-((θ : ℂ) * Complex.I))‖ ≤ |θ| := by
    refine le_of_sq_le_sq ?_ (abs_nonneg θ)
    rw [hnorm_sq, sq_abs]
    have hs := Real.abs_sin_le_abs (x := θ / 2)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs, sq_abs] at hsq
    linarith only [hsq]
  have hle_two : ‖(1 : ℂ) - Complex.exp (-((θ : ℂ) * Complex.I))‖ ≤ 2 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hnorm_sq]
    have hs : Real.sin (θ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    linarith only [hs]
  rcases le_or_gt |θ| 1 with h1 | h1
  · rcases eq_or_lt_of_le (abs_nonneg θ) with h0 | hpos
    · have hθ0 : θ = 0 := abs_eq_zero.mp h0.symm
      subst hθ0; simp
    · have hpow : |θ| ≤ |θ| ^ (1 / 4 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hpos h1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
      linarith only [hle_abs, hpow, Real.rpow_nonneg (abs_nonneg θ) (1 / 4 : ℝ)]
  · have hpow : (1 : ℝ) ≤ |θ| ^ (1 / 4 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
    linarith only [hle_two, hpow]

/-- Exact `T₃⁻` origin Mellin floor on `Δ ∈ [0, Δ₁]` via `pe3_mellin_identity` and Fubini. -/
lemma ceT3m_origin_exact_floor {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) {K1 : ℝ} (hK1 : 0 ≤ K1) :
    ∃ C_3m c₀ : ℝ, 0 < C_3m ∧ 64 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      let B_neg := preEdgeNegPart (cePhysBump χ h c K1)
      let T3m : ℂ → ℂ := fun ζ => bumpDW c B_neg (1 - ζ)
      (T3m 1).im = 0 ∧
      (3 / 1280 : ℝ) * uctIfl 2 * c ^ (-(1 / 3 : ℝ)) ≤ (T3m 1).re ∧
      (T3m 1).re ≤ C_3m * c ^ (-(1 / 12 : ℝ)) ∧
      (∀ y : ℝ, ‖T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ))‖ ≤ (T3m 1).re) ∧
      (∀ {Δ₁ Δ : ℝ}, 1 ≤ Δ₁ → 0 < Δ → Δ ≤ Δ₁ →
        Integrable (fun y : ℝ => (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) *
          Complex.Gamma ((y : ℂ) * Complex.I) *
          (T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1) *
          (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))) ∧
        ((3 / 1280 : ℝ) * uctIfl 2 * Real.exp (-(4 * Real.exp 2 * Δ₁))) * c ^ (-(1 / 3 : ℝ)) ≤
          (T3m 1).re * Real.exp (-(4 * Δ)) +
            (((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) *
              Complex.Gamma ((y : ℂ) * Complex.I) *
              (T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1) *
              (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))).re) := by
  obtain ⟨_, a₀, _, c₀, _, ha₀, _, hc64, hB⟩ := cePhysBump_pos_neg_bounds hχ hK4 h hK1
  set C_3m : ℝ := 8 * uctAlphaFl * (3 / 2 * a₀) ^ (-(1 / 2 : ℝ)) + 1
  refine ⟨C_3m, c₀, by have := uctAlphaFl_pos; positivity, hc64, fun {c} hc => ?_⟩
  have hc0 : 0 < c := by linarith only [hc64.trans hc]
  obtain ⟨hδ_lo, _, hδ0, _, hcont, hint, hsupp, hneg_le, _, _, hneg_lb⟩ := hB hc
  set B := cePhysBump χ h c K1
  set B_neg := preEdgeNegPart B
  set T3m : ℂ → ℂ := fun ζ => bumpDW c B_neg (1 - ζ)
  have hBneg_cont : Continuous B_neg := hcont.neg.max continuous_const
  have hBneg_nn : ∀ L : ℝ, 0 ≤ B_neg L := fun L => preEdgeNegPart_nonneg B L
  have hBneg_zero : ∀ L : ℝ, L < 3 / 2 * physDelta c → B_neg L = 0 := fun L hL => by
    unfold B_neg preEdgeNegPart; rw [hsupp L hL]; simp
  have hBneg_int : Integrable B_neg :=
    hint.abs.mono' hBneg_cont.aestronglyMeasurable
      (ae_of_all _ fun L => by rw [Real.norm_of_nonneg (hBneg_nn L)]; exact preEdgeNegPart_le_abs B L)
  have hT3m1_eq : T3m 1 = (((c ^ (-(1 / 3 : ℝ)) * ∫ L : ℝ, B_neg L : ℝ) : ℝ) : ℂ) := by
    dsimp only [T3m]; unfold bumpDW bumpLaplace
    simp only [sub_self, mul_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [integral_complex_ofReal, ← Complex.ofReal_mul]
  have hT3m1_im : (T3m 1).im = 0 := by rw [hT3m1_eq]; simp
  have hT3m1_re : (T3m 1).re = c ^ (-(1 / 3 : ℝ)) * ∫ L : ℝ, B_neg L := by rw [hT3m1_eq]; simp
  -- Lower bound `(3/1280) * uctIfl 2 ≤ ∫ B_neg` from `[1/2, 2]`
  have hInt_lb : (3 / 1280 : ℝ) * uctIfl 2 ≤ ∫ L : ℝ, B_neg L := by
    have h1 : ∫ L in Icc (1 / 2 : ℝ) 2, B_neg L ≤ ∫ L : ℝ, B_neg L :=
      setIntegral_le_integral hBneg_int (ae_of_all _ hBneg_nn)
    have h2 : (3 / 1280 : ℝ) * uctIfl 2 ≤ ∫ L in Icc (1 / 2 : ℝ) 2, B_neg L := by
      have hconst : ∫ _ in Icc (1 / 2 : ℝ) 2, ((1 / 640 : ℝ) * uctIfl 2) = (3 / 1280 : ℝ) * uctIfl 2 := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
        simp only [smul_eq_mul]; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by simp)) hBneg_int.integrableOn
        measurableSet_Icc fun L hL => hneg_lb L hL.1 hL.2
    exact h2.trans h1
  -- Upper bound `∫ B_neg ≤ C_3m * c^{1/4}`
  set a : ℝ := 3 / 2 * physDelta c
  have ha0 : 0 < a := by positivity
  have hInt_eq_Ioi : ∫ L : ℝ, B_neg L = ∫ L in Ioi a, B_neg L := by
    rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (ae_of_all _ fun L => ?_)
    by_cases hL : a ≤ L
    · rw [Set.indicator_of_mem (show L ∈ Ici a from hL)]
    · push Not at hL; rw [Set.indicator_of_notMem (show L ∉ Ici a from not_le.mpr hL), hBneg_zero L hL]
  have hInt_ub : ∫ L : ℝ, B_neg L ≤ C_3m * c ^ (1 / 4 : ℝ) := by
    rw [hInt_eq_Ioi]
    have hdom_int : IntegrableOn (fun L : ℝ => 4 * uctAlphaFl * L ^ (-(3 / 2 : ℝ))) (Ioi a) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) ha0).const_mul _
    have hdom_val : ∫ L in Ioi a, 4 * uctAlphaFl * L ^ (-(3 / 2 : ℝ)) = 8 * uctAlphaFl * a ^ (-(1 / 2 : ℝ)) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) ha0]
      norm_num; ring
    have hmono := (setIntegral_mono_on hBneg_int.integrableOn hdom_int measurableSet_Ioi
      fun L hL => hneg_le L (le_of_lt hL)).trans_eq hdom_val
    have ha_lo : (3 / 2 * a₀) * c ^ (-(1 / 2 : ℝ)) ≤ a := by dsimp only [a]; linarith only [hδ_lo]
    have ha_pow : a ^ (-(1 / 2 : ℝ)) ≤ (3 / 2 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) ha_lo (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hc0.le _),
        ← Real.rpow_mul hc0.le, show -(1 / 2 : ℝ) * -(1 / 2) = 1 / 4 by norm_num] at h1
      exact h1
    have hα0 : 0 < uctAlphaFl := uctAlphaFl_pos
    calc ∫ L in Ioi a, B_neg L
        ≤ 8 * uctAlphaFl * ((3 / 2 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ)) :=
          hmono.trans (mul_le_mul_of_nonneg_left ha_pow (by positivity))
      _ = (8 * uctAlphaFl * (3 / 2 * a₀) ^ (-(1 / 2 : ℝ))) * c ^ (1 / 4 : ℝ) := by ring
      _ ≤ C_3m * c ^ (1 / 4 : ℝ) := by
          gcongr; dsimp only [C_3m]; linarith only [hα0]
  have hT3m1_lb : (3 / 1280 : ℝ) * uctIfl 2 * c ^ (-(1 / 3 : ℝ)) ≤ (T3m 1).re := by
    rw [hT3m1_re, mul_comm (c ^ (-(1 / 3 : ℝ)))]
    exact mul_le_mul_of_nonneg_right hInt_lb (Real.rpow_nonneg hc0.le _)
  have hT3m1_ub : (T3m 1).re ≤ C_3m * c ^ (-(1 / 12 : ℝ)) := by
    rw [hT3m1_re]
    have hpow : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 4 : ℝ) = c ^ (-(1 / 12 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    calc c ^ (-(1 / 3 : ℝ)) * ∫ L : ℝ, B_neg L
        ≤ c ^ (-(1 / 3 : ℝ)) * (C_3m * c ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hInt_ub (Real.rpow_nonneg hc0.le _)
      _ = C_3m * (c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 4 : ℝ)) := by ring
      _ = C_3m * c ^ (-(1 / 12 : ℝ)) := by rw [hpow]
  -- Vertical bound `‖T3m (1 - iy/c)‖ ≤ (T3m 1).re`
  have hT3m_vert : ∀ y : ℝ, ‖T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ))‖ ≤ (T3m 1).re := fun y => by
    rw [hT3m1_re]; dsimp only [T3m]; unfold bumpDW bumpLaplace
    have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have harg : (c : ℂ) * (1 - (1 - ((y : ℂ) * Complex.I) / (c : ℂ))) = (y : ℂ) * Complex.I := by
      field_simp [hc_ne]; ring
    rw [harg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc0.le _)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (Real.rpow_nonneg hc0.le _)
    refine le_of_eq (integral_congr_ae (ae_of_all _ fun L => ?_))
    dsimp only
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hBneg_nn L)]
    have hre : (-((y : ℂ) * Complex.I) * (L : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
  refine ⟨hT3m1_im, hT3m1_lb, hT3m1_ub, hT3m_vert, fun {Δ₁ Δ} hΔ₁ hΔ hΔ_le => ?_⟩
  -- Rewrite `T3m (1 - iy/c) - T3m 1 = -c^{-1/3} * ∫ L, (1 - exp(-iy L)) * B_neg L`
  have hT3m_diff : ∀ y : ℝ, T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1 =
      -((c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
        ∫ L : ℝ, (1 - Complex.exp (-((y : ℂ) * Complex.I) * (L : ℂ))) * (B_neg L : ℂ) := fun y => by
    dsimp only [T3m]; unfold bumpDW bumpLaplace
    have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have harg : (c : ℂ) * (1 - (1 - ((y : ℂ) * Complex.I) / (c : ℂ))) = (y : ℂ) * Complex.I := by
      field_simp [hc_ne]; ring
    rw [harg, sub_self, mul_zero, neg_zero]
    have hi1 : Integrable (fun L : ℝ => Complex.exp (-((y : ℂ) * Complex.I) * (L : ℂ)) * (B_neg L : ℂ)) := by
      refine hBneg_int.mono' ((by fun_prop : Continuous fun L : ℝ =>
        Complex.exp (-((y : ℂ) * Complex.I) * (L : ℂ)) * (B_neg L : ℂ)).aestronglyMeasurable) (ae_of_all _ fun L => ?_)
      rw [norm_mul, Complex.norm_exp, show (-((y : ℂ) * Complex.I) * (L : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (hBneg_nn L)]
    have hi2 : Integrable (fun L : ℝ => Complex.exp ((0 : ℂ) * (L : ℂ)) * (B_neg L : ℂ)) := by
      have h2 : (fun L : ℝ => Complex.exp ((0 : ℂ) * (L : ℂ)) * (B_neg L : ℂ)) = fun L => (B_neg L : ℂ) := by
        funext L; simp
      rw [h2]; exact hBneg_int.ofReal
    rw [← mul_sub, ← integral_sub hi1 hi2]
    have heq : ∫ L : ℝ, (Complex.exp (-((y : ℂ) * Complex.I) * (L : ℂ)) * (B_neg L : ℂ) -
        Complex.exp (0 * (L : ℂ)) * (B_neg L : ℂ)) =
        -(∫ L : ℝ, (1 - Complex.exp (-((y : ℂ) * Complex.I) * (L : ℂ))) * (B_neg L : ℂ)) := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun L => ?_)
      simp only [zero_mul, Complex.exp_zero, one_mul]; ring
    rw [heq]; ring
  -- Fubini kernel `K(y, L) := 4^{-iy} Γ(iy) (1 - exp(-iy L)) Δ^{-iy} B_neg L`
  set K : ℝ → ℝ → ℂ := fun y L =>
    (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
      (1 - Complex.exp (-((y : ℂ) * Complex.I) * (L : ℂ))) *
      (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)) * (B_neg L : ℂ)
  have hnorm4 : ∀ y : ℝ, ‖(4 : ℂ) ^ (-((y : ℂ) * Complex.I))‖ = 1 := fun y => by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]; simp
  have hnormΔ : ∀ y : ℝ, ‖(Δ : ℂ) ^ (-((y : ℂ) * Complex.I))‖ = 1 := fun y => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hΔ]; simp
  -- Product domination on `ℝ × ℝ`: `g₁(y) * h₁(L) + g₂(y) * h₂(L)`
  set g₁ : ℝ → ℝ := fun y => if |y| ≤ 1 then 2 * |y| ^ (-(3 / 4 : ℝ)) else 0
  set h₁ : ℝ → ℝ := fun L => if a < L then (4 * uctAlphaFl) * L ^ (-(5 / 4 : ℝ)) else 0
  set g₂ : ℝ → ℝ := fun y => if 1 < |y| then 2 * Real.sqrt (3 * π) * |y| ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 2) * |y|) else 0
  have hg₁_int : Integrable g₁ := by
    have hpos : IntegrableOn (fun y : ℝ => 2 * y ^ (-(3 / 4 : ℝ))) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))).1.const_mul 2
    have hIoo : IntegrableOn (fun y : ℝ => 2 * |y| ^ (-(3 / 4 : ℝ))) (Icc (-1) 1) := by
      have h1 : IntegrableOn (fun y : ℝ => 2 * |y| ^ (-(3 / 4 : ℝ))) (Ioc 0 1) :=
        hpos.congr_fun (fun y hy => by rw [abs_of_pos hy.1]) measurableSet_Ioc
      have h2 : IntegrableOn (fun y : ℝ => 2 * |y| ^ (-(3 / 4 : ℝ))) (Ico (-1) 0) := by
        have := h1.comp_neg
        simpa [Set.neg_Ioc, abs_neg] using this
      have h0 : IntegrableOn (fun y : ℝ => 2 * |y| ^ (-(3 / 4 : ℝ))) ({(0 : ℝ)} : Set ℝ) := by
        rw [IntegrableOn, Measure.restrict_eq_zero.mpr (by simp)]; exact integrable_zero_measure
      have hunion : Icc (-1 : ℝ) 1 = Ico (-1) 0 ∪ ({0} ∪ Ioc 0 1) := by
        ext y; simp only [mem_Icc, mem_union, mem_Ico, mem_singleton_iff, mem_Ioc]
        constructor
        · rintro ⟨h1, h2⟩; rcases lt_trichotomy y 0 with h | rfl | h
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨h, h2⟩)
        · rintro (⟨h1, h2⟩ | rfl | ⟨h1, h2⟩) <;> constructor <;> linarith
      rw [hunion]; exact h2.union (h0.union h1)
    have hEq : g₁ = Set.indicator (Icc (-1) 1) (fun y : ℝ => 2 * |y| ^ (-(3 / 4 : ℝ))) := by
      funext y; dsimp only [g₁]
      by_cases h : |y| ≤ 1 <;> simp [Set.indicator, mem_Icc, ← abs_le, h]
    rw [hEq]; exact hIoo.integrable_indicator measurableSet_Icc
  have hh₁_int : Integrable h₁ := by
    have hIoi : IntegrableOn (fun L : ℝ => (4 * uctAlphaFl) * L ^ (-(5 / 4 : ℝ))) (Ioi a) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) ha0).const_mul _
    have hEq : h₁ = Set.indicator (Ioi a) (fun L : ℝ => (4 * uctAlphaFl) * L ^ (-(5 / 4 : ℝ))) := by
      funext L; dsimp only [h₁]; by_cases h : a < L <;> simp [Set.indicator, h]
    rw [hEq]; exact hIoi.integrable_indicator measurableSet_Ioi
  have hg₂_int : Integrable g₂ := by
    have hpos : IntegrableOn (fun y : ℝ => 2 * Real.sqrt (3 * π) * y ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 2) * y)) (Ioi 1) := by
      have hc_pos : ContinuousOn (fun y : ℝ => 2 * Real.sqrt (3 * π) * y ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 2) * y)) (Ioi 1) := by
        refine (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun y hy => Or.inl (by
          change y ≠ 0; exact ne_of_gt (lt_trans zero_lt_one (mem_Ioi.mp hy))))).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      refine ((integrableOn_exp_mul_Ioi (by linarith only [Real.pi_pos] : -(π / 2) < 0) 1).const_mul (2 * Real.sqrt (3 * π))).mono'
        (hc_pos.aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_)
      have hy1 : 1 ≤ y := le_of_lt hy
      have hm12 : y ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
      rw [Real.norm_of_nonneg (by positivity)]
      calc 2 * Real.sqrt (3 * π) * y ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 2) * y)
          ≤ 2 * Real.sqrt (3 * π) * 1 * Real.exp (-(π / 2) * y) := by gcongr
        _ = 2 * Real.sqrt (3 * π) * Real.exp (-(π / 2) * y) := by ring
    have h1 : IntegrableOn (fun y : ℝ => 2 * Real.sqrt (3 * π) * |y| ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 2) * |y|)) (Ioi 1) :=
      hpos.congr_fun (fun y hy => by rw [abs_of_pos (by have hy1 : 1 < y := mem_Ioi.mp hy; linarith only [hy1])]) measurableSet_Ioi
    have h2 : IntegrableOn (fun y : ℝ => 2 * Real.sqrt (3 * π) * |y| ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 2) * |y|)) (Iio (-1)) := by
      have := h1.comp_neg; simpa [Set.neg_Ioi, abs_neg] using this
    have hunion : IntegrableOn (fun y : ℝ => 2 * Real.sqrt (3 * π) * |y| ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 2) * |y|)) (Iio (-1) ∪ Ioi 1) :=
      h2.union h1
    have hEq : g₂ = Set.indicator (Iio (-1) ∪ Ioi 1) (fun y : ℝ => 2 * Real.sqrt (3 * π) * |y| ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 2) * |y|)) := by
      funext y; dsimp only [g₂]
      by_cases h : 1 < |y|
      · simp [h, Set.indicator_of_mem (by
          rcases lt_abs.mp h with h1 | h1
          · exact Or.inr h1
          · exact Or.inl (show y < -1 by linarith only [h1]) : y ∈ Iio (-1) ∪ Ioi 1)]
      · simp [h, Set.indicator_of_notMem (by
          rintro (h1 | h1)
          · have hy1 : y < -1 := mem_Iio.mp h1; exact h (lt_abs.mpr (Or.inr (by linarith only [hy1])))
          · have hy1 : 1 < y := mem_Ioi.mp h1; exact h (lt_abs.mpr (Or.inl hy1)) : y ∉ Iio (-1) ∪ Ioi 1)]
    rw [hEq]; exact hunion.integrable_indicator (measurableSet_Iio.union measurableSet_Ioi)
  have hK_prod_int : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hdom_int : Integrable (fun p : ℝ × ℝ => g₁ p.1 * h₁ p.2 + g₂ p.1 * B_neg p.2) (volume.prod volume) :=
      (hg₁_int.mul_prod hh₁_int).add (hg₂_int.mul_prod hBneg_int)
    have hne0_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ 0 ∧ p.2 ≠ a := by
      have h1 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
      have h2 : ∀ᵐ L : ℝ ∂volume, L ≠ a := by rw [ae_iff]; simp
      have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 ≠ 0} :=
        (isClosed_singleton.measurableSet.preimage measurable_fst).compl
      have hm2 : MeasurableSet {p : ℝ × ℝ | p.2 ≠ a} :=
        (isClosed_singleton.measurableSet.preimage measurable_snd).compl
      exact ((Measure.ae_prod_iff_ae_ae hm1).mpr (h1.mono fun y hy => ae_of_all _ fun _ => hy)).and
        ((Measure.ae_prod_iff_ae_ae hm2).mpr (ae_of_all _ fun _ => h2))
    have hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) := by
      set U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≠ 0}
      have hU_open : IsOpen U := isOpen_ne.preimage continuous_fst
      have hK_cont : ContinuousOn (Function.uncurry K) U := by
        have hc1 : ContinuousOn (fun p : ℝ × ℝ => (4 : ℂ) ^ (-((p.1 : ℂ) * Complex.I))) U :=
          (Continuous.const_cpow (by fun_prop : Continuous fun p : ℝ × ℝ => -((p.1 : ℂ) * Complex.I)) (Or.inl (by norm_num))).continuousOn
        have hc2 : ContinuousOn (fun p : ℝ × ℝ => Complex.Gamma ((p.1 : ℂ) * Complex.I)) U := fun p hp => by
          have hne : ∀ m : ℕ, (p.1 : ℂ) * Complex.I ≠ -(m : ℂ) := fun m hm => by
            have := congrArg Complex.im hm; simp at this; exact hp this
          exact ((Complex.differentiableAt_Gamma _ hne).continuousAt.comp
            (g := Complex.Gamma) (f := fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.I)
            (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.I).continuousAt).continuousWithinAt
        have hc3 : ContinuousOn (fun p : ℝ × ℝ => (1 : ℂ) - Complex.exp (-((p.1 : ℂ) * Complex.I) * (p.2 : ℂ))) U :=
          (by fun_prop : Continuous fun p : ℝ × ℝ => (1 : ℂ) - Complex.exp (-((p.1 : ℂ) * Complex.I) * (p.2 : ℂ))).continuousOn
        have hc4 : ContinuousOn (fun p : ℝ × ℝ => (Δ : ℂ) ^ (-((p.1 : ℂ) * Complex.I))) U :=
          (Continuous.const_cpow (by fun_prop : Continuous fun p : ℝ × ℝ => -((p.1 : ℂ) * Complex.I)) (Or.inl (by exact_mod_cast hΔ.ne'))).continuousOn
        have hc5 : ContinuousOn (fun p : ℝ × ℝ => (B_neg p.2 : ℂ)) U :=
          (Complex.continuous_ofReal.comp (hBneg_cont.comp continuous_snd)).continuousOn
        exact (((hc1.mul hc2).mul hc3).mul hc4).mul hc5
      have hind : AEStronglyMeasurable (U.indicator (Function.uncurry K)) (volume.prod volume) :=
        (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
          (hK_cont.aestronglyMeasurable (μ := volume.prod volume) hU_open.measurableSet)
      refine hind.congr (hne0_ae.mono fun p hp => ?_)
      exact Set.indicator_of_mem (show p ∈ U from hp.1) _
    refine hdom_int.mono' hK_meas (hne0_ae.mono fun p ⟨hp1, hp2⟩ => ?_)
    dsimp only [Function.uncurry, K]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hnorm4 p.1, one_mul, hnormΔ p.1, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (hBneg_nn p.2)]
    have hh1_nn : 0 ≤ h₁ p.2 := by
      dsimp only [h₁]; split_ifs with hL
      · have hL0 : 0 < p.2 := lt_trans ha0 hL; have := uctAlphaFl_pos; positivity
      · rfl
    have hg1_nn : 0 ≤ g₁ p.1 := by dsimp only [g₁]; split_ifs <;> positivity
    have hg2_nn : 0 ≤ g₂ p.1 := by dsimp only [g₂]; split_ifs <;> positivity
    rcases le_or_gt |p.1| 1 with h1 | h1
    · rcases lt_or_gt_of_ne hp2 with hLa | hLa
      · rw [hBneg_zero p.2 hLa, mul_zero]
        exact add_nonneg (mul_nonneg hg1_nn hh1_nn) (mul_nonneg hg2_nn le_rfl)
      · have hG := norm_gamma_imag_abs_small hp1 h1
        have h1e := norm_one_sub_exp_neg_I_mul_le (p.1 * p.2)
        have harg : -((p.1 : ℂ) * Complex.I) * (p.2 : ℂ) = -(((p.1 * p.2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [harg]
        have hL0 : 0 < p.2 := lt_trans ha0 hLa
        have hB := hneg_le p.2 hLa.le
        have hy_pow : (1 / |p.1|) * |p.1| ^ (1 / 4 : ℝ) = |p.1| ^ (-(3 / 4 : ℝ)) := by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add (abs_pos.mpr hp1)]; congr 1; norm_num
        have hL_pow : p.2 ^ (1 / 4 : ℝ) * p.2 ^ (-(3 / 2 : ℝ)) = p.2 ^ (-(5 / 4 : ℝ)) := by
          rw [← Real.rpow_add hL0]; congr 1; norm_num
        have hmul_abs : |p.1 * p.2| ^ (1 / 4 : ℝ) = |p.1| ^ (1 / 4 : ℝ) * p.2 ^ (1 / 4 : ℝ) := by
          rw [abs_mul, abs_of_pos hL0, Real.mul_rpow (abs_nonneg _) hL0.le]
        rw [hmul_abs] at h1e
        have hmain : ‖Complex.Gamma ((p.1 : ℂ) * Complex.I)‖ *
            ‖(1 : ℂ) - Complex.exp (-(((p.1 * p.2 : ℝ) : ℂ) * Complex.I))‖ * B_neg p.2 ≤ g₁ p.1 * h₁ p.2 := by
          dsimp only [g₁, h₁]; rw [if_pos h1, if_pos hLa]
          calc ‖Complex.Gamma ((p.1 : ℂ) * Complex.I)‖ *
                ‖(1 : ℂ) - Complex.exp (-(((p.1 * p.2 : ℝ) : ℂ) * Complex.I))‖ * B_neg p.2
              ≤ (1 / |p.1|) * (2 * (|p.1| ^ (1 / 4 : ℝ) * p.2 ^ (1 / 4 : ℝ))) * (4 * uctAlphaFl * p.2 ^ (-(3 / 2 : ℝ))) :=
                mul_le_mul (mul_le_mul hG h1e (norm_nonneg _) (by positivity)) hB (hBneg_nn _) (by positivity)
            _ = (2 * ((1 / |p.1|) * |p.1| ^ (1 / 4 : ℝ))) * ((4 * uctAlphaFl) * (p.2 ^ (1 / 4 : ℝ) * p.2 ^ (-(3 / 2 : ℝ)))) := by ring
            _ = (2 * |p.1| ^ (-(3 / 4 : ℝ))) * (4 * uctAlphaFl * p.2 ^ (-(5 / 4 : ℝ))) := by rw [hy_pow, hL_pow]
        linarith only [hmain, mul_nonneg hg2_nn (hBneg_nn p.2)]
    · have hG := norm_gamma_imag_abs_large h1.le
      have h1e : ‖(1 : ℂ) - Complex.exp (-((p.1 : ℂ) * Complex.I) * (p.2 : ℂ))‖ ≤ 2 := by
        have hre : (-((p.1 : ℂ) * Complex.I) * (p.2 : ℂ)).re = 0 := by simp
        calc ‖(1 : ℂ) - Complex.exp (-((p.1 : ℂ) * Complex.I) * (p.2 : ℂ))‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-((p.1 : ℂ) * Complex.I) * (p.2 : ℂ))‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_one, Complex.norm_exp, hre, Real.exp_zero]
          _ = 2 := by norm_num
      have hmain : ‖Complex.Gamma ((p.1 : ℂ) * Complex.I)‖ *
          ‖(1 : ℂ) - Complex.exp (-((p.1 : ℂ) * Complex.I) * (p.2 : ℂ))‖ * B_neg p.2 ≤ g₂ p.1 * B_neg p.2 := by
        dsimp only [g₂]; rw [if_pos h1]
        calc ‖Complex.Gamma ((p.1 : ℂ) * Complex.I)‖ *
              ‖(1 : ℂ) - Complex.exp (-((p.1 : ℂ) * Complex.I) * (p.2 : ℂ))‖ * B_neg p.2
            ≤ (Real.sqrt (3 * π) * |p.1| ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 2) * |p.1|)) * 2 * B_neg p.2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul hG h1e (norm_nonneg _) (by positivity)) (hBneg_nn _)
          _ = (2 * Real.sqrt (3 * π) * |p.1| ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 2) * |p.1|)) * B_neg p.2 := by ring
      linarith only [hmain, mul_nonneg hg1_nn hh1_nn]
  -- Deduce integrability of `y ↦ 4^{-iy} Γ(iy) (T3m(1 - iy/c) - T3m 1) Δ^{-iy}` and swap integrals!
  have hInt_y : Integrable (fun y : ℝ => ∫ L : ℝ, K y L) := hK_prod_int.integral_prod_left
  have hTarget_eq : (fun y : ℝ => (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) *
      Complex.Gamma ((y : ℂ) * Complex.I) *
      (T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1) *
      (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))) =
      fun y : ℝ => -((c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ∫ L : ℝ, K y L := by
    funext y
    rw [hT3m_diff y]
    have hpull : ∫ L : ℝ, K y L =
        ((4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
          (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))) *
        ∫ L : ℝ, (1 - Complex.exp (-((y : ℂ) * Complex.I) * (L : ℂ))) * (B_neg L : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun L => ?_)
      dsimp only [K]; ring
    rw [hpull]; ring
  refine ⟨by rw [hTarget_eq]; exact hInt_y.const_mul _, ?_⟩
  -- Swap `∫ y, ∫ L, K y L = ∫ L, ∫ y, K y L`
  have hSwap := MeasureTheory.integral_integral_swap hK_prod_int
  have hInner : ∀ L : ℝ, ((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, K y L =
      (((Real.exp (-(4 * Δ)) - Real.exp (-(4 * Real.exp L * Δ))) * B_neg L : ℝ) : ℂ) := fun L => by
    by_cases hL : 0 ≤ L
    · have hpull : ∫ y : ℝ, K y L = (B_neg L : ℂ) * ∫ y : ℝ,
          (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
            (1 - Complex.exp (-((y : ℂ) * Complex.I) * (L : ℂ))) *
            (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only [K]; ring
      rw [hpull, ← mul_assoc, mul_comm (((1 / (2 * π) : ℝ) : ℂ)) (B_neg L : ℂ), mul_assoc,
        (pe3_mellin_identity hΔ hL).1, ← Complex.ofReal_mul, mul_comm]
    · push Not at hL
      have hB0 : B_neg L = 0 := hBneg_zero L (lt_trans hL ha0)
      simp [K, hB0]
  have hMellin_val : (((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) *
      Complex.Gamma ((y : ℂ) * Complex.I) *
      (T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1) *
      (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))).re =
      -(c ^ (-(1 / 3 : ℝ)) * ∫ L : ℝ, (Real.exp (-(4 * Δ)) - Real.exp (-(4 * Real.exp L * Δ))) * B_neg L) := by
    rw [hTarget_eq, integral_const_mul, hSwap]
    have hmul : ((1 / (2 * π) : ℝ) : ℂ) * (-((c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ∫ L : ℝ, ∫ y : ℝ, K y L) =
        -((c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ∫ L : ℝ, ((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, K y L := by
      rw [integral_const_mul]; ring
    rw [hmul]
    have hint_real : ∫ L : ℝ, ((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, K y L =
        (((∫ L : ℝ, (Real.exp (-(4 * Δ)) - Real.exp (-(4 * Real.exp L * Δ))) * B_neg L) : ℝ) : ℂ) := by
      simp_rw [hInner]; exact integral_complex_ofReal
    rw [hint_real, neg_mul, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
  -- Combine with `(T3m 1).re * exp(-(4 * Δ))`
  have hBexp_int : Integrable (fun L : ℝ => Real.exp (-(4 * Real.exp L * Δ)) * B_neg L) := by
    have hcont_be : Continuous (fun L : ℝ => Real.exp (-(4 * Real.exp L * Δ)) * B_neg L) :=
      (Real.continuous_exp.comp (((continuous_const.mul Real.continuous_exp).mul continuous_const).neg)).mul hBneg_cont
    refine hBneg_int.mono' hcont_be.aestronglyMeasurable (ae_of_all _ fun L => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hBneg_nn L))]
    have hexp1 : Real.exp (-(4 * Real.exp L * Δ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := mul_pos (Real.exp_pos L) hΔ; linarith only [this])
    calc Real.exp (-(4 * Real.exp L * Δ)) * B_neg L ≤ 1 * B_neg L := mul_le_mul_of_nonneg_right hexp1 (hBneg_nn L)
      _ = B_neg L := one_mul _
  have hcomb : (T3m 1).re * Real.exp (-(4 * Δ)) +
      (((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) *
        Complex.Gamma ((y : ℂ) * Complex.I) *
        (T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1) *
        (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))).re =
      c ^ (-(1 / 3 : ℝ)) * ∫ L : ℝ, Real.exp (-(4 * Real.exp L * Δ)) * B_neg L := by
    rw [hT3m1_re, hMellin_val]
    have hsub_int : ∫ L : ℝ, (Real.exp (-(4 * Δ)) - Real.exp (-(4 * Real.exp L * Δ))) * B_neg L =
        Real.exp (-(4 * Δ)) * (∫ L : ℝ, B_neg L) - ∫ L : ℝ, Real.exp (-(4 * Real.exp L * Δ)) * B_neg L := by
      have h1 : (fun L : ℝ => (Real.exp (-(4 * Δ)) - Real.exp (-(4 * Real.exp L * Δ))) * B_neg L) =
          fun L : ℝ => Real.exp (-(4 * Δ)) * B_neg L - Real.exp (-(4 * Real.exp L * Δ)) * B_neg L := by
        funext L; ring
      rw [h1, integral_sub (hBneg_int.const_mul _) hBexp_int, integral_const_mul]
    rw [hsub_int]; ring
  rw [hcomb]
  have hInt_pos_lb : (3 / 1280 : ℝ) * uctIfl 2 * Real.exp (-(4 * Real.exp 2 * Δ₁)) ≤
      ∫ L : ℝ, Real.exp (-(4 * Real.exp L * Δ)) * B_neg L := by
    have h1 : ∫ L in Icc (1 / 2 : ℝ) 2, Real.exp (-(4 * Real.exp L * Δ)) * B_neg L ≤
        ∫ L : ℝ, Real.exp (-(4 * Real.exp L * Δ)) * B_neg L :=
      setIntegral_le_integral hBexp_int (ae_of_all _ fun L => mul_nonneg (Real.exp_pos _).le (hBneg_nn L))
    have h2 : (3 / 1280 : ℝ) * uctIfl 2 * Real.exp (-(4 * Real.exp 2 * Δ₁)) ≤
        ∫ L in Icc (1 / 2 : ℝ) 2, Real.exp (-(4 * Real.exp L * Δ)) * B_neg L := by
      have hconst : ∫ _ in Icc (1 / 2 : ℝ) 2, (Real.exp (-(4 * Real.exp 2 * Δ₁)) * ((1 / 640 : ℝ) * uctIfl 2)) =
          (3 / 1280 : ℝ) * uctIfl 2 * Real.exp (-(4 * Real.exp 2 * Δ₁)) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
        simp only [smul_eq_mul]; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by simp)) hBexp_int.integrableOn
        measurableSet_Icc fun L hL => ?_
      have hexp_ge : Real.exp (-(4 * Real.exp 2 * Δ₁)) ≤ Real.exp (-(4 * Real.exp L * Δ)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1' : Real.exp L ≤ Real.exp 2 := Real.exp_le_exp.mpr hL.2
        have h2' : Real.exp L * Δ ≤ Real.exp 2 * Δ₁ := mul_le_mul h1' hΔ_le hΔ.le (Real.exp_pos 2).le
        linarith only [h2']
      have hIfl_pos : 0 < uctIfl 2 := by unfold uctIfl; exact mul_pos uctAlphaFl_pos (Real.rpow_pos_of_pos (by norm_num) _)
      exact mul_le_mul hexp_ge (hneg_lb L hL.1 hL.2) (by positivity) (Real.exp_pos _).le
    exact h2.trans h1
  calc ((3 / 1280 : ℝ) * uctIfl 2 * Real.exp (-(4 * Real.exp 2 * Δ₁))) * c ^ (-(1 / 3 : ℝ))
      = c ^ (-(1 / 3 : ℝ)) * ((3 / 1280 : ℝ) * uctIfl 2 * Real.exp (-(4 * Real.exp 2 * Δ₁))) := by ring
    _ ≤ c ^ (-(1 / 3 : ℝ)) * ∫ L : ℝ, Real.exp (-(4 * Real.exp L * Δ)) * B_neg L :=
        mul_le_mul_of_nonneg_left hInt_pos_lb (Real.rpow_nonneg hc0.le _)

/-! ### 3. Origin bounds for the floor terms `T₄⁺` and `T₄⁻` -/

/-- Global uniform and origin variation bounds for `ctWflMain Kfl c` and `ctWflRefl Kfl c`. -/
lemma ceT4_origin_bounds {Kfl : ℝ} (hKfl : 0 < Kfl) :
    ∃ C_fl C_fl_var c₀ : ℝ, 0 < C_fl ∧ 0 < C_fl_var ∧ 64 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      (∀ y : ℝ, ‖ctWflMain Kfl c (1 - ((y : ℂ) * Complex.I) / (c : ℂ))‖ ≤ C_fl ∧
        ‖ctWflRefl Kfl c (1 - ((y : ℂ) * Complex.I) / (c : ℂ))‖ ≤ C_fl) ∧
      (∀ y : ℝ, |y| ≤ c / 4 →
        ‖ctWflMain Kfl c (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - ctWflMain Kfl c 1‖ ≤
          C_fl_var * (|y| / c)) ∧
      (∀ y : ℝ, |y| ≤ c ^ (2 / 3 : ℝ) / 2 →
        ‖ctWflRefl Kfl c (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - ctWflRefl Kfl c 1‖ ≤
          C_fl_var * c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ)) := by
  obtain ⟨C_u, hCu, hUnif⟩ := hasU2_norm_liftSymbol_le_unif hasU2_uctSpos
  obtain ⟨Cpos, hCpos, hT4p⟩ := uct_ce_preedge_T4_pos
  obtain ⟨A, B, hA, hB, -, hTAB⟩ := (airySeedU2_sqForm (-1 / 4) 1 1).closed hasU2_uctSpos.continuousOn
  obtain ⟨CH_ab, hCH_ab⟩ := holder_sqrt0 (N1 := fun w => A ((ceCs : ℂ) * w)) (N2 := fun w => B ((ceCs : ℂ) * w))
    (hA.comp ((differentiable_const _).mul differentiable_id))
    (hB.comp ((differentiable_const _).mul differentiable_id)) ceCs_pos
  -- Lipschitz bound for `bsplineE1 ^ 4` on `‖z‖ ≤ 1/2`
  have hE1_diff : Differentiable ℂ (fun z : ℂ => bsplineE1 z ^ 4) := differentiable_bsplineE1.pow 4
  obtain ⟨L_b, hLb0, hLb⟩ := lip_ball (U := univ) isOpen_univ hE1_diff.differentiableOn (z0 := 0) (by simp)
  have hM_T0 : 0 ≤ ‖airyTwistedLaplaceC uctSpos 0‖ := norm_nonneg _
  have hE1_0 : bsplineE1 0 = 1 := bsplineE1_zero
  obtain ⟨c_δ, _, hcδ⟩ := FctSym.exists_rpow_neg_le (p := 1 / 6) (η := 8 / (ceCs * ceBeta1 * Kfl + 1)) (by norm_num)
    (by have := ceCs_pos; have := ceBeta1_pos; positivity)
  set C_fl_var : ℝ := max (4 * Cpos * C_u) (|CH_ab| + L_b * ‖airyTwistedLaplaceC uctSpos 0‖ + 1)
  refine ⟨C_u, C_fl_var, max c_δ 64, hCu, by positivity, le_max_right _ _, fun {c} hc => ?_⟩
  have hc64 : 64 ≤ c := (le_max_right _ _).trans hc
  have hcδ' : c_δ ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc64]
  set δ₀ : ℝ := ceBeta1 * Kfl * liftEps c / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; have := ceBeta1_pos; unfold liftEps; positivity
  have hcsδ_le1 : ceCs * δ₀ / 4 ≤ 1 := by
    dsimp only [δ₀]; unfold liftEps
    have hp : 0 < ceCs * ceBeta1 * Kfl := mul_pos (mul_pos ceCs_pos ceBeta1_pos) hKfl
    have hc13_16 : c ^ (-(1 / 3 : ℝ)) ≤ c ^ (-(1 / 6 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hc64]) (by norm_num)
    have h1 : ceCs * ceBeta1 * Kfl * c ^ (-(1 / 3 : ℝ)) ≤ ceCs * ceBeta1 * Kfl * (8 / (ceCs * ceBeta1 * Kfl + 1)) :=
      mul_le_mul_of_nonneg_left (hc13_16.trans (hcδ c hcδ')) hp.le
    have h2 : ceCs * ceBeta1 * Kfl * (8 / (ceCs * ceBeta1 * Kfl + 1)) ≤ 8 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith only [hp])]; nlinarith only [hp]
    have h3 : ceCs * ceBeta1 * Kfl * c ^ (-(1 / 3 : ℝ)) ≤ 8 := h1.trans h2
    have heq : ceCs * (ceBeta1 * Kfl * c ^ (-(1 / 3 : ℝ)) / 2) / 4 = (ceCs * ceBeta1 * Kfl * c ^ (-(1 / 3 : ℝ))) / 8 := by ring
    rw [heq]; linarith only [h3]
  refine ⟨fun y => ⟨?_, ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · -- Global bound for `ctWflMain`
    unfold ctWflMain
    have hre : 0 ≤ (((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (1 - ((y : ℂ) * Complex.I) / (c : ℂ))).re := by
      rw [Complex.re_ofReal_mul]; simp [Real.rpow_nonneg hc0.le]
    have h := hUnif 4 hδ₀_pos.le hre
    have hpow : (1 + |((((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (1 - ((y : ℂ) * Complex.I) / (c : ℂ))).im)|) ^ (-(5 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg ((((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (1 - ((y : ℂ) * Complex.I) / (c : ℂ))).im)]) (by norm_num)
    exact h.trans (mul_le_of_le_one_right hCu.le hpow)
  · -- Global bound for `ctWflRefl`
    unfold ctWflRefl ctWflMain
    have hre : 0 ≤ (((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (1 - (1 - ((y : ℂ) * Complex.I) / (c : ℂ)))).re := by
      rw [sub_sub_cancel, Complex.re_ofReal_mul]; simp
    have h := hUnif 4 hδ₀_pos.le hre
    have hpow : (1 + |((((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (1 - (1 - ((y : ℂ) * Complex.I) / (c : ℂ)))).im)|) ^ (-(5 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg ((((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (1 - (1 - ((y : ℂ) * Complex.I) / (c : ℂ)))).im)]) (by norm_num)
    exact h.trans (mul_le_of_le_one_right hCu.le hpow)
  · -- Origin variation for `ctWflMain` via `uct_ce_preedge_T4_pos` at `σ = 1`
    obtain ⟨_, _, _, hvar⟩ := hT4p hδ₀_pos hc0 one_pos one_pos
    have hτ : |-(y / c)| ≤ 1 / 4 := by
      rw [abs_neg, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]; linarith only [hy]
    have hv := hvar (-(y / c)) hτ
    have harg : ((1 : ℝ) : ℂ) + ((-(y / c) : ℝ) : ℂ) * Complex.I = 1 - ((y : ℂ) * Complex.I) / (c : ℂ) := by
      push_cast; ring
    have heq : ∀ ζ : ℂ, uctT4Pos δ₀ c 1 ζ = ctWflMain Kfl c ζ := fun ζ => by
      unfold uctT4Pos ctWflMain; simp [δ₀]
    rw [harg, heq, heq] at hv
    simp only [Complex.ofReal_one, div_one, abs_neg, abs_div, abs_of_pos hc0] at hv
    have h1_ub : (ctWflMain Kfl c 1).re ≤ C_u := by
      unfold ctWflMain
      have h := hUnif (δ₀ := δ₀) 4 hδ₀_pos.le (w := ((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * 1) (by simp [Real.rpow_nonneg hc0.le])
      simp only [mul_one, Complex.ofReal_im, abs_zero, add_zero, Real.one_rpow, mul_one] at h
      exact (Complex.re_le_norm _).trans (by simpa [δ₀] using h)
    calc ‖ctWflMain Kfl c (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - ctWflMain Kfl c 1‖
        ≤ 4 * Cpos * (|y| / c) * (ctWflMain Kfl c 1).re := hv
      _ ≤ 4 * Cpos * (|y| / c) * C_u := mul_le_mul_of_nonneg_left h1_ub (by positivity)
      _ = (4 * Cpos * C_u) * (|y| / c) := by ring
      _ ≤ C_fl_var * (|y| / c) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- Origin variation for `ctWflRefl` via `holder_sqrt0` + `lip_ball` on `liftMultiplier`
    set w : ℂ := ((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (((y : ℂ) * Complex.I) / (c : ℂ))
    have harg1 : ((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (1 - (1 - ((y : ℂ) * Complex.I) / (c : ℂ))) = w := by
      rw [sub_sub_cancel]
    have hwn : ‖w‖ = c ^ (-(2 / 3 : ℝ)) * |y| := by
      dsimp only [w]
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hc0.le _), Real.norm_eq_abs, Complex.norm_I, mul_one,
        Real.norm_of_nonneg hc0.le]
      have hpow : c ^ (1 / 3 : ℝ) / c = c ^ (-(2 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc0]; congr 1; norm_num
      rw [← mul_div_assoc, mul_comm (c ^ (1 / 3 : ℝ)) |y|, mul_div_assoc, hpow, mul_comm]
    have hwn_le : ‖w‖ ≤ 1 / 2 := by
      rw [hwn]
      have hpow : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero]
      calc c ^ (-(2 / 3 : ℝ)) * |y|
          ≤ c ^ (-(2 / 3 : ℝ)) * (c ^ (2 / 3 : ℝ) / 2) := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hc0.le _)
        _ = (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) / 2 := by ring
        _ = 1 / 2 := by rw [hpow]
    have hwn_sqrt : ‖w‖ ^ (1 / 2 : ℝ) = c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ) := by
      rw [hwn, Real.mul_rpow (Real.rpow_nonneg hc0.le _) (abs_nonneg y), ← Real.rpow_mul hc0.le]
      norm_num
    have hre_w : 0 ≤ w.re := by dsimp only [w]; rw [Complex.re_ofReal_mul]; simp
    have hmul_bd : ‖liftMultiplier δ₀ 4 w‖ ≤ 1 := by
      -- `liftMultiplier δ₀ 4 w = (bsplineE1 (δ₀ * w))^4`, and `‖liftMultiplier δ₀ 4 w‖ ≤ 1` on `Re w ≥ 0`
      exact norm_liftMultiplier_le_one hδ₀_pos.le 4 hre_w
    have hmul_sub : ‖liftMultiplier δ₀ 4 w - 1‖ ≤ L_b * ‖w‖ := by
      have hcsδ_nn : 0 ≤ ceCs * δ₀ / 4 := by have := ceCs_pos; positivity
      have hδw : ‖((ceCs * δ₀ / 4 : ℝ) : ℂ) * w - 0‖ ≤ 1 / 2 := by
        rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcsδ_nn]
        exact (mul_le_of_le_one_left (norm_nonneg w) hcsδ_le1).trans hwn_le
      have hlip := hLb (((ceCs * δ₀ / 4 : ℝ) : ℂ) * w) hδw
      rw [sub_zero, hE1_0, one_pow] at hlip
      have hmult_eq : liftMultiplier δ₀ 4 w = bsplineE1 (((ceCs * δ₀ / 4 : ℝ) : ℂ) * w) ^ 4 := by
        unfold liftMultiplier; norm_num
      rw [hmult_eq]
      refine hlip.trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcsδ_nn]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg w) hcsδ_le1) hLb0
    have hT_sub : ‖airyTwistedLaplaceC uctSpos ((ceCs : ℂ) * w) - airyTwistedLaplaceC uctSpos 0‖ ≤
        |CH_ab| * ‖w‖ ^ (1 / 2 : ℝ) := by
      have h1 := hTAB ((ceCs : ℂ) * w) (by rw [Complex.re_ofReal_mul]; exact mul_nonneg ceCs_pos.le hre_w)
      have h0 := hTAB 0 (by simp)
      have h2 := hCH_ab w hwn_le
      rw [h1, h0]
      simp only [mul_zero] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self CH_ab) (Real.rpow_nonneg (norm_nonneg w) _))
    have hwn_le_sqrt : ‖w‖ ≤ ‖w‖ ^ (1 / 2 : ℝ) := by
      rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
      · rw [← h0]; simp
      · simpa using Real.rpow_le_rpow_of_exponent_ge hpos (hwn_le.trans (by norm_num)) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    unfold ctWflRefl ctWflMain
    rw [harg1, sub_self, mul_zero]
    unfold liftSymbol
    have hmult0 : liftMultiplier δ₀ 4 0 = 1 := by
      unfold liftMultiplier; rw [mul_zero, hE1_0, one_pow]
    rw [hmult0, one_mul, mul_zero]
    have hsplit : liftMultiplier δ₀ 4 w * airyTwistedLaplaceC uctSpos ((ceCs : ℂ) * w) -
        airyTwistedLaplaceC uctSpos 0 =
        liftMultiplier δ₀ 4 w * (airyTwistedLaplaceC uctSpos ((ceCs : ℂ) * w) - airyTwistedLaplaceC uctSpos 0) +
        (liftMultiplier δ₀ 4 w - 1) * airyTwistedLaplaceC uctSpos 0 := by ring
    rw [hsplit]
    calc ‖liftMultiplier δ₀ 4 w * (airyTwistedLaplaceC uctSpos ((ceCs : ℂ) * w) - airyTwistedLaplaceC uctSpos 0) +
            (liftMultiplier δ₀ 4 w - 1) * airyTwistedLaplaceC uctSpos 0‖
        ≤ ‖liftMultiplier δ₀ 4 w‖ * ‖airyTwistedLaplaceC uctSpos ((ceCs : ℂ) * w) - airyTwistedLaplaceC uctSpos 0‖ +
            ‖liftMultiplier δ₀ 4 w - 1‖ * ‖airyTwistedLaplaceC uctSpos 0‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ 1 * (|CH_ab| * ‖w‖ ^ (1 / 2 : ℝ)) + (L_b * ‖w‖) * ‖airyTwistedLaplaceC uctSpos 0‖ :=
          add_le_add (mul_le_mul hmul_bd hT_sub (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_right hmul_sub (norm_nonneg _))
      _ ≤ |CH_ab| * ‖w‖ ^ (1 / 2 : ℝ) + (L_b * ‖airyTwistedLaplaceC uctSpos 0‖) * ‖w‖ ^ (1 / 2 : ℝ) := by
          rw [one_mul]
          have h2 : (L_b * ‖w‖) * ‖airyTwistedLaplaceC uctSpos 0‖ ≤ (L_b * ‖airyTwistedLaplaceC uctSpos 0‖) * ‖w‖ ^ (1 / 2 : ℝ) := by
            have := mul_le_mul_of_nonneg_left hwn_le_sqrt (mul_nonneg hLb0 (norm_nonneg (airyTwistedLaplaceC uctSpos 0)))
            linarith only [this]
          linarith only [h2]
      _ = (|CH_ab| + L_b * ‖airyTwistedLaplaceC uctSpos 0‖) * ‖w‖ ^ (1 / 2 : ℝ) := by ring
      _ ≤ C_fl_var * ‖w‖ ^ (1 / 2 : ℝ) := by
          gcongr
          have h1 : |CH_ab| + L_b * ‖airyTwistedLaplaceC uctSpos 0‖ + 1 ≤ C_fl_var := le_max_right _ _
          linarith only [h1]
      _ = C_fl_var * c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ) := by rw [hwn_sqrt]; ring

/-! ### 4. Global bound and leading `(iy)^{1/2}` expansion of `ceT1 h c (1 - iy/c)` -/

/-- Global uniform bound `‖ceT1 h c (1 - iy/c)‖ ≤ C_1g` for all `y ∈ ℝ` and `c ≥ c₀(K₄, h)`. -/
lemma ceT1_origin_global_bound {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ C_1g c₀ : ℝ, 0 < C_1g ∧ 64 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      ∀ y : ℝ, ‖ceT1 h c (1 - ((y : ℂ) * Complex.I) / (c : ℂ))‖ ≤ C_1g := by
  obtain ⟨C_seg, hCseg, hPsi_seg⟩ := fctPsiCE_segment_small_bound
  obtain ⟨C_ray, hCray, hPsi_ray⟩ := fctPsiCE_ray_ibp_bound
  obtain ⟨c_seg0, _, hPsi_seg_c⟩ := hPsi_seg hK4 h
  obtain ⟨c_ray0, _, hPsi_ray_c⟩ := hPsi_ray hK4 h
  obtain ⟨C_sp, c_sp0, hCsp, _, hT1sp⟩ := cePreEdge_T1sp_bound hK4 h
  obtain ⟨c_Nc0, _, hNc_facts⟩ := fctNcK_facts .ce hK4 h
  obtain ⟨c_Dc, hDc⟩ := fctDcomp_compDataK .ce hK4 (zeroPairBoundsK .ce h).alpha_le
  obtain ⟨c_w0, _, hwadm⟩ := ctWwarpK_ce_admissible_uncond hK4 h
  set C_1g : ℝ := 2 * |uctCAi| * max (C_seg * Real.sqrt 5) (2 * C_ray) + 2 * C_sp + 1
  refine ⟨C_1g, max (max (max c_seg0 c_ray0) (max c_sp0 c_Nc0)) (max (max c_Dc c_w0) 1000),
    by positivity, le_max_of_le_right (le_max_of_le_right (by norm_num)), fun {c} hc y => ?_⟩
  have hcseg' : c_seg0 ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcray' : c_ray0 ≤ c := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcsp' : c_sp0 ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcNc' : c_Nc0 ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcDc' : c_Dc ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hcw' : c_w0 ≤ c := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hc1000 : 1000 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := by linarith only [hc1000]
  have hc1 : 1 ≤ c := by linarith only [hc1000]
  obtain ⟨hNc_eq, hNc_lo, _, _⟩ := hNc_facts (-1) c (by simp [kindEps]) hcNc'
  have hDc_c := hDc (-1) c (by simp [kindEps]) hcDc'
  have hT1_cont : ContinuousOn (ceT1 h c) closedStrip := by
    have h1 := ((hwadm hcw').1.reflect).smul_real (-1)
    have heq : (fun ζ => ((-1 : ℝ) : ℂ) * ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c (1 - ζ)) =
        ceT1 h c := by funext ζ; unfold ceT1; push_cast; ring
    rw [← heq]; exact h1.toStripM1.cont
  set τ : ℝ := y / c
  have hlim : Tendsto (fun s : ℝ => ‖ceT1 h c (1 - ((s : ℂ) + (τ : ℂ) * Complex.I))‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖ceT1 h c (1 - ((y : ℂ) * Complex.I) / (c : ℂ))‖) := by
    have harg : (1 : ℂ) - ((y : ℂ) * Complex.I) / (c : ℂ) = 1 - ((0 : ℝ) : ℂ) - (τ : ℂ) * Complex.I := by
      dsimp only [τ]; push_cast; ring
    have hmem : (1 : ℂ) - ((y : ℂ) * Complex.I) / (c : ℂ) ∈ closedStrip := ⟨by simp, by simp⟩
    have hf : Tendsto (fun s : ℝ => (1 : ℂ) - ((s : ℂ) + (τ : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
        (𝓝[closedStrip] (1 - ((y : ℂ) * Complex.I) / (c : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc' : Continuous fun s : ℝ => (1 : ℂ) - ((s : ℂ) + (τ : ℂ) * Complex.I) := by fun_prop
        have := hc'.tendsto 0
        convert this.mono_left nhdsWithin_le_nhds using 2
        dsimp only [τ]; push_cast; ring
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
        exact ⟨by simp; linarith only [hs.2], by simp; linarith only [hs.1]⟩
    exact (continuous_norm.continuousAt.tendsto.comp ((hT1_cont _ hmem).tendsto.comp hf))
  refine le_of_tendsto hlim ?_
  have hr_pos : 0 < min (1 / 16 : ℝ) (c ^ (-(1 / 3 : ℝ))) := lt_min (by norm_num) (Real.rpow_pos_of_pos hc0 _)
  filter_upwards [Ioo_mem_nhdsGT hr_pos] with s hs
  have hs0 : 0 < s := hs.1
  have hs_le16 : s ≤ 1 / 16 := (hs.2.trans_le (min_le_left _ _)).le
  have hs_lec : s ≤ c ^ (-(1 / 3 : ℝ)) := (hs.2.trans_le (min_le_right _ _)).le
  set ζ : ℂ := 1 - ((s : ℂ) + (τ : ℂ) * Complex.I)
  have hζ_cl : ζ ∈ closedStrip := ⟨by simp [ζ]; linarith only [hs_le16], by simp [ζ]; linarith only [hs0]⟩
  have hζ_ne0 : ζ ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [ζ] at this; linarith only [this, hs_le16]
  have hζ_ne1 : ζ ≠ 1 := fun h0 => by have := congrArg Complex.re h0; simp [ζ] at this; linarith only [this, hs0]
  have h1ζ : 1 - ζ = (s : ℂ) + (τ : ℂ) * Complex.I := by dsimp only [ζ]; ring
  have hdec := cePreEdge_T1_split_decomp hc0 hDc_c hζ_cl hζ_ne0
    (by rw [h1ζ]; simp [hs0]) (by rw [h1ζ]; simp; linarith only [hs_le16])
  rw [hdec]
  -- Bound `ceT1Sp`
  have hsp : ‖ceT1Sp h c ζ‖ ≤ 2 * C_sp := by
    have h1 := hT1sp hcsp' ζ hζ_cl hζ_ne1 (by rw [h1ζ]; simp; linarith only [hs_le16])
    rw [h1ζ] at h1
    have hζim : |ζ.im| = |τ| := by simp [ζ]
    rw [hζim] at h1
    have hwn_le : ‖(s : ℂ) + (τ : ℂ) * Complex.I‖ ≤ 1 + |τ| := by
      have := Complex.norm_le_abs_re_add_abs_im ((s : ℂ) + (τ : ℂ) * Complex.I)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add] at this
      rw [abs_of_pos hs0] at this; linarith only [this, hs_le16]
    have hprod_le : (1 + |τ|) ^ (1 / 2 : ℝ) * Real.exp (-(π / 2) * |τ|) ≤ 2 := by
      have h1' : (1 + |τ|) ^ (1 / 2 : ℝ) ≤ 1 + |τ| := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg τ]) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have he : 1 + |τ| ≤ 2 * Real.exp ((π / 2) * |τ|) := by
        have := Real.add_one_le_exp ((π / 2) * |τ|); nlinarith only [this, Real.pi_gt_three, abs_nonneg τ]
      calc (1 + |τ|) ^ (1 / 2 : ℝ) * Real.exp (-(π / 2) * |τ|)
          ≤ (2 * Real.exp ((π / 2) * |τ|)) * Real.exp (-(π / 2) * |τ|) :=
            mul_le_mul_of_nonneg_right (h1'.trans he) (Real.exp_pos _).le
        _ = 2 := by rw [mul_assoc, ← Real.exp_add]; simp
    have hpow_le : ‖(s : ℂ) + (τ : ℂ) * Complex.I‖ ^ (1 / 2 : ℝ) ≤ (1 + |τ|) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hwn_le (by norm_num)
    have hc11 : c ^ (-(11 / 6 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    calc ‖ceT1Sp h c ζ‖
        ≤ C_sp * 1 * ((1 + |τ|) ^ (1 / 2 : ℝ) * Real.exp (-(π / 2) * |τ|)) := by
          refine h1.trans ?_
          rw [mul_assoc (C_sp * c ^ (-(11 / 6 : ℝ)))]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hc11 hCsp) (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ ≤ C_sp * 1 * 2 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = 2 * C_sp := by ring
  -- Bound `ceT1Main` via `qLamC ≤ 1`, `Nc ≥ 1/2`, and segment/ray bounds for `Ψ_c^{CE}`
  set w : ℂ := (s : ℂ) + ((|τ| : ℝ) : ℂ) * Complex.I
  have hPsi_eq : ‖fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (1 - ζ)‖ =
      ‖fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w‖ := by
    rw [h1ζ]
    rcases le_total 0 τ with hτ0 | hτ0
    · simp [w, abs_of_nonneg hτ0]
    · have heq : (s : ℂ) + (τ : ℂ) * Complex.I = starRingEnd ℂ w := by
        apply Complex.ext <;> simp [w, abs_of_nonpos hτ0]
      rw [heq, fctPsiK_conj .ce (fun z hz => hDc_c.conj z hz) (fun z hz => ctHGk_ce_conj (-1) hz)
        (by simp [w, hs0.le]) (by simp [w]; linarith only [hs_le16]), Complex.norm_conj]
  have hq_le1 : ‖qLamC c ζ‖ ≤ 1 := norm_qLamC_le hc0 (by simp [ζ]; linarith only [hs_le16]) hζ_ne0
  have hMain_bd : ‖ceT1Main h c ζ‖ ≤ 2 * |uctCAi| * (c ^ (1 / 6 : ℝ) *
      ‖fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w‖) := by
    unfold ceT1Main
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      hNc_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hNc_lo]), hPsi_eq]
    have hinv : (fctNcK .ce h (-1) c)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith only [hNc_lo])]; linarith only [hNc_lo]
    calc |uctCAi| * c ^ (1 / 6 : ℝ) / fctNcK .ce h (-1) c * ‖qLamC c ζ‖ * ‖fctPsiK .ce K4 (-1) c _ _ w‖
        ≤ (|uctCAi| * c ^ (1 / 6 : ℝ) * 2) * 1 * ‖fctPsiK .ce K4 (-1) c _ _ w‖ := by
          rw [div_eq_mul_inv]
          gcongr
      _ = 2 * |uctCAi| * (c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c _ _ w‖) := by ring
  have hPsi_ub : c ^ (1 / 6 : ℝ) *
      ‖fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w‖ ≤
      max (C_seg * Real.sqrt 5) (2 * C_ray) := by
    have hwn_sq : ‖w‖ ^ 2 = s ^ 2 + |τ| ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [w]; ring
    have hw_ne : w ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [w] at this; linarith only [this, hs0]
    rcases le_or_gt |τ| (4 * c ^ (-(1 / 3 : ℝ))) with hτ_sm | hτ_lg
    · have hw5 : ‖w‖ ≤ 5 * c ^ (-(1 / 3 : ℝ)) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [hwn_sq]
        have h1 := pow_le_pow_left₀ hs0.le hs_lec 2
        have h2 := pow_le_pow_left₀ (abs_nonneg τ) hτ_sm 2
        nlinarith only [h1, h2]
      have hseg := hPsi_seg_c hcseg' (w := w) (by simp [w, hs0.le]) (by simp [w]; linarith only [hs_le16]) hw_ne hw5
      have hcw5 : c ^ (1 / 3 : ℝ) * ‖w‖ ≤ 5 := by
        have h1 := mul_le_mul_of_nonneg_left hw5 (Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)).le
        have heq : c ^ (1 / 3 : ℝ) * (5 * c ^ (-(1 / 3 : ℝ))) = 5 := by
          rw [mul_comm, mul_assoc, ← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero, mul_one]
        linarith only [h1, heq]
      have hsq5 : (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (1 / 2 : ℝ) ≤ Real.sqrt 5 := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hcw5
      exact (hseg.trans (mul_le_mul_of_nonneg_left hsq5 hCseg.le)).trans (le_max_left _ _)
    · have hray := hPsi_ray_c hcray' hs0 (by linarith only [hs_le16]) (abs_nonneg τ)
        (Or.inr ⟨hs_lec.trans (by linarith only [Real.rpow_pos_of_pos hc0 (-(1 / 3 : ℝ))]), hτ_lg.le⟩)
      refine le_trans ?_ (le_max_right _ _)
      rcases le_or_gt |τ| 1 with hτ1 | hτ1
      · have h1 := hray.1 hτ1
        have hcw1 : 1 ≤ c ^ (1 / 3 : ℝ) * ‖w‖ := by
          have hτw : |τ| ≤ ‖w‖ := by
            calc |τ| = |w.im| := by simp [w]
              _ ≤ ‖w‖ := Complex.abs_im_le_norm w
          have h2 := mul_le_mul_of_nonneg_left (hτ_lg.le.trans hτw) (Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)).le
          have heq : c ^ (1 / 3 : ℝ) * (4 * c ^ (-(1 / 3 : ℝ))) = 4 := by
            rw [mul_comm, mul_assoc, ← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero, mul_one]
          linarith only [h2, heq]
        have hpow := Real.rpow_le_one_of_one_le_of_nonpos hcw1 (by norm_num : -(5 / 2 : ℝ) ≤ 0)
        exact (h1.trans (mul_le_mul_of_nonneg_left hpow hCray.le)).trans (by linarith only [hCray])
      · have h1 := hray.2 hτ1.le
        have hc56 : c ^ (-(5 / 6 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
        have hye : (1 + |τ|) ^ (3 / 2 : ℝ) * Real.exp (-(π * |τ|)) ≤ 2 := by
          have hsq : (1 + |τ|) ^ (3 / 2 : ℝ) ≤ (1 + |τ|) ^ 2 := by
            have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hτ1] : (1 : ℝ) ≤ 1 + |τ|) (by norm_num : (3 / 2 : ℝ) ≤ 2)
            rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
          have hexp : (1 + |τ|) ^ 2 ≤ 2 * Real.exp (π * |τ|) := by
            have hlin : 1 + |τ| ≤ 2 * |τ| := by linarith only [hτ1]
            have h2 := Real.add_one_le_exp ((π / 2) * |τ|)
            have h3 : (2 * |τ|) ^ 2 ≤ (2 * Real.exp ((π / 2) * |τ|) / Real.sqrt 2) ^ 2 := by
              refine pow_le_pow_left₀ (by linarith only [hτ1]) ?_ 2
              have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
                refine le_of_sq_le_sq ?_ (by norm_num); rw [Real.sq_sqrt (by norm_num)]; norm_num
              rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
              nlinarith only [h2, hs2, Real.pi_gt_three, hτ1]
            have he2 : Real.exp ((π / 2) * |τ|) ^ 2 = Real.exp (π * |τ|) := by
              rw [_root_.sq, ← Real.exp_add]; congr 1; ring
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), he2] at h3
            have h4 := pow_le_pow_left₀ (by linarith only [hτ1]) hlin 2
            linarith only [h3, h4]
          calc (1 + |τ|) ^ (3 / 2 : ℝ) * Real.exp (-(π * |τ|))
              ≤ (2 * Real.exp (π * |τ|)) * Real.exp (-(π * |τ|)) :=
                mul_le_mul_of_nonneg_right (hsq.trans hexp) (Real.exp_pos _).le
            _ = 2 := by rw [mul_assoc, ← Real.exp_add]; simp
        calc c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c _ _ w‖
            ≤ C_ray * c ^ (-(5 / 6 : ℝ)) * ((1 + |τ|) ^ (3 / 2 : ℝ) * Real.exp (-(π * |τ|))) := by
              simpa [mul_assoc] using h1
          _ ≤ C_ray * 1 * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hc56 hCray.le) hye (by positivity) (by positivity)
          _ = 2 * C_ray := by ring
  calc ‖ceT1Main h c ζ + ceT1Sp h c ζ‖
      ≤ ‖ceT1Main h c ζ‖ + ‖ceT1Sp h c ζ‖ := norm_add_le _ _
    _ ≤ 2 * |uctCAi| * max (C_seg * Real.sqrt 5) (2 * C_ray) + 2 * C_sp :=
        add_le_add (hMain_bd.trans (mul_le_mul_of_nonneg_left hPsi_ub (by positivity))) hsp
    _ ≤ C_1g := by dsimp only [C_1g]; linarith

/-- Real strictly positive leading coefficient of `ceT1 h c (1 - iy/c)` in front of `c^{-1/3} (iy)^{1/2}`. -/
noncomputable def ceT1LeadCoef {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c : ℝ) : ℝ :=
  (|uctCAi| / fctNcK .ce h (-1) c) * (qLamC c 1).re * (π ^ 2 / 6) *
    (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c 0).re

/-- Near-zero asymptotic of `fctWarpAK .ce K4 (-1) c L1 α t` on `t ∈ strip`, `‖t‖ ≤ 1/16`:
`‖fctWarpAK t - ((π^2 / 12) * (D 0).re) * t^{-1/2}‖ ≤ C_A1 * ‖t‖^{1/2}`. -/
private lemma fctWarpAK_near_zero_asymp {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ C_A1 c₀ : ℝ, 0 < C_A1 ∧ 64 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      let L1 := fctWarpL1K .ce h (-1) c
      let α := fctWarpAlphaK .ce h (-1) c
      let D0 := (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c 0).re
      ∀ {t : ℂ}, t ∈ strip → ‖t‖ ≤ 1 / 16 →
        ‖fctWarpAK .ce K4 (-1) c L1 α t - (((π ^ 2 / 12 * D0 : ℝ) : ℂ) * t ^ (-(1 / 2 : ℂ)))‖ ≤
          C_A1 * ‖t‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C_gD, c_D, hCgD, hcD64, hD_bd⟩ := fctDcompK_ce_near_one_and_deriv hK4 h
  obtain ⟨c_Dc, hDc⟩ := fctDcomp_compDataK .ce hK4 (zeroPairBoundsK .ce h).alpha_le
  obtain ⟨c_L1, _, hL1_bds⟩ := fctWarpL1K_ce_bounds hK4 h
  obtain ⟨C_φ8, hCφ8, hφ8⟩ := FctPhiKill.norm_phiPQ_le 8 8
  obtain ⟨C_oh, hCoh0, hCoh⟩ := norm_deriv_outerH_le_strip
  -- Lipschitz bound for `z ↦ (1 - z)^{-1/2}` on `closedBall 0 (1/2)`
  have h1z_diff : DifferentiableOn ℂ (fun z : ℂ => (1 - z) ^ (-(1 / 2 : ℂ))) (ball 0 (3 / 4)) := fun z hz => by
    have hre : 0 < (1 - z).re := by
      have h1 : ‖z‖ < 3 / 4 := by simpa [Metric.mem_ball] using hz
      have h2 := (Complex.abs_re_le_norm z).trans h1.le
      simp only [Complex.sub_re, Complex.one_re]; linarith only [(abs_le.mp h2).2]
    exact (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const (Or.inl hre)).differentiableWithinAt
  obtain ⟨L_1z, hL1z0, hL1z⟩ := lip_ball (U := ball 0 (3 / 4)) isOpen_ball h1z_diff (z0 := 0)
    (closedBall_subset_ball (by norm_num))
  -- Lipschitz bound for `z ↦ (z / sin z)^2` on `ball 0 1` via `sin z - z`
  have hsin_sub : ∀ u : ℂ, ‖u‖ ≤ 1 / 4 → ‖Complex.sin u - u‖ ≤ 2 * ‖u‖ ^ 3 := fun u hu => by
    have hcos_sub : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖Complex.cos z - 1‖ ≤ 2 * ‖z‖ ^ 2 := fun z hz => by
      have hsin_bd : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → ‖Complex.sin w‖ ≤ 2 * ‖w‖ := fun w hw => by
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := Complex.sin)
          (s := closedBall (0 : ℂ) (1 / 4)) (C := 2)
          (fun x _ => Complex.differentiable_sin x)
          (fun x hx => by
            rw [Complex.deriv_sin, Complex.cos, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
            have hxn : ‖x‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hx
            have him : |x.im| ≤ 1 / 4 := (Complex.abs_im_le_norm x).trans hxn
            have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
              have hinv : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
                have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith only [this]
              rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hinv
              exact hinv.trans (by norm_num)
            have he1 : Real.exp (-x.im) ≤ 2 := (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp him).1])).trans hexp14
            have he2 : Real.exp x.im ≤ 2 := (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp him).2])).trans hexp14
            have htri : ‖Complex.exp (x * Complex.I) + Complex.exp (-x * Complex.I)‖ ≤ 4 := by
              calc ‖Complex.exp (x * Complex.I) + Complex.exp (-x * Complex.I)‖
                  ≤ ‖Complex.exp (x * Complex.I)‖ + ‖Complex.exp (-x * Complex.I)‖ := norm_add_le _ _
                _ = Real.exp (-x.im) + Real.exp x.im := by rw [Complex.norm_exp, Complex.norm_exp]; simp
                _ ≤ 4 := by linarith only [he1, he2]
            linarith only [htri])
          (convex_closedBall _ _) (mem_closedBall_self (by norm_num)) (by simpa [Metric.mem_closedBall] using hw)
        simpa [Complex.sin_zero] using hmvt
      -- Integrate `deriv cos = -sin` from `0` to `z`
      have hpath : Complex.cos z - 1 = ∫ r in (0 : ℝ)..1, -(Complex.sin ((r : ℂ) * z)) * z := by
        have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ => Complex.cos ((t : ℂ) * z)) (-(Complex.sin ((r : ℂ) * z)) * z) r := fun r _ => by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z r := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const z
          refine ((Complex.hasDerivAt_cos ((r : ℂ) * z)).scomp r h1).congr_deriv ?_
          simp [smul_eq_mul]; ring
        have hint : IntervalIntegrable (fun r : ℝ => -(Complex.sin ((r : ℂ) * z)) * z) volume 0 1 :=
          (by fun_prop : Continuous fun r : ℝ => -(Complex.sin ((r : ℂ) * z)) * z).intervalIntegrable _ _
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        simpa [Complex.cos_zero] using hftc.symm
      rw [hpath, intervalIntegral.integral_of_le zero_le_one]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom : IntervalIntegrable (fun r : ℝ => (2 * ‖z‖ ^ 2) * r) volume 0 1 :=
        (by fun_prop : Continuous fun r : ℝ => (2 * ‖z‖ ^ 2) * r).intervalIntegrable _ _
      have hle := setIntegral_mono_on
        ((by fun_prop : Continuous fun r : ℝ => ‖-(Complex.sin ((r : ℂ) * z)) * z‖).integrableOn_Ioc) hdom.1 measurableSet_Ioc fun r hr => by
        rw [norm_mul, norm_neg]
        have hrn : ‖(r : ℂ) * z‖ ≤ 1 / 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
          exact (mul_le_of_le_one_left (norm_nonneg z) hr.2).trans hz
        have hsb := hsin_bd ((r : ℂ) * z) hrn
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le] at hsb
        calc ‖Complex.sin ((r : ℂ) * z)‖ * ‖z‖ ≤ (2 * (r * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right hsb (norm_nonneg z)
          _ = (2 * ‖z‖ ^ 2) * r := by ring
      conv_rhs at hle => rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul, integral_id]
      exact hle.trans (by have := sq_nonneg ‖z‖; linarith)
    have hpath : Complex.sin u - u = ∫ r in (0 : ℝ)..1, (Complex.cos ((r : ℂ) * u) - 1) * u := by
      have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Complex.sin ((t : ℂ) * u) - (t : ℂ) * u)
            ((Complex.cos ((r : ℂ) * u) - 1) * u) r := fun r _ => by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * u) u r := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const u
        have h2 := (Complex.hasDerivAt_sin ((r : ℂ) * u)).scomp r h1
        refine (h2.sub h1).congr_deriv ?_
        simp [smul_eq_mul]; ring
      have hint : IntervalIntegrable (fun r : ℝ => (Complex.cos ((r : ℂ) * u) - 1) * u) volume 0 1 :=
        (by fun_prop : Continuous fun r : ℝ => (Complex.cos ((r : ℂ) * u) - 1) * u).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simpa [Complex.sin_zero] using hftc.symm
    rw [hpath, intervalIntegral.integral_of_le zero_le_one]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom : IntervalIntegrable (fun r : ℝ => (2 * ‖u‖ ^ 3) * r ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun r : ℝ => (2 * ‖u‖ ^ 3) * r ^ 2).intervalIntegrable _ _
    have hle := setIntegral_mono_on
      ((by fun_prop : Continuous fun r : ℝ => ‖(Complex.cos ((r : ℂ) * u) - 1) * u‖).integrableOn_Ioc) hdom.1 measurableSet_Ioc fun r hr => by
      rw [norm_mul]
      have hrn : ‖(r : ℂ) * u‖ ≤ 1 / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg u) hr.2).trans hu
      have hcb := hcos_sub ((r : ℂ) * u) hrn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le] at hcb
      calc ‖Complex.cos ((r : ℂ) * u) - 1‖ * ‖u‖ ≤ (2 * (r * ‖u‖) ^ 2) * ‖u‖ := mul_le_mul_of_nonneg_right hcb (norm_nonneg u)
        _ = (2 * ‖u‖ ^ 3) * r ^ 2 := by ring
    conv_rhs at hle => rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul, integral_pow]
    exact hle.trans (by have := pow_nonneg (norm_nonneg u) 3; norm_num; linarith)
  -- Lipschitz bound for `outerH` near `0`: `‖outerH t‖ ≤ C_oh * ‖t‖` on `t ∈ strip`, `‖t‖ ≤ 1/16`
  have hOH_lip : ∀ t : ℂ, t ∈ strip → ‖t‖ ≤ 1 / 16 → ‖outerH t‖ ≤ C_oh * ‖t‖ := fun t ht htn => by
    have hlim : Tendsto (fun ε : ℝ => ‖outerH t - outerH ((ε : ℂ) * t)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖outerH t‖) := by
      have hc : ContinuousOn outerHbar closedStrip := continuousOn_outerHbar
      have hmem0 : (0 : ℂ) ∈ closedStrip := ⟨by norm_num, by norm_num⟩
      have hf : Tendsto (fun ε : ℝ => (ε : ℂ) * t) (𝓝[>] (0 : ℝ)) (𝓝[closedStrip] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h1 : Continuous fun ε : ℝ => (ε : ℂ) * t := by fun_prop
          simpa using h1.tendsto 0 |>.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
          exact ⟨by rw [Complex.re_ofReal_mul]; exact mul_nonneg hε.1.le ht.1.le,
            by rw [Complex.re_ofReal_mul]; exact (mul_le_of_le_one_left ht.1.le hε.2.le).trans ht.2.le⟩
      have h0 := ((hc 0 hmem0).tendsto.comp hf)
      rw [outerHbar_zero] at h0
      have hcongr : (fun ε : ℝ => ‖outerH t - outerH ((ε : ℂ) * t)‖) =ᶠ[𝓝[>] (0 : ℝ)]
          fun ε : ℝ => ‖outerH t - outerHbar ((ε : ℂ) * t)‖ := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
        have hεt : (ε : ℂ) * t ∈ strip :=
          ⟨by rw [Complex.re_ofReal_mul]; exact mul_pos hε.1 ht.1,
           by rw [Complex.re_ofReal_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left ht.1.le hε.2.le) ht.2⟩
        rw [outerHbar_of_mem_strip hεt]
      have hlim2 : Tendsto (fun ε : ℝ => ‖outerH t - outerHbar ((ε : ℂ) * t)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖outerH t - 0‖) :=
        continuous_norm.continuousAt.tendsto.comp (tendsto_const_nhds.sub h0)
      rw [sub_zero] at hlim2
      exact hlim2.congr' hcongr.symm
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    set S : Set ℂ := {z : ℂ | ε * t.re ≤ z.re ∧ z.re ≤ 1 / 2}
    have hconv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      have h1a := mul_le_mul_of_nonneg_left hx.1 ha
      have h1b := mul_le_mul_of_nonneg_left hy.1 hb
      have h2a := mul_le_mul_of_nonneg_left hx.2 ha
      have h2b := mul_le_mul_of_nonneg_left hy.2 hb
      exact ⟨by
          simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
          calc ε * t.re = (a + b) * (ε * t.re) := by rw [hab, one_mul]
            _ = a * (ε * t.re) + b * (ε * t.re) := by ring
            _ ≤ a * x.re + b * y.re := add_le_add h1a h1b,
        by
          simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
          calc a * x.re + b * y.re ≤ a * (1 / 2) + b * (1 / 2) := add_le_add h2a h2b
            _ = (a + b) * (1 / 2) := by ring
            _ = 1 / 2 := by rw [hab, one_mul]⟩
    have hS_sub : S ⊆ strip := fun z hz =>
      ⟨lt_of_lt_of_le (mul_pos hε.1 ht.1) hz.1, lt_of_le_of_lt hz.2 (by norm_num)⟩
    have ht_S : t ∈ S := ⟨by nlinarith only [hε.2, ht.1], (Complex.re_le_norm t).trans (htn.trans (by norm_num))⟩
    have hεt_S : (ε : ℂ) * t ∈ S := ⟨by rw [Complex.re_ofReal_mul],
      by rw [Complex.re_ofReal_mul]; exact (mul_le_of_le_one_left ht.1.le (by linarith only [hε.2])).trans ((Complex.re_le_norm t).trans (htn.trans (by norm_num)))⟩
    have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => differentiableOn_outerH.differentiableAt (isOpen_strip.mem_nhds (hS_sub hz)))
      (fun z hz => hCoh z (hS_sub hz)) hεt_S ht_S
    have hsub : ‖t - (ε : ℂ) * t‖ = (1 - ε) * ‖t‖ := by
      rw [show t - (ε : ℂ) * t = ((1 - ε : ℝ) : ℂ) * t by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hε.2])]
    rw [hsub] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg t) (by linarith only [hε.1])) hCoh0)
  -- Constants for the combined error
  set C_H1 : ℝ := 120 * (1 + C_oh * Real.exp (C_oh / 16) + L_1z) + 1
  set C_S : ℝ := 10 + 4 * C_φ8
  set C_A1 : ℝ := (π ^ 2 / 12) * (11 / 10) * C_H1 + (π ^ 2 / 12) * (2 * C_gD) * (1 + C_H1) +
    C_S * (11 / 10) * (1 + C_H1) + 1
  refine ⟨C_A1, max (max (max c_D c_Dc) c_L1) 64, by positivity, le_max_right _ _, fun {c} hc => ?_⟩
  have hcD' : c_D ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcDc' : c_Dc ≤ c := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcL1' : c_L1 ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc64 : 64 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc64]
  have hc1 : 1 ≤ c := by linarith only [hc64]
  obtain ⟨hD_cs, hD_deriv, hD_real⟩ := hD_bd hcD'
  have hDc_c := hDc (-1) c (by simp [kindEps]) hcDc'
  obtain ⟨hL1_lo, hL1_hi, _, _⟩ := hL1_bds hcL1'
  intro L1 α D0 t ht htn
  set D := fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c
  have hD0_real := hD_real 0 le_rfl zero_le_one
  simp only [Complex.ofReal_zero] at hD0_real
  have hD0_eq : D 0 = ((D 0).re : ℂ) := Complex.ext rfl (by simp [D, hD0_real.1])
  have ht_ne : t ≠ 0 := fun h0 => by rw [h0] at ht; exact lt_irrefl 0 ht.1
  have htn_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne
  -- (a) `‖(stripG t + L1 * phiKill a t) - (π^2 / 12) * t^2‖ ≤ C_S * ‖t‖^4`
  have hS_sub : ‖(stripG t + (L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) t) - ((π ^ 2 / 12 : ℝ) : ℂ) * t ^ 2‖ ≤
      C_S * ‖t‖ ^ 4 := by
    have hsg := stripG_sub_le (htn.trans (by norm_num))
    have hφ := hφ8 (a := c ^ (-(1 / 12 : ℝ))) (Real.rpow_pos_of_pos hc0 _) ht.1.le
    have hpow8 : (‖t‖ / c ^ (-(1 / 12 : ℝ))) ^ 8 = c ^ (2 / 3 : ℝ) * ‖t‖ ^ 8 := by
      rw [div_pow, ← Real.rpow_natCast (c ^ (-(1 / 12 : ℝ))) 8, ← Real.rpow_mul hc0.le,
        show -(1 / 12 : ℝ) * ((8 : ℕ) : ℝ) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hc0.le, div_inv_eq_mul, mul_comm]
    have hL1φ : ‖(L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) t‖ ≤ 4 * C_φ8 * ‖t‖ ^ 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hL1_lo, Real.rpow_pos_of_pos hc0 (-(2 / 3 : ℝ))])]
      have h1 : ‖phiKill (c ^ (-(1 / 12 : ℝ))) t‖ ≤ C_φ8 * (c ^ (2 / 3 : ℝ) * ‖t‖ ^ 8) := by
        unfold phiKill; exact hφ.trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans_eq hpow8) hCφ8)
      have hpow_c : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero]
      have ht84 : ‖t‖ ^ 8 ≤ ‖t‖ ^ 4 := by
        have hle1 : ‖t‖ ≤ 1 := htn.trans (by norm_num)
        calc ‖t‖ ^ 8 = ‖t‖ ^ 4 * ‖t‖ ^ 4 := by ring
          _ ≤ ‖t‖ ^ 4 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg t) hle1) (by positivity)
          _ = ‖t‖ ^ 4 := mul_one _
      calc L1 * ‖phiKill (c ^ (-(1 / 12 : ℝ))) t‖
          ≤ (4 * c ^ (-(2 / 3 : ℝ))) * (C_φ8 * (c ^ (2 / 3 : ℝ) * ‖t‖ ^ 8)) :=
            mul_le_mul (show L1 ≤ 4 * c ^ (-(2 / 3 : ℝ)) from hL1_hi) h1 (norm_nonneg _) (by positivity)
        _ = 4 * C_φ8 * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * ‖t‖ ^ 8 := by ring
        _ = 4 * C_φ8 * ‖t‖ ^ 8 := by rw [hpow_c, mul_one]
        _ ≤ 4 * C_φ8 * ‖t‖ ^ 4 := mul_le_mul_of_nonneg_left ht84 (by positivity)
    have hre : (stripG t + (L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) t) - ((π ^ 2 / 12 : ℝ) : ℂ) * t ^ 2 =
        (stripG t - (π ^ 2 / 12 : ℂ) * t ^ 2) + (L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) t := by push_cast; ring
    rw [hre]
    calc ‖(stripG t - (π ^ 2 / 12 : ℂ) * t ^ 2) + (L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) t‖
        ≤ ‖stripG t - (π ^ 2 / 12 : ℂ) * t ^ 2‖ + ‖(L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) t‖ := norm_add_le _ _
      _ ≤ 10 * ‖t‖ ^ 4 + 4 * C_φ8 * ‖t‖ ^ 4 := add_le_add hsg hL1φ
      _ = C_S * ‖t‖ ^ 4 := by dsimp only [C_S]; ring
  -- (b) `‖D t - D 0‖ ≤ 2 * C_gD * ‖t‖` (MVT from `ε t` to `t` as `ε → 0⁺`)
  have hD_sub : ‖D t - D 0‖ ≤ 2 * C_gD * ‖t‖ := by
    have hD_cont : ContinuousOn D closedStrip := hDc_c.cont
    have hlim : Tendsto (fun ε : ℝ => ‖D t - D ((ε : ℂ) * t)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖D t - D 0‖) := by
      have hf : Tendsto (fun ε : ℝ => (ε : ℂ) * t) (𝓝[>] (0 : ℝ)) (𝓝[closedStrip] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h1 : Continuous fun ε : ℝ => (ε : ℂ) * t := by fun_prop
          simpa using h1.tendsto 0 |>.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
          exact ⟨by rw [Complex.re_ofReal_mul]; exact mul_nonneg hε.1.le ht.1.le,
            by rw [Complex.re_ofReal_mul]; exact (mul_le_of_le_one_left ht.1.le hε.2.le).trans ht.2.le⟩
      exact continuous_norm.continuousAt.tendsto.comp (tendsto_const_nhds.sub ((hD_cont 0 ⟨by norm_num, by norm_num⟩).tendsto.comp hf))
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    set S : Set ℂ := {z : ℂ | ε * t.re ≤ z.re ∧ z.re ≤ 1 / 2}
    have hconv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      have h1a := mul_le_mul_of_nonneg_left hx.1 ha
      have h1b := mul_le_mul_of_nonneg_left hy.1 hb
      have h2a := mul_le_mul_of_nonneg_left hx.2 ha
      have h2b := mul_le_mul_of_nonneg_left hy.2 hb
      exact ⟨by
          simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
          calc ε * t.re = (a + b) * (ε * t.re) := by rw [hab, one_mul]
            _ = a * (ε * t.re) + b * (ε * t.re) := by ring
            _ ≤ a * x.re + b * y.re := add_le_add h1a h1b,
        by
          simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
          calc a * x.re + b * y.re ≤ a * (1 / 2) + b * (1 / 2) := add_le_add h2a h2b
            _ = (a + b) * (1 / 2) := by ring
            _ = 1 / 2 := by rw [hab, one_mul]⟩
    have hS_sub : S ⊆ strip := fun z hz => ⟨lt_of_lt_of_le (mul_pos hε.1 ht.1) hz.1, lt_of_le_of_lt hz.2 (by norm_num)⟩
    have hD_diff : DifferentiableOn ℂ D strip := hDc_c.hol
    have ht_S : t ∈ S := ⟨by nlinarith only [hε.2, ht.1], (Complex.re_le_norm t).trans (htn.trans (by norm_num))⟩
    have hεt_S : (ε : ℂ) * t ∈ S := ⟨by rw [Complex.re_ofReal_mul],
      by rw [Complex.re_ofReal_mul]; exact (mul_le_of_le_one_left ht.1.le (by linarith only [hε.2])).trans ((Complex.re_le_norm t).trans (htn.trans (by norm_num)))⟩
    have hc14 : c ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hD_diff.differentiableAt (isOpen_strip.mem_nhds (hS_sub hz)))
      (fun z hz => (hD_deriv z (hS_sub hz)).2.trans (mul_le_of_le_one_right (by positivity) hc14)) hεt_S ht_S
    have hsub : ‖t - (ε : ℂ) * t‖ = (1 - ε) * ‖t‖ := by
      rw [show t - (ε : ℂ) * t = ((1 - ε : ℝ) : ℂ) * t by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hε.2])]
    rw [hsub] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg t) (by linarith only [hε.1])) (by positivity))
  -- (c) `‖ctHGk .ce (-1) t - t^{-5/2}‖ ≤ C_H1 * ‖t‖^{-3/2}`
  have hHG_sub : ‖ctHGk .ce (-1) t - t ^ (-(5 / 2 : ℂ))‖ ≤ C_H1 * ‖t‖ ^ (-(3 / 2 : ℝ)) := by
    rw [ctHGk_ce_strip_eq ht]
    set u : ℂ := (π : ℂ) * t / 2
    have hun : ‖u‖ = π / 2 * ‖t‖ := by
      dsimp only [u]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        show ‖(2 : ℂ)‖ = 2 by norm_num]; ring
    have hun_le : ‖u‖ ≤ 1 / 4 := by rw [hun]; nlinarith only [Real.pi_lt_four, htn, norm_nonneg t]
    have hu_ne : u ≠ 0 := by dsimp only [u]; exact div_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) ht_ne) two_ne_zero
    have hsin_diff := hsin_sub u hun_le
    have hsin_lb : ‖u‖ / 2 ≤ ‖Complex.sin u‖ := by
      have h1 : ‖u‖ - ‖Complex.sin u‖ ≤ ‖u - Complex.sin u‖ := norm_sub_norm_le u (Complex.sin u)
      rw [norm_sub_rev] at h1
      have h2 : 2 * ‖u‖ ^ 3 ≤ ‖u‖ / 2 := by
        calc 2 * ‖u‖ ^ 3 = (2 * ‖u‖ ^ 2) * ‖u‖ := by ring
          _ ≤ (2 * (1 / 4 : ℝ) ^ 2) * ‖u‖ := by gcongr
          _ ≤ ‖u‖ / 2 := by linarith only [norm_nonneg u]
      linarith only [h1, hsin_diff, h2]
    have hsin_ne : Complex.sin u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hsin_lb)
    have hratio_tight : ‖(u / Complex.sin u) ^ 2 - 1‖ ≤ 4 * ‖t‖ := by
      have h1 : ‖u / Complex.sin u - 1‖ ≤ 4 * ‖u‖ ^ 2 := by
        rw [show u / Complex.sin u - 1 = -(Complex.sin u - u) / Complex.sin u by field_simp [hsin_ne]; ring,
          norm_div, norm_neg]
        calc ‖Complex.sin u - u‖ / ‖Complex.sin u‖
            ≤ (2 * ‖u‖ ^ 3) / (‖u‖ / 2) := div_le_div₀ (by positivity) hsin_diff (by positivity) hsin_lb
          _ = 4 * ‖u‖ ^ 2 := by field_simp [(norm_pos_iff.mpr hu_ne).ne']; ring
      have h2 : ‖u / Complex.sin u + 1‖ ≤ 3 := by
        rw [show u / Complex.sin u + 1 = (u / Complex.sin u - 1) + 2 by ring]
        calc ‖(u / Complex.sin u - 1) + 2‖ ≤ ‖u / Complex.sin u - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
          _ ≤ 4 * ‖u‖ ^ 2 + 2 := by rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith only [h1]
          _ ≤ 3 := by nlinarith only [hun_le, norm_nonneg u]
      rw [show (u / Complex.sin u) ^ 2 - 1 = (u / Complex.sin u - 1) * (u / Complex.sin u + 1) by ring, norm_mul]
      calc ‖u / Complex.sin u - 1‖ * ‖u / Complex.sin u + 1‖
          ≤ (4 * ‖u‖ ^ 2) * 3 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 3 * π ^ 2 * ‖t‖ * ‖t‖ := by rw [hun]; ring
        _ ≤ 3 * 4 ^ 2 * (1 / 16) * ‖t‖ := by
            have hpi2 : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
            gcongr
        _ ≤ 4 * ‖t‖ := by linarith only [norm_nonneg t]
    have hexp_sub : ‖Complex.exp (-outerH t) - 1‖ ≤ C_oh * Real.exp (C_oh / 16) * ‖t‖ := by
      have hoh := hOH_lip t ht htn
      have h1 : ‖-outerH t‖ ≤ C_oh / 16 := by
        rw [norm_neg]
        exact (hoh.trans (mul_le_mul_of_nonneg_left htn hCoh0)).trans_eq (by ring)
      have h2 : ‖Complex.exp (-outerH t) - 1‖ ≤ ‖-outerH t‖ * Real.exp ‖-outerH t‖ := by
        -- Standard bound `‖exp z - 1‖ ≤ ‖z‖ exp ‖z‖` via FTC on `[0, 1]`
        have hpath : Complex.exp (-outerH t) - 1 = ∫ r in (0 : ℝ)..1, Complex.exp ((r : ℂ) * (-outerH t)) * (-outerH t) := by
          have hd : ∀ r ∈ uIcc (0 : ℝ) 1,
              HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * (-outerH t)))
                (Complex.exp ((r : ℂ) * (-outerH t)) * (-outerH t)) r := fun r _ => by
            have ha : HasDerivAt (fun s : ℝ => (s : ℂ) * (-outerH t)) (-outerH t) r := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (-outerH t)
            exact ((Complex.hasDerivAt_exp _).scomp r ha).congr_deriv (by simp [smul_eq_mul]; ring)
          have hint : IntervalIntegrable (fun r : ℝ => Complex.exp ((r : ℂ) * (-outerH t)) * (-outerH t)) volume 0 1 :=
            (by fun_prop : Continuous fun r : ℝ => Complex.exp ((r : ℂ) * (-outerH t)) * (-outerH t)).intervalIntegrable _ _
          simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
        rw [hpath, intervalIntegral.integral_of_le zero_le_one]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hconst : ∫ _ in Ioc (0 : ℝ) 1, (‖-outerH t‖ * Real.exp ‖-outerH t‖) = ‖-outerH t‖ * Real.exp ‖-outerH t‖ := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
          simp only [sub_zero, one_smul]
        rw [← hconst]
        refine setIntegral_mono_on
          ((by fun_prop : Continuous fun r : ℝ => ‖Complex.exp ((r : ℂ) * (-outerH t)) * (-outerH t)‖).integrableOn_Ioc)
          (integrableOn_const (by simp)) measurableSet_Ioc fun r hr => ?_
        rw [norm_mul, Complex.norm_exp, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        calc ((r : ℂ) * (-outerH t)).re ≤ ‖(r : ℂ) * (-outerH t)‖ := Complex.re_le_norm _
          _ = r * ‖-outerH t‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
          _ ≤ 1 * ‖-outerH t‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
          _ = ‖-outerH t‖ := one_mul _
      rw [norm_neg] at h2
      calc ‖Complex.exp (-outerH t) - 1‖
          ≤ (C_oh * ‖t‖) * Real.exp (C_oh / 16) :=
            h2.trans (mul_le_mul hoh (Real.exp_le_exp.mpr (by simpa [norm_neg] using h1)) (Real.exp_pos _).le (by positivity))
        _ = C_oh * Real.exp (C_oh / 16) * ‖t‖ := by ring
    have h1z_sub : ‖(1 - t) ^ (-(1 / 2 : ℂ)) - 1‖ ≤ L_1z * ‖t‖ := by
      have h := hL1z t (by simpa using htn.trans (by norm_num))
      simpa using h
    -- Product `(A * B * C) - 1 = (A - 1) * B * C + (B - 1) * C + (C - 1)`
    set fA : ℂ := (u / Complex.sin u) ^ 2
    set fB : ℂ := Complex.exp (-outerH t)
    set fC : ℂ := (1 - t) ^ (-(1 / 2 : ℂ))
    have hprod_eq : ((π / 2 : ℝ) : ℂ) ^ 2 * Complex.exp (-outerH t) /
          (Complex.sin ((π : ℂ) * t / 2) ^ 2 * t ^ (1 / 2 : ℂ) * (1 - t) ^ (1 / 2 : ℂ)) =
        t ^ (-(5 / 2 : ℂ)) * (fA * fB * fC) := by
      dsimp only [fA, fB, fC, u]
      have ht52 : t ^ (-(5 / 2 : ℂ)) = (t ^ 2)⁻¹ * (t ^ (1 / 2 : ℂ))⁻¹ := by
        rw [show -(5 / 2 : ℂ) = -(2 : ℂ) + -(1 / 2 : ℂ) by norm_num, Complex.cpow_add _ _ ht_ne,
          Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_two]
      have h1t_ne : 1 - t ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp at this; linarith only [this, ht.2]
      have h1t_neg : (1 - t) ^ (-(1 / 2 : ℂ)) = ((1 - t) ^ (1 / 2 : ℂ))⁻¹ := Complex.cpow_neg _ _
      have ht12_ne : t ^ (1 / 2 : ℂ) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero ht_ne]; exact Complex.exp_ne_zero _
      have h1t12_ne : (1 - t) ^ (1 / 2 : ℂ) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero h1t_ne]; exact Complex.exp_ne_zero _
      rw [ht52, h1t_neg]; push_cast
      field_simp [ht_ne, ht12_ne, h1t12_ne, hsin_ne]
    rw [hprod_eq, show t ^ (-(5 / 2 : ℂ)) * (fA * fB * fC) - t ^ (-(5 / 2 : ℂ)) =
        t ^ (-(5 / 2 : ℂ)) * (fA * fB * fC - 1) by ring, norm_mul]
    have ht52_norm : ‖t ^ (-(5 / 2 : ℂ))‖ = ‖t‖ ^ (-(5 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_of_ne_zero ht_ne]
      simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.neg_im,
        Complex.div_ofNat_im, Complex.ofReal_im, zero_div, neg_zero, mul_zero, Real.exp_zero, div_one]
      norm_num
    have hB_ub : ‖fB‖ ≤ Real.exp (C_oh / 16) := by
      dsimp only [fB]; rw [Complex.norm_exp, Complex.neg_re]
      refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((hOH_lip t ht htn).trans ?_)))
      exact (mul_le_mul_of_nonneg_left htn hCoh0).trans_eq (by ring)
    have hC_ub : ‖fC‖ ≤ 2 := by
      dsimp only [fC]
      have h1t_lb : 1 / 2 ≤ ‖1 - t‖ := by
        have := norm_sub_norm_le (1 : ℂ) t; rw [norm_one] at this; linarith only [this, htn]
      have h1t_ne : 1 - t ≠ 0 := norm_pos_iff.mp (by linarith only [h1t_lb])
      rw [Complex.norm_cpow_of_ne_zero h1t_ne]
      simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.neg_im,
        Complex.div_ofNat_im, Complex.one_im, zero_div, neg_zero, mul_zero, Real.exp_zero, div_one]
      have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num) h1t_lb (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have h2 : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
        rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv,
          show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        refine le_of_sq_le_sq ?_ (by norm_num); rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact h1.trans h2
    have hABC_sub : ‖fA * fB * fC - 1‖ ≤ C_H1 * ‖t‖ := by
      have hid : fA * fB * fC - 1 = (fA - 1) * fB * fC + (fB - 1) * fC + (fC - 1) := by ring
      rw [hid]
      have htri : ‖(fA - 1) * fB * fC + (fB - 1) * fC + (fC - 1)‖ ≤
          ‖fA - 1‖ * ‖fB‖ * ‖fC‖ + ‖fB - 1‖ * ‖fC‖ + ‖fC - 1‖ := by
        have h1 := norm_add_le ((fA - 1) * fB * fC + (fB - 1) * fC) (fC - 1)
        have h2 := norm_add_le ((fA - 1) * fB * fC) ((fB - 1) * fC)
        rw [norm_mul, norm_mul, norm_mul] at h2
        linarith only [h1, h2]
      have h2' : ‖fB - 1‖ * ‖fC‖ ≤ (C_oh * Real.exp (C_oh / 16) * ‖t‖) * 2 :=
        mul_le_mul hexp_sub hC_ub (norm_nonneg _) (by positivity)
      have hB_ub2 : ‖fB‖ ≤ 1 + C_oh * Real.exp (C_oh / 16) / 16 := by
        have htriB : ‖fB‖ ≤ ‖(1 : ℂ)‖ + ‖fB - 1‖ := by
          have := norm_add_le (1 : ℂ) (fB - 1); simpa using this
        rw [norm_one] at htriB
        have h3 := hexp_sub.trans (mul_le_mul_of_nonneg_left htn (by positivity))
        linarith only [htriB, h3]
      have h1''' : ‖fA - 1‖ * ‖fB‖ * ‖fC‖ ≤ (4 * ‖t‖) * (1 + C_oh * Real.exp (C_oh / 16) / 16) * 2 :=
        mul_le_mul (mul_le_mul hratio_tight hB_ub2 (norm_nonneg _) (by positivity)) hC_ub (norm_nonneg _) (by positivity)
      have hcoef : 8 * (1 + C_oh * Real.exp (C_oh / 16) / 16) + 2 * (C_oh * Real.exp (C_oh / 16)) + L_1z ≤ C_H1 := by
        dsimp only [C_H1]; nlinarith only [hCoh0, hL1z0, Real.exp_pos (C_oh / 16)]
      have hsum : ‖(fA - 1) * fB * fC + (fB - 1) * fC + (fC - 1)‖ ≤
          (8 * (1 + C_oh * Real.exp (C_oh / 16) / 16) + 2 * (C_oh * Real.exp (C_oh / 16)) + L_1z) * ‖t‖ := by
        linarith only [htri, h1''', h2', h1z_sub]
      exact hsum.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg t))
    rw [ht52_norm]
    have hpow : ‖t‖ ^ (-(5 / 2 : ℝ)) * ‖t‖ = ‖t‖ ^ (-(3 / 2 : ℝ)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one ‖t‖]
      rw [← Real.rpow_add htn_pos]; congr 1; norm_num
    calc ‖t‖ ^ (-(5 / 2 : ℝ)) * ‖fA * fB * fC - 1‖
        ≤ ‖t‖ ^ (-(5 / 2 : ℝ)) * (C_H1 * ‖t‖) := mul_le_mul_of_nonneg_left hABC_sub (Real.rpow_nonneg (norm_nonneg t) _)
      _ = C_H1 * (‖t‖ ^ (-(5 / 2 : ℝ)) * ‖t‖) := by ring
      _ = C_H1 * ‖t‖ ^ (-(3 / 2 : ℝ)) := by rw [hpow]
  -- Combine (a), (b), (c) into `fctWarpAK`
  have hHG_ub : ‖ctHGk .ce (-1) t‖ ≤ (1 + C_H1) * ‖t‖ ^ (-(5 / 2 : ℝ)) := by
    have h1 : ‖ctHGk .ce (-1) t‖ ≤ ‖t ^ (-(5 / 2 : ℂ))‖ + ‖ctHGk .ce (-1) t - t ^ (-(5 / 2 : ℂ))‖ := by
      have := norm_add_le (t ^ (-(5 / 2 : ℂ))) (ctHGk .ce (-1) t - t ^ (-(5 / 2 : ℂ))); simpa using this
    have ht52 : ‖t ^ (-(5 / 2 : ℂ))‖ = ‖t‖ ^ (-(5 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_of_ne_zero ht_ne]
      simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.neg_im,
        Complex.div_ofNat_im, Complex.ofReal_im, zero_div, neg_zero, mul_zero, Real.exp_zero, div_one]; norm_num
    have h32_52 : ‖t‖ ^ (-(3 / 2 : ℝ)) ≤ ‖t‖ ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge htn_pos (htn.trans (by norm_num)) (by norm_num)
    rw [ht52] at h1
    calc ‖ctHGk .ce (-1) t‖ ≤ ‖t‖ ^ (-(5 / 2 : ℝ)) + C_H1 * ‖t‖ ^ (-(3 / 2 : ℝ)) := by linarith only [h1, hHG_sub]
      _ ≤ ‖t‖ ^ (-(5 / 2 : ℝ)) + C_H1 * ‖t‖ ^ (-(5 / 2 : ℝ)) := by gcongr
      _ = (1 + C_H1) * ‖t‖ ^ (-(5 / 2 : ℝ)) := by ring
  have hS_lead : ((π ^ 2 / 12 : ℝ) : ℂ) * t ^ 2 * D 0 * t ^ (-(5 / 2 : ℂ)) =
      (((π ^ 2 / 12 * (D 0).re : ℝ) : ℂ) * t ^ (-(1 / 2 : ℂ))) := by
    rw [hD0_eq]
    have ht_pow : t ^ 2 * t ^ (-(5 / 2 : ℂ)) = t ^ (-(1 / 2 : ℂ)) := by
      rw [← Complex.cpow_two, ← Complex.cpow_add _ _ ht_ne]; congr 1; norm_num
    push_cast
    calc ((π : ℂ) ^ 2 / 12) * t ^ 2 * ((D 0).re : ℂ) * t ^ (-(5 / 2 : ℂ))
        = ((π : ℂ) ^ 2 / 12 * ((D 0).re : ℂ)) * (t ^ 2 * t ^ (-(5 / 2 : ℂ))) := by ring
      _ = ((π : ℂ) ^ 2 / 12 * ((D 0).re : ℂ)) * t ^ (-(1 / 2 : ℂ)) := by rw [ht_pow]
  have hAK_eq : fctWarpAK .ce K4 (-1) c L1 α t =
      (stripG t + (L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) t) * D t * ctHGk .ce (-1) t := by
    unfold fctWarpAK; rfl
  rw [hAK_eq, ← hS_lead]
  set S_t : ℂ := stripG t + (L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) t
  set S0 : ℂ := ((π ^ 2 / 12 : ℝ) : ℂ) * t ^ 2
  have hsplit : S_t * D t * ctHGk .ce (-1) t - S0 * D 0 * t ^ (-(5 / 2 : ℂ)) =
      (S_t - S0) * D t * ctHGk .ce (-1) t + S0 * (D t - D 0) * ctHGk .ce (-1) t +
      S0 * D 0 * (ctHGk .ce (-1) t - t ^ (-(5 / 2 : ℂ))) := by ring
  rw [hsplit]
  have htri3 : ‖(S_t - S0) * D t * ctHGk .ce (-1) t + S0 * (D t - D 0) * ctHGk .ce (-1) t +
      S0 * D 0 * (ctHGk .ce (-1) t - t ^ (-(5 / 2 : ℂ)))‖ ≤
      ‖S_t - S0‖ * ‖D t‖ * ‖ctHGk .ce (-1) t‖ + ‖S0‖ * ‖D t - D 0‖ * ‖ctHGk .ce (-1) t‖ +
      ‖S0‖ * ‖D 0‖ * ‖ctHGk .ce (-1) t - t ^ (-(5 / 2 : ℂ))‖ := by
    have h1 := norm_add_le ((S_t - S0) * D t * ctHGk .ce (-1) t + S0 * (D t - D 0) * ctHGk .ce (-1) t)
      (S0 * D 0 * (ctHGk .ce (-1) t - t ^ (-(5 / 2 : ℂ))))
    have h2 := norm_add_le ((S_t - S0) * D t * ctHGk .ce (-1) t) (S0 * (D t - D 0) * ctHGk .ce (-1) t)
    simp only [norm_mul] at h1 h2; linarith only [h1, h2]
  have hS0_n : ‖S0‖ = (π ^ 2 / 12) * ‖t‖ ^ 2 := by
    dsimp only [S0]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
  have hDt_ub : ‖D t‖ ≤ 11 / 10 := (hD_cs t (strip_subset_closedStrip ht)).2
  have hD0_ub : ‖D 0‖ ≤ 11 / 10 := (hD_cs 0 ⟨by norm_num, by norm_num⟩).2
  have hp1 : ‖t‖ ^ 4 * ‖t‖ ^ (-(5 / 2 : ℝ)) ≤ ‖t‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast ‖t‖ 4, ← Real.rpow_add htn_pos, show ((4 : ℕ) : ℝ) + -(5 / 2 : ℝ) = 3 / 2 by norm_num]
    exact Real.rpow_le_rpow_of_exponent_ge htn_pos (htn.trans (by norm_num)) (by norm_num)
  have hp2 : ‖t‖ ^ 2 * ‖t‖ * ‖t‖ ^ (-(5 / 2 : ℝ)) = ‖t‖ ^ (1 / 2 : ℝ) := by
    rw [show ‖t‖ ^ 2 * ‖t‖ = ‖t‖ ^ (3 : ℕ) by ring, ← Real.rpow_natCast ‖t‖ 3, ← Real.rpow_add htn_pos]
    congr 1; norm_num
  have hp3 : ‖t‖ ^ 2 * ‖t‖ ^ (-(3 / 2 : ℝ)) = ‖t‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast ‖t‖ 2, ← Real.rpow_add htn_pos]; congr 1; norm_num
  have ht1 : ‖S_t - S0‖ * ‖D t‖ * ‖ctHGk .ce (-1) t‖ ≤ (C_S * (11 / 10) * (1 + C_H1)) * ‖t‖ ^ (1 / 2 : ℝ) := by
    calc ‖S_t - S0‖ * ‖D t‖ * ‖ctHGk .ce (-1) t‖
        ≤ (C_S * ‖t‖ ^ 4) * (11 / 10) * ((1 + C_H1) * ‖t‖ ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul (mul_le_mul hS_sub hDt_ub (norm_nonneg _) (by positivity)) hHG_ub (norm_nonneg _) (by positivity)
      _ = (C_S * (11 / 10) * (1 + C_H1)) * (‖t‖ ^ 4 * ‖t‖ ^ (-(5 / 2 : ℝ))) := by ring
      _ ≤ (C_S * (11 / 10) * (1 + C_H1)) * ‖t‖ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hp1 (by positivity)
  have ht2 : ‖S0‖ * ‖D t - D 0‖ * ‖ctHGk .ce (-1) t‖ ≤ ((π ^ 2 / 12) * (2 * C_gD) * (1 + C_H1)) * ‖t‖ ^ (1 / 2 : ℝ) := by
    rw [hS0_n]
    calc (π ^ 2 / 12) * ‖t‖ ^ 2 * ‖D t - D 0‖ * ‖ctHGk .ce (-1) t‖
        ≤ (π ^ 2 / 12) * ‖t‖ ^ 2 * (2 * C_gD * ‖t‖) * ((1 + C_H1) * ‖t‖ ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD_sub (by positivity)) hHG_ub (norm_nonneg _) (by positivity)
      _ = ((π ^ 2 / 12) * (2 * C_gD) * (1 + C_H1)) * (‖t‖ ^ 2 * ‖t‖ * ‖t‖ ^ (-(5 / 2 : ℝ))) := by ring
      _ = ((π ^ 2 / 12) * (2 * C_gD) * (1 + C_H1)) * ‖t‖ ^ (1 / 2 : ℝ) := by rw [hp2]
  have ht3 : ‖S0‖ * ‖D 0‖ * ‖ctHGk .ce (-1) t - t ^ (-(5 / 2 : ℂ))‖ ≤ ((π ^ 2 / 12) * (11 / 10) * C_H1) * ‖t‖ ^ (1 / 2 : ℝ) := by
    rw [hS0_n]
    calc (π ^ 2 / 12) * ‖t‖ ^ 2 * ‖D 0‖ * ‖ctHGk .ce (-1) t - t ^ (-(5 / 2 : ℂ))‖
        ≤ (π ^ 2 / 12) * ‖t‖ ^ 2 * (11 / 10) * (C_H1 * ‖t‖ ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD0_ub (by positivity)) hHG_sub (norm_nonneg _) (by positivity)
      _ = ((π ^ 2 / 12) * (11 / 10) * C_H1) * (‖t‖ ^ 2 * ‖t‖ ^ (-(3 / 2 : ℝ))) := by ring
      _ = ((π ^ 2 / 12) * (11 / 10) * C_H1) * ‖t‖ ^ (1 / 2 : ℝ) := by rw [hp3]
  have hsum : ‖(S_t - S0) * D t * ctHGk .ce (-1) t + S0 * (D t - D 0) * ctHGk .ce (-1) t +
      S0 * D 0 * (ctHGk .ce (-1) t - t ^ (-(5 / 2 : ℂ)))‖ ≤
      ((π ^ 2 / 12) * (11 / 10) * C_H1 + (π ^ 2 / 12) * (2 * C_gD) * (1 + C_H1) +
        C_S * (11 / 10) * (1 + C_H1)) * ‖t‖ ^ (1 / 2 : ℝ) := by
    linarith only [htri3, ht1, ht2, ht3]
  exact hsum.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_A1]; linarith) (Real.rpow_nonneg (norm_nonneg t) _))

/-- Near-zero ratio bound for `mellinK0 c (r w) (fctXi1 L1) / mellinK0 c w (fctXi1 L1) - 1`
on `w ∈ strip`, `‖w‖ ≤ 1/16`, `c * ‖w‖ * (L1 + ‖w‖^2) ≤ 1/4`, `r ∈ (0, 1]`. -/
private lemma mellinK0_ratio_sub_one_near_zero {c L1 r : ℝ} {w : ℂ}
    (hc64 : 64 ≤ c) (hL1_nn : 0 ≤ L1) (hw : w ∈ strip) (hwn : ‖w‖ ≤ 1 / 16)
    (hcw : c * ‖w‖ * (L1 + 2 * ‖w‖ ^ 2) ≤ 1 / 4) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ‖(mellinK0 c w (fctXi1 L1))⁻¹ * mellinK0 c ((r : ℂ) * w) (fctXi1 L1) - 1‖ ≤
      16 * (c * ‖w‖ * (L1 + 2 * ‖w‖ ^ 2) + ‖w‖ + c⁻¹) := by
  have hc0 : 0 < c := by linarith only [hc64]
  have h1w_re : 1 / 2 ≤ (1 - w).re := by
    have := (Complex.abs_re_le_norm w).trans hwn
    simp only [Complex.sub_re, Complex.one_re]; linarith only [(abs_le.mp this).2]
  have h1rw_re : 1 / 2 ≤ (1 - (r : ℂ) * w).re := by
    have hrwn : ‖(r : ℂ) * w‖ ≤ 1 / 16 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (mul_le_of_le_one_left (norm_nonneg w) hr1).trans hwn
    have := (Complex.abs_re_le_norm ((r : ℂ) * w)).trans hrwn
    simp only [Complex.sub_re, Complex.one_re]; linarith only [(abs_le.mp this).2]
  have h1w_ne : 1 - w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at h1w_re; linarith only [h1w_re]
  have h1rw_ne : 1 - (r : ℂ) * w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at h1rw_re; linarith only [h1rw_re]
  -- Write ratio = `((1 - w)/(1 - r w))^{1/2} * exp(binetDiff(r w) - binetDiff w) * exp(c * (mellinPhi(r w) - mellinPhi w))`
  have hratio : (mellinK0 c w (fctXi1 L1))⁻¹ * mellinK0 c ((r : ℂ) * w) (fctXi1 L1) =
      ((1 - w) ^ (1 / 2 : ℂ) * (1 - (r : ℂ) * w) ^ (-(1 / 2 : ℂ))) *
      Complex.exp (binetDiff c ((r : ℂ) * w) - binetDiff c w +
        (c : ℂ) * (mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1))) := by
    rw [mellinK0_eq_factor'', mellinK0_eq_factor'']
    simp only [mul_inv, Complex.cpow_neg, inv_inv, ← Complex.exp_neg]
    calc ((1 - w) ^ (1 / 2 : ℂ) * Complex.exp (-binetDiff c w) * Complex.exp (-((c : ℂ) * mellinPhi w (fctXi1 L1)))) *
          (((1 - (r : ℂ) * w) ^ (1 / 2 : ℂ))⁻¹ * Complex.exp (binetDiff c ((r : ℂ) * w)) *
            Complex.exp ((c : ℂ) * mellinPhi ((r : ℂ) * w) (fctXi1 L1)))
        = ((1 - w) ^ (1 / 2 : ℂ) * ((1 - (r : ℂ) * w) ^ (1 / 2 : ℂ))⁻¹) *
            ((Complex.exp (binetDiff c ((r : ℂ) * w)) * Complex.exp (-binetDiff c w)) *
              (Complex.exp ((c : ℂ) * mellinPhi ((r : ℂ) * w) (fctXi1 L1)) * Complex.exp (-((c : ℂ) * mellinPhi w (fctXi1 L1))))) := by ring
      _ = ((1 - w) ^ (1 / 2 : ℂ) * ((1 - (r : ℂ) * w) ^ (1 / 2 : ℂ))⁻¹) *
            Complex.exp (binetDiff c ((r : ℂ) * w) - binetDiff c w +
              (c : ℂ) * (mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1))) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
  rw [hratio]
  -- Bound factor 1: `‖((1 - w)^{1/2} * (1 - r w)^{-1/2}) - 1‖ ≤ 4 * ‖w‖`
  set f1 : ℂ := (1 - w) ^ (1 / 2 : ℂ) * (1 - (r : ℂ) * w) ^ (-(1 / 2 : ℂ))
  have hf1_sub : ‖f1 - 1‖ ≤ 4 * ‖w‖ := by
    have hsq_eq : f1 ^ 2 - 1 = (1 - w) / (1 - (r : ℂ) * w) - 1 := by
      dsimp only [f1]
      rw [mul_pow, _root_.sq, _root_.sq, ← Complex.cpow_add _ _ h1w_ne, ← Complex.cpow_add _ _ h1rw_ne,
        show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, show -(1 / 2 : ℂ) + -(1 / 2) = -1 by norm_num,
        Complex.cpow_one, Complex.cpow_neg_one, div_eq_mul_inv]
    have hf1_re_nn : 0 ≤ f1.re := by
      dsimp only [f1]
      rw [Complex.cpow_def_of_ne_zero h1w_ne, Complex.cpow_def_of_ne_zero h1rw_ne, ← Complex.exp_add, Complex.exp_re]
      refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
      have ha1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith only [h1w_re]))
      have ha2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith only [h1rw_re]))
      have him : (Complex.log (1 - w) * (1 / 2 : ℂ) + Complex.log (1 - (r : ℂ) * w) * -(1 / 2 : ℂ)).im =
          (1 - w).arg / 2 - (1 - (r : ℂ) * w).arg / 2 := by
        simp [Complex.log_im]; ring
      rw [him]; constructor <;> linarith only [(abs_lt.mp ha1).1, (abs_lt.mp ha1).2, (abs_lt.mp ha2).1, (abs_lt.mp ha2).2]
    have hden_ge1 : 1 ≤ ‖f1 + 1‖ := by
      have h1 : 1 ≤ (f1 + 1).re := by simp; linarith only [hf1_re_nn]
      exact h1.trans (Complex.re_le_norm _)
    have hden_ne : f1 + 1 ≠ 0 := norm_pos_iff.mp (by linarith only [hden_ge1])
    have hfac : f1 - 1 = ((1 - w) / (1 - (r : ℂ) * w) - 1) / (f1 + 1) := by
      field_simp [hden_ne]; linear_combination hsq_eq
    rw [hfac, norm_div]
    have hdiff : (1 - w) / (1 - (r : ℂ) * w) - 1 = -(((1 - r : ℝ) : ℂ) * w) / (1 - (r : ℂ) * w) := by
      rw [div_sub_one h1rw_ne]; push_cast; congr 1; ring
    have h1rw_lb : 1 / 2 ≤ ‖1 - (r : ℂ) * w‖ := h1rw_re.trans (Complex.re_le_norm _)
    calc ‖(1 - w) / (1 - (r : ℂ) * w) - 1‖ / ‖f1 + 1‖
        ≤ ‖(1 - w) / (1 - (r : ℂ) * w) - 1‖ := div_le_self (norm_nonneg _) hden_ge1
      _ = (1 - r) * ‖w‖ / ‖1 - (r : ℂ) * w‖ := by
          rw [hdiff, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hr1])]
      _ ≤ (1 * ‖w‖) / (1 / 2) := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith only [hr0]) (norm_nonneg w)) (by norm_num) h1rw_lb
      _ = 2 * ‖w‖ := by ring
      _ ≤ 4 * ‖w‖ := by linarith only [norm_nonneg w]
  -- Bound exponent: `‖binetDiff(rw) - binetDiff w + c*(mellinPhi(rw) - mellinPhi w)‖ ≤ c⁻¹ + c * ‖w‖ * (L1 + 2‖w‖^2)`
  set E : ℂ := binetDiff c ((r : ℂ) * w) - binetDiff c w +
    (c : ℂ) * (mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1))
  have hE_bd : ‖E‖ ≤ c * ‖w‖ * (L1 + 2 * ‖w‖ ^ 2) + c⁻¹ := by
    have hb1 := norm_binetDiff_le_uniform hc0 (ζ := (r : ℂ) * w) (by
      have hrwn : ‖(r : ℂ) * w‖ ≤ 1 / 16 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_le_of_le_one_left (norm_nonneg w) hr1).trans hwn
      exact (Complex.re_le_norm _).trans (hrwn.trans (by norm_num)))
    have hb2 := norm_binetDiff_le_uniform hc0 (ζ := w) ((Complex.re_le_norm w).trans (hwn.trans (by norm_num)))
    have hb_diff : ‖binetDiff c ((r : ℂ) * w) - binetDiff c w‖ ≤ c⁻¹ := by
      have h1 := (norm_sub_le _ _).trans (add_le_add hb1 hb2)
      have h2 : 1 / (4 * c) + 1 / (4 * c) ≤ c⁻¹ := by
        rw [← one_div]; field_simp [hc0.ne']; norm_num
      exact h1.trans h2
    -- `mellinPhi (r w) - mellinPhi w = -∫_r^1 (stripG (s w) + L1) * w ds`
    have hphi_diff : ‖mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1)‖ ≤
        ‖w‖ * (L1 + 2 * ‖w‖ ^ 2) := by
      have hpath : mellinPhi w (fctXi1 L1) - mellinPhi ((r : ℂ) * w) (fctXi1 L1) =
          ∫ s in r..1, (stripG ((s : ℂ) * w) + (L1 : ℂ)) * w := by
        have hd : ∀ s ∈ uIcc r 1,
            HasDerivAt (fun t : ℝ => mellinPhi ((t : ℂ) * w) (fctXi1 L1))
              ((stripG ((s : ℂ) * w) + (L1 : ℂ)) * w) s := fun s hs => by
          rw [Set.uIcc_of_le hr1] at hs
          have hsw : (s : ℂ) * w ∈ strip :=
            ⟨by rw [Complex.re_ofReal_mul]; exact mul_pos (lt_of_lt_of_le hr0 hs.1) hw.1,
             by rw [Complex.re_ofReal_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left hw.1.le hs.2) hw.2⟩
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
          have h2 : HasDerivAt (fun z : ℂ => mellinPhi z (fctXi1 L1)) (stripG ((s : ℂ) * w) + (L1 : ℂ)) ((s : ℂ) * w) := by
            have := hasDerivAt_mellinPhi_fct L1 (t := (s : ℂ) * w) (by
              rw [Complex.re_ofReal_mul, abs_of_pos (mul_pos (lt_of_lt_of_le hr0 hs.1) hw.1)]
              exact lt_of_le_of_lt (mul_le_of_le_one_left hw.1.le hs.2) hw.2)
            simpa [fctRayP] using this
          refine (h2.scomp s h1).congr_deriv ?_
          simp [smul_eq_mul]; ring
        have hcont : ContinuousOn (fun s : ℝ => (stripG ((s : ℂ) * w) + (L1 : ℂ)) * w) (uIcc r 1) := by
          refine ((stripG_differentiableOn.continuousOn.comp
            (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * w).continuousOn fun s hs => ?_).add continuousOn_const).mul continuousOn_const
          rw [Set.uIcc_of_le hr1] at hs
          exact ⟨by rw [Complex.re_ofReal_mul, abs_of_pos (mul_pos (lt_of_lt_of_le hr0 hs.1) hw.1)]
                    exact lt_of_le_of_lt (mul_le_of_le_one_left hw.1.le hs.2) hw.2,
                 mul_ne_zero (by exact_mod_cast (lt_of_lt_of_le hr0 hs.1).ne') (fun h0 => by rw [h0] at hw; exact lt_irrefl 0 hw.1)⟩
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)
        simpa using hftc.symm
      rw [norm_sub_rev, hpath, intervalIntegral.integral_of_le hr1]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hconst : ∫ _ in Ioc r 1, ((2 * ‖w‖ ^ 2 + L1) * ‖w‖) = (1 - r) * ((2 * ‖w‖ ^ 2 + L1) * ‖w‖) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith only [hr1])]
        simp only [smul_eq_mul]
      have hmono : ∫ s in Ioc r 1, ‖(stripG ((s : ℂ) * w) + (L1 : ℂ)) * w‖ ≤
          ∫ _ in Ioc r 1, ((2 * ‖w‖ ^ 2 + L1) * ‖w‖) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc fun s hs => ?_
        · have hcont : ContinuousOn (fun s : ℝ => ‖(stripG ((s : ℂ) * w) + (L1 : ℂ)) * w‖) (Icc r 1) := by
            refine continuous_norm.comp_continuousOn (((stripG_differentiableOn.continuousOn.comp
              (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * w).continuousOn fun s hs => ?_).add continuousOn_const).mul continuousOn_const)
            exact ⟨by rw [Complex.re_ofReal_mul, abs_of_pos (mul_pos (lt_of_lt_of_le hr0 hs.1) hw.1)]
                      exact lt_of_le_of_lt (mul_le_of_le_one_left hw.1.le hs.2) hw.2,
                   mul_ne_zero (by exact_mod_cast (lt_of_lt_of_le hr0 hs.1).ne') (fun h0 => by rw [h0] at hw; exact lt_irrefl 0 hw.1)⟩
          exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · rw [norm_mul]
          have hswn : ‖(s : ℂ) * w‖ ≤ ‖w‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_trans hr0.le hs.1.le)]
            exact mul_le_of_le_one_left (norm_nonneg w) hs.2
          have hsg := norm_stripG_le_sq (hswn.trans (hwn.trans (by norm_num)))
          have hsq : ‖(s : ℂ) * w‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hswn 2
          have hadd : ‖stripG ((s : ℂ) * w) + (L1 : ℂ)‖ ≤ 2 * ‖w‖ ^ 2 + L1 := by
            calc ‖stripG ((s : ℂ) * w) + (L1 : ℂ)‖
                ≤ ‖stripG ((s : ℂ) * w)‖ + ‖(L1 : ℂ)‖ := norm_add_le _ _
              _ ≤ 2 * ‖w‖ ^ 2 + L1 := by
                  rw [Complex.norm_real, Real.norm_of_nonneg hL1_nn]; linarith only [hsg, hsq]
          exact mul_le_mul_of_nonneg_right hadd (norm_nonneg w)
      rw [hconst] at hmono
      calc ∫ s in Ioc r 1, ‖(stripG ((s : ℂ) * w) + (L1 : ℂ)) * w‖
          ≤ (1 - r) * ((2 * ‖w‖ ^ 2 + L1) * ‖w‖) := hmono
        _ ≤ 1 * ((2 * ‖w‖ ^ 2 + L1) * ‖w‖) := mul_le_mul_of_nonneg_right (by linarith only [hr0]) (by positivity)
        _ = ‖w‖ * (L1 + 2 * ‖w‖ ^ 2) := by ring
    dsimp only [E]
    calc ‖binetDiff c ((r : ℂ) * w) - binetDiff c w +
            (c : ℂ) * (mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1))‖
        ≤ ‖binetDiff c ((r : ℂ) * w) - binetDiff c w‖ +
            c * ‖mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1)‖ := by
          have := norm_add_le (binetDiff c ((r : ℂ) * w) - binetDiff c w)
            ((c : ℂ) * (mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1)))
          rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le] at this
      _ ≤ c⁻¹ + c * (‖w‖ * (L1 + 2 * ‖w‖ ^ 2)) := add_le_add hb_diff (mul_le_mul_of_nonneg_left hphi_diff hc0.le)
      _ = c * ‖w‖ * (L1 + 2 * ‖w‖ ^ 2) + c⁻¹ := by ring
  have hE_le1 : ‖E‖ ≤ 1 := hE_bd.trans (by
    have hc_inv : c⁻¹ ≤ 1 / 64 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hc64
    linarith only [hcw, hc_inv])
  have hexp_sub : ‖Complex.exp E - 1‖ ≤ 2 * ‖E‖ := (Complex.norm_exp_sub_one_le hE_le1).trans (by linarith only [norm_nonneg E])
  have hf1_ub : ‖f1‖ ≤ 2 := by
    have := norm_add_le (1 : ℂ) (f1 - 1); rw [add_sub_cancel, norm_one] at this
    linarith only [this, hf1_sub, hwn]
  have hid : f1 * Complex.exp E - 1 = f1 * (Complex.exp E - 1) + (f1 - 1) := by ring
  rw [hid]
  calc ‖f1 * (Complex.exp E - 1) + (f1 - 1)‖
      ≤ ‖f1‖ * ‖Complex.exp E - 1‖ + ‖f1 - 1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ 2 * (2 * ‖E‖) + 4 * ‖w‖ := add_le_add (mul_le_mul hf1_ub hexp_sub (norm_nonneg _) (by norm_num)) hf1_sub
    _ ≤ 4 * (c * ‖w‖ * (L1 + 2 * ‖w‖ ^ 2) + c⁻¹) + 4 * ‖w‖ := by linarith only [hE_bd]
    _ ≤ 16 * (c * ‖w‖ * (L1 + 2 * ‖w‖ ^ 2) + ‖w‖ + c⁻¹) := by
        have hnn : 0 ≤ c * ‖w‖ * (L1 + 2 * ‖w‖ ^ 2) := by positivity
        linarith only [hnn, norm_nonneg w, inv_nonneg.mpr hc0.le]

/-- Auxiliary Lipschitz bound `‖qLamC c (1 - w) - qLamC c 1‖ ≤ 4 * ‖w‖` for `c ≥ 1`, `‖w‖ ≤ 1/16`, `w.re ≤ 1/32`. -/
private lemma qLamC_sub_one_le {c : ℝ} {w : ℂ} (hc1 : 1 ≤ c) (hwn : ‖w‖ ≤ 1 / 16) (hw_re : w.re ≤ 1 / 32) :
    ‖qLamC c (1 - w) - qLamC c 1‖ ≤ 4 * ‖w‖ := by
  have hc0 : 0 < c := by linarith only [hc1]
  set ζ : ℂ := 1 - w
  set u : ℂ := ζ / (((1 / c : ℝ) : ℂ) + ζ)
  set u₁ : ℂ := 1 / (((1 / c : ℝ) : ℂ) + 1)
  have h1c_pos : 0 < 1 / c := div_pos zero_lt_one hc0
  have h1c_le1 : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc1
  have hζ_re : 1 / 2 ≤ ζ.re := by simp [ζ]; linarith only [hw_re]
  have hden_ne : ((1 / c : ℝ) : ℂ) + ζ ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith only [this, hζ_re, h1c_pos]
  have hden1_ne : ((1 / c : ℝ) : ℂ) + 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; rw [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at this
    linarith only [this, h1c_pos]
  have hu_diff : u - u₁ = -(((1 / c : ℝ) : ℂ) * w) / ((((1 / c : ℝ) : ℂ) + ζ) * (((1 / c : ℝ) : ℂ) + 1)) := by
    dsimp only [u, u₁, ζ]; rw [div_sub_div _ _ hden_ne hden1_ne]; ring
  have hu_diff_n : ‖u - u₁‖ ≤ 2 * ‖w‖ := by
    rw [hu_diff, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1c_pos.le]
    have hd1 : 1 / 2 ≤ ‖((1 / c : ℝ) : ℂ) + ζ‖ := by
      have h1 : 1 / 2 ≤ (((1 / c : ℝ) : ℂ) + ζ).re := by rw [Complex.add_re, Complex.ofReal_re]; linarith only [hζ_re, h1c_pos]
      exact h1.trans (Complex.re_le_norm _)
    have hd2 : 1 ≤ ‖((1 / c : ℝ) : ℂ) + 1‖ := by
      have h1 : 1 ≤ (((1 / c : ℝ) : ℂ) + 1).re := by rw [Complex.add_re, Complex.ofReal_re, Complex.one_re]; linarith only [h1c_pos]
      exact h1.trans (Complex.re_le_norm _)
    calc (1 / c) * ‖w‖ / (‖((1 / c : ℝ) : ℂ) + ζ‖ * ‖((1 / c : ℝ) : ℂ) + 1‖)
        ≤ (1 * ‖w‖) / ((1 / 2) * 1) := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right h1c_le1 (norm_nonneg w)) (by norm_num) (mul_le_mul hd1 hd2 zero_le_one (by positivity))
      _ = 2 * ‖w‖ := by ring
  have hu1_eq : u₁ = ((1 / (1 / c + 1) : ℝ) : ℂ) := by dsimp only [u₁]; push_cast; rfl
  have hu1_re : 1 / 2 ≤ u₁.re := by
    rw [hu1_eq, Complex.ofReal_re, le_div_iff₀ (by positivity)]
    linarith only [h1c_le1]
  have hu_re : 0 < u.re := by
    have h1 : |(u - u₁).re| ≤ 1 / 8 :=
      (Complex.abs_re_le_norm (u - u₁)).trans (hu_diff_n.trans (by linarith only [hwn]))
    simp only [Complex.sub_re] at h1; linarith only [(abs_le.mp h1).1, hu1_re]
  have hu_ne : u ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hu_re; exact lt_irrefl 0 hu_re
  have hu1_ne : u₁ ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hu1_re; linarith only [hu1_re]
  have hq_re_nn : 0 ≤ (qLamC c ζ).re := by
    change 0 ≤ (u ^ (1 / 2 : ℂ)).re
    rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re)
    have him : (Complex.log u * (1 / 2 : ℂ)).im = u.arg / 2 := by simp [Complex.log_im]; ring
    rw [him]; constructor <;> linarith only [(abs_lt.mp harg).1, (abs_lt.mp harg).2]
  have hq1_re_lo : 1 / 2 ≤ (qLamC c 1).re := by
    change 1 / 2 ≤ (u₁ ^ (1 / 2 : ℂ)).re
    have hpos : 0 < 1 / (1 / c + 1) := by positivity
    rw [hu1_eq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hpos.le,
      Complex.ofReal_re, ← Real.sqrt_eq_rpow]
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hpos.le, le_div_iff₀ (by positivity)]
    linarith only [h1c_le1]
  have hsum_ge : 1 / 2 ≤ ‖qLamC c ζ + qLamC c 1‖ := by
    have h1 : 1 / 2 ≤ (qLamC c ζ + qLamC c 1).re := by simp; linarith only [hq_re_nn, hq1_re_lo]
    exact h1.trans (Complex.re_le_norm _)
  have hsum_ne : qLamC c ζ + qLamC c 1 ≠ 0 := norm_pos_iff.mp (by linarith only [hsum_ge])
  have hsq_u : qLamC c ζ ^ 2 = u := by
    change (u ^ (1 / 2 : ℂ)) ^ 2 = u
    rw [_root_.sq, ← Complex.cpow_add _ _ hu_ne, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one]
  have hsq_u1 : qLamC c 1 ^ 2 = u₁ := by
    change (u₁ ^ (1 / 2 : ℂ)) ^ 2 = u₁
    rw [_root_.sq, ← Complex.cpow_add _ _ hu1_ne, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one]
  have hfac : qLamC c ζ - qLamC c 1 = (u - u₁) / (qLamC c ζ + qLamC c 1) := by
    field_simp [hsum_ne]; linear_combination hsq_u - hsq_u1
  rw [hfac, norm_div]
  calc ‖u - u₁‖ / ‖qLamC c ζ + qLamC c 1‖
      ≤ (2 * ‖w‖) / (1 / 2) := div_le_div₀ (by positivity) hu_diff_n (by norm_num) hsum_ge
    _ = 4 * ‖w‖ := by ring

/-- Near-zero leading-term difference for `fctPsiK` along `w = s + i y/c ∈ strip`. -/
private lemma fctPsiCE_origin_lead_diff {K4 c L1 D0 C_A1 y : ℝ} (h : FctWarpSolveStmtK .ce K4) {w : ℂ}
    (hc64 : 64 ≤ c) (hL1_nn : 0 ≤ L1) (hD0_lo : 0 < D0) (hD0_hi : D0 ≤ 11 / 10)
    (hCA1 : 0 < C_A1)
    (hDc_c : CompData (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c))
    (hw_strip : w ∈ strip) (hwn_le16 : ‖w‖ ≤ 1 / 16) (hwn_le_2y : ‖w‖ ≤ 2 * |y| / c)
    (hL1_bd : L1 + 2 * ‖w‖ ^ 2 ≤ 5 * c ^ (-(2 / 3 : ℝ)))
    (hcw_le : c * ‖w‖ * (L1 + 2 * ‖w‖ ^ 2) ≤ 1 / 4)
    (hAK_asymp : ∀ {t : ℂ}, t ∈ strip → ‖t‖ ≤ 1 / 16 →
      ‖fctWarpAK .ce K4 (-1) c L1 (fctWarpAlphaK .ce h (-1) c) t -
        (((π ^ 2 / 12 * D0 : ℝ) : ℂ) * t ^ (-(1 / 2 : ℂ)))‖ ≤
        C_A1 * ‖t‖ ^ (1 / 2 : ℝ)) :
    ‖fctPsiK .ce K4 (-1) c L1 (fctWarpAlphaK .ce h (-1) c) w - (((π ^ 2 / 6 * D0 : ℝ) : ℂ) * w ^ (1 / 2 : ℂ))‖ ≤
      (8 * C_A1 + 800 * ((π ^ 2 / 12) * (11 / 10) + C_A1)) *
        c ^ (-(2 / 3 : ℝ)) * (|y| / c) ^ (1 / 2 : ℝ) * (1 + |y|) := by
  set α := fctWarpAlphaK .ce h (-1) c
  have hc0 : 0 < c := by linarith only [hc64]
  have hc1 : 1 ≤ c := by linarith only [hc64]
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0] at hw_strip; exact lt_irrefl 0 hw_strip.1
  have hseg_exact : w * ∫ r in (0 : ℝ)..1, ((r : ℂ) * w) ^ (-(1 / 2 : ℂ)) = 2 * w ^ (1 / 2 : ℂ) := by
    have hcongr : ∫ r in (0 : ℝ)..1, ((r : ℂ) * w) ^ (-(1 / 2 : ℂ)) =
        w ^ (-(1 / 2 : ℂ)) * ∫ r in (0 : ℝ)..1, ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      rw [mul_cpow_of_pos_real hr.1 hw_ne (-(1 / 2 : ℂ)),
        show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hr.1.le, mul_comm]
    rw [hcongr, intervalIntegral.integral_ofReal,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
      Real.one_rpow, Real.zero_rpow (by norm_num), sub_zero]
    have hval : ((1 : ℝ) / (-(1 / 2 : ℝ) + 1) : ℝ) = 2 := by norm_num
    rw [hval]
    have hw_pow : w * w ^ (-(1 / 2 : ℂ)) = w ^ (1 / 2 : ℂ) := by
      conv_lhs => arg 1; rw [← Complex.cpow_one w]
      rw [← Complex.cpow_add _ _ hw_ne]; congr 1; norm_num
    push_cast
    calc w * (w ^ (-(1 / 2 : ℂ)) * 2) = 2 * (w * w ^ (-(1 / 2 : ℂ))) := by ring
      _ = 2 * w ^ (1 / 2 : ℂ) := by rw [hw_pow]
  have hPsi_seg : fctPsiK .ce K4 (-1) c L1 α w =
      w * ∫ r in (0 : ℝ)..1,
        ((mellinK0 c w (fctXi1 L1))⁻¹ * mellinK0 c ((r : ℂ) * w) (fctXi1 L1)) *
        fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w) := by
    unfold fctPsiK
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1; apply intervalIntegral.integral_congr; intro r _; ring
  have hlead_eq : (((π ^ 2 / 6 * D0 : ℝ) : ℂ) * w ^ (1 / 2 : ℂ)) =
      w * ∫ r in (0 : ℝ)..1, (((π ^ 2 / 12 * D0 : ℝ) : ℂ) * ((r : ℂ) * w) ^ (-(1 / 2 : ℂ))) := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm w, mul_assoc, hseg_exact]
    push_cast; ring
  have hint_L : IntervalIntegrable (fun r : ℝ =>
      ((mellinK0 c w (fctXi1 L1))⁻¹ * mellinK0 c ((r : ℂ) * w) (fctXi1 L1)) *
      fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w)) volume 0 1 := by
    have hseg := (fctWarpKAK_segment_integrable .ce (L1 := L1) hc0 hDc_c.cont hDc_c.bd (KernelBandFacts.cont (-1))
      (kernelBand_hHb .ce (-1)) hw_strip.1.le hw_strip.2).const_mul (mellinK0 c w (fctXi1 L1))⁻¹
    exact hseg.congr (fun r _ => by unfold fctWarpKAK; ring)
  have hint_R : IntervalIntegrable (fun r : ℝ =>
      (((π ^ 2 / 12 * D0 : ℝ) : ℂ) * ((r : ℂ) * w) ^ (-(1 / 2 : ℂ)))) volume 0 1 := by
    have h1 : IntervalIntegrable (fun r : ℝ => ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1.ofReal
    refine (h1.const_mul ((((π ^ 2 / 12 * D0 : ℝ) : ℂ) * w ^ (-(1 / 2 : ℂ))))).congr ?_
    intro r hr
    rw [Set.uIoc_of_le zero_le_one] at hr
    dsimp only
    rw [mul_cpow_of_pos_real hr.1 hw_ne (-(1 / 2 : ℂ)),
      show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hr.1.le]; ring
  rw [hPsi_seg, hlead_eq, ← mul_sub, ← intervalIntegral.integral_sub hint_L hint_R, norm_mul]
  set δ_K : ℝ := 16 * (c * ‖w‖ * (L1 + 2 * ‖w‖ ^ 2) + ‖w‖ + c⁻¹)
  set M_AK : ℝ := (π ^ 2 / 12) * (11 / 10) + C_A1
  have hMAK_nn : 0 ≤ M_AK := by dsimp only [M_AK]; positivity
  have hdom_err : IntervalIntegrable (fun r : ℝ =>
      (δ_K * M_AK * ‖w‖ ^ (-(1 / 2 : ℝ)) + C_A1 * ‖w‖ ^ (1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hint_err : ‖∫ r in (0 : ℝ)..1,
      (((mellinK0 c w (fctXi1 L1))⁻¹ * mellinK0 c ((r : ℂ) * w) (fctXi1 L1)) *
        fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w) -
        (((π ^ 2 / 12 * D0 : ℝ) : ℂ) * ((r : ℂ) * w) ^ (-(1 / 2 : ℂ))))‖ ≤
      (δ_K * M_AK * ‖w‖ ^ (-(1 / 2 : ℝ)) + C_A1 * ‖w‖ ^ (1 / 2 : ℝ)) * 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have h1 : ‖∫ r in Ioc (0 : ℝ) 1,
        (((mellinK0 c w (fctXi1 L1))⁻¹ * mellinK0 c ((r : ℂ) * w) (fctXi1 L1)) *
          fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w) -
          (((π ^ 2 / 12 * D0 : ℝ) : ℂ) * ((r : ℂ) * w) ^ (-(1 / 2 : ℂ))))‖ ≤
        ∫ r in Ioc (0 : ℝ) 1, (δ_K * M_AK * ‖w‖ ^ (-(1 / 2 : ℝ)) + C_A1 * ‖w‖ ^ (1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hint_L.sub hint_R).1.norm hdom_err.1
        measurableSet_Ioc fun r hr => ?_)
      have hrw_s : (r : ℂ) * w ∈ strip :=
        ⟨by rw [Complex.re_ofReal_mul]; exact mul_pos hr.1 hw_strip.1,
         by rw [Complex.re_ofReal_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left hw_strip.1.le hr.2) hw_strip.2⟩
      have hrwn : ‖(r : ℂ) * w‖ = r * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      have hK := mellinK0_ratio_sub_one_near_zero hc64 hL1_nn hw_strip hwn_le16 hcw_le hr.1 hr.2
      have hAK := hAK_asymp hrw_s (by rw [hrwn]; exact (mul_le_of_le_one_left (norm_nonneg w) hr.2).trans hwn_le16)
      rw [hrwn] at hAK
      have hAK_ub : ‖fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w)‖ ≤
          M_AK * ‖w‖ ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) := by
        have h2 := norm_add_le (((π ^ 2 / 12 * D0 : ℝ) : ℂ) * ((r : ℂ) * w) ^ (-(1 / 2 : ℂ)))
          (fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w) - (((π ^ 2 / 12 * D0 : ℝ) : ℂ) * ((r : ℂ) * w) ^ (-(1 / 2 : ℂ))))
        rw [add_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_cpow_of_ne_zero (mul_ne_zero (by exact_mod_cast hr.1.ne') hw_ne)] at h2
        simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.neg_im,
          Complex.div_ofNat_im, Complex.one_im, zero_div, neg_zero, mul_zero, Real.exp_zero, div_one] at h2
        rw [hrwn] at h2
        have hpow_le : (r * ‖w‖) ^ (1 / 2 : ℝ) ≤ (r * ‖w‖) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (mul_pos hr.1 (norm_pos_iff.mpr hw_ne))
            ((mul_le_of_le_one_left (norm_nonneg w) hr.2).trans (hwn_le16.trans (by norm_num))) (by norm_num)
        have hmul_rpow : (r * ‖w‖) ^ (-(1 / 2 : ℝ)) = ‖w‖ ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow hr.1.le (norm_nonneg w), mul_comm]
        rw [hmul_rpow] at h2 hpow_le
        have hnn : 0 ≤ ‖w‖ ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg (Real.rpow_nonneg (norm_nonneg w) _) (Real.rpow_nonneg hr.1.le _)
        have hD_term : (π ^ 2 / 12 * D0) * (‖w‖ ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) ≤
            (π ^ 2 / 12 * (11 / 10)) * (‖w‖ ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD0_hi (by positivity)) hnn
        have hA_term : C_A1 * (r * ‖w‖) ^ (1 / 2 : ℝ) ≤ C_A1 * (‖w‖ ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le hCA1.le
        dsimp only [M_AK]; linarith only [hAK, h2, hD_term, hA_term]
      have hr_pow : (r * ‖w‖) ^ (1 / 2 : ℝ) ≤ ‖w‖ ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow hr.1.le (norm_nonneg w), mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by norm_num)) (Real.rpow_nonneg (norm_nonneg w) _)
      set Kr : ℂ := (mellinK0 c w (fctXi1 L1))⁻¹ * mellinK0 c ((r : ℂ) * w) (fctXi1 L1)
      set AKr : ℂ := fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w)
      set Lr : ℂ := ((π ^ 2 / 12 * D0 : ℝ) : ℂ) * ((r : ℂ) * w) ^ (-(1 / 2 : ℂ))
      have hid : Kr * AKr - Lr = (Kr - 1) * AKr + (AKr - Lr) := by ring
      rw [hid]
      calc ‖(Kr - 1) * AKr + (AKr - Lr)‖
          ≤ ‖Kr - 1‖ * ‖AKr‖ + ‖AKr - Lr‖ := (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ δ_K * (M_AK * ‖w‖ ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) + C_A1 * (‖w‖ ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ))) :=
            add_le_add (mul_le_mul hK hAK_ub (norm_nonneg _) (by dsimp only [δ_K]; positivity))
              (hAK.trans (mul_le_mul_of_nonneg_left hr_pow hCA1.le))
        _ = (δ_K * M_AK * ‖w‖ ^ (-(1 / 2 : ℝ)) + C_A1 * ‖w‖ ^ (1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) := by ring
    have hrhs : ∫ r in Ioc (0 : ℝ) 1,
        (δ_K * M_AK * ‖w‖ ^ (-(1 / 2 : ℝ)) + C_A1 * ‖w‖ ^ (1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) =
        (δ_K * M_AK * ‖w‖ ^ (-(1 / 2 : ℝ)) + C_A1 * ‖w‖ ^ (1 / 2 : ℝ)) * 2 := by
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
        Real.one_rpow, Real.zero_rpow (by norm_num), sub_zero]
      norm_num
    exact h1.trans_eq hrhs
  have hw_p1 : ‖w‖ * ‖w‖ ^ (-(1 / 2 : ℝ)) = ‖w‖ ^ (1 / 2 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one ‖w‖]
    rw [← Real.rpow_add (norm_pos_iff.mpr hw_ne)]; congr 1; norm_num
  have hc_inv_le : c⁻¹ ≤ c ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hδK_bd : δ_K ≤ 16 * (12 * c ^ (-(2 / 3 : ℝ)) * (1 + |y|)) := by
    have hcw_y : c * ‖w‖ ≤ 2 * |y| := by
      have := mul_le_mul_of_nonneg_left hwn_le_2y hc0.le
      rwa [mul_div_cancel₀ _ hc0.ne'] at this
    have hwn_le_c23 : ‖w‖ ≤ 2 * c ^ (-(2 / 3 : ℝ)) * |y| := by
      calc ‖w‖ ≤ 2 * |y| / c := hwn_le_2y
        _ = 2 * c⁻¹ * |y| := by rw [div_eq_mul_inv]; ring
        _ ≤ 2 * c ^ (-(2 / 3 : ℝ)) * |y| := by gcongr
    have h1 : c * ‖w‖ * (L1 + 2 * ‖w‖ ^ 2) ≤ 10 * c ^ (-(2 / 3 : ℝ)) * |y| := by
      calc c * ‖w‖ * (L1 + 2 * ‖w‖ ^ 2)
          ≤ (2 * |y|) * (5 * c ^ (-(2 / 3 : ℝ))) := mul_le_mul hcw_y hL1_bd (by positivity) (by positivity)
        _ = 10 * c ^ (-(2 / 3 : ℝ)) * |y| := by ring
    dsimp only [δ_K]
    nlinarith only [h1, hwn_le_c23, hc_inv_le, abs_nonneg y, Real.rpow_pos_of_pos hc0 (-(2 / 3 : ℝ))]
  have hwn_sqrt : ‖w‖ ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * (|y| / c) ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (norm_nonneg w) hwn_le_2y (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity),
      show (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 from (Real.sqrt_eq_rpow 2).symm] at h1
    exact h1
  have hwn_le_c23_y : ‖w‖ ≤ 2 * c ^ (-(2 / 3 : ℝ)) * (1 + |y|) := by
    calc ‖w‖ ≤ 2 * c⁻¹ * |y| := by rw [div_eq_mul_inv] at hwn_le_2y; linarith only [hwn_le_2y]
      _ ≤ 2 * c ^ (-(2 / 3 : ℝ)) * |y| := by gcongr
      _ ≤ 2 * c ^ (-(2 / 3 : ℝ)) * (1 + |y|) := by gcongr; linarith only [abs_nonneg y]
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    refine le_of_sq_le_sq ?_ (by norm_num); rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hstep1 : ‖w‖ * ((δ_K * M_AK * ‖w‖ ^ (-(1 / 2 : ℝ)) + C_A1 * ‖w‖ ^ (1 / 2 : ℝ)) * 2) =
      (2 * δ_K * M_AK + 2 * C_A1 * ‖w‖) * ‖w‖ ^ (1 / 2 : ℝ) := by
    calc ‖w‖ * ((δ_K * M_AK * ‖w‖ ^ (-(1 / 2 : ℝ)) + C_A1 * ‖w‖ ^ (1 / 2 : ℝ)) * 2)
        = 2 * δ_K * M_AK * (‖w‖ * ‖w‖ ^ (-(1 / 2 : ℝ))) + 2 * C_A1 * ‖w‖ * ‖w‖ ^ (1 / 2 : ℝ) := by ring
      _ = (2 * δ_K * M_AK + 2 * C_A1 * ‖w‖) * ‖w‖ ^ (1 / 2 : ℝ) := by rw [hw_p1]; ring
  have hA : 2 * δ_K * M_AK + 2 * C_A1 * ‖w‖ ≤ (4 * C_A1 + 400 * M_AK) * c ^ (-(2 / 3 : ℝ)) * (1 + |y|) := by
    have h1 : 2 * δ_K * M_AK ≤ (384 * M_AK) * c ^ (-(2 / 3 : ℝ)) * (1 + |y|) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδK_bd (by norm_num : (0 : ℝ) ≤ 2)) hMAK_nn
      linarith only [this]
    have h2 : 2 * C_A1 * ‖w‖ ≤ (4 * C_A1) * c ^ (-(2 / 3 : ℝ)) * (1 + |y|) := by
      have := mul_le_mul_of_nonneg_left hwn_le_c23_y (by positivity : (0 : ℝ) ≤ 2 * C_A1)
      linarith only [this]
    have hnn : 0 ≤ M_AK * c ^ (-(2 / 3 : ℝ)) * (1 + |y|) := by positivity
    linarith only [h1, h2, hnn]
  have hB : ‖w‖ ^ (1 / 2 : ℝ) ≤ 2 * (|y| / c) ^ (1 / 2 : ℝ) :=
    hwn_sqrt.trans (mul_le_mul_of_nonneg_right hsqrt2 (by positivity))
  calc ‖w‖ * ‖∫ r in (0 : ℝ)..1,
          (((mellinK0 c w (fctXi1 L1))⁻¹ * mellinK0 c ((r : ℂ) * w) (fctXi1 L1)) *
            fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w) -
            (((π ^ 2 / 12 * D0 : ℝ) : ℂ) * ((r : ℂ) * w) ^ (-(1 / 2 : ℂ))))‖
      ≤ ‖w‖ * ((δ_K * M_AK * ‖w‖ ^ (-(1 / 2 : ℝ)) + C_A1 * ‖w‖ ^ (1 / 2 : ℝ)) * 2) :=
        mul_le_mul_of_nonneg_left hint_err (norm_nonneg w)
    _ = (2 * δ_K * M_AK + 2 * C_A1 * ‖w‖) * ‖w‖ ^ (1 / 2 : ℝ) := hstep1
    _ ≤ ((4 * C_A1 + 400 * M_AK) * c ^ (-(2 / 3 : ℝ)) * (1 + |y|)) * (2 * (|y| / c) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hA hB (Real.rpow_nonneg (norm_nonneg w) _) (by positivity)
    _ = (8 * C_A1 + 800 * M_AK) * c ^ (-(2 / 3 : ℝ)) * (|y| / c) ^ (1 / 2 : ℝ) * (1 + |y|) := by ring

/-- Leading `(iy)^{1/2}` asymptotic of `ceT1 h c (1 - iy/c)` on `0 < |y| ≤ (8/π) log(c^{1/3})`. -/
lemma ceT1_origin_leading_expansion {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ C_lead_max C_1rem c₀ : ℝ, 0 < C_lead_max ∧ 0 < C_1rem ∧ 64 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      0 < ceT1LeadCoef h c ∧ ceT1LeadCoef h c ≤ C_lead_max ∧
      ∀ {y : ℝ}, y ≠ 0 → |y| ≤ (8 / π) * Real.log (c ^ (1 / 3 : ℝ)) →
        ‖ceT1 h c (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) -
          ((ceT1LeadCoef h c : ℝ) : ℂ) * ((c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
            ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖ ≤
          C_1rem * c⁻¹ * (|y| ^ (1 / 2 : ℝ) + |y| ^ (3 / 2 : ℝ)) := by
  obtain ⟨C_A1, c_A1, hCA1, hcA1, hAK_asymp⟩ := fctWarpAK_near_zero_asymp hK4 h
  obtain ⟨_, c_D, _, hcD64, hD_bd⟩ := fctDcompK_ce_near_one_and_deriv hK4 h
  obtain ⟨c_L1, _, hL1_bds⟩ := fctWarpL1K_ce_bounds hK4 h
  obtain ⟨C_sp, c_sp0, hCsp, _, hT1sp⟩ := cePreEdge_T1sp_bound hK4 h
  obtain ⟨c_Nc0, _, hNc_facts⟩ := fctNcK_facts .ce hK4 h
  obtain ⟨c_Dc, hDc⟩ := fctDcomp_compDataK .ce hK4 (zeroPairBoundsK .ce h).alpha_le
  obtain ⟨c_w0, _, hwadm⟩ := ctWwarpK_ce_admissible_uncond hK4 h
  -- Threshold `c_small` so `T_y / c ≤ 1 / 32` and `c * (T_y / c) * (4 c^{-2/3} + 2 (T_y / c)^2) ≤ 1 / 8`
  obtain ⟨c_sm1, _, hcsm1⟩ := FctSym.exists_rpow_neg_le (p := 3 / 4) (η := 1 / 128) (by norm_num) (by positivity)
  obtain ⟨c_sm2, _, hcsm2⟩ := FctSym.exists_rpow_neg_le (p := 5 / 12) (η := 1 / 256) (by norm_num) (by positivity)
  set C_lead_max : ℝ := 2 * |uctCAi| * (π ^ 2 / 6) * (11 / 10)
  set C_Ψ_err : ℝ := 8 * C_A1 + 800 * ((π ^ 2 / 12) * (11 / 10) + C_A1)
  set C_1rem : ℝ := 2 * |uctCAi| * C_Ψ_err + 8 * |uctCAi| * ((π ^ 2 / 6) * (11 / 10)) + C_sp + 1
  refine ⟨C_lead_max, C_1rem,
    max (max (max c_A1 c_D) (max c_L1 c_sp0)) (max (max c_Nc0 (max c_Dc c_w0)) (max (max c_sm1 c_sm2) 1000)),
    by have := abs_pos.mpr uctCAi_ne; positivity, by positivity,
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (by norm_num))), fun {c} hc => ?_⟩
  have hcA1' : c_A1 ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcD' : c_D ≤ c := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcL1' : c_L1 ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcsp' : c_sp0 ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcNc' : c_Nc0 ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hcDc' : c_Dc ≤ c := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hcw' : c_w0 ≤ c := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hcsm1' : c_sm1 ≤ c := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hcsm2' : c_sm2 ≤ c := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hc1000 : 1000 ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hc64 : 64 ≤ c := by linarith only [hc1000]
  have hc0 : 0 < c := by linarith only [hc1000]
  have hc1 : 1 ≤ c := by linarith only [hc1000]
  obtain ⟨hNc_eq, hNc_lo, hNc_hi, _⟩ := hNc_facts (-1) c (by simp [kindEps]) hcNc'
  have hDc_c := hDc (-1) c (by simp [kindEps]) hcDc'
  obtain ⟨_, _, hD_real⟩ := hD_bd hcD'
  obtain ⟨hL1_lo, hL1_hi, _, _⟩ := hL1_bds hcL1'
  have hD0_r := hD_real 0 le_rfl zero_le_one
  simp only [Complex.ofReal_zero] at hD0_r
  set L1 := fctWarpL1K .ce h (-1) c
  set α := fctWarpAlphaK .ce h (-1) c
  set D0 : ℝ := (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c 0).re
  -- `qLamC c 1` is real and lies in `[1/2, 1]`
  have hq1_val : qLamC c 1 = ((Real.sqrt (1 / (1 / c + 1)) : ℝ) : ℂ) := by
    unfold qLamC
    have hpos : 0 < 1 / (1 / c + 1) := by positivity
    rw [show (1 : ℂ) / (((1 / c : ℝ) : ℂ) + 1) = ((1 / (1 / c + 1) : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hpos.le,
      ← Real.sqrt_eq_rpow]
  have hq1_re_lo : 1 / 2 ≤ (qLamC c 1).re := by
    rw [hq1_val, Complex.ofReal_re]
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
    have hc_inv : 1 / c ≤ 1 := by rw [div_le_one hc0]; linarith only [hc1]
    linarith only [hc_inv]
  have hq1_re_hi : (qLamC c 1).re ≤ 1 := by
    rw [hq1_val, Complex.ofReal_re, Real.sqrt_le_one]
    rw [div_le_one (by positivity)]; linarith only [show 0 < 1 / c by positivity]
  have hq1_eq : qLamC c 1 = (((qLamC c 1).re : ℝ) : ℂ) := by rw [hq1_val]; simp
  have hlead_pos : 0 < ceT1LeadCoef h c := by
    unfold ceT1LeadCoef
    have hCAi := abs_pos.mpr uctCAi_ne
    have hNc_pos : 0 < fctNcK .ce h (-1) c := by linarith only [hNc_lo]
    have hq_pos : 0 < (qLamC c 1).re := by linarith only [hq1_re_lo]
    have hD0_pos : 0 < (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c 0).re := by linarith only [hD0_r.2.1]
    positivity
  have hlead_ub : ceT1LeadCoef h c ≤ C_lead_max := by
    unfold ceT1LeadCoef
    have hinv : (fctNcK .ce h (-1) c)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith only [hNc_lo])]; linarith only [hNc_lo]
    rw [div_eq_mul_inv]
    have hD0_nn : 0 ≤ (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c 0).re := by linarith only [hD0_r.2.1]
    calc |uctCAi| * (fctNcK .ce h (-1) c)⁻¹ * (qLamC c 1).re * (π ^ 2 / 6) *
            (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c 0).re
        ≤ |uctCAi| * 2 * 1 * (π ^ 2 / 6) * (11 / 10) := by
          gcongr; exact hD0_r.2.2
      _ = C_lead_max := by dsimp only [C_lead_max]; ring
  refine ⟨hlead_pos, hlead_ub, fun {y} hy0 hyT => ?_⟩
  set τ : ℝ := y / c
  have hτ_abs : |τ| = |y| / c := by dsimp only [τ]; rw [abs_div, abs_of_pos hc0]
  have hτ_le32 : |τ| ≤ 1 / 32 := by
    have h1 : |y| ≤ 4 * c ^ (1 / 4 : ℝ) := hyT.trans (originTy_le_four_rpow_quarter hc1)
    have hpow : c ^ (1 / 4 : ℝ) / c = c ^ (-(3 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc0]; congr 1; norm_num
    rw [hτ_abs]
    calc |y| / c ≤ (4 * c ^ (1 / 4 : ℝ)) / c := div_le_div_of_nonneg_right h1 hc0.le
      _ = 4 * c ^ (-(3 / 4 : ℝ)) := by rw [mul_div_assoc, hpow]
      _ ≤ 4 * (1 / 128) := mul_le_mul_of_nonneg_left (hcsm1 c hcsm1') (by norm_num)
      _ = 1 / 32 := by norm_num
  have hT1_cont : ContinuousOn (ceT1 h c) closedStrip := by
    have h1 := ((hwadm hcw').1.reflect).smul_real (-1)
    have heq : (fun ζ => ((-1 : ℝ) : ℂ) * ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c (1 - ζ)) =
        ceT1 h c := by funext ζ; unfold ceT1; push_cast; ring
    rw [← heq]; exact h1.toStripM1.cont
  -- Take `s → 0⁺` along `w_s = s + i τ`, `ζ_s = 1 - w_s`
  have hlim : Tendsto (fun s : ℝ =>
      ‖ceT1 h c (1 - ((s : ℂ) + (τ : ℂ) * Complex.I)) -
        ((ceT1LeadCoef h c : ℝ) : ℂ) * ((c ^ (1 / 6 : ℝ) : ℝ) : ℂ) * ((s : ℂ) + (τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖)
      (𝓝[>] (0 : ℝ))
      (𝓝 ‖ceT1 h c (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) -
        ((ceT1LeadCoef h c : ℝ) : ℂ) * ((c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖) := by
    have hmem : (1 : ℂ) - ((y : ℂ) * Complex.I) / (c : ℂ) ∈ closedStrip := ⟨by simp, by simp⟩
    have hf : Tendsto (fun s : ℝ => (1 : ℂ) - ((s : ℂ) + (τ : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
        (𝓝[closedStrip] (1 - ((y : ℂ) * Complex.I) / (c : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc' : Continuous fun s : ℝ => (1 : ℂ) - ((s : ℂ) + (τ : ℂ) * Complex.I) := by fun_prop
        convert hc'.tendsto 0 |>.mono_left nhdsWithin_le_nhds using 2; dsimp only [τ]; push_cast; ring
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
        exact ⟨by simp; linarith only [hs.2], by simp; linarith only [hs.1]⟩
    have h1 := (hT1_cont _ hmem).tendsto.comp hf
    have hslit : ((τ : ℂ) * Complex.I) ∈ Complex.slitPlane := Or.inr (by simp [τ, hy0, hc0.ne'])
    have h2 : Tendsto (fun s : ℝ => ((s : ℂ) + (τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (((τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ))) := by
      have hc' : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) ((τ : ℂ) * Complex.I) :=
        ((hasDerivAt_id ((τ : ℂ) * Complex.I)).cpow_const hslit).continuousAt
      have hg : Tendsto (fun s : ℝ => (s : ℂ) + (τ : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 ((τ : ℂ) * Complex.I)) := by
        have : Continuous fun s : ℝ => (s : ℂ) + (τ : ℂ) * Complex.I := by fun_prop
        simpa using this.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      exact hc'.tendsto.comp hg
    have hpow_eq : ((c ^ (1 / 6 : ℝ) : ℝ) : ℂ) * ((τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ) =
        ((c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ) := by
      have harg : (τ : ℂ) * Complex.I = ((c⁻¹ : ℝ) : ℂ) * ((y : ℂ) * Complex.I) := by
        dsimp only [τ]; push_cast; ring
      have hyI_ne : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hy0) Complex.I_ne_zero
      rw [harg, mul_cpow_of_pos_real (inv_pos.mpr hc0) hyI_ne (1 / 2 : ℂ)]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (inv_nonneg.mpr hc0.le)]
      rw [← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      rw [Real.inv_rpow hc0.le, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; congr 1; norm_num
    have h3 : Tendsto (fun s : ℝ =>
        ‖ceT1 h c (1 - ((s : ℂ) + (τ : ℂ) * Complex.I)) -
          (((ceT1LeadCoef h c : ℝ) : ℂ) * ((c ^ (1 / 6 : ℝ) : ℝ) : ℂ)) * ((s : ℂ) + (τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖)
        (𝓝[>] (0 : ℝ))
        (𝓝 ‖ceT1 h c (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) -
          (((ceT1LeadCoef h c : ℝ) : ℂ) * ((c ^ (1 / 6 : ℝ) : ℝ) : ℂ)) * ((τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖) :=
      continuous_norm.continuousAt.tendsto.comp
        (h1.sub ((tendsto_const_nhds (x := ((ceT1LeadCoef h c : ℝ) : ℂ) * ((c ^ (1 / 6 : ℝ) : ℝ) : ℂ))).mul h2))
    rwa [mul_assoc, hpow_eq, ← mul_assoc] at h3
  have hRHS_lim : Tendsto (fun s : ℝ => C_1rem * c⁻¹ * (|y| ^ (1 / 2 : ℝ) + |y| ^ (3 / 2 : ℝ)) + s)
      (𝓝[>] (0 : ℝ)) (𝓝 (C_1rem * c⁻¹ * (|y| ^ (1 / 2 : ℝ) + |y| ^ (3 / 2 : ℝ)))) := by
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      (continuous_id : Continuous fun s : ℝ => s).tendsto 0 |>.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add hid
  refine le_of_tendsto_of_tendsto hlim hRHS_lim ?_
  have hτ_pos : 0 < |τ| := by rw [hτ_abs]; exact div_pos (abs_pos.mpr hy0) hc0
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 32)
    (lt_min (by positivity : 0 < |τ| / 4) (Real.rpow_pos_of_pos hc0 (-(2 : ℝ)))))] with s hs
  have hs0 : 0 < s := hs.1
  have hs32 : s ≤ 1 / 32 := (hs.2.trans_le (min_le_left _ _)).le
  have hs_τ4 : s ≤ |τ| / 4 := (hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  set w : ℂ := (s : ℂ) + (τ : ℂ) * Complex.I
  set ζ : ℂ := 1 - w
  have hw_strip : w ∈ strip := ⟨by simp [w, hs0], by simp [w]; linarith only [hs32]⟩
  have hw_ne : w ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [w] at this; linarith only [this, hs0]
  have hwn_le : ‖w‖ ≤ (5 / 4 : ℝ) * |τ| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    rw [show w.re = s by simp [w], show w.im = τ by simp [w], abs_of_pos hs0] at h1
    linarith only [h1, hs_τ4]
  have hwn_le16 : ‖w‖ ≤ 1 / 16 := hwn_le.trans (by linarith only [hτ_le32])
  have hL1_nn : 0 ≤ L1 := by linarith only [hL1_lo, Real.rpow_pos_of_pos hc0 (-(2 / 3 : ℝ))]
  have hwn_le_2y : ‖w‖ ≤ 2 * |y| / c := by
    rw [hτ_abs] at hwn_le
    calc ‖w‖ ≤ (5 / 4 : ℝ) * (|y| / c) := hwn_le
      _ = (5 / 4 : ℝ) * |y| / c := by ring
      _ ≤ 2 * |y| / c := div_le_div_of_nonneg_right (by linarith only [abs_nonneg y]) hc0.le
  have hL1_bd : L1 + 2 * ‖w‖ ^ 2 ≤ 5 * c ^ (-(2 / 3 : ℝ)) := by
    have hw2 : 2 * ‖w‖ ^ 2 ≤ c ^ (-(2 / 3 : ℝ)) := by
      have h1 : |y| ≤ 4 * c ^ (1 / 4 : ℝ) := hyT.trans (originTy_le_four_rpow_quarter hc1)
      have h2 : ‖w‖ ≤ 8 * c ^ (-(3 / 4 : ℝ)) := by
        have hpow : c ^ (1 / 4 : ℝ) / c = c ^ (-(3 / 4 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc0]; congr 1; norm_num
        calc ‖w‖ ≤ 2 * |y| / c := hwn_le_2y
          _ ≤ 2 * (4 * c ^ (1 / 4 : ℝ)) / c := by gcongr
          _ = 8 * (c ^ (1 / 4 : ℝ) / c) := by ring
          _ = 8 * c ^ (-(3 / 4 : ℝ)) := by rw [hpow]
      have hsq := pow_le_pow_left₀ (norm_nonneg w) h2 2
      rw [mul_pow, ← Real.rpow_natCast (c ^ (-(3 / 4 : ℝ))) 2, ← Real.rpow_mul hc0.le] at hsq
      norm_num at hsq
      have h3 : 128 * c ^ (-(3 / 2 : ℝ)) ≤ c ^ (-(2 / 3 : ℝ)) := by
        have hpow : c ^ (-(3 / 2 : ℝ)) = c ^ (-(5 / 6 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
          rw [← Real.rpow_add hc0]; congr 1; norm_num
        rw [hpow]
        have h56 : c ^ (-(5 / 6 : ℝ)) ≤ 1 / 128 := by
          have h1' : (128 : ℝ) ≤ c ^ (5 / 6 : ℝ) := by
            have h1000' : (128 : ℝ) ≤ (1000 : ℝ) ^ (5 / 6 : ℝ) := by
              have h6 : (128 : ℝ) ^ (6 / 5 : ℝ) ≤ 1000 := by
                have h2_7 : (128 : ℝ) = 2 ^ (7 : ℝ) := by norm_num
                have hpow2 : (128 : ℝ) ^ (6 / 5 : ℝ) ≤ 2 ^ (9 : ℝ) := by
                  rw [h2_7, ← Real.rpow_mul (by norm_num)]
                  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                linarith only [hpow2, show (2 : ℝ) ^ (9 : ℝ) = 512 by norm_num]
              have hr := Real.rpow_le_rpow (by positivity) h6 (by norm_num : (0 : ℝ) ≤ 5 / 6)
              rw [← Real.rpow_mul (by norm_num)] at hr; norm_num at hr; exact hr
            exact h1000'.trans (Real.rpow_le_rpow (by norm_num) hc1000 (by norm_num))
          rw [Real.rpow_neg hc0.le, ← one_div, one_div_le_one_div (by positivity) (by norm_num)]; exact h1'
        calc 128 * (c ^ (-(5 / 6 : ℝ)) * c ^ (-(2 / 3 : ℝ)))
            ≤ 128 * ((1 / 128) * c ^ (-(2 / 3 : ℝ))) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h56 (Real.rpow_nonneg hc0.le _)) (by norm_num)
          _ = c ^ (-(2 / 3 : ℝ)) := by ring
      linarith only [hsq, h3]
    linarith only [hL1_hi, hw2]
  have hcw_le : c * ‖w‖ * (L1 + 2 * ‖w‖ ^ 2) ≤ 1 / 4 := by
    have h1 : |y| ≤ 4 * c ^ (1 / 4 : ℝ) := hyT.trans (originTy_le_four_rpow_quarter hc1)
    have hcw' : c * ‖w‖ ≤ 8 * c ^ (1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hwn_le_2y hc0.le
      rw [mul_div_cancel₀ _ hc0.ne'] at this; linarith only [this, h1]
    have hpow : c ^ (1 / 4 : ℝ) * c ^ (-(2 / 3 : ℝ)) = c ^ (-(5 / 12 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    calc c * ‖w‖ * (L1 + 2 * ‖w‖ ^ 2)
        ≤ (8 * c ^ (1 / 4 : ℝ)) * (5 * c ^ (-(2 / 3 : ℝ))) := mul_le_mul hcw' hL1_bd (by positivity) (by positivity)
      _ = 40 * (c ^ (1 / 4 : ℝ) * c ^ (-(2 / 3 : ℝ))) := by ring
      _ = 40 * c ^ (-(5 / 12 : ℝ)) := by rw [hpow]
      _ ≤ 40 * (1 / 256) := mul_le_mul_of_nonneg_left (hcsm2 c hcsm2') (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  -- Bound `‖fctPsiK w - ((π^2 / 6 * D0) : ℂ) * w^{1/2}‖`
  have hPsi_diff : ‖fctPsiK .ce K4 (-1) c L1 α w - (((π ^ 2 / 6 * D0 : ℝ) : ℂ) * w ^ (1 / 2 : ℂ))‖ ≤
      C_Ψ_err * c ^ (-(2 / 3 : ℝ)) * (|y| / c) ^ (1 / 2 : ℝ) * (1 + |y|) :=
    fctPsiCE_origin_lead_diff h hc64 hL1_nn (by linarith only [hD0_r.2.1]) hD0_r.2.2 hCA1 hDc_c
      hw_strip hwn_le16 hwn_le_2y hL1_bd hcw_le (fun ht htn => hAK_asymp hcA1' ht htn)
  -- Bound `qLamC c (1 - w) - qLamC c 1`
  have hq_sub : ‖qLamC c ζ - qLamC c 1‖ ≤ 4 * ‖w‖ :=
    qLamC_sub_one_le hc1 hwn_le16 (by rw [show w.re = s by simp [w]]; exact hs32)
  -- Combine `ceT1 = ceT1Main + ceT1Sp` and assemble!
  have hζ_cl : ζ ∈ closedStrip := ⟨by simp [ζ, w]; linarith only [hs32], by simp [ζ, w]; linarith only [hs0]⟩
  have hζ_ne0 : ζ ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [ζ, w] at this; linarith only [this, hs32]
  have hζ_ne1 : ζ ≠ 1 := fun h0 => by have := congrArg Complex.re h0; simp [ζ, w] at this; linarith only [this, hs0]
  have h1ζ : 1 - ζ = w := by dsimp only [ζ]; ring
  have hdec := cePreEdge_T1_split_decomp hc0 hDc_c hζ_cl hζ_ne0
    (by rw [h1ζ]; simp [w, hs0]) (by rw [h1ζ]; simp [w]; linarith only [hs32])
  rw [hdec]
  -- Rewrite leading term as `(|uctCAi| c^{1/6} / Nc) * qLamC c 1 * ((π^2 / 6 * D0) * w^{1/2})`
  have hlead_fac : ((ceT1LeadCoef h c : ℝ) : ℂ) * ((c ^ (1 / 6 : ℝ) : ℝ) : ℂ) * w ^ (1 / 2 : ℂ) =
      ((|uctCAi| * c ^ (1 / 6 : ℝ) : ℝ) : ℂ) /
        fctNcCK .ce K4 (-1) c L1 α * qLamC c 1 * (((π ^ 2 / 6 * D0 : ℝ) : ℂ) * w ^ (1 / 2 : ℂ)) := by
    rw [hNc_eq, hq1_eq]; unfold ceT1LeadCoef; push_cast; ring
  have hmain_split : ceT1Main h c ζ + ceT1Sp h c ζ -
        ((ceT1LeadCoef h c : ℝ) : ℂ) * ((c ^ (1 / 6 : ℝ) : ℝ) : ℂ) * w ^ (1 / 2 : ℂ) =
      ((|uctCAi| * c ^ (1 / 6 : ℝ) : ℝ) : ℂ) / fctNcCK .ce K4 (-1) c L1 α *
        (qLamC c ζ * (fctPsiK .ce K4 (-1) c L1 α w - (((π ^ 2 / 6 * D0 : ℝ) : ℂ) * w ^ (1 / 2 : ℂ))) +
        (qLamC c ζ - qLamC c 1) * (((π ^ 2 / 6 * D0 : ℝ) : ℂ) * w ^ (1 / 2 : ℂ))) +
      ceT1Sp h c ζ := by
    rw [hlead_fac]; unfold ceT1Main; rw [h1ζ]; ring
  rw [hmain_split]
  have hpref_ub : ‖((|uctCAi| * c ^ (1 / 6 : ℝ) : ℝ) : ℂ) / fctNcCK .ce K4 (-1) c L1 α‖ ≤ 2 * |uctCAi| * c ^ (1 / 6 : ℝ) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), hNc_eq,
      Complex.norm_real, Real.norm_of_nonneg (by linarith only [hNc_lo]), div_eq_mul_inv]
    have hinv : (fctNcK .ce h (-1) c)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith only [hNc_lo])]; linarith only [hNc_lo]
    calc |uctCAi| * c ^ (1 / 6 : ℝ) * (fctNcK .ce h (-1) c)⁻¹
        ≤ |uctCAi| * c ^ (1 / 6 : ℝ) * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * |uctCAi| * c ^ (1 / 6 : ℝ) := by ring
  have hq_le1 : ‖qLamC c ζ‖ ≤ 1 := by
    have hre_ζ : 1 / 2 ≤ ζ.re := by simp [ζ, w]; linarith only [hs32]
    exact norm_qLamC_le hc0 (by linarith only [hre_ζ]) hζ_ne0
  have hpow_c1 : c ^ (1 / 6 : ℝ) * (c ^ (-(2 / 3 : ℝ)) * (|y| / c) ^ (1 / 2 : ℝ)) = c⁻¹ * |y| ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow (abs_nonneg y) hc0.le, div_eq_mul_inv (|y| ^ (1 / 2 : ℝ)), ← Real.rpow_neg hc0.le]
    have h1 : c ^ (1 / 6 : ℝ) * c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 2 : ℝ)) = c⁻¹ := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0, ← Real.rpow_neg_one]; congr 1; norm_num
    calc c ^ (1 / 6 : ℝ) * (c ^ (-(2 / 3 : ℝ)) * (|y| ^ (1 / 2 : ℝ) * c ^ (-(1 / 2 : ℝ))))
        = (c ^ (1 / 6 : ℝ) * c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 2 : ℝ))) * |y| ^ (1 / 2 : ℝ) := by ring
      _ = c⁻¹ * |y| ^ (1 / 2 : ℝ) := by rw [h1]
  have hy_p32 : |y| ^ (1 / 2 : ℝ) * (1 + |y|) = |y| ^ (1 / 2 : ℝ) + |y| ^ (3 / 2 : ℝ) := by
    rw [mul_add, mul_one]
    have h1 : |y| ^ (1 / 2 : ℝ) * |y| = |y| ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one |y|]
      rw [← Real.rpow_add (abs_pos.mpr hy0)]; congr 1; norm_num
    rw [h1]
  have hterm1 : (2 * |uctCAi| * c ^ (1 / 6 : ℝ)) * (1 * (C_Ψ_err * c ^ (-(2 / 3 : ℝ)) * (|y| / c) ^ (1 / 2 : ℝ) * (1 + |y|))) =
      (2 * |uctCAi| * C_Ψ_err) * c⁻¹ * (|y| ^ (1 / 2 : ℝ) + |y| ^ (3 / 2 : ℝ)) := by
    rw [one_mul, ← hy_p32]
    calc 2 * |uctCAi| * c ^ (1 / 6 : ℝ) * (C_Ψ_err * c ^ (-(2 / 3 : ℝ)) * (|y| / c) ^ (1 / 2 : ℝ) * (1 + |y|))
        = (2 * |uctCAi| * C_Ψ_err) * (c ^ (1 / 6 : ℝ) * (c ^ (-(2 / 3 : ℝ)) * (|y| / c) ^ (1 / 2 : ℝ))) * (1 + |y|) := by ring
      _ = (2 * |uctCAi| * C_Ψ_err) * (c⁻¹ * |y| ^ (1 / 2 : ℝ)) * (1 + |y|) := by rw [hpow_c1]
      _ = (2 * |uctCAi| * C_Ψ_err) * c⁻¹ * (|y| ^ (1 / 2 : ℝ) * (1 + |y|)) := by ring
  have hw12_n : ‖w ^ (1 / 2 : ℂ)‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_of_ne_zero hw_ne]
    simp only [Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
      zero_div, mul_zero, Real.exp_zero, div_one]
  have hwn_32 : ‖w‖ * ‖w‖ ^ (1 / 2 : ℝ) ≤ 4 * (|y| / c) ^ (3 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (norm_nonneg w) hwn_le_2y (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : ‖w‖ * ‖w‖ ^ (1 / 2 : ℝ) ≤ (2 * (|y| / c)) * (2 * (|y| / c)) ^ (1 / 2 : ℝ) := by
      rw [mul_div_assoc] at hwn_le_2y h1
      exact mul_le_mul hwn_le_2y h1 (Real.rpow_nonneg (norm_nonneg w) _) (by positivity)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
    have hsqrt2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_eq_rpow]; refine le_of_sq_le_sq ?_ (by norm_num); rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hpow32 : (|y| / c) * (|y| / c) ^ (1 / 2 : ℝ) = (|y| / c) ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (|y| / c)]
      rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
    calc ‖w‖ * ‖w‖ ^ (1 / 2 : ℝ)
        ≤ (2 * (2 : ℝ) ^ (1 / 2 : ℝ)) * ((|y| / c) * (|y| / c) ^ (1 / 2 : ℝ)) := by linarith only [h2]
      _ ≤ (2 * 2) * (|y| / c) ^ (3 / 2 : ℝ) := by rw [hpow32]; gcongr
      _ = 4 * (|y| / c) ^ (3 / 2 : ℝ) := by ring
  have hterm2 : (2 * |uctCAi| * c ^ (1 / 6 : ℝ)) * (4 * ‖w‖ * ((π ^ 2 / 6 * D0) * ‖w ^ (1 / 2 : ℂ)‖)) ≤
      (8 * |uctCAi| * ((π ^ 2 / 6) * (11 / 10))) * c⁻¹ * |y| ^ (3 / 2 : ℝ) := by
    rw [hw12_n]
    have hc43 : c ^ (1 / 6 : ℝ) * c ^ (-(3 / 2 : ℝ)) ≤ c⁻¹ / 4 := by
      have hpow : c ^ (1 / 6 : ℝ) * c ^ (-(3 / 2 : ℝ)) = c ^ (-(1 / 3 : ℝ)) * c⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; norm_num
      rw [hpow, div_eq_mul_inv (c⁻¹), mul_comm (c⁻¹)]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hc0.le)
      have h10 : (4 : ℝ) ≤ c ^ (1 / 3 : ℝ) := by
        have h4 : (4 : ℝ) = 64 ^ (1 / 3 : ℝ) := by
          rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [h4]; exact Real.rpow_le_rpow (by norm_num) hc64 (by norm_num)
      rw [Real.rpow_neg hc0.le, ← one_div, ← one_div 4, one_div_le_one_div (by positivity) (by norm_num)]; exact h10
    have hdiv32 : (|y| / c) ^ (3 / 2 : ℝ) = |y| ^ (3 / 2 : ℝ) * c ^ (-(3 / 2 : ℝ)) := by
      rw [Real.div_rpow (abs_nonneg y) hc0.le, div_eq_mul_inv (|y| ^ (3 / 2 : ℝ)), ← Real.rpow_neg hc0.le]
    calc (2 * |uctCAi| * c ^ (1 / 6 : ℝ)) * (4 * ‖w‖ * ((π ^ 2 / 6 * D0) * ‖w‖ ^ (1 / 2 : ℝ)))
        = (8 * |uctCAi| * (π ^ 2 / 6 * D0)) * c ^ (1 / 6 : ℝ) * (‖w‖ * ‖w‖ ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (8 * |uctCAi| * (π ^ 2 / 6 * (11 / 10))) * c ^ (1 / 6 : ℝ) * (4 * (|y| / c) ^ (3 / 2 : ℝ)) := by
          have hD0_le : D0 ≤ 11 / 10 := hD0_r.2.2
          have hD0_pos : 0 < D0 := by linarith only [hD0_r.2.1]
          gcongr
      _ = (8 * |uctCAi| * ((π ^ 2 / 6) * (11 / 10))) * (4 * (c ^ (1 / 6 : ℝ) * c ^ (-(3 / 2 : ℝ)))) * |y| ^ (3 / 2 : ℝ) := by
          rw [hdiv32]; ring
      _ ≤ (8 * |uctCAi| * ((π ^ 2 / 6) * (11 / 10))) * (4 * (c⁻¹ / 4)) * |y| ^ (3 / 2 : ℝ) := by gcongr
      _ = (8 * |uctCAi| * ((π ^ 2 / 6) * (11 / 10))) * c⁻¹ * |y| ^ (3 / 2 : ℝ) := by ring
  have hterm3 : ‖ceT1Sp h c ζ‖ ≤ C_sp * c⁻¹ * |y| ^ (1 / 2 : ℝ) := by
    have h1 := hT1sp hcsp' ζ hζ_cl hζ_ne1 (by rw [h1ζ]; simp [w]; linarith only [hs32])
    rw [h1ζ] at h1
    have hexp1 : Real.exp (-(π / 2) * |ζ.im|) ≤ 1 := Real.exp_le_one_iff.mpr (by have := mul_nonneg (by positivity : (0 : ℝ) ≤ π / 2) (abs_nonneg ζ.im); linarith only [this])
    have hw_sq : ‖w‖ ^ (1 / 2 : ℝ) ≤ 2 * (|y| / c) ^ (1 / 2 : ℝ) := by
      have h2 := Real.rpow_le_rpow (norm_nonneg w) hwn_le_2y (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)] at h2
      have hsq2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_eq_rpow]; refine le_of_sq_le_sq ?_ (by norm_num); rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact h2.trans (mul_le_mul_of_nonneg_right hsq2 (by positivity))
    have hc_pow : c ^ (-(11 / 6 : ℝ)) * (2 * c ^ (-(1 / 2 : ℝ))) ≤ c⁻¹ := by
      have hpow : c ^ (-(11 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) = c ^ (-(4 / 3 : ℝ)) * c⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; norm_num
      have h43 : 2 * c ^ (-(4 / 3 : ℝ)) ≤ 1 := by
        have h1' : (2 : ℝ) ≤ c ^ (4 / 3 : ℝ) := by
          have : (2 : ℝ) ≤ c := by linarith only [hc1000]
          exact this.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num : (1 : ℝ) ≤ 4 / 3))
        rw [Real.rpow_neg hc0.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hc0 _), one_mul]; exact h1'
      calc c ^ (-(11 / 6 : ℝ)) * (2 * c ^ (-(1 / 2 : ℝ)))
          = 2 * (c ^ (-(11 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ))) := by ring
        _ = (2 * c ^ (-(4 / 3 : ℝ))) * c⁻¹ := by rw [hpow]; ring
        _ ≤ 1 * c⁻¹ := mul_le_mul_of_nonneg_right h43 (inv_nonneg.mpr hc0.le)
        _ = c⁻¹ := one_mul _
    calc ‖ceT1Sp h c ζ‖
        ≤ C_sp * c ^ (-(11 / 6 : ℝ)) * (2 * (|y| / c) ^ (1 / 2 : ℝ)) * 1 :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hw_sq (by positivity)) hexp1 (Real.exp_pos _).le (by positivity))
      _ = C_sp * (c ^ (-(11 / 6 : ℝ)) * (2 * c ^ (-(1 / 2 : ℝ)))) * |y| ^ (1 / 2 : ℝ) := by
          rw [Real.div_rpow (abs_nonneg y) hc0.le, div_eq_mul_inv (|y| ^ (1 / 2 : ℝ)), ← Real.rpow_neg hc0.le]; ring
      _ ≤ C_sp * c⁻¹ * |y| ^ (1 / 2 : ℝ) := by gcongr
  -- Final triangle inequality
  have htri_in : ‖qLamC c ζ * (fctPsiK .ce K4 (-1) c L1 α w - (((π ^ 2 / 6 * D0 : ℝ) : ℂ) * w ^ (1 / 2 : ℂ))) +
        (qLamC c ζ - qLamC c 1) * (((π ^ 2 / 6 * D0 : ℝ) : ℂ) * w ^ (1 / 2 : ℂ))‖ ≤
      1 * (C_Ψ_err * c ^ (-(2 / 3 : ℝ)) * (|y| / c) ^ (1 / 2 : ℝ) * (1 + |y|)) +
      4 * ‖w‖ * ((π ^ 2 / 6 * D0) * ‖w ^ (1 / 2 : ℂ)‖) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul hq_le1 hPsi_diff (norm_nonneg _) zero_le_one
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := hD0_r.2.1; positivity)]
      exact mul_le_mul_of_nonneg_right hq_sub (by have := hD0_r.2.1; positivity)
  have htri : ‖((|uctCAi| * c ^ (1 / 6 : ℝ) : ℝ) : ℂ) / fctNcCK .ce K4 (-1) c L1 α *
        (qLamC c ζ * (fctPsiK .ce K4 (-1) c L1 α w - (((π ^ 2 / 6 * D0 : ℝ) : ℂ) * w ^ (1 / 2 : ℂ))) +
        (qLamC c ζ - qLamC c 1) * (((π ^ 2 / 6 * D0 : ℝ) : ℂ) * w ^ (1 / 2 : ℂ))) + ceT1Sp h c ζ‖ ≤
      (2 * |uctCAi| * c ^ (1 / 6 : ℝ)) * (1 * (C_Ψ_err * c ^ (-(2 / 3 : ℝ)) * (|y| / c) ^ (1 / 2 : ℝ) * (1 + |y|))) +
      (2 * |uctCAi| * c ^ (1 / 6 : ℝ)) * (4 * ‖w‖ * ((π ^ 2 / 6 * D0) * ‖w ^ (1 / 2 : ℂ)‖)) +
      C_sp * c⁻¹ * |y| ^ (1 / 2 : ℝ) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hterm3)
    rw [norm_mul]
    exact (mul_le_mul hpref_ub htri_in (norm_nonneg _) (by positivity)).trans_eq (mul_add _ _ _)
  have hnn1 : 0 ≤ (8 * |uctCAi| * ((π ^ 2 / 6) * (11 / 10))) * c⁻¹ * |y| ^ (1 / 2 : ℝ) := by positivity
  have hnn2 : 0 ≤ C_sp * c⁻¹ * |y| ^ (3 / 2 : ℝ) := by positivity
  have hC1_le : 2 * |uctCAi| * C_Ψ_err + 8 * |uctCAi| * ((π ^ 2 / 6) * (11 / 10)) + C_sp ≤ C_1rem := by
    dsimp only [C_1rem]; linarith
  have htot : (2 * |uctCAi| * C_Ψ_err) * c⁻¹ * (|y| ^ (1 / 2 : ℝ) + |y| ^ (3 / 2 : ℝ)) +
      (8 * |uctCAi| * ((π ^ 2 / 6) * (11 / 10))) * c⁻¹ * |y| ^ (3 / 2 : ℝ) +
      C_sp * c⁻¹ * |y| ^ (1 / 2 : ℝ) ≤
      C_1rem * c⁻¹ * (|y| ^ (1 / 2 : ℝ) + |y| ^ (3 / 2 : ℝ)) + s := by
    have heq : (2 * |uctCAi| * C_Ψ_err + 8 * |uctCAi| * ((π ^ 2 / 6) * (11 / 10)) + C_sp) * c⁻¹ *
        (|y| ^ (1 / 2 : ℝ) + |y| ^ (3 / 2 : ℝ)) =
        (2 * |uctCAi| * C_Ψ_err) * c⁻¹ * (|y| ^ (1 / 2 : ℝ) + |y| ^ (3 / 2 : ℝ)) +
        (8 * |uctCAi| * ((π ^ 2 / 6) * (11 / 10))) * c⁻¹ * |y| ^ (1 / 2 : ℝ) +
        (8 * |uctCAi| * ((π ^ 2 / 6) * (11 / 10))) * c⁻¹ * |y| ^ (3 / 2 : ℝ) +
        C_sp * c⁻¹ * |y| ^ (1 / 2 : ℝ) + C_sp * c⁻¹ * |y| ^ (3 / 2 : ℝ) := by ring
    have hc1rem : (2 * |uctCAi| * C_Ψ_err + 8 * |uctCAi| * ((π ^ 2 / 6) * (11 / 10)) + C_sp) * c⁻¹ *
        (|y| ^ (1 / 2 : ℝ) + |y| ^ (3 / 2 : ℝ)) ≤
        C_1rem * c⁻¹ * (|y| ^ (1 / 2 : ℝ) + |y| ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le (inv_nonneg.mpr hc0.le))
        (add_nonneg (Real.rpow_nonneg (abs_nonneg y) _) (Real.rpow_nonneg (abs_nonneg y) _))
    linarith only [heq, hc1rem, hnn1, hnn2, hs0]
  exact htri.trans (by linarith only [hterm1, hterm2, htot])

end FormalResearch.SignUncertainty
