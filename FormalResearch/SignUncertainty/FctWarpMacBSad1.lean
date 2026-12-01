/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.CtOuterBandCore

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: stationary phase with local dispersion data

`LocM cl C₀ τ₀ m m₁ m₂ m₃`: the dispersion data of `MData` (`CtOuterBandReg`) on the window `[τ₀/2, 3τ₀/2]` only, with lower constant `cl`
(`cl τ/(1+τ²) ≤ m₁ ≤ C₀ τ/(1+τ²)`).  `phase_data_loc` and `piece1_loc` are `phase_data` and `piece1` (`CtOuterBandCore`) with these local hypotheses: the
amplitude `B` is supported in `|t| < θ` (`τ = τ₀(1 + t/2)`), so only the window matters; the amplitude weights stay global.

Class: proved (the proofs are those of `phase_data`, `piece1`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.SignUncertainty.CtOsc

/-- Local dispersion data on the window `[τ₀/2, 3τ₀/2]`. -/
structure LocM (cl C0 τ0 : ℝ) (m m1 m2 m3 : ℝ → ℝ) : Prop where
  cl_pos : 0 < cl
  d0 : ∀ τ : ℝ, τ0 / 2 ≤ τ → τ ≤ 3 * τ0 / 2 → HasDerivAt m (m1 τ) τ
  d1 : ∀ τ : ℝ, τ0 / 2 ≤ τ → τ ≤ 3 * τ0 / 2 → HasDerivAt m1 (m2 τ) τ
  d2 : ∀ τ : ℝ, τ0 / 2 ≤ τ → τ ≤ 3 * τ0 / 2 → HasDerivAt m2 (m3 τ) τ
  c3 : ContinuousOn m3 (Icc (τ0 / 2) (3 * τ0 / 2))
  lo : ∀ τ ∈ Icc (τ0 / 2) (3 * τ0 / 2), cl * (τ / (1 + τ ^ 2)) ≤ m1 τ
  hi : ∀ τ ∈ Icc (τ0 / 2) (3 * τ0 / 2), m1 τ ≤ C0 * (τ / (1 + τ ^ 2))
  b2 : ∀ τ ∈ Icc (τ0 / 2) (3 * τ0 / 2), |m2 τ| ≤ C0 / (1 + τ) ^ 2
  b3 : ∀ τ ∈ Icc (τ0 / 2) (3 * τ0 / 2), |m3 τ| ≤ C0 / (1 + τ) ^ 3

lemma mem_win {τ0 : ℝ} (hτ0 : 0 < τ0) : τ0 ∈ Icc (τ0 / 2) (3 * τ0 / 2) :=
  ⟨by linarith, by linarith⟩

section
variable {cl C0 τ0 : ℝ} {m m1 m2 m3 : ℝ → ℝ}

lemma LocM.m1_pos_win (h : LocM cl C0 τ0 m m1 m2 m3) {τ : ℝ} (hτ : τ ∈ Icc (τ0 / 2) (3 * τ0 / 2)) (hτ0 : 0 < τ0) :
    0 < m1 τ := by
  have : 0 < τ := lt_of_lt_of_le (by positivity) hτ.1
  exact lt_of_lt_of_le (by have := h.cl_pos; positivity) (h.lo τ hτ)

lemma LocM.m1_pos (h : LocM cl C0 τ0 m m1 m2 m3) (hτ0 : 0 < τ0) : 0 < m1 τ0 :=
  h.m1_pos_win (mem_win hτ0) hτ0

lemma LocM.cl_le (h : LocM cl C0 τ0 m m1 m2 m3) (hτ0 : 0 < τ0) : cl ≤ C0 := by
  have a := h.lo τ0 (mem_win hτ0)
  have b := h.hi τ0 (mem_win hτ0)
  have hx : 0 < τ0 / (1 + τ0 ^ 2) := by positivity
  have : cl * (τ0 / (1 + τ0 ^ 2)) ≤ C0 * (τ0 / (1 + τ0 ^ 2)) := a.trans b
  exact le_of_mul_le_mul_right this hx

/-- The rescaled phase satisfies the hypotheses of `stat_phase`. -/
theorem phase_data_loc {cl : ℝ} {τ0 : ℝ} (hM : LocM cl C0 τ0 m m1 m2 m3) (hτ0 : 0 < τ0) {ϕ : ℝ → ℝ}
    (hϕ : ∀ τ : ℝ, τ0 / 2 ≤ τ → τ ≤ 3 * τ0 / 2 → HasDerivAt ϕ (m τ - m τ0) τ) :
    Phase (2 * cl / (9 * C0)) (6 * C0 / cl) (fun t => (ϕ (tt τ0 t) - ϕ τ0) / (τ0 ^ 2 * m1 τ0 / 4))
      (fun t => (τ0 / 2) * (m (tt τ0 t) - m τ0) / (τ0 ^ 2 * m1 τ0 / 4))
      (fun t => m1 (tt τ0 t) / m1 τ0) (fun t => (τ0 / 2) * m2 (tt τ0 t) / m1 τ0)
      (fun t => (τ0 / 2) ^ 2 * m3 (tt τ0 t) / m1 τ0) := by
  have hC0 := hM.cl_le hτ0
  have hC0p : 0 < C0 := lt_of_lt_of_le hM.cl_pos hC0
  have hm1 := hM.m1_pos hτ0
  have hD : 0 < τ0 ^ 2 * m1 τ0 / 4 := by positivity
  have hm1lo := hM.lo τ0 (mem_win hτ0)
  have hm1hi := hM.hi τ0 (mem_win hτ0)
  have hν : 0 < τ0 / (1 + τ0 ^ 2) := by positivity
  refine
    { d0 := fun y hy => ?_, d1 := fun y hy => ?_, d2 := fun y hy => ?_, d3 := fun y hy => ?_, c2 := ?_,
      z0 := ?_, z1 := ?_, lo := fun y hy => ?_, b0 := fun y hy => ?_, b1 := fun y hy => ?_, b2 := fun y hy => ?_ }
  · have hτ := tt_pos hτ0 hy
    have := ((hϕ _ (tt_ge hτ0 hy) (tt_le hτ0 hy)).comp y (hasDerivAt_tt τ0 y)).sub_const (ϕ τ0) |>.div_const (τ0 ^ 2 * m1 τ0 / 4)
    refine this.congr_deriv ?_
    ring
  · have hτ := tt_pos hτ0 hy
    have h1 := (hM.d0 _ (tt_ge hτ0 hy) (tt_le hτ0 hy)).comp y (hasDerivAt_tt τ0 y)
    have := ((h1.sub_const (m τ0)).const_mul (τ0 / 2)).div_const (τ0 ^ 2 * m1 τ0 / 4)
    refine this.congr_deriv ?_
    field_simp
    ring
  · have hτ := tt_pos hτ0 hy
    have h1 := (hM.d1 _ (tt_ge hτ0 hy) (tt_le hτ0 hy)).comp y (hasDerivAt_tt τ0 y)
    have := h1.div_const (m1 τ0)
    refine this.congr_deriv ?_
    ring
  · have hτ := tt_pos hτ0 hy
    have h1 := (hM.d2 _ (tt_ge hτ0 hy) (tt_le hτ0 hy)).comp y (hasDerivAt_tt τ0 y)
    have := (h1.const_mul ((τ0 / 2))).div_const (m1 τ0)
    refine this.congr_deriv ?_
    ring
  · have hc3 : ContinuousOn m3 (Icc (τ0 / 2) (3 * τ0 / 2)) := hM.c3
    have hcomp : ContinuousOn (fun t => m3 (tt τ0 t)) (Ioo (-1 : ℝ) 1) :=
      hc3.comp (fun t _ => (hasDerivAt_tt τ0 t).continuousAt.continuousWithinAt)
        (fun t ht => ⟨tt_ge hτ0 ht, tt_le hτ0 ht⟩)
    exact (continuousOn_const.mul hcomp).div_const _
  · simp [tt]
  · have : tt τ0 0 = τ0 := by simp [tt]
    simp [this]
  · have hτ := tt_pos hτ0 hy
    have a1 := ratio_lo hτ0 (tt_ge hτ0 hy) (tt_le hτ0 hy)
    have a2 := hM.lo _ ⟨tt_ge hτ0 hy, tt_le hτ0 hy⟩
    have a3 : cl * (2 / 9 * (τ0 / (1 + τ0 ^ 2))) ≤ m1 (tt τ0 y) :=
      (mul_le_mul_of_nonneg_left a1 hM.cl_pos.le).trans a2
    rw [le_div_iff₀ hm1]
    calc 2 * cl / (9 * C0) * m1 τ0 ≤ 2 * cl / (9 * C0) * (C0 * (τ0 / (1 + τ0 ^ 2))) :=
          mul_le_mul_of_nonneg_left hm1hi (by have := hM.cl_pos; positivity)
      _ = cl * (2 / 9 * (τ0 / (1 + τ0 ^ 2))) := by field_simp
      _ ≤ _ := a3
  · have hτ := tt_pos hτ0 hy
    have a1 := ratio_hi hτ0 (tt_ge hτ0 hy) (tt_le hτ0 hy)
    have a2 := hM.hi _ ⟨tt_ge hτ0 hy, tt_le hτ0 hy⟩
    have hp := hM.m1_pos_win ⟨tt_ge hτ0 hy, tt_le hτ0 hy⟩ hτ0
    rw [abs_of_pos (div_pos hp hm1), div_le_iff₀ hm1]
    calc m1 (tt τ0 y) ≤ C0 * (tt τ0 y / (1 + tt τ0 y ^ 2)) := a2
      _ ≤ C0 * (6 * (τ0 / (1 + τ0 ^ 2))) := mul_le_mul_of_nonneg_left a1 hC0p.le
      _ ≤ 6 * C0 / cl * m1 τ0 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hM.cl_pos]
          nlinarith [mul_le_mul_of_nonneg_left hm1lo (by positivity : (0 : ℝ) ≤ 6 * C0)]
  · have hτ := tt_pos hτ0 hy
    have hu := one_add_ge hτ0 (tt_ge hτ0 hy)
    set u := 1 + tt τ0 y with hu_def
    have hu0 : 0 < u := by rw [hu_def]; linarith
    have hb := hM.b2 _ ⟨tt_ge hτ0 hy, tt_le hτ0 hy⟩
    have e : (1 + tt τ0 y) = u := rfl
    rw [e] at hb
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < τ0 / 2), abs_of_pos hm1, div_le_iff₀ hm1]
    have h1 : τ0 / 2 * |m2 (tt τ0 y)| ≤ τ0 / 2 * (C0 / u ^ 2) := mul_le_mul_of_nonneg_left hb (by positivity)
    have h2 : τ0 / 2 * (C0 / u ^ 2) ≤ 6 * C0 * (τ0 / (1 + τ0 ^ 2)) := by
      have : (1 + τ0 ^ 2) ≤ 12 * u ^ 2 := by nlinarith [sq_nonneg τ0, sq_nonneg (u - (1 + τ0) / 2)]
      rw [show τ0 / 2 * (C0 / u ^ 2) = C0 * τ0 / (2 * u ^ 2) by ring_nf, show 6 * C0 * (τ0 / (1 + τ0 ^ 2)) =
        6 * C0 * τ0 / (1 + τ0 ^ 2) by ring, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ C0 * τ0 := by positivity
      nlinarith [mul_nonneg this (sub_nonneg.2 ‹1 + τ0 ^ 2 ≤ 12 * u ^ 2›)]
    have h3 : 6 * C0 * (τ0 / (1 + τ0 ^ 2)) ≤ 6 * C0 / cl * m1 τ0 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM.cl_pos]
      nlinarith [mul_le_mul_of_nonneg_left hm1lo (by positivity : (0 : ℝ) ≤ 6 * C0)]
    linarith
  · have hτ := tt_pos hτ0 hy
    have hu := one_add_ge hτ0 (tt_ge hτ0 hy)
    set u := 1 + tt τ0 y with hu_def
    have hu0 : 0 < u := by rw [hu_def]; linarith
    have hb := hM.b3 _ ⟨tt_ge hτ0 hy, tt_le hτ0 hy⟩
    have e : (1 + tt τ0 y) = u := rfl
    rw [e] at hb
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < (τ0 / 2) ^ 2), abs_of_pos hm1, div_le_iff₀ hm1]
    have h1 : (τ0 / 2) ^ 2 * |m3 (tt τ0 y)| ≤ (τ0 / 2) ^ 2 * (C0 / u ^ 3) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have h2 : (τ0 / 2) ^ 2 * (C0 / u ^ 3) ≤ 6 * C0 * (τ0 / (1 + τ0 ^ 2)) := by
      have h8 : (1 + τ0) ^ 3 ≤ 8 * u ^ 3 := by
        have : 1 + τ0 ≤ 2 * u := by linarith
        calc (1 + τ0) ^ 3 ≤ (2 * u) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
          _ = 8 * u ^ 3 := by ring
      have h9 : τ0 * (1 + τ0 ^ 2) ≤ 24 * u ^ 3 := by nlinarith [pow_pos hτ0 3, sq_nonneg τ0]
      rw [show (τ0 / 2) ^ 2 * (C0 / u ^ 3) = C0 * τ0 ^ 2 / (4 * u ^ 3) by ring_nf, show 6 * C0 * (τ0 / (1 + τ0 ^ 2)) =
        6 * C0 * τ0 / (1 + τ0 ^ 2) by ring, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ C0 * τ0 := by positivity
      nlinarith [mul_nonneg this (sub_nonneg.2 h9)]
    have h3 : 6 * C0 * (τ0 / (1 + τ0 ^ 2)) ≤ 6 * C0 / cl * m1 τ0 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM.cl_pos]
      nlinarith [mul_le_mul_of_nonneg_left hm1lo (by positivity : (0 : ℝ) ≤ 6 * C0)]
    linarith


/-- **Piece 1** (stationary-phase core): `∫₀^T B e^{icϕ} = e^{iπ/4} √(2π/(c m'(τ₀))) B(τ₀) e^{icϕ(τ₀)} + O(...)`. -/
theorem piece1_loc (cl C0 : ℝ) (hcl : 0 < cl) (hC0 : 0 < C0) :
    ∃ θ K : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ K ∧
      ∀ {m m1 m2 m3 : ℝ → ℝ} {τ0 c T KB : ℝ} {ϕ : ℝ → ℝ} {B B1 B2 : ℝ → ℂ},
        LocM cl C0 τ0 m m1 m2 m3 → 0 < τ0 → 0 < c → 0 < T → 0 ≤ KB →
        1 ≤ c * (τ0 ^ 2 * m1 τ0 / 4) →
        (∀ τ : ℝ, τ0 / 2 ≤ τ → τ ≤ 3 * τ0 / 2 → HasDerivAt ϕ (m τ - m τ0) τ) →
        (∀ τ : ℝ, 0 < τ → HasDerivAt B (B1 τ) τ) → (∀ τ : ℝ, 0 < τ → HasDerivAt B1 (B2 τ) τ) →
        ContinuousOn B2 (Ioi 0) →
        (∀ τ : ℝ, 0 < τ → ‖B τ‖ ≤ KB * τ ^ (1 / 2 : ℝ) / (1 + τ)) →
        (∀ τ : ℝ, 0 < τ → ‖B1 τ‖ ≤ KB * τ ^ (-1 / 2 : ℝ) / (1 + τ)) →
        (∀ τ : ℝ, 0 < τ → ‖B2 τ‖ ≤ KB * τ ^ (-3 / 2 : ℝ) / (1 + τ)) →
        (∀ t : ℝ, θ ≤ |t| → B (tt τ0 t) = 0) → (∀ τ : ℝ, τ ≤ 0 ∨ T ≤ τ → B τ = 0) →
        ‖(∫ τ in (0 : ℝ)..T, B τ * Complex.exp (Complex.I * c * (ϕ τ : ℂ))) -
            Complex.exp ((π : ℂ) / 4 * Complex.I) * ((Real.sqrt (2 * π / (c * m1 τ0)) : ℝ) : ℂ) * B τ0 *
              Complex.exp (Complex.I * c * (ϕ τ0 : ℂ))‖ ≤
          τ0 / 2 * Nn τ0 * K * (4 * KB) / ((c * (τ0 ^ 2 * m1 τ0 / 4)) * Real.sqrt (c * (τ0 ^ 2 * m1 τ0 / 4))) := by
  have hc1 : 0 < 2 * cl / (9 * C0) := by positivity
  obtain ⟨θ, K, hθ0, hθ1, hK0, H⟩ := stat_phase (2 * cl / (9 * C0)) (6 * C0 / cl) hc1
  refine ⟨θ, K, hθ0, hθ1, hK0, ?_⟩
  intro m m1 m2 m3 τ0 c T KB ϕ B B1 B2 hM hτ0 hc hT hKB hlam hϕ hB hB1 hc2 hbB hbB1 hbB2 hsupp hB0
  have hN := Nn_pos hτ0
  have hm1 := hM.m1_pos hτ0
  set D := τ0 ^ 2 * m1 τ0 / 4 with hD
  have hD0 : 0 < D := by positivity
  set lam := c * D with hlam_def
  have hlam0 : 0 < lam := by positivity
  have hph := phase_data_loc hM hτ0 hϕ
  have hA := amp_D2 hτ0 hKB hB hB1 hc2 hbB hbB1 hbB2
  have hsupp' : ∀ t : ℝ, θ ≤ |t| → (Nn τ0)⁻¹ • B (tt τ0 t) = 0 := fun t ht => by rw [hsupp t ht, smul_zero]
  have key := H hph hA hsupp' hlam
  set E0 : ℂ := Complex.exp (Complex.I * c * (ϕ τ0 : ℂ)) with hE0
  set F : ℝ → ℂ := fun τ => B τ * Complex.exp (Complex.I * c * (ϕ τ : ℂ)) with hF
  have h1 : ∫ τ in (0 : ℝ)..T, F τ = ∫ τ, F τ := by
    rw [intervalIntegral.integral_of_le hT.le]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ => ?_
    have : τ ≤ 0 ∨ T ≤ τ := by
      by_contra hcon
      push Not at hcon
      exact hτ ⟨hcon.1, hcon.2.le⟩
    simp [hF, hB0 τ this]
  have hexp : ∀ t : ℝ, F (tt τ0 t) = ((Nn τ0 : ℝ) : ℂ) * E0 *
      ((Nn τ0)⁻¹ • B (tt τ0 t) * Complex.exp (Complex.I * (lam : ℂ) *
        (((ϕ (tt τ0 t) - ϕ τ0) / (τ0 ^ 2 * m1 τ0 / 4) : ℝ) : ℂ))) := by
    intro t
    have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
    have hNc : ((Nn τ0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hexp2 : Complex.exp (Complex.I * c * (ϕ (tt τ0 t) : ℂ)) = E0 * Complex.exp (Complex.I * (lam : ℂ) *
        (((ϕ (tt τ0 t) - ϕ τ0) / (τ0 ^ 2 * m1 τ0 / 4) : ℝ) : ℂ)) := by
      rw [hE0, ← Complex.exp_add]
      congr 1
      rw [hlam_def]
      push_cast
      have : ((τ0 : ℂ) ^ 2 * (m1 τ0 : ℂ) / 4) = (D : ℂ) := by rw [hD]; push_cast; ring
      rw [this]
      field_simp
      ring
    simp only [hF]
    rw [hexp2, Complex.real_smul]
    push_cast
    field_simp
  have h2 : ∫ τ, F τ = ((τ0 / 2 : ℝ) : ℂ) * (((Nn τ0 : ℝ) : ℂ) * E0 * ∫ t : ℝ, ((Nn τ0)⁻¹ • B (tt τ0 t) *
      Complex.exp (Complex.I * (lam : ℂ) * (((ϕ (tt τ0 t) - ϕ τ0) / (τ0 ^ 2 * m1 τ0 / 4) : ℝ) : ℂ)))) := by
    rw [integral_tt hτ0 F]
    congr 1
    rw [← integral_const_mul]
    congr 1; funext t
    exact hexp t
  have hf0 : m1 (tt τ0 0) / m1 τ0 = 1 := by
    have : tt τ0 0 = τ0 := by simp [tt]
    rw [this]; exact div_self hm1.ne'
  have hlead : Complex.exp ((π : ℂ) / 4 * Complex.I) * ((Real.sqrt (2 * π / (c * m1 τ0)) : ℝ) : ℂ) * B τ0 * E0 =
      ((τ0 / 2 : ℝ) : ℂ) * (((Nn τ0 : ℝ) : ℂ) * E0 * (Complex.exp ((π : ℂ) / 4 * Complex.I) *
        ((Real.sqrt (2 * π / (lam * (m1 (tt τ0 0) / m1 τ0))) : ℝ) : ℂ) * ((Nn τ0)⁻¹ • B (tt τ0 0)))) := by
    rw [hf0, mul_one, ← sqrt_scale hτ0 hc hm1]
    have : tt τ0 0 = τ0 := by simp [tt]
    rw [this, Complex.real_smul]
    have hNc : ((Nn τ0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hlam_def, hD]
    push_cast
    field_simp
  rw [h1, h2, hlead, ← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_mul]
  have hE0n : ‖E0‖ = 1 := norm_cexp_phase _ _
  rw [hE0n, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < τ0 / 2), abs_of_pos hN]
  have := key
  calc τ0 / 2 * (Nn τ0 * ‖_‖) ≤ τ0 / 2 * (Nn τ0 * (K * (4 * KB) / (lam * Real.sqrt lam))) := by
        gcongr
    _ = _ := by ring


end

/-- info: 'FormalResearch.SignUncertainty.CtOsc.phase_data_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phase_data_loc

/-- info: 'FormalResearch.SignUncertainty.CtOsc.piece1_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms piece1_loc

end FormalResearch.SignUncertainty.CtOsc
