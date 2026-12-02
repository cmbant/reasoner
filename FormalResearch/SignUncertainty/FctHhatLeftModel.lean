/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatCutModel
public import FormalResearch.SignUncertainty.FctHhatConj

/-!
# `ĥ` macroscopic band: the half-line model transform from the full-line cut moments (`fct:hhat-mac`)

`integral_conj_symm`: a conjugate-symmetric integrable `F` has `∫_ℝ F = 2 Re ∫_{(0,∞)} F` (real).
`hhatModelAmp_conj`: `G_ρ(-τ) = conj G_ρ(τ)`.
`hhatModel_fullLine`: `∫_ℝ G_ρ e^{iωτ} = ∑ coefficients · hhatCutMoment ψ₀ ρ j c⁻¹ ω`, `j ∈ {0,2,3,6}`.
`hhatModel_halfline_re`: `2 Re ∫_{(0,∞)} G_ρ e^{iωτ} = Re(L_0 - i(π²/36) c L_3 - (π⁴/2592) c² L_6 + b L_2) - (cut errors)`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.SignUncertainty

/-- A conjugate-symmetric integrable function has real full-line integral `2 Re` of the half-line integral. -/
lemma integral_conj_symm {F : ℝ → ℂ} (hint : Integrable F) (hF : ∀ τ, F (-τ) = starRingEnd ℂ (F τ)) :
    (∫ τ : ℝ, F τ) = ((2 * (∫ τ in Ioi (0 : ℝ), F τ).re : ℝ) : ℂ) := by
  have hsplit : (∫ τ : ℝ, F τ) = (∫ τ in Iic (0 : ℝ), F τ) + ∫ τ in Ioi (0 : ℝ), F τ :=
    by rw [← integral_add_compl measurableSet_Iic hint, compl_Iic]
  have hneg : (∫ τ in Iic (0 : ℝ), F τ) = starRingEnd ℂ (∫ τ in Ioi (0 : ℝ), F τ) := by
    have := integral_comp_neg_Ioi (0 : ℝ) F
    rw [neg_zero] at this
    rw [← this, ← integral_conj]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ => hF τ
  rw [hsplit, hneg, add_comm, Complex.add_conj]

lemma hhatPsi0_neg (t : ℝ) : hhatPsi0 (-t) = hhatPsi0 t := by
  unfold hhatPsi0 smoothCutoff0
  rw [show 2 * (-t / 2) = -(2 * (t / 2)) by ring, FormalResearch.SignUncertainty.CtOuter.chi_neg]

/-- **Conjugate symmetry of the cut model.** -/
lemma hhatModelAmp_conj {c : ℝ} (hc : 0 < c) (b ρ τ : ℝ) :
    hhatModelAmp c b ρ (-τ) = starRingEnd ℂ (hhatModelAmp c b ρ τ) := by
  unfold hhatModelAmp hhatPoly
  rw [show -τ / ρ = -(τ / ρ) by ring, hhatPsi0_neg, regSqrt_neg (one_div_pos.mpr hc) τ]
  simp only [map_mul, map_add, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

/-- The cut moment integrand is integrable (continuous, compactly supported). -/
lemma integrable_cutMom {lam : ℝ} (hl : 0 < lam) {ρ : ℝ} (hρ : 0 < ρ) (ω : ℝ) (j : ℕ) :
    Integrable (fun τ : ℝ => ((hhatPsi0 (τ / ρ) : ℝ) : ℂ) * hhatMomInt j lam ω 0 τ) := by
  have hcont : Continuous (fun τ : ℝ => ((hhatPsi0 (τ / ρ) : ℝ) : ℂ) * hhatMomInt j lam ω 0 τ) := by
    have h1 : Continuous (fun τ : ℝ => ((hhatPsi0 (τ / ρ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hhatPsi0_continuous.comp (continuous_id.div_const ρ))
    have h2 : Continuous (fun τ : ℝ => hhatMomInt j lam ω 0 τ) := by
      unfold hhatMomInt
      have h3 : Continuous (fun τ : ℝ => regSqrt lam τ) := (contDiff_regSqrt hl).continuous
      exact (h3.mul (Complex.continuous_ofReal.pow j)).mul (by fun_prop)
    exact h1.mul h2
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * ρ)) (b := 2 * ρ)) fun τ hτ => ?_
  have h2 : 2 * ρ < |τ| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hτ
    rcases hτ with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact h
  have : hhatPsi0 (τ / ρ) = 0 := by
    apply hhatPsi0_zero
    rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ]; exact h2.le
  simp [this]

/-- The cut model integrand as a combination of cut moment integrands. -/
lemma hhatModel_integrand_eq (c b ρ ω τ : ℝ) :
    hhatModelAmp c b ρ τ * Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ)) =
      ((hhatPsi0 (τ / ρ) : ℝ) : ℂ) * hhatMomInt 0 (1 / c) ω 0 τ + (b : ℂ) * (((hhatPsi0 (τ / ρ) : ℝ) : ℂ) * hhatMomInt 2 (1 / c) ω 0 τ) +
        (-(Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ))) * (((hhatPsi0 (τ / ρ) : ℝ) : ℂ) * hhatMomInt 3 (1 / c) ω 0 τ) +
        (-(((π ^ 4 / 2592 * c ^ 2 : ℝ)) : ℂ)) * (((hhatPsi0 (τ / ρ) : ℝ) : ℂ) * hhatMomInt 6 (1 / c) ω 0 τ) := by
  unfold hhatModelAmp hhatPoly hhatMomInt regSqrt
  simp only [zero_mul, Complex.ofReal_zero, sub_zero]
  push_cast
  ring

lemma integrable_hhatModel {c b ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (ω : ℝ) :
    Integrable (fun τ : ℝ => hhatModelAmp c b ρ τ * Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ))) := by
  have hl : 0 < 1 / c := one_div_pos.mpr hc
  have hI := fun j => integrable_cutMom hl hρ ω j
  simp_rw [hhatModel_integrand_eq]
  exact (((hI 0).add ((hI 2).const_mul _)).add ((hI 3).const_mul _)).add ((hI 6).const_mul _)

/-- **The full-line integral of the cut model against `e^{iωτ}`** is the combination of cut moments. -/
lemma hhatModel_fullLine {c b ρ ω : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    (∫ τ : ℝ, hhatModelAmp c b ρ τ * Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ))) =
      hhatCutMoment hhatPsi0 ρ 0 (1 / c) ω + (b : ℂ) * hhatCutMoment hhatPsi0 ρ 2 (1 / c) ω +
        (-(Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ))) * hhatCutMoment hhatPsi0 ρ 3 (1 / c) ω +
        (-(((π ^ 4 / 2592 * c ^ 2 : ℝ)) : ℂ)) * hhatCutMoment hhatPsi0 ρ 6 (1 / c) ω := by
  have hl : 0 < 1 / c := one_div_pos.mpr hc
  have hI := fun j => integrable_cutMom hl hρ ω j
  simp_rw [hhatModel_integrand_eq]
  rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
  · rfl
  · exact hI 0
  · exact (hI 2).const_mul _
  · exact (hI 0).add ((hI 2).const_mul _)
  · exact (hI 3).const_mul _
  · exact ((hI 0).add ((hI 2).const_mul _)).add ((hI 3).const_mul _)
  · exact (hI 6).const_mul _

/-- **Half-line model transform.**  The real part of the half-line integral of the cut model equals half the real part of the
uncut moment combination, up to the cut errors `O((1+|b|)(1+c²) ω^{-81} ρ^{1/2-81})`. -/
theorem hhatModel_halfline : ∃ C : ℝ, 0 ≤ C ∧ ∀ {c b ρ ω : ℝ}, 0 < c → 0 < ρ → ρ ≤ 1 → 0 < ω →
    |(∫ τ in Ioi (0 : ℝ), hhatModelAmp c b ρ τ * Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ))).re -
        1 / 2 * (hhatLim 0 (1 / c) ω - Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ) * hhatLim 3 (1 / c) ω -
          ((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * hhatLim 6 (1 / c) ω + (b : ℂ) * hhatLim 2 (1 / c) ω).re| ≤
      C * ((1 + |b|) * (1 + c ^ 2)) * ((ω ^ 81)⁻¹ * ρ ^ (1 / 2 - ((81 : ℕ) : ℝ))) := by
  obtain ⟨C0, hC00, h0⟩ := hhatCutMoment_eq (n := 81) 0 (by norm_num)
  obtain ⟨C2, hC20, h2⟩ := hhatCutMoment_eq (n := 81) 2 (by norm_num)
  obtain ⟨C3, hC30, h3⟩ := hhatCutMoment_eq (n := 81) 3 (by norm_num)
  obtain ⟨C6, hC60, h6⟩ := hhatCutMoment_eq (n := 81) 6 (by norm_num)
  refine ⟨C0 + C2 + C3 + C6, by positivity, fun {c b ρ ω} hc hρ hρ1 hω => ?_⟩
  have hl : 0 < 1 / c := one_div_pos.mpr hc
  obtain ⟨I0, hI0, hb0⟩ := h0 hl hω hρ hρ1
  obtain ⟨I2, hI2, hb2⟩ := h2 hl hω hρ hρ1
  obtain ⟨I3, hI3, hb3⟩ := h3 hl hω hρ hρ1
  obtain ⟨I6, hI6, hb6⟩ := h6 hl hω hρ hρ1
  have hF := integral_conj_symm (integrable_hhatModel (b := b) hc hρ ω) (fun τ => by
    rw [hhatModelAmp_conj hc, map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 2
    push_cast
    ring)
  rw [hhatModel_fullLine hc hρ, hI0, hI2, hI3, hI6] at hF
  set N := ∫ τ in Ioi (0 : ℝ), hhatModelAmp c b ρ τ * Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ)) with hN
  set m := hhatLim 0 (1 / c) ω - Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ) * hhatLim 3 (1 / c) ω -
    ((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * hhatLim 6 (1 / c) ω + (b : ℂ) * hhatLim 2 (1 / c) ω with hm
  set E : ℂ := I0 + (b : ℂ) * I2 - Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ) * I3 - ((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * I6 with hE
  have hdiff : ((2 * N.re : ℝ) : ℂ) = m - E := by
    rw [← hF, hm, hE]; ring
  have hre : 2 * N.re = (m - E).re := by
    have := congrArg Complex.re hdiff
    simpa using this
  have hN' : N.re - 1 / 2 * m.re = -(1 / 2 * E.re) := by
    rw [Complex.sub_re] at hre; linarith only [hre]
  rw [hN', abs_neg]
  have hEre : |E.re| ≤ ‖E‖ := Complex.abs_re_le_norm E
  have hρe : ∀ j : ℕ, ρ ^ ((j : ℝ) + 1 / 2 - ((81 : ℕ) : ℝ)) ≤ ρ ^ (1 / 2 - ((81 : ℕ) : ℝ)) := fun j =>
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
  have hW0 : 0 ≤ (ω ^ 81)⁻¹ * ρ ^ (1 / 2 - ((81 : ℕ) : ℝ)) := by positivity
  set W : ℝ := (ω ^ 81)⁻¹ * ρ ^ (1 / 2 - ((81 : ℕ) : ℝ)) with hW
  have bd : ∀ (j : ℕ) (Cj : ℝ), 0 ≤ Cj → ∀ I : ℂ, ‖I‖ ≤ Cj * (ω ^ 81)⁻¹ * ρ ^ ((j : ℝ) + 1 / 2 - ((81 : ℕ) : ℝ)) →
      ‖I‖ ≤ Cj * W := fun j Cj hCj I hI => by
    refine hI.trans ?_
    calc Cj * (ω ^ 81)⁻¹ * ρ ^ ((j : ℝ) + 1 / 2 - ((81 : ℕ) : ℝ)) ≤ Cj * (ω ^ 81)⁻¹ * ρ ^ (1 / 2 - ((81 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hρe j) (by positivity)
      _ = Cj * W := by rw [hW]; ring
  have n0 := bd 0 C0 hC00 I0 (by simpa using hb0)
  have n2 := bd 2 C2 hC20 I2 (by simpa using hb2)
  have n3 := bd 3 C3 hC30 I3 (by simpa using hb3)
  have n6 := bd 6 C6 hC60 I6 (by simpa using hb6)
  have hD1 : 1 ≤ (1 + |b|) * (1 + c ^ 2) := by
    have h1 : 1 ≤ 1 + |b| := by linarith only [abs_nonneg b]
    have h2 : 1 ≤ 1 + c ^ 2 := by nlinarith only [sq_nonneg c]
    nlinarith only [h1, h2]
  have hπ : π ^ 2 / 36 ≤ 1 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
  have hπ4 : π ^ 4 / 2592 ≤ 1 := by
    have : π ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 4
    nlinarith only [this]
  have k2 : ‖(b : ℂ)‖ ≤ (1 + |b|) * (1 + c ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs]; nlinarith only [abs_nonneg b, sq_nonneg c]
  have k3 : ‖Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ)‖ ≤ (1 + |b|) * (1 + c ^ 2) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith only [hπ, hc, sq_nonneg (c - 1), abs_nonneg b, sq_nonneg c, mul_nonneg (abs_nonneg b) (sq_nonneg c),
      mul_nonneg (abs_nonneg b) hc.le]
  have k6 : ‖((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ)‖ ≤ (1 + |b|) * (1 + c ^ 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith only [hπ4, sq_nonneg c, abs_nonneg b, mul_nonneg (abs_nonneg b) (sq_nonneg c)]
  have hD0 : 0 ≤ (1 + |b|) * (1 + c ^ 2) := by linarith only [hD1]
  have hEn : ‖E‖ ≤ (C0 + C2 + C3 + C6) * ((1 + |b|) * (1 + c ^ 2)) * W := by
    rw [hE]
    have t1 : ‖I0 + (b : ℂ) * I2 - Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ) * I3 - ((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * I6‖ ≤
        ‖I0‖ + ‖(b : ℂ)‖ * ‖I2‖ + ‖Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ)‖ * ‖I3‖ + ‖((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ)‖ * ‖I6‖ := by
      refine (norm_sub_le _ _).trans ?_
      gcongr
      · refine (norm_sub_le _ _).trans ?_
        gcongr
        · refine (norm_add_le _ _).trans ?_
          gcongr
          rw [norm_mul]
        · rw [norm_mul]
      · rw [norm_mul]
    refine t1.trans ?_
    have m2 := mul_le_mul k2 n2 (norm_nonneg _) hD0
    have m3 := mul_le_mul k3 n3 (norm_nonneg _) hD0
    have m6 := mul_le_mul k6 n6 (norm_nonneg _) hD0
    have n0' : ‖I0‖ ≤ C0 * ((1 + |b|) * (1 + c ^ 2)) * W := by
      refine n0.trans ?_
      have := mul_le_mul_of_nonneg_left hD1 (mul_nonneg hC00 hW0)
      nlinarith only [this]
    nlinarith only [n0', m2, m3, m6, mul_nonneg hC00 hD0, mul_nonneg hC20 hD0, mul_nonneg hC30 hD0, mul_nonneg hC60 hD0, hW0]
  calc |1 / 2 * E.re| = 1 / 2 * |E.re| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ 1 / 2 * ‖E‖ := by gcongr
    _ ≤ (C0 + C2 + C3 + C6) * ((1 + |b|) * (1 + c ^ 2)) * W := by
        have : 0 ≤ (C0 + C2 + C3 + C6) * ((1 + |b|) * (1 + c ^ 2)) * W := by positivity
        linarith only [hEn, this]

/-- info: 'FormalResearch.SignUncertainty.hhatModel_halfline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatModel_halfline

end FormalResearch.SignUncertainty
