module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPJet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFinitePart
public import FormalResearch.Special.AiryPwsDeriv

/-! # A5 step (4a-i): the Airy kernel paired with a holomorphic amplitude

* `lobe_end_bounds`: the mass and first-moment primitives of the Airy kernel are `O(a^{-2})` at a
  far lobe end `a ≤ -10` (they are exponentially small; the polynomial form is all A5 needs).
* `holo_airy_pairing`: for `A` holomorphic and bounded by `M` on `ball 0 R`, `10 ≤ S ≤ R/2`,
  `-R < a ≤ -10`, the integral `∫_a^S Re A(-v) k(v) dv` equals the Airy finite part of the real trace
  with the Cauchy jet `A0 = Re A(0)`, `A1 = -Re A'(0)`, up to
  `K (M/R^2 (1 + log S) + (|A0| + |A1|)(S^{-2} + a^{-2}) ...)`.
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPair

open UpperA5WindowAiry UpperA5WindowFinitePart UpperA5FPJet UpperDesign FormalResearch.Special

/-- `exp (-L) ≤ 24 / L^4` for `L > 0`. -/
theorem exp_neg_le_inv4 {L : ℝ} (hL : 0 < L) : Real.exp (-L) ≤ 24 / L ^ 4 := by
  have h := Real.pow_div_factorial_le_exp (x := L) hL.le 4
  have h24 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h24] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith only [h, hL]

/-- Mass primitive at a far lobe end. -/
theorem mass_lobe_end : ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, a ≤ -10 → |airyWindowMass a| ≤ K / a ^ 2 := by
  have hir : Integrable (fun u : ℝ => (fAiry (u : ℂ)).re) := UpperE8.fAiry_integral_zero.1.re
  refine ⟨9 * 24, by norm_num, fun a ha => ?_⟩
  set L : ℝ := -a with hLdef
  have hL : 10 ≤ L := by linarith only [ha]
  have hLp : 0 < L := by linarith only [hL]
  have hint : IntegrableOn (fun u : ℝ => 9 * Real.exp (-(3 * L)) * Real.exp (-u)) (Ioi L) :=
    (_root_.integrableOn_exp_neg_Ioi L).const_mul _
  have hbd : ∀ u ∈ Ioi L, ‖(fAiry (u : ℂ)).re‖ ≤ 9 * Real.exp (-(3 * L)) * Real.exp (-u) := by
    intro u hu
    have hu10 : 10 ≤ u := hL.trans (le_of_lt hu)
    have h1 := UpperE8.fAiry_pos_le hu10
    have h2 : 4 * u ≤ (4 / 3) * u ^ (3 / 2 : ℝ) := by
      have hsq : 3 ≤ Real.sqrt u := by
        rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith only [hu10])
      have : u ^ (3 / 2 : ℝ) = u * Real.sqrt u := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by linarith only [hu10]) (by norm_num)]; norm_num
      rw [this]; nlinarith only [hsq, hu10]
    rw [Real.norm_eq_abs]
    refine h1.trans ?_
    have : Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) ≤ Real.exp (-(3 * L)) * Real.exp (-u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hLu : L ≤ u := le_of_lt hu
      nlinarith only [h2, hLu]
    nlinarith only [this]
  have hmass : airyWindowMass a = ∫ u in Ioi L, (fAiry (u : ℂ)).re := by
    simp only [airyWindowMass, hLdef]
  rw [hmass]
  have hle := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi L)) hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hbd))
  rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi] at hle
  rw [Real.norm_eq_abs] at hle
  refine hle.trans ?_
  have h4 := exp_neg_le_inv4 hLp
  have h5 : 9 * Real.exp (-(3 * L)) * Real.exp (-L) ≤ 9 * 1 * Real.exp (-L) := by
    have : Real.exp (-(3 * L)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hLp])
    gcongr
  have hLa : L ^ 2 = a ^ 2 := by rw [hLdef]; ring
  have hL2 : 24 / L ^ 4 ≤ 24 / L ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
    nlinarith only [h1, sq_nonneg L]
  rw [← hLa]
  calc 9 * Real.exp (-(3 * L)) * Real.exp (-L) ≤ 9 * 1 * Real.exp (-L) := h5
    _ ≤ 9 * (24 / L ^ 4) := by nlinarith only [h4]
    _ ≤ 9 * (24 / L ^ 2) := by nlinarith only [hL2]
    _ = 9 * 24 / L ^ 2 := by ring

/-- Energy term at a far lobe end. -/
theorem energy_lobe_end : ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, a ≤ -10 → |airyEnergy a| ≤ K / a ^ 2 := by
  obtain ⟨C0, hC0, h0⟩ := abs_airyAi_le_exp
  obtain ⟨C1, hC1, h1⟩ := abs_airyD_le 1
  rw [airyD_one] at h1
  refine ⟨(C1 ^ 2 * 4 + C0 ^ 2 + 1) * (24 * (81 / 256)), by positivity, fun a ha => ?_⟩
  set s : ℝ := -a with hs
  have hs10 : 10 ≤ s := by linarith only [ha]
  have hsp : 0 < s := by linarith only [hs10]
  have hA := h0 s
  have hD := h1 s
  rw [abs_of_pos hsp] at hD
  have e1 : airyEnergy a = airyAi' s ^ 2 + a * airyAi s ^ 2 := by
    unfold airyEnergy
    rw [show -a = s from rfl]
  have hex : Real.exp (-(2 / 3) * s) ^ 2 = Real.exp (-(4 / 3) * s) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexp : Real.exp (-(4 / 3) * s) ≤ 24 * (3 / 4) ^ 4 / s ^ 4 := by
    have := exp_neg_le_inv4 (L := 4 / 3 * s) (by positivity)
    rw [show -(4 / 3) * s = -(4 / 3 * s) by ring]
    refine this.trans (le_of_eq ?_)
    field_simp
  rw [e1]
  have hAi2 : airyAi s ^ 2 ≤ C0 ^ 2 * Real.exp (-(4 / 3) * s) := by
    have := sq_le_sq' (abs_le.mp hA).1 (abs_le.mp hA).2
    rw [mul_pow, hex] at this; exact this
  have hAd2 : airyAi' s ^ 2 ≤ C1 ^ 2 * (1 + s) ^ 2 * Real.exp (-(4 / 3) * s) := by
    have hb : |airyAi' s| ≤ C1 * (1 + s) * Real.exp (-(2 / 3) * s) := by
      simpa [abs_of_pos hsp] using hD
    have := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    calc airyAi' s ^ 2 ≤ (C1 * (1 + s) * Real.exp (-(2 / 3) * s)) ^ 2 := this
      _ = C1 ^ 2 * (1 + s) ^ 2 * Real.exp (-(4 / 3) * s) := by rw [mul_pow, mul_pow, hex]
  have hE : 0 ≤ Real.exp (-(4 / 3) * s) := (Real.exp_pos _).le
  have hs1 : 1 ≤ s := by linarith only [hs10]
  have h1s : (1 + s) ^ 2 ≤ 4 * s ^ 2 := by nlinarith only [hs1]
  have hbig : |airyAi' s ^ 2 + a * airyAi s ^ 2| ≤
      (C1 ^ 2 * 4 + C0 ^ 2 + 1) * (s ^ 2 * Real.exp (-(4 / 3) * s)) := by
    have hpos1 : 0 ≤ airyAi' s ^ 2 := sq_nonneg _
    have hpos2 : 0 ≤ airyAi s ^ 2 := sq_nonneg _
    have hsa : a = -s := by rw [hs]; ring
    calc |airyAi' s ^ 2 + a * airyAi s ^ 2| ≤ |airyAi' s ^ 2| + |a * airyAi s ^ 2| := abs_add_le _ _
      _ ≤ airyAi' s ^ 2 + s * airyAi s ^ 2 := by
          rw [abs_of_nonneg hpos1, abs_mul, abs_of_nonneg hpos2, hsa, abs_neg, abs_of_pos hsp]
      _ ≤ C1 ^ 2 * (1 + s) ^ 2 * Real.exp (-(4 / 3) * s) + s * (C0 ^ 2 * Real.exp (-(4 / 3) * s)) := by
          gcongr
      _ ≤ _ := by
          have h2 : C1 ^ 2 * (1 + s) ^ 2 * Real.exp (-(4 / 3) * s) ≤ C1 ^ 2 * 4 * (s ^ 2 * Real.exp (-(4 / 3) * s)) := by
            have := mul_le_mul_of_nonneg_left h1s (mul_nonneg (sq_nonneg C1) hE)
            nlinarith only [this, sq_nonneg C1, hE]
          have h3 : s * (C0 ^ 2 * Real.exp (-(4 / 3) * s)) ≤ C0 ^ 2 * (s ^ 2 * Real.exp (-(4 / 3) * s)) := by
            have : s ≤ s ^ 2 := by nlinarith only [hs1]
            have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg C0) hE)
            nlinarith only [this]
          have h4 : 0 ≤ s ^ 2 * Real.exp (-(4 / 3) * s) := by positivity
          nlinarith only [h2, h3, h4]
  refine hbig.trans ?_
  have : s ^ 2 * Real.exp (-(4 / 3) * s) ≤ s ^ 2 * (24 * (3 / 4) ^ 4 / s ^ 4) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have hsq : s ^ 2 * (24 * (3 / 4) ^ 4 / s ^ 4) = 24 * (81 / 256) / a ^ 2 := by
    rw [show a ^ 2 = s ^ 2 by rw [hs]; ring]
    field_simp
    norm_num
  rw [hsq] at this
  have hpos : 0 ≤ C1 ^ 2 * 4 + C0 ^ 2 + 1 := by positivity
  calc (C1 ^ 2 * 4 + C0 ^ 2 + 1) * (s ^ 2 * Real.exp (-(4 / 3) * s))
      ≤ (C1 ^ 2 * 4 + C0 ^ 2 + 1) * (24 * (81 / 256) / a ^ 2) := mul_le_mul_of_nonneg_left this hpos
    _ = _ := by ring

theorem lobe_end_bounds : ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, a ≤ -10 →
    |airyWindowMass a| ≤ K / a ^ 2 ∧ |airyWindowFirstMoment a| ≤ K / a ^ 2 := by
  obtain ⟨K1, hK1, h1⟩ := mass_lobe_end
  obtain ⟨K2, hK2, h2⟩ := energy_lobe_end
  have hα : 0 < -airyZero 1 := neg_pos.mpr (airyZero_neg 1)
  refine ⟨K1 + K2 + (-airyZero 1) * K1, by positivity, fun a ha => ⟨?_, ?_⟩⟩
  · have := h1 a ha
    have : K1 / a ^ 2 ≤ (K1 + K2 + (-airyZero 1) * K1) / a ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith only [hK2, hα, hK1]) (by positivity)
    linarith only [h1 a ha, this]
  · unfold airyWindowFirstMoment
    calc |airyEnergy a + (-airyZero 1) * airyWindowMass a|
        ≤ |airyEnergy a| + |(-airyZero 1) * airyWindowMass a| := abs_add_le _ _
      _ ≤ K2 / a ^ 2 + (-airyZero 1) * (K1 / a ^ 2) := by
          rw [abs_mul, abs_of_pos hα]
          exact add_le_add (h2 a ha) (mul_le_mul_of_nonneg_left (h1 a ha) hα.le)
      _ = (K2 + (-airyZero 1) * K1) / a ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [hK1]) (by positivity)

/-- The Airy kernel paired with the real trace of a bounded holomorphic amplitude, in finite-part form.
`A0 = Re A(0)`, `A1 = -Re A'(0)`, `B = 25 M / R²`; the lobe end `a` may be anywhere in `(-R, -10]`. -/
theorem holo_airy_pairing :
    ∃ K : ℝ, 0 < K ∧ ∀ {A : ℂ → ℂ} {R M a S : ℝ}, 0 < R → DifferentiableOn ℂ A (ball 0 R) →
      (∀ z ∈ ball (0 : ℂ) R, ‖A z‖ ≤ M) → -R < a → a ≤ -10 → 10 ≤ S → S ≤ R / 2 →
      |(∫ v in a..S, realTrace A v * airyWindowKernel v) -
        airyWindowFinitePart (realTrace A) (realTrace A 0) (-(deriv A 0).re) S| ≤
        K * (25 * M / R ^ 2 * (1 + Real.log S) + |realTrace A 0| * S ^ (-2 : ℝ) +
          |(-(deriv A 0).re)| / S + (|realTrace A 0| + |(-(deriv A 0).re)|) / a ^ 2) := by
  obtain ⟨K, hK, hW⟩ := weighted_window_finite_part
  obtain ⟨Kl, hKl, hL⟩ := lobe_end_bounds
  refine ⟨K + Kl, by positivity, ?_⟩
  intro A R M a S hR hA hM haR ha hS hSR
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hR))
  have hB : 0 ≤ 25 * M / R ^ 2 := by positivity
  have hdA : DifferentiableOn ℂ (deriv A) (ball 0 R) := hA.deriv isOpen_ball
  have hv : ∀ v ∈ Icc a S, |v| < R := by
    intro v hv
    rw [abs_lt]; constructor
    · linarith only [hv.1, haR]
    · linarith only [hv.2, hSR, hR]
  have hderiv : ∀ v ∈ Icc a S, HasDerivAt (realTrace A) (-(deriv A ((-v : ℝ) : ℂ)).re) v :=
    fun v hv' => hasDerivAt_realTrace hA (hv v hv')
  -- continuity of the derivative on [0, S]
  have hcont : ContinuousOn (fun v : ℝ => -(deriv A ((-v : ℝ) : ℂ)).re) (Icc 0 S) := by
    intro v hvm
    have hvR : |v| < R := by
      rw [abs_of_nonneg hvm.1]; linarith only [hvm.2, hSR, hR]
    have hmem : ((-v : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hvR
    have hc : ContinuousAt (deriv A) ((-v : ℝ) : ℂ) :=
      (hdA.differentiableAt (isOpen_ball.mem_nhds hmem)).continuousAt
    have hc2 : ContinuousAt (fun v : ℝ => deriv A ((-v : ℝ) : ℂ)) v :=
      ContinuousAt.comp (g := deriv A) (f := fun v : ℝ => ((-v : ℝ) : ℂ)) hc (by fun_prop)
    exact ((Complex.continuous_re.continuousAt.comp hc2).neg).continuousWithinAt
  have hval : ∀ v ∈ Icc a S, |realTrace A v - realTrace A 0 - (-(deriv A 0).re) * v| ≤
      25 * M / R ^ 2 * v ^ 2 := fun v hv' => realTrace_remainder hR hA hM (hv v hv')
  have hder : ∀ v ∈ Icc 0 S, |-(deriv A ((-v : ℝ) : ℂ)).re - (-(deriv A 0).re)| ≤ 25 * M / R ^ 2 * v := by
    intro v hv'
    have h := realTrace_deriv_remainder hR hA hM (v := v) (by
      rw [abs_of_nonneg hv'.1]; linarith only [hv'.2, hSR])
    rwa [abs_of_nonneg hv'.1] at h
  have hmain := hW (a := a) (S := S) (B := 25 * M / R ^ 2) (A₀ := realTrace A 0) (A₁ := -(deriv A 0).re)
    (A := realTrace A) (A' := fun v => -(deriv A ((-v : ℝ) : ℂ)).re) (by linarith only [ha]) hS hB hderiv hcont hval hder
  obtain ⟨hm, hmo⟩ := hL a ha
  have hlobe : |realTrace A 0 * airyWindowMass a + (-(deriv A 0).re) * airyWindowFirstMoment a| ≤
      (|realTrace A 0| + |(-(deriv A 0).re)|) * (Kl / a ^ 2) := by
    calc _ ≤ |realTrace A 0 * airyWindowMass a| + |(-(deriv A 0).re) * airyWindowFirstMoment a| := abs_add_le _ _
      _ ≤ |realTrace A 0| * (Kl / a ^ 2) + |(-(deriv A 0).re)| * (Kl / a ^ 2) := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) (mul_le_mul_of_nonneg_left hmo (abs_nonneg _))
      _ = _ := by ring
  have e : (∫ v in a..S, realTrace A v * airyWindowKernel v) -
      airyWindowFinitePart (realTrace A) (realTrace A 0) (-(deriv A 0).re) S =
      ((∫ v in a..S, realTrace A v * airyWindowKernel v) + realTrace A 0 * airyWindowMass a +
        (-(deriv A 0).re) * airyWindowFirstMoment a -
        airyWindowFinitePart (realTrace A) (realTrace A 0) (-(deriv A 0).re) S) -
      (realTrace A 0 * airyWindowMass a + (-(deriv A 0).re) * airyWindowFirstMoment a) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have h2 : (|realTrace A 0| + |(-(deriv A 0).re)|) * (Kl / a ^ 2) =
      Kl * ((|realTrace A 0| + |(-(deriv A 0).re)|) / a ^ 2) := by ring
  have hpos : 0 ≤ (|realTrace A 0| + |(-(deriv A 0).re)|) / a ^ 2 := by positivity
  have hpos2 : 0 ≤ 25 * M / R ^ 2 * (1 + Real.log S) + |realTrace A 0| * S ^ (-2 : ℝ) + |(-(deriv A 0).re)| / S := by
    have : 0 ≤ Real.log S := Real.log_nonneg (by linarith only [hS])
    have : 0 ≤ S ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith only [hS]) _
    have : 0 ≤ |(-(deriv A 0).re)| / S := div_nonneg (abs_nonneg _) (by linarith only [hS])
    positivity
  nlinarith only [hmain, hlobe, h2, hpos, hpos2, hK, hKl]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPair.holo_airy_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms holo_airy_pairing

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPair
