module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Parts
public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Weights

/-!
# `ctu:tip-kernel` (3): the chart assembly in the variable `w = κσ` (piece 5b)

`core_decomp`: the exact decomposition of `∫_a^b k(ŵ) ŵ' Ā` for `Ā = Ā₀ + Ā₁ w + r` into the polynomial part (the closed forms
`M(ŵ b) - M(ŵ a)` and `Mom(ŵ b) - Mom(ŵ a) - ∫ e G`) and the remainder.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuT3Core

open UpperA5WindowAiry UpperA5WindowFinitePart FormalResearch.Special UpperDesign CtuT3Freg CtuT3Chart CtuT3Kernel
  CtuT3Parts CtuT3Weights UpperA5FPPair

variable {e e' : ℝ → ℝ} {a b : ℝ}

/-- The mass and first moment along the chart: `∫_a^b G = M(ŵ b) - M(ŵ a)`, `∫_a^b ŵ G = Mom(ŵ b) - Mom(ŵ a)`. -/
lemma chart_mass_moment (hab : a ≤ b) (hd : ∀ w ∈ Icc a b, HasDerivAt e (e' w) w) (hc : ContinuousOn e' (Icc a b)) :
    (∫ w in a..b, airyWindowKernel (w + e w) * (1 + e' w)) =
      airyWindowMass (b + e b) - airyWindowMass (a + e a) ∧
    (∫ w in a..b, (w + e w) * (airyWindowKernel (w + e w) * (1 + e' w))) =
      airyWindowFirstMoment (b + e b) - airyWindowFirstMoment (a + e a) := by
  have hGc := G_continuousOn hd hc
  have hch : ContinuousOn (fun w => w + e w) (Icc a b) := fun w hw =>
    (chart_hasDerivAt (hd w hw)).continuousAt.continuousWithinAt
  constructor
  · refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w => airyWindowMass (w + e w)) (fun w hw => ?_)
      (hGc.intervalIntegrable_of_Icc hab)
    rw [uIcc_of_le hab] at hw
    exact (hasDerivAt_airyWindowMass (w + e w)).comp w (chart_hasDerivAt (hd w hw))
  · refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w => airyWindowFirstMoment (w + e w)) (fun w hw => ?_)
      ((hch.mul hGc).intervalIntegrable_of_Icc hab)
    rw [uIcc_of_le hab] at hw
    have := (hasDerivAt_airyWindowFirstMoment (w + e w)).comp w (chart_hasDerivAt (hd w hw))
    convert this using 1
    · rfl
    · ring

/-- The polynomial part: `|∫_a^b G - P0 b| ≤ C(b^{-2} + ε₀ b^{-3/2}) + 4K/a²`. -/
lemma mass_part : ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b ε₀ : ℝ} {e e' : ℝ → ℝ}, a ≤ -11 → 12 ≤ b → 0 ≤ ε₀ → ε₀ ≤ 1 / 4 →
    (∀ w ∈ Icc a b, HasDerivAt e (e' w) w) → ContinuousOn e' (Icc a b) → (∀ w ∈ Icc a b, |e w| ≤ ε₀) →
    (∀ w ∈ Icc a b, |e' w| ≤ 1 / 2) →
    |(∫ w in a..b, airyWindowKernel (w + e w) * (1 + e' w)) - P0 b| ≤
      C * (b ^ (-(2) : ℝ) + ε₀ * b ^ (-(3 / 2) : ℝ) + 1 / a ^ 2) := by
  obtain ⟨C1, hC1, hfreg⟩ := freg_bounds
  obtain ⟨Kl, hKl, hlobe⟩ := lobe_end_bounds
  refine ⟨C1 + 4 * Kl, by positivity, ?_⟩
  intro a b ε₀ e e' ha hb hε0 hε hd hc he he'
  have hab : a ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hmm := (chart_mass_moment hab hd hc).1
  rw [hmm]
  have hbd := (hfreg ε₀ (e b) b hε0 hε (he b ⟨hab, le_rfl⟩) hb0).2 (by linarith)
  have hea := abs_le.mp (he a ⟨le_rfl, hab⟩)
  have hwa : a + e a ≤ -10 := by linarith [hea.2]
  have hma := (hlobe (a + e a) hwa).1
  have h1 : a + e a ≤ a / 2 := by linarith only [hea.2, ha, hε]
  have hsq : a ^ 2 / 4 ≤ (a + e a) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ -(a + e a + a / 2) by linarith only [h1, ha])]
  have ha2 : 0 < a ^ 2 := by nlinarith only [ha]
  have hma' : |airyWindowMass (a + e a)| ≤ 4 * Kl * (1 / a ^ 2) := by
    refine hma.trans ?_
    rw [div_le_iff₀ (by linarith only [hsq, ha2])]
    have : 4 * Kl * (1 / a ^ 2) * (a + e a) ^ 2 ≥ 4 * Kl * (1 / a ^ 2) * (a ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have e1 : 4 * Kl * (1 / a ^ 2) * (a ^ 2 / 4) = Kl := by
      have : a ≠ 0 := ne_of_lt (by linarith only [ha])
      field_simp
    linarith only [this, e1]
  have hpw : 0 ≤ b ^ (-(2) : ℝ) + ε₀ * b ^ (-(3 / 2) : ℝ) := by positivity
  have hq : 0 ≤ 1 / a ^ 2 := by positivity
  calc |airyWindowMass (b + e b) - airyWindowMass (a + e a) - P0 b|
      ≤ |airyWindowMass (b + e b) - P0 b| + |airyWindowMass (a + e a)| := by
        have := abs_sub (airyWindowMass (b + e b) - P0 b) (airyWindowMass (a + e a))
        calc _ = |(airyWindowMass (b + e b) - P0 b) - airyWindowMass (a + e a)| := by ring_nf
          _ ≤ _ := this
    _ ≤ C1 * (b ^ (-(2) : ℝ) + ε₀ * b ^ (-(3 / 2) : ℝ)) + 4 * Kl * (1 / a ^ 2) := add_le_add hbd hma'
    _ ≤ _ := by nlinarith only [hpw, hq, hC1, hKl]

/-- The lobe end: `|M(ŵ a)|, |Mom(ŵ a)| ≤ 4 K / a²`. -/
lemma lobe_a : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a ea : ℝ}, a ≤ -11 → |ea| ≤ 1 / 4 →
    |airyWindowMass (a + ea)| ≤ K * (1 / a ^ 2) ∧ |airyWindowFirstMoment (a + ea)| ≤ K * (1 / a ^ 2) := by
  obtain ⟨Kl, hKl, hlobe⟩ := lobe_end_bounds
  refine ⟨4 * Kl, by positivity, ?_⟩
  intro a ea ha hea
  have hea' := abs_le.mp hea
  have hwa : a + ea ≤ -10 := by linarith [hea'.2]
  have h1 : a + ea ≤ a / 2 := by linarith only [hea'.2, ha]
  have hsq : a ^ 2 / 4 ≤ (a + ea) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ -(a + ea + a / 2) by linarith only [h1, ha])]
  have ha2 : 0 < a ^ 2 := by nlinarith only [ha]
  have ha0 : a ≠ 0 := ne_of_lt (by linarith only [ha])
  have key : Kl / (a + ea) ^ 2 ≤ 4 * Kl * (1 / a ^ 2) := by
    rw [div_le_iff₀ (by linarith only [hsq, ha2])]
    have : 4 * Kl * (1 / a ^ 2) * (a + ea) ^ 2 ≥ 4 * Kl * (1 / a ^ 2) * (a ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have e1 : 4 * Kl * (1 / a ^ 2) * (a ^ 2 / 4) = Kl := by field_simp
    linarith only [this, e1]
  obtain ⟨h1', h2'⟩ := hlobe (a + ea) hwa
  exact ⟨h1'.trans key, h2'.trans key⟩

/-- The first-moment part: `|∫_a^b w G - P1 b| ≤ C (1/b + ε₀ b^{-1/2} + ε₁ (1 + √b) + 1/a²)`. -/
lemma moment_part : ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b ε₀ ε₁ : ℝ} {e e' : ℝ → ℝ}, a ≤ -11 → 12 ≤ b → 0 ≤ ε₀ → ε₀ ≤ 1 / 4 →
    0 ≤ ε₁ → ε₁ ≤ 1 / 2 → (∀ w ∈ Icc a b, HasDerivAt e (e' w) w) → ContinuousOn e' (Icc a b) →
    (∀ w ∈ Icc a b, |e w| ≤ ε₀) → (∀ w ∈ Icc a b, |e' w| ≤ ε₁) →
    |(∫ w in a..b, w * (airyWindowKernel (w + e w) * (1 + e' w))) - P1 b| ≤
      C * (1 / b + ε₀ * b ^ (-(1 / 2) : ℝ) + ε₁ * (1 + √b) + 1 / a ^ 2) := by
  obtain ⟨Cm, hCm, hmass⟩ := mass_part
  obtain ⟨Cp, hCp, hprim⟩ := airy_window_primitive_estimates
  obtain ⟨Cs, hCs, hshift⟩ := shift_bounds
  obtain ⟨Kla, hKla, hla⟩ := lobe_a
  obtain ⟨Cw, hCw, hweight⟩ := weight_int
  refine ⟨2 * Cp + Cs + Kla + 2 + 3 * Cm + Cw, by positivity, ?_⟩
  intro a b ε₀ ε₁ e e' ha hb hε0 hε hε1 hε1' hd hc he he'
  have hab : a ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have ha0 : a ≤ 0 := by linarith
  have hGc := G_continuousOn hd hc
  have hch : ContinuousOn (fun w => w + e w) (Icc a b) := fun w hw =>
    (chart_hasDerivAt (hd w hw)).continuousAt.continuousWithinAt
  obtain ⟨hmm, hmo⟩ := chart_mass_moment hab hd hc
  have h0m : (0 : ℝ) ∈ Icc a b := ⟨ha0, hb0.le⟩
  set e0 := e 0 with he0
  have he0b : |e0| ≤ ε₀ := he 0 h0m
  -- the decomposition of `∫ w G`
  have hee : ∀ w ∈ Icc a b, |e w - e0| ≤ ε₁ * |w| := fun w hw => by
    have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := e) (f' := e') (C := ε₁)
      (fun x hx => (hd x hx).hasDerivWithinAt) (fun x hx => by rw [Real.norm_eq_abs]; exact he' x hx) h0m hw
    simpa [Real.norm_eq_abs, he0] using this
  have hec : ContinuousOn e (Icc a b) := fun w hw => (hd w hw).continuousAt.continuousWithinAt
  have c1 : ContinuousOn (fun w => (w + e w) * (airyWindowKernel (w + e w) * (1 + e' w))) (Icc a b) := hch.mul hGc
  have c2 : ContinuousOn (fun w => e0 * (airyWindowKernel (w + e w) * (1 + e' w))) (Icc a b) :=
    continuousOn_const.mul hGc
  have c3 : ContinuousOn (fun w => (e w - e0) * (airyWindowKernel (w + e w) * (1 + e' w))) (Icc a b) :=
    (hec.sub continuousOn_const).mul hGc
  have i1 : IntervalIntegrable (fun w => (w + e w) * (airyWindowKernel (w + e w) * (1 + e' w))) volume a b :=
    c1.intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun w => e0 * (airyWindowKernel (w + e w) * (1 + e' w))) volume a b :=
    c2.intervalIntegrable_of_Icc hab
  have i3 : IntervalIntegrable (fun w => (e w - e0) * (airyWindowKernel (w + e w) * (1 + e' w))) volume a b :=
    c3.intervalIntegrable_of_Icc hab
  have hdec : (∫ w in a..b, w * (airyWindowKernel (w + e w) * (1 + e' w))) =
      ((airyWindowFirstMoment (b + e b) - airyWindowFirstMoment (a + e a)) -
        e0 * (airyWindowMass (b + e b) - airyWindowMass (a + e a))) -
      ∫ w in a..b, (e w - e0) * (airyWindowKernel (w + e w) * (1 + e' w)) := by
    rw [← hmo, ← hmm, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2,
      ← intervalIntegral.integral_sub (i1.sub i2) i3]
    refine intervalIntegral.integral_congr (fun w _ => ?_)
    ring
  have hea0 : |e a| ≤ 1 / 4 := (he a ⟨le_rfl, hab⟩).trans hε
  have heb0 : |e b| ≤ 1 / 4 := (he b ⟨hab, le_rfl⟩).trans hε
  obtain ⟨hMa, hMoa⟩ := hla ha hea0
  have hb1 : |e b| ≤ ε₀ := he b ⟨hab, le_rfl⟩
  have hbb := abs_le.mp hb1
  have hS10 : 10 ≤ b + e b := by linarith [hbb.1]
  have hSb : b / 2 ≤ b + e b := by linarith [hbb.1]
  -- `Mom(ŵ b) - P1 b`
  have hMomb : |airyWindowFirstMoment (b + e b) - P1 b| ≤ 2 * Cp * (1 / b) + Cs * ε₀ * b ^ (-(1 / 2) : ℝ) := by
    have h1 := (hprim (b + e b) hS10).2
    have h2 := (hshift b (e b) ε₀ (by linarith) hb1 hε).2
    have h3 : Cp / (b + e b) ≤ 2 * Cp * (1 / b) := by
      rw [div_le_iff₀ (by linarith)]
      have : 2 * Cp * (1 / b) * (b + e b) ≥ 2 * Cp * (1 / b) * (b / 2) :=
        mul_le_mul_of_nonneg_left hSb (by positivity)
      have e1 : 2 * Cp * (1 / b) * (b / 2) = Cp := by field_simp
      linarith only [this, e1]
    calc |airyWindowFirstMoment (b + e b) - P1 b|
        ≤ |airyWindowFirstMoment (b + e b) - P1 (b + e b)| + |P1 (b + e b) - P1 b| := abs_sub_le _ _ _
      _ ≤ Cp / (b + e b) + Cs * ε₀ * b ^ (-(1 / 2) : ℝ) := add_le_add h1 h2
      _ ≤ _ := by linarith only [h3]
  -- `|P0 b| ≤ 2 b^{-1/2}`
  have hP0 : |P0 b| ≤ 2 * b ^ (-(1 / 2) : ℝ) := by
    obtain ⟨hα0, hα1⟩ := UpperE8.alpha_bounds
    have hπ : 3 ≤ π := Real.pi_gt_three.le
    have hr : b ^ (-(3 / 2) : ℝ) ≤ b ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have p1 : 0 ≤ b ^ (-(3 / 2) : ℝ) := by positivity
    have p2 : 0 ≤ b ^ (-(1 / 2) : ℝ) := by positivity
    have c1 : 1 / π ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have c2 : (-airyZero 1) / (3 * π) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    unfold P0
    rw [abs_neg, abs_of_nonneg (by positivity)]
    calc 1 / π * b ^ (-(1 / 2) : ℝ) + (-airyZero 1) / (3 * π) * b ^ (-(3 / 2) : ℝ)
        ≤ 1 * b ^ (-(1 / 2) : ℝ) + 1 * b ^ (-(1 / 2) : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right c1 p2) ((mul_le_mul_of_nonneg_right c2 p1).trans (by linarith))
      _ = _ := by ring
  have hI0 := hmass (a := a) (b := b) (ε₀ := ε₀) (e := e) (e' := e') ha hb hε0 hε hd hc he
    (fun w hw => (he' w hw).trans hε1')
  rw [hmm] at hI0
  -- the integral of `(e - e₀) G`
  have hI3 : |∫ w in a..b, (e w - e0) * (airyWindowKernel (w + e w) * (1 + e' w))| ≤ ε₁ * (Cw * (1 + √b)) := by
    have hg : ContinuousOn (fun w => ε₁ * (|w| * (|airyWindowKernel (w + e w)| * (1 + e' w)))) (Icc a b) :=
      continuousOn_const.mul (continuous_abs.continuousOn.mul ((continuous_abs.comp_continuousOn
        (continuous_kernel.comp_continuousOn hch)).mul (continuousOn_const.add hc)))
    have hgi : IntervalIntegrable (fun w => ε₁ * (|w| * (|airyWindowKernel (w + e w)| * (1 + e' w)))) volume a b :=
      hg.intervalIntegrable_of_Icc hab
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hab
      (f := fun w => (e w - e0) * (airyWindowKernel (w + e w) * (1 + e' w)))
      (Eventually.of_forall fun w hw => by
        have hw' : w ∈ Icc a b := ⟨hw.1.le, hw.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |1 + e' w| = 1 + e' w := abs_of_nonneg (by linarith [abs_le.mp ((he' w hw').trans hε1')])
        rw [h1]
        calc |e w - e0| * (|airyWindowKernel (w + e w)| * (1 + e' w))
            ≤ (ε₁ * |w|) * (|airyWindowKernel (w + e w)| * (1 + e' w)) :=
              mul_le_mul_of_nonneg_right (hee w hw') (by
                have := abs_nonneg (airyWindowKernel (w + e w))
                have h2 : 0 ≤ 1 + e' w := by linarith [abs_le.mp ((he' w hw').trans hε1')]
                positivity)
          _ = _ := by ring) hgi
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hweight ha0 (by linarith) hd hc
      (fun w hw => (he w hw).trans (by linarith)) (fun w hw => (he' w hw).trans hε1')) hε1
  rw [hdec]
  have hbr : b ^ (-(2) : ℝ) ≤ 1 / b := by
    rw [Real.rpow_neg hb0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    exact inv_anti₀ hb0 (by nlinarith)
  have hbr2 : b ^ (-(3 / 2) : ℝ) ≤ b ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hx1 : 0 ≤ 1 / b := by positivity
  have hx2 : 0 ≤ ε₀ * b ^ (-(1 / 2) : ℝ) := by positivity
  have hx3 : 0 ≤ ε₁ * (1 + √b) := by positivity
  have hx4 : 0 ≤ 1 / a ^ 2 := by positivity
  have hp2 : 0 ≤ b ^ (-(1 / 2) : ℝ) := by positivity
  have hp3 : 0 ≤ b ^ (-(3 / 2) : ℝ) := by positivity
  have hp4 : 0 ≤ b ^ (-(2) : ℝ) := by positivity
  -- `|e₀ I₀|`
  have hT3 : |e0 * (airyWindowMass (b + e b) - airyWindowMass (a + e a))| ≤
      2 * (ε₀ * b ^ (-(1 / 2) : ℝ)) + Cm * (1 / b + ε₀ * b ^ (-(1 / 2) : ℝ) + 1 / a ^ 2) := by
    have hI : |airyWindowMass (b + e b) - airyWindowMass (a + e a)| ≤
        2 * b ^ (-(1 / 2) : ℝ) + Cm * (b ^ (-(2) : ℝ) + ε₀ * b ^ (-(3 / 2) : ℝ) + 1 / a ^ 2) := by
      calc _ ≤ |P0 b| + |(airyWindowMass (b + e b) - airyWindowMass (a + e a)) - P0 b| := by
            have := abs_add_le (P0 b) ((airyWindowMass (b + e b) - airyWindowMass (a + e a)) - P0 b)
            calc _ = |P0 b + ((airyWindowMass (b + e b) - airyWindowMass (a + e a)) - P0 b)| := by ring_nf
              _ ≤ _ := this
        _ ≤ _ := add_le_add hP0 hI0
    rw [abs_mul]
    calc |e0| * |airyWindowMass (b + e b) - airyWindowMass (a + e a)|
        ≤ ε₀ * (2 * b ^ (-(1 / 2) : ℝ) + Cm * (b ^ (-(2) : ℝ) + ε₀ * b ^ (-(3 / 2) : ℝ) + 1 / a ^ 2)) :=
          mul_le_mul he0b hI (abs_nonneg _) hε0
      _ ≤ _ := by
          have m1 : ε₀ * b ^ (-(2) : ℝ) ≤ 1 / b := by nlinarith only [hbr, hε0, hε, hp4]
          have m2 : ε₀ * (ε₀ * b ^ (-(3 / 2) : ℝ)) ≤ ε₀ * b ^ (-(1 / 2) : ℝ) := by
            have : ε₀ * b ^ (-(3 / 2) : ℝ) ≤ b ^ (-(1 / 2) : ℝ) := by nlinarith only [hbr2, hε0, hε, hp3]
            exact mul_le_mul_of_nonneg_left this hε0
          have m3 : ε₀ * (1 / a ^ 2) ≤ 1 / a ^ 2 := by nlinarith only [hε0, hε, hx4]
          have : ε₀ * (Cm * (b ^ (-(2) : ℝ) + ε₀ * b ^ (-(3 / 2) : ℝ) + 1 / a ^ 2)) ≤
              Cm * (1 / b + ε₀ * b ^ (-(1 / 2) : ℝ) + 1 / a ^ 2) := by
            have : ε₀ * (b ^ (-(2) : ℝ) + ε₀ * b ^ (-(3 / 2) : ℝ) + 1 / a ^ 2) ≤ 1 / b + ε₀ * b ^ (-(1 / 2) : ℝ) + 1 / a ^ 2 := by
              nlinarith only [m1, m2, m3]
            nlinarith only [this, hCm]
          nlinarith only [this, hε0]
  have hq := abs_le.mp hMomb
  have hq2 := abs_le.mp hMoa
  have hq3 := abs_le.mp hT3
  have hq4 := abs_le.mp hI3
  have hxs : 0 ≤ Kla * (1 / a ^ 2) := by positivity
  rw [abs_le]
  constructor <;> nlinarith only [hq.1, hq.2, hq2.1, hq2.2, hq3.1, hq3.2, hq4.1, hq4.2, hx1, hx2, hx3, hx4, hCp, hCs, hKla, hCm, hCw]

end FormalResearch.ModularBootstrap.FiveTerm.CtuT3Core
