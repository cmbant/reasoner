module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Kernel
public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Chart

/-!
# `ctu:tip-kernel` (3): weighted integrals of the chart-transformed kernel (piece 5a)

With the chart `ŵ = w + e(w)` (`|e| ≤ 1`, `|e'| ≤ 1/2`) and `G(w) = k(ŵ(w)) ŵ'(w)`:
`weight_int`: `∫_a^b |w| |G(w)| dw ≤ C (1 + √b)` (`a ≤ 0`, `b ≥ 12`), the bound `∫|σ||μ| dt ≲ S^{1/2}` of `ctu:tip-kernel` (3);
`lobe_sq_int`: `∫_a^0 w² |G(w)| dw ≤ L`, the lobe moment.  Both by the change of variables `CtuT3Chart.chart_subst`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuT3Weights

open UpperA5WindowAiry FormalResearch.Special UpperDesign CtuT3Chart CtuT3Kernel

variable {e e' : ℝ → ℝ} {a b : ℝ}

lemma G_continuousOn (hd : ∀ w ∈ Icc a b, HasDerivAt e (e' w) w) (hc : ContinuousOn e' (Icc a b)) :
    ContinuousOn (fun w => airyWindowKernel (w + e w) * (1 + e' w)) (Icc a b) :=
  (continuous_kernel.comp_continuousOn (fun w hw => (chart_hasDerivAt (hd w hw)).continuousAt.continuousWithinAt)).mul
    (continuousOn_const.add hc)

/-- `∫_{a}^{b} |w| |G| ≤ C (1 + √b)`. -/
theorem weight_int : ∃ C : ℝ, 0 ≤ C ∧ ∀ {e e' : ℝ → ℝ} {a b : ℝ}, a ≤ 0 → 12 ≤ b →
    (∀ w ∈ Icc a b, HasDerivAt e (e' w) w) → ContinuousOn e' (Icc a b) → (∀ w ∈ Icc a b, |e w| ≤ 1) →
    (∀ w ∈ Icc a b, |e' w| ≤ 1 / 2) →
    ∫ w in a..b, |w| * (|airyWindowKernel (w + e w)| * (1 + e' w)) ≤ C * (1 + √b) := by
  obtain ⟨L, hL, hLm⟩ := kernel_lobe_moment
  obtain ⟨F, hF, hFe⟩ := kernel_env
  refine ⟨L + 4 * F, by positivity, ?_⟩
  intro e e' a b ha hb hd hc he he'
  have hab : a ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  set g : ℝ → ℝ := fun v => (|v| + 1) * |airyWindowKernel v| with hg
  have hgc : Continuous g := (continuous_abs.add continuous_const).mul continuous_kernel.abs
  have hsub := chart_subst hab hd (fun w hw => (he' w hw).trans (by norm_num)) g
  have hmono : ∫ w in a..b, |w| * (|airyWindowKernel (w + e w)| * (1 + e' w)) ≤
      ∫ w in a..b, g (w + e w) * (1 + e' w) := by
    refine intervalIntegral.integral_mono_on hab ?_ ?_ (fun w hw => ?_)
    · exact ((continuous_abs.continuousOn).mul ((continuous_abs.comp_continuousOn
        (continuous_kernel.comp_continuousOn (fun w hw => (chart_hasDerivAt (hd w hw)).continuousAt.continuousWithinAt))).mul
        (continuousOn_const.add hc))).intervalIntegrable_of_Icc hab
    · exact ((hgc.comp_continuousOn (fun w hw => (chart_hasDerivAt (hd w hw)).continuousAt.continuousWithinAt)).mul
        (continuousOn_const.add hc)).intervalIntegrable_of_Icc hab
    · have h1 : 0 ≤ 1 + e' w := by linarith [abs_le.mp (he' w hw)]
      have h2 : |w| ≤ |w + e w| + 1 := by
        have := abs_le.mp (he w hw)
        calc |w| = |(w + e w) - e w| := by ring_nf
          _ ≤ |w + e w| + |e w| := abs_sub _ _
          _ ≤ _ := by linarith [he w hw]
      simp only [hg]
      calc |w| * (|airyWindowKernel (w + e w)| * (1 + e' w)) = (|w| * |airyWindowKernel (w + e w)|) * (1 + e' w) := by ring
        _ ≤ ((|w + e w| + 1) * |airyWindowKernel (w + e w)|) * (1 + e' w) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) h1
  refine hmono.trans (hsub ▸ ?_)
  -- bound `∫_{ŵ a}^{ŵ b} g`
  have hwa : a + e a ≤ 1 := by linarith [abs_le.mp (he a ⟨le_rfl, hab⟩)]
  have hwb : (1 : ℝ) ≤ b + e b := by linarith [abs_le.mp (he b ⟨hab, le_rfl⟩)]
  have hwb2 : b + e b ≤ 2 * b := by linarith [abs_le.mp (he b ⟨hab, le_rfl⟩)]
  have hmid : ∫ v in (a + e a)..1, g v ≤ L := by
    refine le_trans ?_ (hLm (a + e a) 1 hwa le_rfl)
    refine intervalIntegral.integral_mono_on hwa (hgc.intervalIntegrable _ _)
      (((continuous_abs.add continuous_const).pow 2).mul continuous_kernel.abs |>.intervalIntegrable _ _) (fun v _ => ?_)
    simp only [hg]
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    nlinarith [abs_nonneg v]
  have hhigh : ∫ v in (1 : ℝ)..(b + e b), g v ≤ 4 * F * √b := by
    have hint : IntervalIntegrable (fun v : ℝ => F * v ^ (-(1 / 2) : ℝ)) volume 1 (b + e b) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul F
    refine le_trans (intervalIntegral.integral_mono_on hwb (hgc.intervalIntegrable _ _) hint (fun v hv => ?_)) ?_
    · have hv1 : 1 ≤ v := hv.1
      have hv0 : 0 < v := by linarith
      simp only [hg]
      rw [abs_of_pos hv0]
      have h1 := hFe v
      rw [abs_of_pos hv0] at h1
      have e1 : (v + 1) * (F * (1 + v) ^ (-(3 / 2) : ℝ)) = F * (1 + v) ^ (-(1 / 2) : ℝ) := by
        have : (1 + v) * (1 + v) ^ (-(3 / 2) : ℝ) = (1 + v) ^ (-(1 / 2) : ℝ) := by
          rw [← Real.rpow_one_add' (by linarith) (by norm_num)]; norm_num
        rw [add_comm v 1]; calc _ = F * ((1 + v) * (1 + v) ^ (-(3 / 2) : ℝ)) := by ring
          _ = _ := by rw [this]
      calc (v + 1) * |airyWindowKernel v| ≤ (v + 1) * (F * (1 + v) ^ (-(3 / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = F * (1 + v) ^ (-(1 / 2) : ℝ) := e1
        _ ≤ F * v ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hv0 (by linarith) (by norm_num)) hF
    · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
      have hX : (b + e b) ^ (-(1 / 2) + 1 : ℝ) ≤ 2 * √b := by
        have h1 : (b + e b) ^ (-(1 / 2) + 1 : ℝ) = √(b + e b) := by
          rw [Real.sqrt_eq_rpow]; norm_num
        rw [h1]
        have h2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        calc √(b + e b) ≤ √(2 * b) := Real.sqrt_le_sqrt hwb2
          _ = √2 * √b := Real.sqrt_mul (by norm_num) b
          _ ≤ 2 * √b := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg b)
      rw [show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num] at hX ⊢
      rw [Real.one_rpow]
      calc F * (((b + e b) ^ (1 / 2 : ℝ) - 1) / (1 / 2)) = F * (2 * ((b + e b) ^ (1 / 2 : ℝ) - 1)) := by ring
        _ ≤ F * (2 * (2 * √b)) := mul_le_mul_of_nonneg_left (by linarith only [hX]) hF
        _ = 4 * F * √b := by ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hgc.intervalIntegrable (μ := volume) (a + e a) 1) (hgc.intervalIntegrable (μ := volume) 1 (b + e b))
  rw [← hsplit]
  have hsb : 0 ≤ √b := Real.sqrt_nonneg b
  nlinarith only [hmid, hhigh, hL, hF, hsb]

/-- `∫_a^0 w² |G| ≤ L` (the lobe moment). -/
theorem lobe_sq_int : ∃ L : ℝ, 0 ≤ L ∧ ∀ {e e' : ℝ → ℝ} {a : ℝ}, a ≤ 0 →
    (∀ w ∈ Icc a 0, HasDerivAt e (e' w) w) → ContinuousOn e' (Icc a 0) → (∀ w ∈ Icc a 0, |e w| ≤ 1) →
    (∀ w ∈ Icc a 0, |e' w| ≤ 1 / 2) →
    ∫ w in a..0, w ^ 2 * (|airyWindowKernel (w + e w)| * (1 + e' w)) ≤ L := by
  obtain ⟨L, hL, hLm⟩ := kernel_lobe_moment
  refine ⟨L, hL, ?_⟩
  intro e e' a ha hd hc he he'
  set g : ℝ → ℝ := fun v => (|v| + 1) ^ 2 * |airyWindowKernel v| with hg
  have hgc : Continuous g := ((continuous_abs.add continuous_const).pow 2).mul continuous_kernel.abs
  have hsub := chart_subst ha hd (fun w hw => (he' w hw).trans (by norm_num)) g
  have hch : ContinuousOn (fun w => w + e w) (Icc a 0) := fun w hw =>
    (chart_hasDerivAt (hd w hw)).continuousAt.continuousWithinAt
  have hmono : ∫ w in a..0, w ^ 2 * (|airyWindowKernel (w + e w)| * (1 + e' w)) ≤
      ∫ w in a..0, g (w + e w) * (1 + e' w) := by
    refine intervalIntegral.integral_mono_on ha ?_ ?_ (fun w hw => ?_)
    · exact ((continuousOn_id.pow 2).mul ((continuous_abs.comp_continuousOn
        (continuous_kernel.comp_continuousOn hch)).mul (continuousOn_const.add hc))).intervalIntegrable_of_Icc ha
    · exact ((hgc.comp_continuousOn hch).mul (continuousOn_const.add hc)).intervalIntegrable_of_Icc ha
    · have h1 : 0 ≤ 1 + e' w := by linarith [abs_le.mp (he' w hw)]
      have h2 : |w| ≤ |w + e w| + 1 := by
        calc |w| = |(w + e w) - e w| := by ring_nf
          _ ≤ |w + e w| + |e w| := abs_sub _ _
          _ ≤ _ := by linarith [he w hw]
      have h3 : w ^ 2 ≤ (|w + e w| + 1) ^ 2 := by
        rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      simp only [hg]
      calc w ^ 2 * (|airyWindowKernel (w + e w)| * (1 + e' w)) = (w ^ 2 * |airyWindowKernel (w + e w)|) * (1 + e' w) := by ring
        _ ≤ ((|w + e w| + 1) ^ 2 * |airyWindowKernel (w + e w)|) * (1 + e' w) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)) h1
  refine hmono.trans (hsub ▸ ?_)
  have hle : a + e a ≤ 0 + e 0 := by
    have := chart_strictMonoOn hd (fun w hw => (he' w hw).trans (by norm_num))
    exact this.monotoneOn ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ha
  exact hLm _ _ hle (by linarith [abs_le.mp (he 0 ⟨ha, le_rfl⟩)])

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuT3Weights.weight_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weight_int

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuT3Weights.lobe_sq_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lobe_sq_int

end FormalResearch.ModularBootstrap.FiveTerm.CtuT3Weights
