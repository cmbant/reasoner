module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Freg
public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Chart

/-!
# `ctu:tip-kernel` (3): the finite-part shift of the remainder (piece 4)

In the variable `w = κσ`: for a quadratic remainder `r` (`|r| ≤ B w²`, `|r'| ≤ B w` on `[0, b]`) and a chart shift `e` (`|e| ≤ ε₀ ≤ 1/4`, `|e'| ≤ 1/2`),
`|∫_0^b r(w) k(w + e(w)) (1 + e'(w)) dw - ∫_0^b r(w) ρ(w) dw| ≤ K B (1 + log b + ε₀ √b)`
(`remainder_shift`), by parts with `F_reg(w) = M(w + e(w)) - P0(w)`, `F_reg' = k(ŵ) ŵ' - ρ`.  This is `∫_0^S μ^♯ r = ∫_0^S μ̄ r + O(c^{-4/3} log c)`
of `ctu:tip-kernel` (3).  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuT3Parts

open UpperA5WindowAiry UpperA5WindowFinitePart FormalResearch.Special UpperDesign CtuT3Freg CtuT3Chart CtuT3Kernel

lemma density_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ airyWindowDensity w := by
  obtain ⟨hα0, -⟩ := UpperE8.alpha_bounds
  unfold airyWindowDensity; positivity

lemma continuousOn_density : ContinuousOn airyWindowDensity (Ioi 0) := fun w hw => by
  unfold airyWindowDensity
  have h1 := Real.continuousAt_rpow_const w (-(3 / 2) : ℝ) (Or.inl (ne_of_gt hw))
  have h2 := Real.continuousAt_rpow_const w (-(5 / 2) : ℝ) (Or.inl (ne_of_gt hw))
  exact ((h1.const_mul _).add (h2.const_mul _)).continuousWithinAt

/-- `w² ρ(w) ≤ (1 + α)(w^{-1/2} + w^{1/2})`. -/
lemma sq_mul_density_le {w : ℝ} (hw : 0 < w) :
    w ^ 2 * airyWindowDensity w ≤ (1 + (-airyZero 1)) * (w ^ (-(1 / 2) : ℝ) + w ^ (1 / 2 : ℝ)) := by
  obtain ⟨hα0, -⟩ := UpperE8.alpha_bounds
  have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
  have e1 : w ^ 2 * w ^ (-(3 / 2) : ℝ) = w ^ (1 / 2 : ℝ) := by
    rw [show w ^ 2 = w ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num, ← Real.rpow_add hw]; norm_num
  have e2 : w ^ 2 * w ^ (-(5 / 2) : ℝ) = w ^ (-(1 / 2) : ℝ) := by
    rw [show w ^ 2 = w ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num, ← Real.rpow_add hw]; norm_num
  have hc1 : 1 / (2 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hc2 : (-airyZero 1) / (2 * π) ≤ (-airyZero 1) := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have p1 : 0 ≤ w ^ (1 / 2 : ℝ) := by positivity
  have p2 : 0 ≤ w ^ (-(1 / 2) : ℝ) := by positivity
  unfold airyWindowDensity
  calc w ^ 2 * (1 / (2 * π) * w ^ (-(3 / 2) : ℝ) + (-airyZero 1) / (2 * π) * w ^ (-(5 / 2) : ℝ))
      = 1 / (2 * π) * w ^ (1 / 2 : ℝ) + (-airyZero 1) / (2 * π) * w ^ (-(1 / 2) : ℝ) := by
        rw [← e1, ← e2]; ring
    _ ≤ 1 * w ^ (1 / 2 : ℝ) + (-airyZero 1) * w ^ (-(1 / 2) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 p1) (mul_le_mul_of_nonneg_right hc2 p2)
    _ ≤ _ := by nlinarith only [p1, p2, hα0]

/-- **The finite-part shift of the remainder.** -/
theorem remainder_shift : ∃ K : ℝ, 0 ≤ K ∧ ∀ {b ε₀ B : ℝ} {e e' r r' : ℝ → ℝ}, 12 ≤ b → 0 ≤ ε₀ → ε₀ ≤ 1 / 4 → 0 ≤ B →
    (∀ w ∈ Icc 0 b, HasDerivAt e (e' w) w) → ContinuousOn e' (Icc 0 b) → (∀ w ∈ Icc 0 b, |e w| ≤ ε₀) →
    (∀ w ∈ Icc 0 b, |e' w| ≤ 1 / 2) →
    (∀ w ∈ Icc 0 b, HasDerivAt r (r' w) w) → ContinuousOn r' (Icc 0 b) →
    (∀ w ∈ Icc 0 b, |r w| ≤ B * w ^ 2 ∧ |r' w| ≤ B * w) →
    IntervalIntegrable (fun w => r w * airyWindowDensity w) volume 0 b ∧
    |(∫ w in (0 : ℝ)..b, r w * (airyWindowKernel (w + e w) * (1 + e' w))) -
        ∫ w in (0 : ℝ)..b, r w * airyWindowDensity w| ≤ K * B * (1 + Real.log b + ε₀ * √b) := by
  obtain ⟨C1, hC1, hfreg⟩ := freg_bounds
  refine ⟨4 * C1, by positivity, ?_⟩
  intro b ε₀ B e e' r r' hb hε0 hε hB hde hce hee hee' hdr hcr hrb
  have hb0 : 0 < b := by linarith
  obtain ⟨hα0, -⟩ := UpperE8.alpha_bounds
  have hrc : ContinuousOn r (Icc 0 b) := fun w hw => (hdr w hw).continuousAt.continuousWithinAt
  -- step A: `r ρ` is interval integrable
  have hA : IntervalIntegrable (fun w => r w * airyWindowDensity w) volume 0 b := by
    have hg : IntervalIntegrable (fun w : ℝ => B * ((1 + (-airyZero 1)) * (w ^ (-(1 / 2) : ℝ) + w ^ (1 / 2 : ℝ)))) volume 0 b :=
      (((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).add
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 1 / 2))).const_mul _).const_mul _
    refine hg.mono_fun' ?_ ?_
    · rw [uIoc_of_le hb0.le]
      exact (((hrc.mono Ioc_subset_Icc_self).mul (continuousOn_density.mono (fun w hw => hw.1))).aestronglyMeasurable
        measurableSet_Ioc)
    · rw [uIoc_of_le hb0.le]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun w hw => ?_)
      have hw0 : 0 < w := hw.1
      have hρ := density_nonneg hw0
      have hrw := (hrb w ⟨hw0.le, hw.2⟩).1
      beta_reduce
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ]
      calc |r w| * airyWindowDensity w ≤ B * w ^ 2 * airyWindowDensity w := mul_le_mul_of_nonneg_right hrw hρ
        _ = B * (w ^ 2 * airyWindowDensity w) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (sq_mul_density_le hw0) hB
  -- the regularised mass `F`
  set F : ℝ → ℝ := fun w => airyWindowMass (w + e w) - P0 w with hFdef
  set G : ℝ → ℝ := fun w => airyWindowKernel (w + e w) * (1 + e' w) with hGdef
  have hchc : ContinuousOn (fun w => w + e w) (Icc 0 b) := fun w hw =>
    (chart_hasDerivAt (hde w hw)).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Icc 0 b) :=
    (continuous_kernel.comp_continuousOn hchc).mul (continuousOn_const.add hce)
  -- bounds on `F`
  have hF1 : ∀ w ∈ Ioc (0 : ℝ) 1, |F w| ≤ C1 * w ^ (-(3 / 2) : ℝ) := fun w hw =>
    (hfreg ε₀ (e w) w hε0 hε (hee w ⟨hw.1.le, hw.2.trans (by linarith)⟩) hw.1).1 hw.2
  have hF2 : ∀ w ∈ Icc (1 : ℝ) b, |F w| ≤ C1 * (w ^ (-(2) : ℝ) + ε₀ * w ^ (-(3 / 2) : ℝ)) := fun w hw =>
    (hfreg ε₀ (e w) w hε0 hε (hee w ⟨by linarith [hw.1], hw.2⟩) (by linarith [hw.1])).2 hw.1
  have hr1 : ∀ w ∈ Ioc (0 : ℝ) 1, |r' w * F w| ≤ B * C1 * w ^ (-(1 / 2) : ℝ) := fun w hw => by
    have hw0 := hw.1
    rw [abs_mul]
    have h1 := (hrb w ⟨hw0.le, hw.2.trans (by linarith)⟩).2
    have h2 := hF1 w hw
    have e1 : w * w ^ (-(3 / 2) : ℝ) = w ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_one_add' hw0.le (by norm_num)]; norm_num
    calc |r' w| * |F w| ≤ (B * w) * (C1 * w ^ (-(3 / 2) : ℝ)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = B * C1 * (w * w ^ (-(3 / 2) : ℝ)) := by ring
      _ = _ := by rw [e1]
  have hr2 : ∀ w ∈ Icc (1 : ℝ) b, |r' w * F w| ≤ B * C1 * (w⁻¹ + ε₀ * w ^ (-(1 / 2) : ℝ)) := fun w hw => by
    have hw0 : 0 < w := by linarith [hw.1]
    rw [abs_mul]
    have h1 := (hrb w ⟨hw0.le, hw.2⟩).2
    have h2 := hF2 w hw
    have e1 : w * w ^ (-(3 / 2) : ℝ) = w ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_one_add' hw0.le (by norm_num)]; norm_num
    have e2 : w * w ^ (-(2) : ℝ) = w⁻¹ := by
      rw [← Real.rpow_one_add' hw0.le (by norm_num)]; norm_num [Real.rpow_neg_one]
    calc |r' w| * |F w| ≤ (B * w) * (C1 * (w ^ (-(2) : ℝ) + ε₀ * w ^ (-(3 / 2) : ℝ))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = B * C1 * (w * w ^ (-(2) : ℝ) + ε₀ * (w * w ^ (-(3 / 2) : ℝ))) := by ring
      _ = _ := by rw [e1, e2]
  -- integrals of the majorants
  have hI1 : ∀ s : ℝ, 0 < s → s ≤ 1 → ∫ w in s..1, B * C1 * w ^ (-(1 / 2) : ℝ) ≤ 2 * (B * C1) := fun s hs0 hs1 => by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    have : (0 : ℝ) ≤ s ^ (-(1 / 2) + 1 : ℝ) := by positivity
    norm_num
    nlinarith only [this, mul_nonneg hB hC1]
  have hI2 : ∫ w in (1 : ℝ)..b, B * C1 * (w⁻¹ + ε₀ * w ^ (-(1 / 2) : ℝ)) ≤
      B * C1 * (Real.log b + 2 * (ε₀ * √b)) := by
    have hi1 : IntervalIntegrable (fun w : ℝ => w⁻¹) volume 1 b :=
      intervalIntegral.intervalIntegrable_inv (fun w hw => by
        rw [uIcc_of_le (by linarith)] at hw; exact ne_of_gt (by linarith [hw.1])) continuousOn_id
    have hi2 : IntervalIntegrable (fun w : ℝ => w ^ (-(1 / 2) : ℝ)) volume 1 b :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 (hi2.const_mul _),
      intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos hb0, integral_rpow (Or.inl (by norm_num))]
    have : √b = b ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow b
    norm_num
    rw [this]
    have h1b : (0 : ℝ) ≤ B * C1 := mul_nonneg hB hC1
    have key : ε₀ * ((b ^ (1 / 2 : ℝ) - 1) / (1 / 2)) ≤ 2 * (ε₀ * b ^ (1 / 2 : ℝ)) := by nlinarith only [hε0]
    have := mul_le_mul_of_nonneg_left (add_le_add_right key (Real.log b)) h1b
    linarith only [this]
  have hsq : ∀ x : ℝ, 0 < x → ∀ p : ℝ, x ^ 2 * x ^ p = x ^ (p + 2) := fun x hx p => by
    rw [show x ^ 2 = x ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num, ← Real.rpow_add hx, add_comm]
  -- step B: a bound uniform in `s` for `∫_s^b r (G - ρ)`
  have hB' : ∀ s : ℝ, 0 < s → s < 1 →
      |∫ w in s..b, r w * (G w - airyWindowDensity w)| ≤ 4 * C1 * B * (1 + Real.log b + ε₀ * √b) := by
    intro s hs0 hs1
    have hsb : s ≤ b := by linarith
    have hsub : Icc s b ⊆ Icc 0 b := Icc_subset_Icc hs0.le le_rfl
    have hFd : ∀ x ∈ Icc s b, HasDerivAt F (G x - airyWindowDensity x) x := fun x hx => by
      have hxb : x ∈ Icc 0 b := hsub hx
      have hx0 : 0 < x := lt_of_lt_of_le hs0 hx.1
      have h1 := (hasDerivAt_airyWindowMass (x + e x)).comp x (chart_hasDerivAt (hde x hxb))
      exact h1.sub (P0_deriv hx0)
    have hu : ∀ x ∈ uIcc s b, HasDerivAt r (r' x) x := fun x hx => by
      rw [uIcc_of_le hsb] at hx; exact hdr x (hsub hx)
    have hv : ∀ x ∈ uIcc s b, HasDerivAt F (G x - airyWindowDensity x) x := fun x hx => by
      rw [uIcc_of_le hsb] at hx; exact hFd x hx
    have hu' : IntervalIntegrable r' volume s b := (hcr.mono hsub).intervalIntegrable_of_Icc hsb
    have hv' : IntervalIntegrable (fun x => G x - airyWindowDensity x) volume s b :=
      ((hGc.mono hsub).sub (continuousOn_density.mono (fun x hx => lt_of_lt_of_le hs0 hx.1))).intervalIntegrable_of_Icc hsb
    have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    rw [hp]
    -- the integral of `r' F`
    have hFcont : ContinuousOn F (Icc s b) := fun x hx => (hFd x hx).continuousAt.continuousWithinAt
    have hrF : ContinuousOn (fun x => r' x * F x) (Icc s b) := (hcr.mono hsub).mul hFcont
    have hi_s1 : IntervalIntegrable (fun x => r' x * F x) volume s 1 :=
      (hrF.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hs1.le
    have hi_1b : IntervalIntegrable (fun x => r' x * F x) volume 1 b :=
      (hrF.mono (Icc_subset_Icc hs1.le le_rfl)).intervalIntegrable_of_Icc (by linarith)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_s1 hi_1b
    have hb1 : |∫ x in s..1, r' x * F x| ≤ 2 * (B * C1) := by
      have := intervalIntegral.norm_integral_le_of_norm_le hs1.le
        (Eventually.of_forall fun x hx => by rw [Real.norm_eq_abs]; exact hr1 x ⟨by linarith [hx.1], hx.2⟩)
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul (B * C1))
      rw [Real.norm_eq_abs] at this
      exact this.trans (hI1 s hs0 hs1.le)
    have hb2 : |∫ x in (1 : ℝ)..b, r' x * F x| ≤ B * C1 * (Real.log b + 2 * (ε₀ * √b)) := by
      have hg : IntervalIntegrable (fun w : ℝ => B * C1 * (w⁻¹ + ε₀ * w ^ (-(1 / 2) : ℝ))) volume 1 b := by
        have hi1 : IntervalIntegrable (fun w : ℝ => w⁻¹) volume 1 b :=
          intervalIntegral.intervalIntegrable_inv (fun w hw => by
            rw [uIcc_of_le (by linarith)] at hw; exact ne_of_gt (by linarith [hw.1])) continuousOn_id
        exact (hi1.add ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _)).const_mul _
      have := intervalIntegral.norm_integral_le_of_norm_le (by linarith : (1 : ℝ) ≤ b)
        (Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs]; exact hr2 x ⟨hx.1.le, hx.2⟩) hg
      rw [Real.norm_eq_abs] at this
      exact this.trans hI2
    have hIr : |∫ x in s..b, r' x * F x| ≤ 2 * (B * C1) + B * C1 * (Real.log b + 2 * (ε₀ * √b)) := by
      rw [← hsplit]; exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
    -- the boundary terms
    have hbb : |r b * F b| ≤ B * C1 * (1 + ε₀ * √b) := by
      rw [abs_mul]
      have h1 := (hrb b ⟨hb0.le, le_rfl⟩).1
      have h2 := hF2 b ⟨by linarith, le_rfl⟩
      have e1 : b ^ 2 * b ^ (-(2) : ℝ) = 1 := by rw [hsq b hb0]; norm_num
      have e2 : b ^ 2 * b ^ (-(3 / 2) : ℝ) = √b := by rw [hsq b hb0, Real.sqrt_eq_rpow]; norm_num
      calc |r b| * |F b| ≤ (B * b ^ 2) * (C1 * (b ^ (-(2) : ℝ) + ε₀ * b ^ (-(3 / 2) : ℝ))) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = B * C1 * (b ^ 2 * b ^ (-(2) : ℝ) + ε₀ * (b ^ 2 * b ^ (-(3 / 2) : ℝ))) := by ring
        _ = _ := by rw [e1, e2]
    have hbs : |r s * F s| ≤ B * C1 := by
      rw [abs_mul]
      have h1 := (hrb s ⟨hs0.le, hsb⟩).1
      have h2 := hF1 s ⟨hs0, hs1.le⟩
      have e1 : s ^ 2 * s ^ (-(3 / 2) : ℝ) = s ^ (1 / 2 : ℝ) := by rw [hsq s hs0]; norm_num
      have hs12 : s ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hs0.le hs1.le (by norm_num)
      calc |r s| * |F s| ≤ (B * s ^ 2) * (C1 * s ^ (-(3 / 2) : ℝ)) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = B * C1 * s ^ (1 / 2 : ℝ) := by rw [← e1]; ring
        _ ≤ B * C1 * 1 := mul_le_mul_of_nonneg_left hs12 (mul_nonneg hB hC1)
        _ = _ := mul_one _
    have hlog : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
    have hεs : 0 ≤ ε₀ * √b := by positivity
    have h1b : 0 ≤ B * C1 := mul_nonneg hB hC1
    have a1 := abs_le.mp hbb
    have a2 := abs_le.mp hbs
    have a3 := abs_le.mp hIr
    rw [abs_le]
    have key : B * C1 * (1 + ε₀ * √b) + B * C1 + (2 * (B * C1) + B * C1 * (Real.log b + 2 * (ε₀ * √b))) ≤
        4 * C1 * B * (1 + Real.log b + ε₀ * √b) := by
      have := mul_nonneg h1b hlog
      have := mul_nonneg h1b hεs
      nlinarith only [this, ‹0 ≤ B * C1 * Real.log b›, h1b]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  -- step C: the limit `s → 0⁺`
  have hrG : IntervalIntegrable (fun w => r w * G w) volume 0 b := (hrc.mul hGc).intervalIntegrable_of_Icc hb0.le
  have hmul : (fun w => r w * (G w - airyWindowDensity w)) = fun w => r w * G w - r w * airyWindowDensity w :=
    funext fun w => mul_sub _ _ _
  have hh : IntervalIntegrable (fun w => r w * (G w - airyWindowDensity w)) volume 0 b := by
    rw [hmul]; exact hrG.sub hA
  have hcont := continuousOn_primitive_interval' hh (a := (0 : ℝ)) left_mem_uIcc
  have hlimit := (hcont 0 (show (0 : ℝ) ∈ uIcc 0 b from left_mem_uIcc)).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
      rw [uIcc_of_le hb0.le]
      exact Icc_mem_nhdsGT hb0)))
  have hlim0 : Tendsto (fun s => ∫ w in (0 : ℝ)..s, r w * (G w - airyWindowDensity w)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [intervalIntegral.integral_same] using hlimit
  have hlim : Tendsto (fun s => ∫ w in s..b, r w * (G w - airyWindowDensity w)) (𝓝[>] 0)
      (𝓝 (∫ w in (0 : ℝ)..b, r w * (G w - airyWindowDensity w))) := by
    have := (tendsto_const_nhds (x := ∫ w in (0 : ℝ)..b, r w * (G w - airyWindowDensity w))).sub hlim0
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [Icc_mem_nhdsGT hb0] with s hs
    have hh0s : IntervalIntegrable (fun w => r w * (G w - airyWindowDensity w)) volume 0 s := hh.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le hb0.le]
      exact Icc_subset_Icc_right hs.2)
    exact intervalIntegral.integral_interval_sub_left hh hh0s
  have hbound : |∫ w in (0 : ℝ)..b, r w * (G w - airyWindowDensity w)| ≤ 4 * C1 * B * (1 + Real.log b + ε₀ * √b) :=
    le_of_tendsto hlim.abs (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
      exact hB' s hs.1 hs.2)
  refine ⟨hA, ?_⟩
  have e : (∫ w in (0 : ℝ)..b, r w * (airyWindowKernel (w + e w) * (1 + e' w))) -
      ∫ w in (0 : ℝ)..b, r w * airyWindowDensity w = ∫ w in (0 : ℝ)..b, r w * (G w - airyWindowDensity w) := by
    rw [hmul, intervalIntegral.integral_sub hrG hA]
  rw [e]
  calc _ ≤ 4 * C1 * B * (1 + Real.log b + ε₀ * √b) := hbound
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuT3Parts.remainder_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remainder_shift

end FormalResearch.ModularBootstrap.FiveTerm.CtuT3Parts
