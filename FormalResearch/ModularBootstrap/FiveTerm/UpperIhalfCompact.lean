module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfIntegrals
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAiryBCBounds
public import FormalResearch.Special.AirySquare

/-!
# The undamped kernel and the absolute estimates for ΔI

The Airy-square identity converts ΔI to a single integral with weight
s⁻¹ᐟ²(1 − exp(−τs)). Boundary cancellation controls the large-argument
error. On the compact window the Airy exponential bound suffices.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special UpperDesign

/-- **C11, cts:Ihalf-bnds.** The undamped kernel at every real argument. -/
theorem ihalf_zero (u : ℝ) :
    Ihalf u 0 = 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * airyAi u ^ 2 := by
  unfold Ihalf
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
  rw [integral_rpow_neg_half_airyAi, Real.sqrt_eq_rpow,
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one]
  ring

/-- The regularized integral for the Airy-square difference of C11. -/
theorem deltaI_eq_integral_stepW0 {τ : ℝ} (hτ : -(2 / 3 : ℝ) < τ) (v : ℝ) :
    DeltaI v τ = √π * ∫ s in Ioi (0 : ℝ), stepW0 τ s * airyAi (s - 2 ^ (2 / 3 : ℝ) * v) := by
  let X := (2 : ℝ) ^ (2 / 3 : ℝ) * v
  have h0 := integrableOn_airyLaplaceWeight_mul_airyAi (p := -(1 / 2)) (τ := 0)
    (by norm_num) (by norm_num) X
  have ht := integrableOn_airyLaplaceWeight_mul_airyAi (p := -(1 / 2)) (τ := τ)
    (by norm_num) hτ X
  rw [DeltaI, ← ihalf_zero, Ihalf, Ihalf, ← mul_sub]
  simp only [mul_neg, ← sub_eq_add_neg]
  change √π * ((∫ s in Ioi (0 : ℝ), airyLaplaceWeight (-(1 / 2)) 0 s * airyAi (s - X)) -
      ∫ s in Ioi (0 : ℝ), airyLaplaceWeight (-(1 / 2)) τ s * airyAi (s - X)) = _
  rw [← integral_sub h0 ht]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [airyLaplaceWeight, stepW0, zero_mul, neg_zero, Real.exp_zero, mul_one]
  ring

/-- **C11, cts:Ihalf-bnds, first large-argument estimate.** The absolute bound
for ΔI − M in E4b also holds at τ = 1. -/
theorem deltaI_sub_mker_bound : ∃ C : ℝ, 0 < C ∧ ∀ τ v : ℝ, 0 < τ → τ ≤ 1 → 1 ≤ v →
    |DeltaI v τ - Mker v τ| ≤ C * τ / v := by
  obtain ⟨K, hK⟩ := airyBC_bnd_W0
  refine ⟨√π * max K 1, mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
    (lt_of_lt_of_le zero_lt_one (le_max_right K 1)), fun τ v hτ hτ1 hv => ?_⟩
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hM : Mker v τ = √π * stepW0 τ (2 ^ (2 / 3 : ℝ) * v) := by
    have hX : ((2 : ℝ) ^ (2 / 3 : ℝ) * v) ^ (-(1 / 2) : ℝ) =
        2 ^ (-(1 / 3) : ℝ) * v ^ (-(1 / 2) : ℝ) := by
      rw [Real.mul_rpow (by positivity) hv0.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hE : τ * (2 ^ (2 / 3 : ℝ) * v) = 2 ^ (2 / 3 : ℝ) * τ * v := by ring
    rw [Mker, stepW0, hX, hE]
    ring
  rw [deltaI_eq_integral_stepW0 (by linarith only [hτ]) v, hM, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ √π * (K * τ / v) := mul_le_mul_of_nonneg_left (hK τ v hτ hτ1 hv) (Real.sqrt_nonneg _)
    _ ≤ √π * (max K 1 * τ / v) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.le) hv0.le)
        (Real.sqrt_nonneg _)
    _ = _ := by ring

private lemma shifted_integral_compact_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ℝ) (a v : ℝ), 0 ≤ a → |v| ≤ 4 →
      (∀ s : ℝ, 0 < s → |w s| ≤ a * s ^ (1 / 2 : ℝ)) →
      |∫ s in Ioi (0 : ℝ), w s * airyAi (s - 2 ^ (2 / 3 : ℝ) * v)| ≤ C * a := by
  obtain ⟨K, hK, hA⟩ := abs_airyAi_sub_le_exp
  let k : ℝ := 2 ^ (2 / 3 : ℝ)
  let G := airyLaplaceWeight (1 / 2) (2 / 3)
  let D := K * Real.exp (2 / 3 * (k * 4))
  have hG : IntegrableOn G (Ioi 0) := integrableOn_airyLaplaceWeight (by norm_num) (by norm_num)
  have hG0 : 0 ≤ ∫ s in Ioi (0 : ℝ), G s := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact airyLaplaceWeight_nonneg _ _ (le_of_lt hs)
  have hD : 0 ≤ D := by positivity
  refine ⟨D * (∫ s in Ioi (0 : ℝ), G s) + 1, by positivity, fun w a v ha hv hw => ?_⟩
  have h := norm_integral_le_of_norm_le (hG.const_mul (D * a)) (f := fun s =>
    w s * airyAi (s - k * v)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      have hE : Real.exp (2 / 3 * (k * v)) ≤ Real.exp (2 / 3 * (k * 4)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_abs_self v |>.trans hv) (by positivity)) (by norm_num)
      have hA' : |airyAi (s - k * v)| ≤ D * Real.exp (-(2 / 3 : ℝ) * s) :=
        (hA s (k * v)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hK) (Real.exp_pos _).le)
      rw [Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ (a * s ^ (1 / 2 : ℝ)) * (D * Real.exp (-(2 / 3 : ℝ) * s)) :=
          mul_le_mul (hw s hs0) hA' (abs_nonneg _) (by positivity)
        _ = D * a * G s := by simp only [G, airyLaplaceWeight, neg_mul]; ring)
  rw [Real.norm_eq_abs, integral_const_mul] at h
  exact h.trans (by linarith only [ha, show (D * a) * (∫ s in Ioi (0 : ℝ), G s) =
    D * (∫ s in Ioi (0 : ℝ), G s) * a by ring])

/-- **C11, cts:Ihalf-bnds, compact-window clauses.** Both exact compact-window
estimates of E4b hold for all positive damping. -/
theorem deltaI_j32_compact_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ τ v : ℝ, 0 < τ → |v| ≤ 4 →
      |DeltaI v τ| ≤ C * τ ∧ |J32 v τ| ≤ C := by
  obtain ⟨K, hK, h⟩ := shifted_integral_compact_bound
  refine ⟨(√π + 1) * K, by positivity, fun τ v hτ hv => ?_⟩
  have hV (s : ℝ) (hs : 0 < s) : |stepV0 τ s| ≤ 1 * s ^ (1 / 2 : ℝ) := by
    rw [one_mul]
    exact stepV0_bound hτ.le hs
  have hJ := h (stepV0 τ) 1 v zero_le_one hv hV
  have hd := h (stepW0 τ) τ v hτ.le hv (fun _ hs => stepW0_bound hτ.le hs)
  constructor
  · rw [deltaI_eq_integral_stepW0 (by linarith only [hτ]) v, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)).trans
      (by nlinarith only [mul_nonneg hK.le hτ.le])
  · change |(∫ s in Ioi (0 : ℝ), stepV0 τ s * airyAi (s - 2 ^ (2 / 3 : ℝ) * v))| ≤ _
    simpa only [mul_one] using hJ.trans
      (by nlinarith only [mul_nonneg (Real.sqrt_nonneg π) hK.le] :
        K * 1 ≤ (√π + 1) * K)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ihalf_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ihalf_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.deltaI_eq_integral_stepW0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deltaI_eq_integral_stepW0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.deltaI_sub_mker_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deltaI_sub_mker_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.deltaI_j32_compact_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deltaI_j32_compact_bounds

end FormalResearch.ModularBootstrap.FiveTerm
