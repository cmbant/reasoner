module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl6
public import FormalResearch.Special.AiryEnergyAsym

/-!
# FIVE-U package E8, part 25: the Airy energy on the negative axis (inputs for `E8 (v)`)

For `t ≥ 1`: `Ai(-t)² ≤ 9 t^{-1/2}` (`airyAi_neg_sq_le`) and, with the energy `E(t) = Ai'(-t)² + t Ai(-t)²`
(`E' = Ai(-t)²`), `0 ≤ E(t)` and `|π E(t) - √t| ≤ C_E/t` (`energy_close`), `E(t) ≤ C_E' √t` (`energy_le`).
These are the inputs of the exact tail formula for `∫_R^∞ Ai(-t)²/(t - |a_1|) dt` (plan V3 of the notes).

Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special

/-- `Ai(-t)² ≤ 9 t^{-1/2}` for `t > 0`. -/
lemma airyAi_neg_sq_le {t : ℝ} (ht : 0 < t) : airyAi (-t) ^ 2 ≤ 9 * t ^ (-(1 / 2) : ℝ) := by
  have h := airyAiC_norm_sq_le ((-t : ℝ) : ℂ)
  rw [airyEnv_ofReal_neg (by linarith), airyAiC_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht] at h
  refine h.trans ?_
  have : (1 + t) ^ (-(1 / 2) : ℝ) ≤ t ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)
  linarith

lemma airyAi_neg_abs_le {t : ℝ} (ht : 1 ≤ t) : |airyAi (-t)| ≤ 3 * t ^ (-(1 / 4) : ℝ) := by
  have ht0 : 0 < t := by linarith
  have h := airyAi_neg_sq_le ht0
  have e0 : (t ^ (-(1 / 4) : ℝ)) ^ 2 = t ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have e : (3 * t ^ (-(1 / 4) : ℝ)) ^ 2 = 9 * t ^ (-(1 / 2) : ℝ) := by
    rw [mul_pow, e0]; norm_num
  exact abs_le_of_sq_le_sq (by rw [e]; exact h) (by positivity)

/-- The energy is `π^{-1} √t` up to `O(1/t)`. -/
lemma energy_close : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → |π * airyEnergy t - √t| ≤ C / t := by
  obtain ⟨C, hC, h⟩ := airy_energy_asymptotic
  refine ⟨4 * C, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have h1 := h t ht
  have h2 := airyAi_neg_abs_le ht
  have e1 : t ^ (-(3 / 4) : ℝ) * t ^ (-(1 / 4) : ℝ) = t⁻¹ := by
    rw [← Real.rpow_add ht0, show (-(3 / 4) : ℝ) + -(1 / 4) = -1 by norm_num, Real.rpow_neg_one]
  have h3 : t ^ (-(5 / 2) : ℝ) ≤ t⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have h4 : t ^ (-(3 / 4) : ℝ) * |airyAi (-t)| ≤ 3 * t⁻¹ := by
    calc t ^ (-(3 / 4) : ℝ) * |airyAi (-t)| ≤ t ^ (-(3 / 4) : ℝ) * (3 * t ^ (-(1 / 4) : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht0.le _)
      _ = 3 * t⁻¹ := by rw [← e1]; ring
  refine h1.trans ?_
  have : C * (t ^ (-(3 / 4) : ℝ) * |airyAi (-t)| + t ^ (-(5 / 2) : ℝ)) ≤ C * (3 * t⁻¹ + t⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) hC.le
  calc _ ≤ C * (3 * t⁻¹ + t⁻¹) := this
    _ = 4 * C / t := by field_simp; ring

lemma energy_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ airyEnergy t := by
  unfold airyEnergy; positivity

lemma energy_le : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → airyEnergy t ≤ C * √t := by
  obtain ⟨C, hC, h⟩ := energy_close
  refine ⟨(1 + C) / π, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have h1 := (abs_le.mp (h t ht)).2
  have hs : 1 ≤ √t := Real.one_le_sqrt.mpr ht
  have h2 : C / t ≤ C * √t := by
    rw [div_le_iff₀ ht0]
    have : 1 ≤ √t * t := by nlinarith only [hs, ht]
    have : C * 1 ≤ C * (√t * t) := mul_le_mul_of_nonneg_left this hC.le
    nlinarith only [this]
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  nlinarith only [h1, h2, hs, hC]

/-! ### The pointwise comparison with `π^{-1}(t^{-3/2} + 2α t^{-5/2})` -/

lemma rpow_conv {t : ℝ} (ht : 0 < t) :
    t ^ (-(3 / 2) : ℝ) = (√t ^ 3)⁻¹ ∧ t ^ (-(5 / 2) : ℝ) = (√t ^ 5)⁻¹ ∧ t ^ (-(1 / 2) : ℝ) = (√t)⁻¹ ∧
      t ^ (-3 : ℝ) = (√t ^ 6)⁻¹ := by
  have key : ∀ (a : ℝ) (n : ℕ), a = -(n / 2 : ℝ) → t ^ a = (√t ^ n)⁻¹ := by
    intro a n ha
    rw [ha, Real.rpow_neg ht.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 2
    ring
  refine ⟨key _ 3 (by norm_num), key _ 5 (by norm_num), ?_, key _ 6 (by norm_num)⟩
  have := key (-(1 / 2)) 1 (by norm_num)
  simpa using this

/-- The algebraic core: `s/(s²-α)² - s^{-3} - 2α s^{-5} ∈ [0, (16/3) α² s^{-7}]`. -/
lemma alg_core {s α : ℝ} (hα0 : 0 < α) (hs0 : 0 < s) (hs : 10 ≤ s ^ 2) (hα : α ≤ 5 / 2) :
    0 ≤ s / (s ^ 2 - α) ^ 2 - (s ^ 3)⁻¹ - 2 * α * (s ^ 5)⁻¹ ∧
      s / (s ^ 2 - α) ^ 2 - (s ^ 3)⁻¹ - 2 * α * (s ^ 5)⁻¹ ≤ 16 / 3 * α ^ 2 * (s ^ 7)⁻¹ := by
  have hD : 3 / 4 * s ^ 2 ≤ s ^ 2 - α := by nlinarith only [hs, hα]
  have hD0 : 0 < s ^ 2 - α := by nlinarith only [hD, hs0]
  have e : s / (s ^ 2 - α) ^ 2 - (s ^ 3)⁻¹ - 2 * α * (s ^ 5)⁻¹ =
      (3 * α ^ 2 * s ^ 2 - 2 * α ^ 3) / (s ^ 5 * (s ^ 2 - α) ^ 2) := by
    field_simp
    ring
  rw [e]
  constructor
  · apply div_nonneg _ (by positivity)
    nlinarith only [hs, hα, hα0, mul_nonneg (sq_nonneg α) (by nlinarith only [hs, hα] : 0 ≤ s ^ 2 - α), pow_pos hα0 3]
  · rw [div_le_iff₀ (by positivity)]
    have h1 : 9 / 16 * s ^ 4 ≤ (s ^ 2 - α) ^ 2 := by nlinarith only [hD, hs0]
    have h2 : 3 * α ^ 2 * s ^ 2 - 2 * α ^ 3 ≤ 3 * α ^ 2 * s ^ 2 := by nlinarith only [pow_pos hα0 3]
    have h3 : 16 / 3 * α ^ 2 * (s ^ 7)⁻¹ * (s ^ 5 * (s ^ 2 - α) ^ 2) ≥ 16 / 3 * α ^ 2 * (s ^ 7)⁻¹ * (s ^ 5 * (9 / 16 * s ^ 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
    have h4 : 16 / 3 * α ^ 2 * (s ^ 7)⁻¹ * (s ^ 5 * (9 / 16 * s ^ 4)) = 3 * α ^ 2 * s ^ 2 := by
      field_simp
      ring
    linarith

/-- `α = |a_1|`. -/
lemma alpha_bounds : 0 < -airyZero 1 ∧ -airyZero 1 ≤ 5 / 2 := by
  have := airyZero_one
  constructor <;> linarith [this.1, this.2]

lemma h_close : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 10 ≤ t →
    |airyEnergy t / (t - -airyZero 1) ^ 2 -
        1 / π * (t ^ (-(3 / 2) : ℝ) + 2 * -airyZero 1 * t ^ (-(5 / 2) : ℝ))| ≤ K * t ^ (-3 : ℝ) := by
  obtain ⟨C, hC, hE⟩ := energy_close
  refine ⟨C + 12, by positivity, fun t ht => ?_⟩
  obtain ⟨hα0, hα⟩ := alpha_bounds
  set α := -airyZero 1 with hαdef
  have ht0 : 0 < t := by linarith
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ t = s ^ 2 := ⟨√t, Real.sqrt_pos.mpr ht0, (Real.sq_sqrt ht0.le).symm⟩
  obtain ⟨c1, c2, c3, c4⟩ := rpow_conv ht0
  rw [Real.sqrt_sq hs0.le] at c1 c2 c3 c4
  rw [c1, c2, c4]
  have hpi := Real.pi_pos
  have hE1 := hE (s ^ 2) (by linarith)
  rw [Real.sqrt_sq hs0.le] at hE1
  obtain ⟨hB0, hB1⟩ := alg_core hα0 hs0 ht hα
  have hD : 3 / 4 * s ^ 2 ≤ s ^ 2 - α := by nlinarith only [ht, hα]
  have hD0 : 0 < s ^ 2 - α := by nlinarith only [hD, ht]
  have hD2 : 9 / 16 * (s ^ 2) ^ 2 ≤ (s ^ 2 - α) ^ 2 := by nlinarith only [hD, ht]
  have e : airyEnergy (s ^ 2) / (s ^ 2 - α) ^ 2 - 1 / π * ((s ^ 3)⁻¹ + 2 * α * (s ^ 5)⁻¹) =
      (airyEnergy (s ^ 2) - s / π) / (s ^ 2 - α) ^ 2 +
        1 / π * (s / (s ^ 2 - α) ^ 2 - (s ^ 3)⁻¹ - 2 * α * (s ^ 5)⁻¹) := by
    field_simp
    ring
  rw [e]
  have f1 : |airyEnergy (s ^ 2) - s / π| ≤ C / (π * s ^ 2) := by
    have : airyEnergy (s ^ 2) - s / π = (π * airyEnergy (s ^ 2) - s) / π := by field_simp
    rw [this, abs_div, abs_of_pos hpi, div_le_div_iff₀ hpi (by positivity)]
    calc |π * airyEnergy (s ^ 2) - s| * (π * s ^ 2) ≤ C / s ^ 2 * (π * s ^ 2) :=
          mul_le_mul_of_nonneg_right hE1 (by positivity)
      _ = C * π := by field_simp
  have f2 : |(airyEnergy (s ^ 2) - s / π) / (s ^ 2 - α) ^ 2| ≤ 16 / 9 * C / π * (s ^ 6)⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (s ^ 2 - α) ^ 2)]
    calc |airyEnergy (s ^ 2) - s / π| / (s ^ 2 - α) ^ 2 ≤ (C / (π * s ^ 2)) / (9 / 16 * (s ^ 2) ^ 2) :=
          div_le_div₀ (by positivity) f1 (by positivity) hD2
      _ = 16 / 9 * C / π * (s ^ 6)⁻¹ := by field_simp
  have f3 : |1 / π * (s / (s ^ 2 - α) ^ 2 - (s ^ 3)⁻¹ - 2 * α * (s ^ 5)⁻¹)| ≤ 12 * (s ^ 6)⁻¹ := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / π), abs_of_nonneg hB0]
    have h7 : (s ^ 7)⁻¹ ≤ (s ^ 6)⁻¹ := by
      have hs1 : 1 ≤ s := by nlinarith only [ht, hs0]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hs1 (by norm_num))
    have hα2 : α ^ 2 ≤ 25 / 4 := by nlinarith only [hα, hα0]
    have : 1 / π * (16 / 3 * α ^ 2 * (s ^ 7)⁻¹) ≤ 1 / π * (16 / 3 * (25 / 4) * (s ^ 6)⁻¹) := by
      gcongr
    refine (mul_le_mul_of_nonneg_left hB1 (by positivity)).trans (this.trans ?_)
    have hpi3 : 3.14 < π := Real.pi_gt_d2
    have hs6 : 0 < (s ^ 6)⁻¹ := by positivity
    rw [show 1 / π * (16 / 3 * (25 / 4) * (s ^ 6)⁻¹) = (400 / 12) / π * (s ^ 6)⁻¹ by field_simp; ring]
    have : (400 / 12 : ℝ) / π ≤ 12 := by
      rw [div_le_iff₀ hpi]; nlinarith only [hpi3]
    nlinarith only [mul_le_mul_of_nonneg_right this hs6.le]
  refine (abs_add_le _ _).trans ?_
  have g1 : 16 / 9 * C / π ≤ C := by
    rw [div_le_iff₀ hpi]
    have hpi3 : 3.14 < π := Real.pi_gt_d2
    nlinarith only [hC, hpi3]
  have hs6 : 0 < (s ^ 6)⁻¹ := by positivity
  nlinarith only [f2, f3, mul_le_mul_of_nonneg_right g1 hs6.le]

lemma boundary_close : ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 10 ≤ R →
    |airyEnergy R / (R - -airyZero 1) -
        1 / π * (R ^ (-(1 / 2) : ℝ) + -airyZero 1 * R ^ (-(3 / 2) : ℝ))| ≤ K * R ^ (-2 : ℝ) := by
  obtain ⟨C, hC, hE⟩ := energy_close
  refine ⟨C + 3, by positivity, fun t ht => ?_⟩
  obtain ⟨hα0, hα⟩ := alpha_bounds
  set α := -airyZero 1 with hαdef
  have ht0 : 0 < t := by linarith
  have c2 : t ^ (-2 : ℝ) = ((t) ^ 2)⁻¹ := by
    rw [Real.rpow_neg ht0.le, Real.rpow_two]
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ t = s ^ 2 := ⟨√t, Real.sqrt_pos.mpr ht0, (Real.sq_sqrt ht0.le).symm⟩
  obtain ⟨c1, c2', c3, c4⟩ := rpow_conv ht0
  rw [Real.sqrt_sq hs0.le] at c1 c2' c3 c4
  rw [c1, c3, c2]
  have hpi := Real.pi_pos
  have hE1 := hE (s ^ 2) (by linarith)
  rw [Real.sqrt_sq hs0.le] at hE1
  have hD : 3 / 4 * s ^ 2 ≤ s ^ 2 - α := by nlinarith only [ht, hα]
  have hD0 : 0 < s ^ 2 - α := by nlinarith only [hD, ht]
  have e : airyEnergy (s ^ 2) / (s ^ 2 - α) - 1 / π * (s⁻¹ + α * (s ^ 3)⁻¹) =
      (airyEnergy (s ^ 2) - s / π) / (s ^ 2 - α) + 1 / π * (α ^ 2 / (s ^ 3 * (s ^ 2 - α))) := by
    field_simp
    ring
  rw [e]
  have f1 : |airyEnergy (s ^ 2) - s / π| ≤ C / (π * s ^ 2) := by
    have : airyEnergy (s ^ 2) - s / π = (π * airyEnergy (s ^ 2) - s) / π := by field_simp
    rw [this, abs_div, abs_of_pos hpi, div_le_div_iff₀ hpi (by positivity)]
    calc |π * airyEnergy (s ^ 2) - s| * (π * s ^ 2) ≤ C / s ^ 2 * (π * s ^ 2) :=
          mul_le_mul_of_nonneg_right hE1 (by positivity)
      _ = C * π := by field_simp
  have f2 : |(airyEnergy (s ^ 2) - s / π) / (s ^ 2 - α)| ≤ 4 / 3 * C / π * ((s ^ 2) ^ 2)⁻¹ := by
    rw [abs_div, abs_of_pos hD0]
    calc |airyEnergy (s ^ 2) - s / π| / (s ^ 2 - α) ≤ (C / (π * s ^ 2)) / (3 / 4 * s ^ 2) :=
          div_le_div₀ (by positivity) f1 (by positivity) hD
      _ = 4 / 3 * C / π * ((s ^ 2) ^ 2)⁻¹ := by field_simp
  have f3 : |1 / π * (α ^ 2 / (s ^ 3 * (s ^ 2 - α)))| ≤ 3 * ((s ^ 2) ^ 2)⁻¹ := by
    rw [abs_of_nonneg (by positivity)]
    have hα2 : α ^ 2 ≤ 25 / 4 := by nlinarith only [hα, hα0]
    have hs1 : 1 ≤ s := by nlinarith only [ht, hs0]
    have h5 : α ^ 2 / (s ^ 3 * (s ^ 2 - α)) ≤ 25 / 4 * (4 / 3) * ((s ^ 2) ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have : 25 / 4 * (4 / 3) * ((s ^ 2) ^ 2)⁻¹ * (s ^ 3 * (s ^ 2 - α)) ≥
          25 / 4 * (4 / 3) * ((s ^ 2) ^ 2)⁻¹ * (s ^ 3 * (3 / 4 * s ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by positivity)) (by positivity)
      have e2 : 25 / 4 * (4 / 3) * ((s ^ 2) ^ 2)⁻¹ * (s ^ 3 * (3 / 4 * s ^ 2)) = 25 / 4 * s := by
        field_simp
      nlinarith only [this, e2, hα2, hs1]
    have hpi3 : 3.14 < π := Real.pi_gt_d2
    have hq : 0 < ((s ^ 2) ^ 2)⁻¹ := by positivity
    calc 1 / π * (α ^ 2 / (s ^ 3 * (s ^ 2 - α))) ≤ 1 / π * (25 / 4 * (4 / 3) * ((s ^ 2) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (25 / 3) / π * ((s ^ 2) ^ 2)⁻¹ := by field_simp
      _ ≤ 3 * ((s ^ 2) ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ hq.le
          rw [div_le_iff₀ hpi]; nlinarith only [hpi3]
  refine (abs_add_le _ _).trans ?_
  have g1 : 4 / 3 * C / π ≤ C := by
    rw [div_le_iff₀ hpi]
    have hpi3 : 3.14 < π := Real.pi_gt_d2
    nlinarith only [hC, hpi3]
  have hq : 0 < ((s ^ 2) ^ 2)⁻¹ := by positivity
  nlinarith only [f2, f3, mul_le_mul_of_nonneg_right g1 hq.le]

/-! ### The tail integral of `f_*` on the negative axis -/

lemma energy_continuous : Continuous airyEnergy :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_airyEnergy t).continuousAt

/-- A continuous function with a `t^{-3/2}` bound is integrable on `(R, ∞)`. -/
lemma integrableOn_of_bound {f : ℝ → ℝ} {R K : ℝ} (hR : 0 < R) (hf : ContinuousOn f (Ioi R))
    (hb : ∀ t : ℝ, R < t → |f t| ≤ K * t ^ (-(3 / 2) : ℝ)) : IntegrableOn f (Ioi R) := by
  have hint : IntegrableOn (fun t : ℝ => K * t ^ (-(3 / 2) : ℝ)) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hR).const_mul K
  refine Integrable.mono' hint (hf.aestronglyMeasurable measurableSet_Ioi) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
    rw [Real.norm_eq_abs]; exact hb t ht

lemma g_bound {t : ℝ} (ht : 10 ≤ t) :
    |airyAi (-t) ^ 2 / (t - -airyZero 1)| ≤ 12 * t ^ (-(3 / 2) : ℝ) := by
  obtain ⟨hα0, hα⟩ := alpha_bounds
  have ht0 : 0 < t := by linarith
  have hD : 3 / 4 * t ≤ t - -airyZero 1 := by linarith
  have hD0 : 0 < t - -airyZero 1 := by linarith
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hD0.le)]
  have h1 := airyAi_neg_sq_le ht0
  have e : t ^ (-(3 / 2) : ℝ) = t ^ (-(1 / 2) : ℝ) * t⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num
  rw [e, div_le_iff₀ hD0]
  have h2 : 12 * (t ^ (-(1 / 2) : ℝ) * t⁻¹) * (t - -airyZero 1) ≥ 12 * (t ^ (-(1 / 2) : ℝ) * t⁻¹) * (3 / 4 * t) :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have h3 : 12 * (t ^ (-(1 / 2) : ℝ) * t⁻¹) * (3 / 4 * t) = 9 * t ^ (-(1 / 2) : ℝ) := by field_simp; ring
  linarith

lemma h_bound : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 10 ≤ t →
    |airyEnergy t / (t - -airyZero 1) ^ 2| ≤ K * t ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC, hE⟩ := energy_le
  obtain ⟨hα0, hα⟩ := alpha_bounds
  refine ⟨2 * C, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hD : 3 / 4 * t ≤ t - -airyZero 1 := by linarith
  have hD0 : 0 < t - -airyZero 1 := by linarith
  have hD2 : 9 / 16 * t ^ 2 ≤ (t - -airyZero 1) ^ 2 := by nlinarith only [hD, ht0]
  rw [abs_of_nonneg (div_nonneg (energy_nonneg t ht0.le) (by positivity))]
  have h1 := hE t (by linarith)
  have e : t ^ (-(3 / 2) : ℝ) = √t * (t ^ 2)⁻¹ := by
    rw [Real.sqrt_eq_rpow, show t ^ 2 = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
    norm_num
  rw [e, div_le_iff₀ (by positivity)]
  have h2 : 2 * C * (√t * (t ^ 2)⁻¹) * (t - -airyZero 1) ^ 2 ≥ 2 * C * (√t * (t ^ 2)⁻¹) * (9 / 16 * t ^ 2) :=
    mul_le_mul_of_nonneg_left hD2 (by positivity)
  have h3 : 2 * C * (√t * (t ^ 2)⁻¹) * (9 / 16 * t ^ 2) = 9 / 8 * C * √t := by field_simp; norm_num
  nlinarith only [h1, h2, h3, hC, Real.sqrt_nonneg t]

/-- **The tail of `∫ f_*` on the negative axis**: with `α = |a_1|` and `R ≥ 10`,
`∫_R^∞ Ai(-t)²/(t - α) dt = π^{-1} R^{-1/2} + α/(3π) R^{-3/2} + O(R^{-2})`. -/
theorem fstar_tail : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R →
    IntegrableOn (fun t : ℝ => airyAi (-t) ^ 2 / (t - -airyZero 1)) (Ioi R) ∧
    |(∫ t in Ioi R, airyAi (-t) ^ 2 / (t - -airyZero 1)) -
        (1 / π * R ^ (-(1 / 2) : ℝ) + -airyZero 1 / (3 * π) * R ^ (-(3 / 2) : ℝ))| ≤ C * R ^ (-2 : ℝ) := by
  obtain ⟨K1, hK1, hh⟩ := h_close
  obtain ⟨K2, hK2, hb⟩ := boundary_close
  obtain ⟨K3, hK3, hhb⟩ := h_bound
  obtain ⟨C', hC', hEl⟩ := energy_le
  obtain ⟨hα0, hα⟩ := alpha_bounds
  refine ⟨K1 / 2 + K2, by positivity, fun R hR => ?_⟩
  set α := -airyZero 1 with hαdef
  have hR0 : 0 < R := by linarith
  have hpi := Real.pi_pos
  have hden : ∀ t : ℝ, R ≤ t → 0 < t - α := fun t ht => by linarith
  -- continuity
  have hcg : ContinuousOn (fun t : ℝ => airyAi (-t) ^ 2 / (t - α)) (Ioi R) := by
    refine ContinuousOn.div ((differentiable_airyAi.continuous.comp continuous_neg).pow 2).continuousOn (by fun_prop) fun t ht => (hden t (le_of_lt ht)).ne'
  have hch : ContinuousOn (fun t : ℝ => airyEnergy t / (t - α) ^ 2) (Ioi R) := by
    refine ContinuousOn.div energy_continuous.continuousOn (by fun_prop) fun t ht => (pow_pos (hden t ht.le) 2).ne'
  have hig : IntegrableOn (fun t : ℝ => airyAi (-t) ^ 2 / (t - α)) (Ioi R) :=
    integrableOn_of_bound hR0 hcg (fun t ht => g_bound (by linarith [ht, hR]))
  have hih : IntegrableOn (fun t : ℝ => airyEnergy t / (t - α) ^ 2) (Ioi R) :=
    integrableOn_of_bound hR0 hch (fun t ht => hhb t (by linarith [ht, hR]))
  refine ⟨hig, ?_⟩
  -- the antiderivative
  have hderiv : ∀ x ∈ Ici R, HasDerivAt (fun t : ℝ => airyEnergy t / (t - α))
      (airyAi (-x) ^ 2 / (x - α) - airyEnergy x / (x - α) ^ 2) x := by
    intro x hx
    have hxα := hden x hx
    have h1 := (hasDerivAt_airyEnergy x).div ((hasDerivAt_id x).sub_const α) hxα.ne'
    refine h1.congr_deriv ?_
    simp only [id]
    field_simp
  have hlim : Tendsto (fun t : ℝ => airyEnergy t / (t - α)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => 2 * C' * t ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (2 * C')
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [eventually_ge_atTop (10 : ℝ)] with t ht
      exact div_nonneg (energy_nonneg t (by linarith)) (by linarith)
    · filter_upwards [eventually_ge_atTop (10 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      have hD : t / 2 ≤ t - α := by linarith
      have hD0 : 0 < t - α := by linarith
      rw [div_le_iff₀ hD0]
      have e : t ^ (-(1 / 2) : ℝ) * t = √t := by
        calc t ^ (-(1 / 2) : ℝ) * t = t ^ (-(1 / 2) : ℝ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (-(1 / 2) + 1 : ℝ) := (Real.rpow_add ht0 _ _).symm
          _ = √t := by rw [Real.sqrt_eq_rpow]; norm_num
      have h1 := hEl t (by linarith)
      have hq : 0 ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg ht0.le _
      nlinarith only [h1, e, hq, hD, hC', mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2 * C' * t ^ (-(1 / 2) : ℝ))]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hig.sub hih) hlim
  rw [integral_sub hig hih] at hftc
  simp only [zero_sub] at hftc
  -- `∫ g = -E(R)/(R-α) + ∫ h`
  have hgh : ∫ t in Ioi R, airyAi (-t) ^ 2 / (t - α) =
      (∫ t in Ioi R, airyEnergy t / (t - α) ^ 2) - airyEnergy R / (R - α) := by linarith
  -- the model `H0`
  have hI1 : ∫ t in Ioi R, t ^ (-(3 / 2) : ℝ) = 2 * R ^ (-(1 / 2) : ℝ) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hR0]; norm_num; ring_nf
  have hI2 : ∫ t in Ioi R, t ^ (-(5 / 2) : ℝ) = 2 / 3 * R ^ (-(3 / 2) : ℝ) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hR0]; norm_num; ring_nf
  have hI3 : ∫ t in Ioi R, t ^ (-3 : ℝ) = 1 / 2 * R ^ (-2 : ℝ) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hR0]; norm_num; ring_nf
  have hint1 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (Ioi R) := integrableOn_Ioi_rpow_of_lt (by norm_num) hR0
  have hint2 : IntegrableOn (fun t : ℝ => t ^ (-(5 / 2) : ℝ)) (Ioi R) := integrableOn_Ioi_rpow_of_lt (by norm_num) hR0
  have hint3 : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Ioi R) := integrableOn_Ioi_rpow_of_lt (by norm_num) hR0
  have hH0 : IntegrableOn (fun t : ℝ => 1 / π * (t ^ (-(3 / 2) : ℝ) + 2 * α * t ^ (-(5 / 2) : ℝ))) (Ioi R) :=
    (hint1.add (hint2.const_mul (2 * α))).const_mul (1 / π)
  have hH0v : ∫ t in Ioi R, 1 / π * (t ^ (-(3 / 2) : ℝ) + 2 * α * t ^ (-(5 / 2) : ℝ)) =
      1 / π * (2 * R ^ (-(1 / 2) : ℝ) + 2 * α * (2 / 3 * R ^ (-(3 / 2) : ℝ))) := by
    rw [integral_const_mul, integral_add hint1 (hint2.const_mul (2 * α)), integral_const_mul, hI1, hI2]
  -- difference of the integrals
  have hdiff : |(∫ t in Ioi R, airyEnergy t / (t - α) ^ 2) -
      ∫ t in Ioi R, 1 / π * (t ^ (-(3 / 2) : ℝ) + 2 * α * t ^ (-(5 / 2) : ℝ))| ≤ K1 / 2 * R ^ (-2 : ℝ) := by
    rw [← integral_sub hih hH0]
    have := norm_integral_le_of_norm_le (hint3.const_mul K1)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs]; exact hh t (by linarith [mem_Ioi.mp ht, hR] : 10 ≤ t))
    rw [integral_const_mul, hI3] at this
    rw [Real.norm_eq_abs] at this
    linarith
  have hb' := hb R hR
  rw [hgh]
  have e : (∫ t in Ioi R, airyEnergy t / (t - α) ^ 2) - airyEnergy R / (R - α) -
      (1 / π * R ^ (-(1 / 2) : ℝ) + α / (3 * π) * R ^ (-(3 / 2) : ℝ)) =
      ((∫ t in Ioi R, airyEnergy t / (t - α) ^ 2) -
        ∫ t in Ioi R, 1 / π * (t ^ (-(3 / 2) : ℝ) + 2 * α * t ^ (-(5 / 2) : ℝ))) -
      (airyEnergy R / (R - α) - 1 / π * (R ^ (-(1 / 2) : ℝ) + α * R ^ (-(3 / 2) : ℝ))) := by
    rw [hH0v]
    field_simp
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.fstar_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fstar_tail

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
