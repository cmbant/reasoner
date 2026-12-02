/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacIdAlg
public import FormalResearch.SignUncertainty.FctWarpMacMQuad

/-!
# Macroscopic band `fct:warp-asymp` (3): Lipschitz control of the smooth even profiles

`lip_symW`: a profile in `SymW (0, 1/8] (t²)` is Lipschitz with constant `K₁ max(a,b)`.  Consequences for `mQ`, `mD`, `warpG` and
`zBar`, together with positive two-sided bounds of `mQ`, `mD`, `zBar` and the size bounds of `m`, `m'` on `(0, 1/8]`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

lemma lip_symW {K : ℕ → ℝ} {f : ℝ → ℝ} (h : SymW (Ioc (0 : ℝ) (1 / 8)) (fun t => t ^ 2) K f)
    {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1 / 8)) (hb : b ∈ Ioc (0 : ℝ) (1 / 8)) (hab : a ≤ b) :
    |f b - f a| ≤ K 1 * b * |b - a| := by
  obtain ⟨U, hU, hSU, hcd⟩ := h.smooth
  have hsub : Icc a b ⊆ Ioc (0 : ℝ) (1 / 8) := fun x hx => ⟨lt_of_lt_of_le ha.1 hx.1, hx.2.trans hb.2⟩
  have hdiff : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x := fun x hx =>
    ((hcd.contDiffAt (hU.mem_nhds (hSU (hsub hx)))).differentiableAt (by simp))
  have hder : ∀ x ∈ Icc a b, ‖deriv f x‖ ≤ K 1 * b := by
    intro x hx
    have := h.bound 1 x (hsub hx)
    rw [iteratedDeriv_one] at this
    have hx0 : 0 < x := (hsub hx).1
    rw [Real.norm_eq_abs]
    refine this.trans ?_
    have e : K 1 * x ^ 2 * (x ^ 1)⁻¹ = K 1 * x := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hx.2 (h.K_nonneg 1)
  have := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hder (convex_Icc a b)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa [Real.norm_eq_abs] using this

lemma lip_mQ : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a b : ℝ}, a ∈ Ioc (0 : ℝ) (1 / 8) → b ∈ Ioc (0 : ℝ) (1 / 8) → a ≤ b →
    |mQ b - mQ a| ≤ K * b * |b - a| := by
  obtain ⟨K, hK⟩ := mQ_sub_symW
  refine ⟨K 1, hK.K_nonneg 1, fun ha hb hab => ?_⟩
  simpa using lip_symW hK ha hb hab

lemma lip_mD : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a b : ℝ}, a ∈ Ioc (0 : ℝ) (1 / 8) → b ∈ Ioc (0 : ℝ) (1 / 8) → a ≤ b →
    |mD b - mD a| ≤ K * b * |b - a| := by
  obtain ⟨K, hK⟩ := even_sub_symW contDiffOn_mD (fun t ht => mD_even ht)
  refine ⟨K 1, hK.K_nonneg 1, fun ha hb hab => ?_⟩
  simpa using lip_symW hK ha hb hab

lemma lip_warpG : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a b : ℝ}, a ∈ Ioc (0 : ℝ) (1 / 8) → b ∈ Ioc (0 : ℝ) (1 / 8) → a ≤ b →
    |warpG b - warpG a| ≤ K * b * |b - a| := by
  obtain ⟨K, hK⟩ := warpG_sub_symW
  refine ⟨K 1, hK.K_nonneg 1, fun ha hb hab => ?_⟩
  simpa using lip_symW hK ha hb hab

/-- Two-sided bounds of `mQ`, `mD` and an upper bound of `warpG` on `(0, 1/8]`. -/
lemma prof_bounds : ∃ m0 B : ℝ, 0 < m0 ∧ m0 ≤ B ∧ ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) (1 / 8) →
    m0 ≤ mQ t ∧ mQ t ≤ B ∧ m0 ≤ mD t ∧ mD t ≤ B ∧ warpG t ≤ B := by
  obtain ⟨q0, Bq, hq0, hqB, hq⟩ := mQ_bounds
  obtain ⟨d0, hd0, hd⟩ := mD_ge
  obtain ⟨Kd, hKd⟩ := even_sub_symW contDiffOn_mD (fun t ht => mD_even ht)
  obtain ⟨Kg, hKg⟩ := warpG_sub_symW
  have hKd0 := hKd.K_nonneg 0
  have hKg0 := hKg.K_nonneg 0
  have hpi := Real.pi_pos
  refine ⟨min q0 d0, max (max Bq (π ^ 2 / 6 + Kd 0)) (π ^ 2 / 12 + Kg 0), lt_min hq0 hd0,
    (min_le_left _ _).trans (hqB.trans ((le_max_left Bq _).trans (le_max_left _ _))), fun {t} ht => ?_⟩
  have ht' : t ∈ Icc (0 : ℝ) (1 / 8) := ⟨ht.1.le, ht.2⟩
  have h1 := hq t ht'
  have h2 := hd t ht
  have h3 := hKd.bound 0 t ht
  have h4 := hKg.bound 0 t ht
  simp only [iteratedDeriv_zero, pow_zero, inv_one, mul_one] at h3 h4
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hd_up : mD t ≤ π ^ 2 / 6 + Kd 0 := by
    have := (abs_le.mp h3).2
    have : Kd 0 * t ^ 2 ≤ Kd 0 := by nlinarith
    have hmD0 : mD 0 = π ^ 2 / 6 := mD_zero
    linarith [abs_le.mp h3]
  have hg_up : warpG t ≤ π ^ 2 / 12 + Kg 0 := by
    have : Kg 0 * t ^ 2 ≤ Kg 0 := by nlinarith
    linarith [abs_le.mp h4]
  refine ⟨(min_le_left _ _).trans h1.1, ?_, (min_le_right _ _).trans h2, ?_, ?_⟩
  · exact h1.2.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact hd_up.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact hg_up.trans (le_max_right _ _)

lemma continuousOn_zBar : ContinuousOn zBar (Icc (0 : ℝ) (1 / 8)) := by
  have hsub : Icc (0 : ℝ) (1 / 8) ⊆ Ioo (-1 / 4) (1 / 4) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 := contDiffOn_warpG.continuousOn.mono hsub
  have h2 := contDiffOn_mQ.continuousOn.mono hsub
  have h3 := contDiffOn_mD.continuousOn.mono hsub
  unfold zBar
  refine h1.mul (Real.continuous_sqrt.comp_continuousOn (h2.div h3 fun x hx => ?_))
  exact (mD_pos_of_mem (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)).ne'

lemma zBar_zero_pos : 0 < zBar 0 := by
  unfold zBar
  rw [warpG_zero, mQ_zero, mD_zero]
  have := Real.pi_pos
  positivity

lemma zBar_bounds : ∃ z0 Z : ℝ, 0 < z0 ∧ ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) (1 / 8) → z0 ≤ zBar t ∧ zBar t ≤ Z := by
  have hK : IsCompact (Icc (0 : ℝ) (1 / 8)) := isCompact_Icc
  have hne : (Icc (0 : ℝ) (1 / 8)).Nonempty := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨x, hx, hxmin⟩ := hK.exists_isMinOn hne continuousOn_zBar
  obtain ⟨y, hy, hymax⟩ := hK.exists_isMaxOn hne continuousOn_zBar
  have hpos : ∀ z ∈ Icc (0 : ℝ) (1 / 8), 0 < zBar z := fun z hz => by
    rcases hz.1.eq_or_lt with h | h
    · rw [← h]; exact zBar_zero_pos
    · exact zBar_pos h (by linarith [hz.2])
  refine ⟨zBar x, zBar y, hpos x hx, fun {t} ht => ⟨?_, ?_⟩⟩
  · exact hxmin ⟨ht.1.le, ht.2⟩
  · exact hymax ⟨ht.1.le, ht.2⟩

lemma lip_zBar : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a b : ℝ}, a ∈ Ioc (0 : ℝ) (1 / 8) → b ∈ Ioc (0 : ℝ) (1 / 8) → a ≤ b →
    |zBar b - zBar a| ≤ K * b * |b - a| := by
  obtain ⟨m0, B, hm0, hmB, hpb⟩ := prof_bounds
  obtain ⟨Kq, hKq0, hKq⟩ := lip_mQ
  obtain ⟨Kd, hKd0, hKd⟩ := lip_mD
  obtain ⟨Kg, hKg0, hKg⟩ := lip_warpG
  have hB0 : 0 < B := lt_of_lt_of_le hm0 hmB
  set r0 : ℝ := Real.sqrt (m0 / B) with hr0
  have hr0pos : 0 < r0 := Real.sqrt_pos.mpr (by positivity)
  set Kg' : ℝ := B * Kq + B * Kd with hKg'
  refine ⟨Kg * Real.sqrt (B / m0) + B * (Kg' / m0 ^ 2 / (2 * r0)), by positivity, fun {a b} ha hb hab => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hpb ha
  obtain ⟨b1, b2, b3, b4, b5⟩ := hpb hb
  have hQ := hKq ha hb hab
  have hD := hKd ha hb hab
  have hG := hKg ha hb hab
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < b := hb.1
  have hwa : 0 < warpG a := warpG_pos ha0 (by linarith [ha.2])
  have hDa : 0 < mD a := by linarith
  have hDb : 0 < mD b := by linarith
  have hQa : 0 < mQ a := by linarith
  have hQb : 0 < mQ b := by linarith
  set X : ℝ := mQ b / mD b with hX
  set Y : ℝ := mQ a / mD a with hY
  have hX1 : m0 / B ≤ X := by
    rw [hX]; exact div_le_div₀ (by linarith) b1 (by linarith) b4
  have hY1 : m0 / B ≤ Y := by
    rw [hY]; exact div_le_div₀ (by linarith) a1 (by linarith) a4
  have hX2 : X ≤ B / m0 := by
    rw [hX]; exact div_le_div₀ (by linarith) b2 hm0 b3
  have hdiff : |X - Y| ≤ Kg' / m0 ^ 2 * (b * |b - a|) := by
    have e : X - Y = ((mQ b - mQ a) * mD a + mQ a * (mD a - mD b)) / (mD b * mD a) := by
      rw [hX, hY]; field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos hDb hDa), div_le_iff₀ (mul_pos hDb hDa)]
    have n1 : |(mQ b - mQ a) * mD a + mQ a * (mD a - mD b)| ≤ |mQ b - mQ a| * |mD a| + |mQ a| * |mD a - mD b| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
    rw [abs_of_pos (by linarith : 0 < mD a), abs_of_pos (by linarith : 0 < mQ a), abs_sub_comm (mD a)] at n1
    have n2 : |mQ b - mQ a| * mD a + mQ a * |mD b - mD a| ≤ (Kq * b * |b - a|) * B + B * (Kd * b * |b - a|) := by
      have := mul_le_mul hQ a4 hDa.le (by positivity)
      have := mul_le_mul a2 hD (abs_nonneg _) hB0.le
      nlinarith only [‹|mQ b - mQ a| * mD a ≤ _›, this]
    have n3 : Kg' / m0 ^ 2 * (b * |b - a|) * (mD b * mD a) ≥ Kg' * (b * |b - a|) := by
      have : m0 ^ 2 ≤ mD b * mD a := by nlinarith
      have hk : 0 ≤ Kg' * (b * |b - a|) := by positivity
      calc Kg' * (b * |b - a|) = Kg' / m0 ^ 2 * (b * |b - a|) * m0 ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    have n4 : (Kq * b * |b - a|) * B + B * (Kd * b * |b - a|) = Kg' * (b * |b - a|) := by rw [hKg']; ring
    linarith only [n1, n2, n3, n4]
  have hsq : |Real.sqrt X - Real.sqrt Y| ≤ |X - Y| / (2 * r0) := by
    have hsX : r0 ≤ Real.sqrt X := Real.sqrt_le_sqrt hX1
    have hsY : r0 ≤ Real.sqrt Y := Real.sqrt_le_sqrt hY1
    have hX0 : 0 ≤ X := by linarith [hX1, show 0 < m0 / B by positivity]
    have hY0 : 0 ≤ Y := by linarith [hY1, show 0 < m0 / B by positivity]
    have e : Real.sqrt X - Real.sqrt Y = (X - Y) / (Real.sqrt X + Real.sqrt Y) := by
      have hpos : 0 < Real.sqrt X + Real.sqrt Y := by linarith
      rw [eq_div_iff hpos.ne']
      linear_combination (Real.sq_sqrt hX0) - (Real.sq_sqrt hY0)
    rw [e, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt X + Real.sqrt Y)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
  have hSb : Real.sqrt X ≤ Real.sqrt (B / m0) := Real.sqrt_le_sqrt hX2
  have hwb : 0 ≤ warpG b := (warpG_pos hb0 (by linarith [hb.2])).le
  unfold zBar
  change |warpG b * Real.sqrt X - warpG a * Real.sqrt Y| ≤ _
  have e : warpG b * Real.sqrt X - warpG a * Real.sqrt Y =
      (warpG b - warpG a) * Real.sqrt X + warpG a * (Real.sqrt X - Real.sqrt Y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg X), abs_of_pos hwa]
  have t1 : |warpG b - warpG a| * Real.sqrt X ≤ Kg * Real.sqrt (B / m0) * (b * |b - a|) := by
    calc _ ≤ (Kg * b * |b - a|) * Real.sqrt (B / m0) := by
          gcongr
      _ = _ := by ring
  have t2 : warpG a * |Real.sqrt X - Real.sqrt Y| ≤ B * (Kg' / m0 ^ 2 / (2 * r0)) * (b * |b - a|) := by
    calc _ ≤ B * (|X - Y| / (2 * r0)) := by gcongr
      _ ≤ B * ((Kg' / m0 ^ 2 * (b * |b - a|)) / (2 * r0)) := by gcongr
      _ = _ := by ring
  nlinarith only [t1, t2]

lemma lip_mprime : ∃ L : ℝ, 0 ≤ L ∧ ∀ {a b : ℝ}, a ∈ Ioc (0 : ℝ) (1 / 8) → b ∈ Ioc (0 : ℝ) (1 / 8) → a ≤ b →
    |uctMderiv b - uctMderiv a| ≤ L * |b - a| := by
  obtain ⟨m0, B, hm0, hmB, hpb⟩ := prof_bounds
  obtain ⟨Kd, hKd0, hKd⟩ := lip_mD
  refine ⟨B + Kd, by linarith, fun {a b} ha hb hab => ?_⟩
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < b := hb.1
  have e1 := uctMderiv_eq_mul_mD ha0 (by linarith [ha.2])
  have e2 := uctMderiv_eq_mul_mD hb0 (by linarith [hb.2])
  obtain ⟨-, -, -, hb4, -⟩ := hpb hb
  obtain ⟨-, -, hb3, -, -⟩ := hpb hb
  have hD := hKd ha hb hab
  rw [e1, e2]
  have e : b * mD b - a * mD a = (b - a) * mD b + a * (mD b - mD a) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos (by linarith : 0 < mD b)]
  have hba : 0 ≤ b - a := by linarith
  have h1 : |b - a| * mD b ≤ |b - a| * B := mul_le_mul_of_nonneg_left hb4 (abs_nonneg _)
  have h2 : a * |mD b - mD a| ≤ a * (Kd * b * |b - a|) := mul_le_mul_of_nonneg_left hD ha0.le
  have h3 : a * (Kd * b * |b - a|) ≤ 1 * (Kd * 1 * |b - a|) := by
    have hab8 : a * b ≤ 1 := by nlinarith [ha.2, hb.2]
    have : a * (Kd * b * |b - a|) = (a * b) * (Kd * |b - a|) := by ring
    rw [this]
    have hh : 0 ≤ Kd * |b - a| := mul_nonneg hKd0 (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hab8 hh]
  nlinarith only [h1, h2, h3, abs_nonneg (b - a), hKd0]

lemma lip_kindRho (kind : StripKernelChoice) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a b : ℝ}, a ∈ Ioc (0 : ℝ) (1 / 8) →
    b ∈ Ioc (0 : ℝ) (1 / 8) → a ≤ b → |kindRho kind b - kindRho kind a| ≤ K * b * |b - a| := by
  obtain ⟨K, hK⟩ := kindRho_sub_one_symW kind
  refine ⟨K 1, hK.K_nonneg 1, fun ha hb hab => ?_⟩
  have := lip_symW hK ha hb hab
  simpa using this

/-- Two-sided bounds of `zBarK kind` on `(0, 1/8]`. -/
lemma zBarK_bounds (kind : StripKernelChoice) : ∃ z0 Z : ℝ, 0 < z0 ∧
    ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) (1 / 8) → z0 ≤ zBarK kind t ∧ zBarK kind t ≤ Z := by
  obtain ⟨z0, Z, hz0, hzb⟩ := zBar_bounds
  refine ⟨z0 / 2, Z, by positivity, fun {t} ht => ?_⟩
  obtain ⟨h1, h2⟩ := hzb ht
  have hr1 := kindRho_half_le kind t
  have hr2 := kindRho_le_one kind t
  have hZ0 : 0 ≤ Z := le_trans (by positivity) (h1.trans h2)
  unfold zBarK
  constructor <;> nlinarith

lemma lip_zBarK (kind : StripKernelChoice) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a b : ℝ}, a ∈ Ioc (0 : ℝ) (1 / 8) →
    b ∈ Ioc (0 : ℝ) (1 / 8) → a ≤ b → |zBarK kind b - zBarK kind a| ≤ K * b * |b - a| := by
  obtain ⟨Kz, hKz0, hKz⟩ := lip_zBar
  obtain ⟨Kr, hKr0, hKr⟩ := lip_kindRho kind
  obtain ⟨z0, Z, hz0, hzb⟩ := zBar_bounds
  have hZ0 : 0 ≤ Z := by
    have := hzb (t := 1 / 8) ⟨by norm_num, le_rfl⟩
    exact le_trans (by positivity) (this.1.trans this.2)
  refine ⟨Kz + Z * Kr, add_nonneg hKz0 (mul_nonneg hZ0 hKr0), fun {a b} ha hb hab => ?_⟩
  have h1 := hKz ha hb hab
  have h2 := hKr ha hb hab
  have hr := kindRho_le_one kind b
  have hr0 := kindRho_pos kind b
  have hza := (hzb ha).2
  have hza0 : 0 ≤ zBar a := (lt_of_lt_of_le hz0 (hzb ha).1).le
  have e : zBarK kind b - zBarK kind a = (zBar b - zBar a) * kindRho kind b + zBar a * (kindRho kind b - kindRho kind a) := by
    unfold zBarK; ring
  rw [e]
  have hb0 : 0 ≤ b * |b - a| := mul_nonneg hb.1.le (abs_nonneg _)
  calc |(zBar b - zBar a) * kindRho kind b + zBar a * (kindRho kind b - kindRho kind a)|
      ≤ |zBar b - zBar a| * kindRho kind b + zBar a * |kindRho kind b - kindRho kind a| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hr0, abs_of_nonneg hza0]
    _ ≤ (Kz * b * |b - a|) * 1 + Z * (Kr * b * |b - a|) := by
        exact add_le_add (mul_le_mul h1 hr hr0.le (mul_nonneg (mul_nonneg hKz0 hb.1.le) (abs_nonneg _)))
          (mul_le_mul hza h2 (abs_nonneg _) hZ0)
    _ = (Kz + Z * Kr) * b * |b - a| := by ring

end FormalResearch.SignUncertainty
