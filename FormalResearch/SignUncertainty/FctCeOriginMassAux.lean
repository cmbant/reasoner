/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCeOriginEdge
public import FormalResearch.SignUncertainty.FctPhysicalBudgetConcrete
public import FormalResearch.SignUncertainty.FctVacuumPointwise

/-!
# Auxiliary size facts for the two-sided mass of the physical bump (component (E), origin matching, item (a))

Pointwise ingredients of the positive-mass lower bound for the margin of `physBump` (`fct:physical-budget` (e)), for the concrete
physical datum: `γ ≥ 1/2` on the support of the cutoff, the floor lower bound `F ≳ δ^{-3/2}` on `[3δ, 4δ]`, `O ≥ 0`, and
`n_c = 1 + O(c⁻¹)` for `n_c = fctNinvK`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `γ(L̃) ≥ 1/2` on `[3δ/2, ∞)` for `|s| ≤ 3δ/4`, `δ ≥ a₀ c^{-1/2}` and `c` large (`(5π²/96) c⁻² L̃⁻³ ≲ c^{-1/2}`). -/
lemma physGamma_ge_half {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c δ s x : ℝ, c₀ ≤ c → a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ → |s| ≤ 3 / 2 * δ / 2 →
      3 / 2 * δ ≤ x → 1 / 2 ≤ physGamma c s x := by
  set Cg : ℝ := (5 * π ^ 2 / 96) * (3 * a₀ / 4) ^ (-(3 : ℝ)) with hCg
  have hCg0 : 0 ≤ Cg := by rw [hCg]; positivity
  obtain ⟨c₀, hc₀, h⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2) (η := 1 / (2 * (Cg + 1))) (by norm_num) (by positivity)
  refine ⟨c₀, hc₀, fun c δ s x hc hδ hs hx => ?_⟩
  have hc0 : 0 < c := by linarith
  have hy : 0 < (3 * a₀ / 4) * c ^ (-(1 / 2 : ℝ)) := by positivity
  have hxs : (3 * a₀ / 4) * c ^ (-(1 / 2 : ℝ)) ≤ x - s := by
    have := (abs_le.mp hs).2
    nlinarith
  have h1 := rpow_neg_le_of_le hy hxs (by norm_num : (0 : ℝ) ≤ 3)
  rw [rpow_scale_half (by positivity) hc0] at h1
  have hcc : c⁻¹ ^ 2 * c ^ (3 / 2 : ℝ) = c ^ (-(1 / 2 : ℝ)) := by
    rw [show c⁻¹ ^ 2 = c ^ (-(2 : ℝ)) by rw [Real.rpow_neg hc0.le, Real.rpow_two]; simp, ← Real.rpow_add hc0]
    norm_num
  have hcp : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hpi : 0 ≤ (5 * π ^ 2 / 96) := by positivity
  have h2 : (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * (x - s) ^ (-3 : ℝ) ≤ Cg * c ^ (-(1 / 2 : ℝ)) := by
    calc (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * (x - s) ^ (-3 : ℝ)
        ≤ (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * ((3 * a₀ / 4) ^ (-(3 : ℝ)) * c ^ (3 / 2 : ℝ)) := by
          gcongr
      _ = Cg * (c⁻¹ ^ 2 * c ^ (3 / 2 : ℝ)) := by rw [hCg]; ring
      _ = _ := by rw [hcc]
  have h3 : Cg * c ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    have := h c hc
    calc Cg * c ^ (-(1 / 2 : ℝ)) ≤ Cg * (1 / (2 * (Cg + 1))) := by gcongr
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  unfold physGamma
  linarith

/-- The floor on `[3δ, 4δ]`: `F ≥ (1/2) α_fl (5δ)^{-3/2}` for `|s|, |L₁| ≤ 3δ/4`. -/
lemma physF_lower {δ s L1 x : ℝ} (hδ : 0 < δ) (hs : |s| ≤ 3 / 2 * δ / 2) (hL1 : |L1| ≤ 3 / 2 * δ / 2)
    (hx : 3 * δ ≤ x) (hx2 : x ≤ 4 * δ) :
    (1 / 2) * (uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ))) ≤ physF s L1 x := by
  have hs' := abs_le.mp hs
  have hL' := abs_le.mp hL1
  have h1 : 0 < x - s := by linarith
  have h2 : 0 < x - L1 := by linarith
  have hfl := uctAlphaFl_pos
  have hr : 1 / 2 ≤ (x - s) / (x - L1) := by
    rw [le_div_iff₀ h2]; linarith
  have hI : uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ)) ≤ uctIfl (x - s) := by
    unfold uctIfl
    refine mul_le_mul_of_nonneg_left (rpow_neg_le_of_le h1 (by linarith) (by norm_num)) hfl.le
  have hI0 : 0 ≤ uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ)) := by positivity
  unfold physF
  exact mul_le_mul hr hI hI0 (by positivity)

/-- `n_c = fctNinvK = 1 + O(c⁻¹)`. -/
lemma fctNinvK_sub_one (kind : StripKernelChoice) {K4 : ℝ} {h : FctWarpSolveStmtK kind K4}
    (hD : FctDescentStmtK kind h) :
    ∃ C c₁ : ℝ, ∀ ε c : ℝ, kindEps kind ε → c₁ ≤ c → 1 ≤ c ∧ |fctNinvK kind h ε c - 1| ≤ C * c⁻¹ := by
  obtain ⟨C, c₀, hC⟩ := fctSplittingNorm_of_descentK kind hD
  refine ⟨4 / 3 * (1 + |C|), max c₀ (max 4 (4 * |C| + 4)), fun ε c hε hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc0, hc4, hcC⟩ := hc
  have hc1 : 1 ≤ c := by linarith only [hc4]
  have hcpos : 0 < c := by linarith only [hc4]
  refine ⟨hc1, ?_⟩
  obtain ⟨hR1, hR2, hR3⟩ := fctRightConstK_facts kind hc1
  have hN : |fctNcK kind h ε c - 1| ≤ C * c⁻¹ := hC ε c hε hc0
  have hCc : |C| * c⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hcpos]; linarith only [hcC, abs_nonneg C]
  have hCc' : C * c⁻¹ ≤ 1 / 4 := (mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.mpr hcpos.le)).trans hCc
  have hNlo : 3 / 4 ≤ fctNcK kind h ε c := by linarith only [(abs_le.mp hN).1, hCc']
  have hNpos : 0 < fctNcK kind h ε c := by linarith only [hNlo]
  have hinv : 1 / c = c⁻¹ := one_div c
  have hNC : |fctNcK kind h ε c - 1| ≤ |C| * c⁻¹ :=
    hN.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.mpr hcpos.le))
  have hnum : |fctRightConstK kind c - fctNcK kind h ε c| ≤ (1 + |C|) * c⁻¹ := by
    have h1 : |fctRightConstK kind c - 1| ≤ c⁻¹ := by
      rw [abs_le]; constructor <;> linarith only [hR2, hR3, hinv, inv_nonneg.mpr hcpos.le]
    calc |fctRightConstK kind c - fctNcK kind h ε c|
        = |(fctRightConstK kind c - 1) - (fctNcK kind h ε c - 1)| := by ring_nf
      _ ≤ |fctRightConstK kind c - 1| + |fctNcK kind h ε c - 1| := abs_sub _ _
      _ ≤ c⁻¹ + |C| * c⁻¹ := add_le_add h1 hNC
      _ = (1 + |C|) * c⁻¹ := by ring
  unfold fctNinvK
  have e : fctRightConstK kind c / fctNcK kind h ε c - 1 =
      (fctRightConstK kind c - fctNcK kind h ε c) / fctNcK kind h ε c := by field_simp
  rw [e, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  calc |fctRightConstK kind c - fctNcK kind h ε c| ≤ (1 + |C|) * c⁻¹ := hnum
    _ ≤ 4 / 3 * (1 + |C|) * c⁻¹ * fctNcK kind h ε c := by
      have : 0 ≤ (1 + |C|) * c⁻¹ := by positivity
      nlinarith

/-- `O ≥ 0` for the physical envelope on `x > max (s, L₁)`: `P ≥ 0` (`vacPointwise_concrete`) for large `c`. -/
lemma physOscDatum_nonneg (kind : StripKernelChoice) {K4 : ℝ} (hK4 : 1 ≤ K4) (T1 αf : ℝ → ℝ → ℝ)
    (hα : ∃ Kα c₀ : ℝ, ∀ ε c : ℝ, (kindEps kind ε) → c₀ ≤ c → |αf ε c| ≤ Kα * c ^ (-(2 / 3 : ℝ))) :
    ∃ c₀ : ℝ, ∀ ε c x : ℝ, kindEps kind ε → c₀ ≤ c → 0 < x - physShift ε c → 0 < x - physL1 T1 ε c →
      0 ≤ physOscDatum kind K4 T1 αf ε c x := by
  obtain ⟨K, τ₀, hτ₀, hK1, hV⟩ := vacPointwise_concrete kind K4 hK4
  obtain ⟨Kα, cα, hKα⟩ := hα
  obtain ⟨c₁, hc₁1, hc₁⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4) (η := τ₀) (by norm_num) hτ₀
  obtain ⟨c₂, hc₂1, hc₂⟩ := FctSym.exists_rpow_neg_le (p := 1 / 6) (η := 1 / (|Kα| + 1)) (by norm_num) (by positivity)
  refine ⟨max (max cα c₁) c₂, fun ε c x hε hc hxs hxL => ?_⟩
  have hc' : cα ≤ c ∧ c₁ ≤ c ∧ c₂ ≤ c := by
    simp only [max_le_iff] at hc; exact ⟨hc.1.1, hc.1.2, hc.2⟩
  have hc0 : 0 < c := by linarith [hc'.2.1]
  have hτ : 0 < c ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have ha : 0 < c ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hτ4 : (c ^ (-(1 / 4 : ℝ))) ^ 4 * c = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    have : c ^ (-(1 / 4 : ℝ) * ((4 : ℕ) : ℝ)) = c⁻¹ := by
      rw [← Real.rpow_neg_one]; congr 1; norm_num
    rw [this]; field_simp
  have ha3 : (c ^ (-(1 / 12 : ℝ))) ^ 3 = c ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; norm_num
  have hτ2 : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; norm_num
  have hαb : |αf ε c| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [hτ2]
    have h1 := hKα ε c hε hc'.1
    have h2 := hc₂ c hc'.2.2
    have e : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hcp : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0.le _
    have h3 : |Kα| * c ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      calc |Kα| * c ^ (-(1 / 6 : ℝ)) ≤ |Kα| * (1 / (|Kα| + 1)) := by gcongr
        _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; linarith
    calc |αf ε c| ≤ Kα * c ^ (-(2 / 3 : ℝ)) := h1
      _ ≤ |Kα| * c ^ (-(2 / 3 : ℝ)) := by gcongr; exact le_abs_self _
      _ = (|Kα| * c ^ (-(1 / 6 : ℝ))) * c ^ (-(1 / 2 : ℝ)) := by rw [e]; ring
      _ ≤ 1 * c ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = _ := one_mul _
  have V := hV hc0 hτ (hc₁ c hc'.2.1) hτ4 hαb ha ha3
  unfold physOscDatum physOsc
  exact div_nonneg (mul_nonneg (V.hP0 _ hxs) (norm_nonneg _)) hxL.le

/-- The margin pieces `χ γ (w (F (O/F) + F))` with `w ≥ 0` are nonnegative, given `γ ≥ 0` and `O ≥ 0` on the support. -/
lemma margin_nonneg {χ : ℝ → ℝ} (hχ : IsCutoff χ) {c δ s L1 : ℝ} {O w : ℝ → ℝ} (hδ : 0 < δ)
    (hs : |s| ≤ 3 / 2 * δ / 2) (hL1 : |L1| ≤ 3 / 2 * δ / 2)
    (hγ : ∀ x, 3 / 2 * δ ≤ x → 1 / 2 ≤ physGamma c s x) (hO : ∀ x, 3 / 2 * δ ≤ x → 0 ≤ O x)
    (hw : ∀ x, 3 / 2 * δ ≤ x → 0 ≤ w x) (x : ℝ) :
    0 ≤ χ (x / (3 * δ)) * physGamma c s x * (w x * (physF s L1 x * (O x / physF s L1 x) + physF s L1 x)) := by
  by_cases hx : 3 / 2 * δ ≤ x
  · have hF := physF_pos (x₀ := 3 / 2 * δ) (by positivity) hs hL1 hx
    rw [mul_div_cancel₀ _ hF.ne']
    have := (hχ.mem (x / (3 * δ))).1
    have := hγ x hx
    have := hO x hx
    have := hw x hx
    positivity
  · have hx3 : x / (3 * δ) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [not_le.mp hx]
    simp [hχ.zero _ hx3]

/-- **Positive mass of a margin piece**: for a nonnegative integrable `p = χ γ (w (F R + F))` with `γ ≥ 1/2`, `w ≥ w₀` on `[3δ, 4δ]`:
`∫ p ≥ δ · w₀ · (1/4) α_fl (5δ)^{-3/2}`. -/
lemma margin_integral_lower {χ : ℝ → ℝ} (hχ : IsCutoff χ) {c δ s L1 w₀ : ℝ} {O w : ℝ → ℝ} (hδ : 0 < δ)
    (hs : |s| ≤ 3 / 2 * δ / 2) (hL1 : |L1| ≤ 3 / 2 * δ / 2)
    (hγ : ∀ x, 3 / 2 * δ ≤ x → 1 / 2 ≤ physGamma c s x) (hO : ∀ x, 3 / 2 * δ ≤ x → 0 ≤ O x)
    (hw : ∀ x, 3 / 2 * δ ≤ x → 0 ≤ w x) (hw0 : 0 ≤ w₀) (hwl : ∀ x, 3 * δ ≤ x → x ≤ 4 * δ → w₀ ≤ w x)
    (hint : Integrable (fun x => χ (x / (3 * δ)) * physGamma c s x * (w x * (physF s L1 x * (O x / physF s L1 x) + physF s L1 x)))) :
    δ * (w₀ * ((1 / 4) * (uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ))))) ≤
      ∫ x, χ (x / (3 * δ)) * physGamma c s x * (w x * (physF s L1 x * (O x / physF s L1 x) + physF s L1 x)) := by
  have hfl := uctAlphaFl_pos
  have hnn := margin_nonneg hχ (c := c) (O := O) (w := w) hδ hs hL1 hγ hO hw
  have h1 := setIntegral_le_integral (s := Icc (3 * δ) (4 * δ)) hint (Filter.Eventually.of_forall hnn)
  have hI : ∀ x ∈ Icc (3 * δ) (4 * δ), w₀ * ((1 / 4) * (uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ)))) ≤
      χ (x / (3 * δ)) * physGamma c s x * (w x * (physF s L1 x * (O x / physF s L1 x) + physF s L1 x)) := by
    intro x hx
    have hx3 : 3 / 2 * δ ≤ x := by linarith [hx.1]
    have hF := physF_pos (x₀ := 3 / 2 * δ) (by positivity) hs hL1 hx3
    have hFl := physF_lower hδ hs hL1 hx.1 hx.2
    rw [mul_div_cancel₀ _ hF.ne', hχ.one _ (by rw [le_div_iff₀ (by positivity)]; linarith [hx.1]), one_mul]
    have hg := hγ x hx3
    have hOx := hO x hx3
    have hwx := hwl x hx.1 hx.2
    have hq : 0 ≤ uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ)) := by positivity
    have hFF : (1 / 2) * (uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ))) ≤ O x + physF s L1 x := by linarith
    have h2 : w₀ * ((1 / 2) * (uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ)))) ≤ w x * (O x + physF s L1 x) :=
      mul_le_mul hwx hFF (by positivity) (hw x hx3)
    have h3 := mul_le_mul hg h2 (by positivity) (by linarith : (0 : ℝ) ≤ physGamma c s x)
    linarith
  have h2 := setIntegral_ge_of_const_le_real (μ := volume) (s := Icc (3 * δ) (4 * δ)) measurableSet_Icc
    (by simp) hI hint.integrableOn
  have hvol : volume.real (Icc (3 * δ) (4 * δ)) = δ := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [hvol] at h2
  calc δ * (w₀ * ((1 / 4) * (uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ)))))
      = (w₀ * ((1 / 4) * (uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ))))) * δ := by ring
    _ ≤ _ := h2.trans h1

/-- **The transition bump has mass `O(δ^{3/2})`**: a nonnegative `p` with `|p x| ≤ K M x^{1/2}` on `[3δ/2, 6δ]` vanishing outside,
and continuous, has `0 ≤ ∫ p ≤ K M (6δ)^{1/2} (9δ/2)`. -/
lemma transition_integral_le {δ M K : ℝ} {p : ℝ → ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hK : 0 ≤ K) (_hc : Continuous p)
    (h0 : ∀ x, 0 ≤ p x) (hsup : ∀ x, x < 3 / 2 * δ → p x = 0) (hsup2 : ∀ x, 6 * δ ≤ x → p x = 0)
    (hb : ∀ x, 3 / 2 * δ ≤ x → p x ≤ K * M * x ^ (1 / 2 : ℝ)) :
    0 ≤ ∫ x, p x ∧ ∫ x, p x ≤ K * M * (6 * δ) ^ (1 / 2 : ℝ) * (9 / 2 * δ) := by
  refine ⟨integral_nonneg h0, ?_⟩
  have hz : ∀ x ∉ Icc (3 / 2 * δ) (6 * δ), p x = 0 := by
    intro x hx
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · exact hsup x hx
    · exact hsup2 x hx.le
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hvol : volume.real (Icc (3 / 2 * δ) (6 * δ)) = 9 / 2 * δ := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (3 / 2 * δ) (6 * δ))
    (C := K * M * (6 * δ) ^ (1 / 2 : ℝ)) (f := p) (by simp) (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
      refine (hb x hx.1).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK hM))
      exact Real.rpow_le_rpow (by linarith [hx.1]) hx.2 (by norm_num))
  rw [hvol] at this
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)

/-- `(3δ/2)^{-p} ≤ (3a₀/2)^{-p} c^{p/2}` for `δ ≥ a₀ c^{-1/2}`, `p ≥ 0`. -/
lemma half_pow_le {a₀ δ c p : ℝ} (ha₀ : 0 < a₀) (hc : 0 < c) (hδ : a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ) (hp : 0 ≤ p) :
    (3 / 2 * δ) ^ (-p) ≤ (3 * a₀ / 2) ^ (-p) * c ^ (p / 2) := by
  have hylow : 0 < (3 * a₀ / 2) * c ^ (-(1 / 2 : ℝ)) := by positivity
  have hδlow : (3 * a₀ / 2) * c ^ (-(1 / 2 : ℝ)) ≤ 3 / 2 * δ := by linarith
  refine (rpow_neg_le_of_le hylow hδlow hp).trans (le_of_eq ?_)
  rw [rpow_scale_half (by positivity) hc]

/-- `δ (5δ)^{-3/2} = 5^{-3/2} δ^{-1/2} ≥ 5^{-3/2} a₁^{-1/2} c^{1/4}` for `0 < δ ≤ a₁ c^{-1/2}`. -/
lemma delta_pow_lower {a₁ δ c : ℝ} (ha₁ : 0 < a₁) (hδ : 0 < δ) (hc : 0 < c) (hδb : δ ≤ a₁ * c ^ (-(1 / 2 : ℝ))) :
    5 ^ (-(3 / 2 : ℝ)) * (a₁ ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ)) ≤ δ * (5 * δ) ^ (-(3 / 2 : ℝ)) := by
  have e1 : δ * (5 * δ) ^ (-(3 / 2 : ℝ)) = 5 ^ (-(3 / 2 : ℝ)) * δ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hδ.le]
    have : δ ^ (-(1 / 2 : ℝ)) = δ * δ ^ (-(3 / 2 : ℝ)) := by
      conv_lhs => rw [show (-(1 / 2 : ℝ)) = 1 + -(3 / 2) by norm_num, Real.rpow_add hδ, Real.rpow_one]
    rw [this]; ring
  have e2 : (a₁ * c ^ (-(1 / 2 : ℝ))) ^ (-(1 / 2 : ℝ)) = a₁ ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ) := by
    rw [rpow_scale_half ha₁ hc]; norm_num
  have e3 := rpow_neg_le_of_le hδ hδb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left e3 (by positivity)

/-- `(6δ)^{1/2} (9δ/2) ≤ (6a₁)^{1/2} (9a₁/2) c^{-3/4}` for `0 < δ ≤ a₁ c^{-1/2}`. -/
lemma trans_const {a₁ δ c : ℝ} (ha₁ : 0 < a₁) (hδ : 0 < δ) (hc : 0 < c) (hδb : δ ≤ a₁ * c ^ (-(1 / 2 : ℝ))) :
    (6 * δ) ^ (1 / 2 : ℝ) * (9 / 2 * δ) ≤ (6 * a₁) ^ (1 / 2 : ℝ) * (9 / 2 * a₁) * c ^ (-(3 / 4 : ℝ)) := by
  have hT6 : (6 * δ) ^ (1 / 2 : ℝ) ≤ (6 * a₁) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ)) := by
    calc (6 * δ) ^ (1 / 2 : ℝ) ≤ (6 * a₁ * c ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hc.le]; norm_num
  calc (6 * δ) ^ (1 / 2 : ℝ) * (9 / 2 * δ)
      ≤ ((6 * a₁) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ))) * (9 / 2 * (a₁ * c ^ (-(1 / 2 : ℝ)))) := by
        gcongr
    _ = (6 * a₁) ^ (1 / 2 : ℝ) * (9 / 2 * a₁) * (c ^ (-(1 / 4 : ℝ)) * c ^ (-(1 / 2 : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hc]; norm_num

end FormalResearch.SignUncertainty
