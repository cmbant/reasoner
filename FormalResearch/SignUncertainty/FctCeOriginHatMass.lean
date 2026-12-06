/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCeOriginHatP1
public import FormalResearch.SignUncertainty.FctCeOriginMass

/-!
# Two-sided mass of the second floor-trimming bump `B_ĥ` (component (E), origin matching, item (b))

`ceHhatMass` (`fct:ce-band`, origin matching, the `B_ĥ` bullet): for `K₄ ≥ 1`, `h : FctWarpSolveStmtK .ce K₄`
there are `c₃ > 0`, `C₃, C₀ ≥ 0`, `c₀` (independent of `K₁, K₃, c`) with, for all `K₁`, `K₃ ≥ 0` and `c ≥ c₀`,
`I₀ + (c₃ K₃ - C₀ (1 + |K₁|)) c^{-3/4} ≤ ∫ B_ĥ ≤ I₀ + (C₃ K₃ + C₀ (1 + |K₁|)) c^{-3/4}`,
`I₀ = (π/2) α_osc - (π²/4)|C_Ai|`.

Proof: `B_ĥ = p₁ + p₂ + p₃ + p₄` (`ceHhatBump_decomp`).  `∫ p₁ = I₀ + O(c^{-3/4})` (`ceHat_p1_mass`: `uct_int_hhat`,
`uctIflHhat_integral`, the `D^{CE}` correction and the cutoff/`γ` truncation).  `p₂, p₃` are the `η`-margin pieces: `|∫ p₂| + |∫ p₃| ≤ C |K₁| c^{-3/4}`
(`BSym`, `l1_profile_eq`).  `p₄ = χ(L/3δ) K₃ c^{-1} I_fl ≥ 0` has `∫ p₄ ≍ K₃ c^{-1} δ^{-1/2} ≍ K₃ c^{-3/4}`
(upper by `BSym`, lower by the mass on `[3δ, 4δ]`, `I_fl = α_fl L^{-3/2}`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- A `BSym` bound with exponents `α ≤ β` is a `BSym` bound with `(β, β)`. -/
lemma BSym.weaken {δ M α β : ℝ} {K : ℕ → ℝ} {p : ℝ → ℝ} (h : BSym δ M α β K p) (hM : 0 ≤ M) :
    BSym δ M β β K p where
  smooth := h.smooth
  support := h.support
  K_nonneg := h.K_nonneg
  bound := fun r x hx => by
    refine (h.bound r x hx).trans ?_
    rw [min_self]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (h.K_nonneg r) hM)

/-- Integrability and `|∫ p| ≤ 2 K₀ M (3a₀/2)^{-(β-1)} c^{(β-1)/2}/(β-1)` for a `BSym` piece with `1 < β`. -/
lemma hat_bsym_bound {δ c a₀ M α β : ℝ} {K : ℕ → ℝ} {p : ℝ → ℝ} (hc : 0 < c) (ha₀ : 0 < a₀)
    (hδa : a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ) (hδ32 : 3 / 2 * δ ≤ 1) (hM : 0 ≤ M) (hβ : 1 < β)
    (h : BSym δ M α β K p) (_hαβ : α ≤ β) :
    Integrable p ∧ |∫ x, p x| ≤ 2 * K 0 * M * ((3 * a₀ / 2) ^ (-(β - 1)) * c ^ ((β - 1) / 2)) / (β - 1) := by
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hδa
  obtain ⟨hi, hl⟩ := l1_profile_eq ((h.weaken hM).profile hM) (h.K_nonneg 0) hM hδ hδ32 hβ
  refine ⟨hi, (abs_integral_le_integral_abs.trans (by simpa [Real.norm_eq_abs] using hl)).trans ?_⟩
  have hp := half_pow_le ha₀ hc hδa (show 0 ≤ β - 1 by linarith)
  rw [show 1 - β = -(β - 1) by ring]
  have hK := h.K_nonneg 0
  gcongr

lemma hat_sum_integral {B p1 p2 p3 p4 : ℝ → ℝ} (hB : B = fun x => p1 x + p2 x + p3 x + p4 x)
    (i1 : Integrable p1) (i2 : Integrable p2) (i3 : Integrable p3) (i4 : Integrable p4) :
    ∫ x, B x = (∫ x, p1 x) + (∫ x, p2 x) + (∫ x, p3 x) + ∫ x, p4 x := by
  subst hB
  have h12 : ∫ x, (p1 x + p2 x) = (∫ x, p1 x) + ∫ x, p2 x := integral_add i1 i2
  have h123 : ∫ x, (p1 x + p2 x + p3 x) = (∫ x, (p1 x + p2 x)) + ∫ x, p3 x := integral_add (i1.add i2) i3
  have h1234 : ∫ x, (p1 x + p2 x + p3 x + p4 x) = (∫ x, (p1 x + p2 x + p3 x)) + ∫ x, p4 x :=
    integral_add ((i1.add i2).add i3) i4
  show ∫ x, (p1 x + p2 x + p3 x + p4 x) = _
  rw [h1234, h123, h12]

/-- The mass of `p₄ = χ(x/3δ) K₃ c^{-1} I_fl` (`K₃ ≥ 0`) is at least `δ K₃ c^{-1} α_fl (5δ)^{-3/2}`. -/
lemma hat_p4_lower {χ : ℝ → ℝ} (hχ : IsCutoff χ) {c δ K3 : ℝ} (hδ : 0 < δ) (hK3 : 0 ≤ K3) (hc : 0 < c)
    (hint : Integrable (fun x => χ (x / (3 * δ)) * (K3 * c⁻¹ * uctIfl x))) :
    δ * (K3 * c⁻¹ * (uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ)))) ≤ ∫ x, χ (x / (3 * δ)) * (K3 * c⁻¹ * uctIfl x) := by
  have hfl := uctAlphaFl_pos
  have hnn : ∀ x, 0 ≤ χ (x / (3 * δ)) * (K3 * c⁻¹ * uctIfl x) := by
    intro x
    by_cases hx : x / (3 * δ) ≤ 1 / 2
    · simp [hχ.zero _ hx]
    · have hx' : 0 < x := by
        have : 1 / 2 < x / (3 * δ) := not_le.mp hx
        rw [lt_div_iff₀ (by positivity)] at this; linarith
      have : 0 ≤ uctIfl x := by unfold uctIfl; positivity
      exact mul_nonneg (hχ.mem _).1 (by positivity)
  have h1 := setIntegral_le_integral (s := Icc (3 * δ) (4 * δ)) hint (Filter.Eventually.of_forall hnn)
  have hI : ∀ x ∈ Icc (3 * δ) (4 * δ), K3 * c⁻¹ * (uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ))) ≤
      χ (x / (3 * δ)) * (K3 * c⁻¹ * uctIfl x) := by
    intro x hx
    rw [hχ.one _ (by rw [le_div_iff₀ (by positivity)]; linarith [hx.1]), one_mul]
    have hx0 : 0 < x := by linarith [hx.1]
    have : (5 * δ) ^ (-(3 / 2 : ℝ)) ≤ x ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx0 (by linarith [hx.2]) (by norm_num)
    unfold uctIfl
    have hq : 0 ≤ K3 * c⁻¹ := by positivity
    have h3 : uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ)) ≤ uctAlphaFl * x ^ (-(3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left this hfl.le
    exact mul_le_mul_of_nonneg_left h3 hq
  have h2 := setIntegral_ge_of_const_le_real (μ := volume) (s := Icc (3 * δ) (4 * δ)) measurableSet_Icc
    (by simp) hI hint.integrableOn
  have hvol : volume.real (Icc (3 * δ) (4 * δ)) = δ := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [hvol] at h2
  calc δ * (K3 * c⁻¹ * (uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ))))
      = (K3 * c⁻¹ * (uctAlphaFl * (5 * δ) ^ (-(3 / 2 : ℝ)))) * δ := by ring
    _ ≤ _ := h2.trans h1

lemma hat_p1_pointwise {χ : ℝ → ℝ} (hχ : IsCutoff χ) {c δ s : ℝ} (hδ : 0 < δ) (hs : |s| ≤ 3 / 2 * δ / 2) (O : ℝ → ℝ)
    (x : ℝ) :
    χ (x / (3 * δ)) * physGamma c s x * (uctIflHhat (x - s) * (O x / uctIflHhat (x - s)) - uctIflHhat (x - s)) =
      χ (x / (3 * δ)) * physGamma c s x * (O x - uctIflHhat (x - s)) := by
  by_cases hx : x / (3 * δ) ≤ 1 / 2
  · simp [hχ.zero _ hx]
  · have h1 : 1 / 2 < x / (3 * δ) := not_le.mp hx
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 : 0 < x - s := by have := (abs_le.mp hs).2; linarith
    rw [mul_div_cancel₀ _ (uctIflHhat_pos h2).ne']

/-- The mass of `B_ĥ` from the four pieces, in terms of the piece estimates (see `ceHhatMass`). -/
lemma ceHat_mass_core {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) {a₀ a₁ Cp cp : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hp1 : ∀ {c δ s : ℝ}, cp ≤ c → a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ → δ ≤ a₁ * c ^ (-(1 / 2 : ℝ)) →
      |s| ≤ 3 / 2 * δ / 2 →
      |(∫ x, χ (x / (3 * δ)) * physGamma c s x * (hhatIoscD h c (x - s) - uctIflHhat (x - s))) -
          (π / 2 * uctAlphaOsc - π ^ 2 / 4 * |uctCAi|)| ≤ Cp * c ^ (-(3 / 4 : ℝ)))
    {c δ s K1 K3 M1 M2 M3 M4 : ℝ} {K1k K2k K3k K4k : ℕ → ℝ} {B p1 p2 p3 p4 : ℝ → ℝ}
    (hc : cp ≤ c) (hc0 : 0 < c) (hK3 : 0 ≤ K3) (hδlo : a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ) (hδhi : δ ≤ a₁ * c ^ (-(1 / 2 : ℝ)))
    (hδ32 : 3 / 2 * δ ≤ 1) (hs : |s| ≤ 3 / 2 * δ / 2) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3) (hM4 : 0 ≤ M4)
    (hB : B = fun x => p1 x + p2 x + p3 x + p4 x)
    (hp1def : ∀ x, p1 x = χ (x / (3 * δ)) * physGamma c s x *
      (uctIflHhat (x - s) * (hhatIoscD h c (x - s) / uctIflHhat (x - s)) - uctIflHhat (x - s)))
    (hp4def : ∀ x, p4 x = χ (x / (3 * δ)) * (K3 * c⁻¹ * uctIfl x))
    (b1 : BSym δ M1 (-(1 / 2)) (3 / 2) K1k p1) (b2 : BSym δ (M2 * |K1| * c⁻¹ ^ 2) (5 / 2) (7 / 2) K2k p2)
    (b3 : BSym δ (M3 * |K1| * c⁻¹) (1 / 2) (3 / 2) K3k p3) (b4 : BSym δ (M4 * |K3| * c⁻¹) (3 / 2) (3 / 2) K4k p4) :
    (π / 2 * uctAlphaOsc - π ^ 2 / 4 * |uctCAi|) - Cp * c ^ (-(3 / 4 : ℝ)) -
        (2 * K2k 0 * M2 * (3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) / (5 / 2) + 2 * K3k 0 * M3 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2)) *
          |K1| * c ^ (-(3 / 4 : ℝ)) +
        uctAlphaFl * (5 ^ (-(3 / 2 : ℝ)) * a₁ ^ (-(1 / 2 : ℝ))) * K3 * c ^ (-(3 / 4 : ℝ)) ≤ ∫ x, B x ∧
    ∫ x, B x ≤ (π / 2 * uctAlphaOsc - π ^ 2 / 4 * |uctCAi|) + Cp * c ^ (-(3 / 4 : ℝ)) +
        (2 * K2k 0 * M2 * (3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) / (5 / 2) + 2 * K3k 0 * M3 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2)) *
          |K1| * c ^ (-(3 / 4 : ℝ)) +
        (2 * K4k 0 * M4 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2)) * K3 * c ^ (-(3 / 4 : ℝ)) := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδlo
  have hq : 0 ≤ c ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  have c2 : c⁻¹ ^ 2 * c ^ (5 / 4 : ℝ) = c ^ (-(3 / 4 : ℝ)) := by
    rw [show c⁻¹ ^ 2 = c ^ (-(2 : ℝ)) by rw [Real.rpow_neg hc0.le, Real.rpow_two]; simp, ← Real.rpow_add hc0]
    norm_num
  have c3 : c⁻¹ * c ^ (1 / 4 : ℝ) = c ^ (-(3 / 4 : ℝ)) := by
    rw [show c⁻¹ = c ^ (-(1 : ℝ)) by rw [Real.rpow_neg hc0.le, Real.rpow_one], ← Real.rpow_add hc0]; norm_num
  obtain ⟨i1, -⟩ := hat_bsym_bound hc0 ha₀ hδlo hδ32 hM1 (by norm_num : (1 : ℝ) < 3 / 2) b1 (by norm_num)
  obtain ⟨i2, e2⟩ := hat_bsym_bound hc0 ha₀ hδlo hδ32 (by positivity : 0 ≤ M2 * |K1| * c⁻¹ ^ 2)
    (by norm_num : (1 : ℝ) < 7 / 2) b2 (by norm_num)
  obtain ⟨i3, e3⟩ := hat_bsym_bound hc0 ha₀ hδlo hδ32 (by positivity : 0 ≤ M3 * |K1| * c⁻¹)
    (by norm_num : (1 : ℝ) < 3 / 2) b3 (by norm_num)
  obtain ⟨i4, e4⟩ := hat_bsym_bound hc0 ha₀ hδlo hδ32 (by positivity : 0 ≤ M4 * |K3| * c⁻¹)
    (by norm_num : (1 : ℝ) < 3 / 2) b4 (by norm_num)
  have hsum := hat_sum_integral hB i1 i2 i3 i4
  -- p₁
  have hI1 : (∫ x, p1 x) = ∫ x, χ (x / (3 * δ)) * physGamma c s x * (hhatIoscD h c (x - s) - uctIflHhat (x - s)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [hp1def x]
    exact hat_p1_pointwise hχ hδ0 hs (fun x => hhatIoscD h c (x - s)) x
  have hp := hp1 hc hδlo hδhi hs
  rw [← hI1] at hp
  obtain ⟨hp_lo, hp_hi⟩ := abs_le.mp hp
  -- p₂, p₃
  have f2 : |∫ x, p2 x| ≤ (2 * K2k 0 * M2 * (3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) / (5 / 2)) * |K1| * c ^ (-(3 / 4 : ℝ)) := by
    refine e2.trans (le_of_eq ?_)
    rw [show (7 / 2 - 1 : ℝ) = 5 / 2 by norm_num, show ((5 : ℝ) / 2) / 2 = 5 / 4 by norm_num]
    calc 2 * K2k 0 * (M2 * |K1| * c⁻¹ ^ 2) * ((3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) * c ^ (5 / 4 : ℝ)) / (5 / 2)
        = (2 * K2k 0 * M2 * (3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) / (5 / 2)) * |K1| * (c⁻¹ ^ 2 * c ^ (5 / 4 : ℝ)) := by ring
      _ = _ := by rw [c2]
  have f3 : |∫ x, p3 x| ≤ (2 * K3k 0 * M3 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2)) * |K1| * c ^ (-(3 / 4 : ℝ)) := by
    refine e3.trans (le_of_eq ?_)
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, show ((1 : ℝ) / 2) / 2 = 1 / 4 by norm_num]
    calc 2 * K3k 0 * (M3 * |K1| * c⁻¹) * ((3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ)) / (1 / 2)
        = (2 * K3k 0 * M3 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2)) * |K1| * (c⁻¹ * c ^ (1 / 4 : ℝ)) := by ring
      _ = _ := by rw [c3]
  -- p₄
  have f4 : |∫ x, p4 x| ≤ (2 * K4k 0 * M4 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2)) * K3 * c ^ (-(3 / 4 : ℝ)) := by
    refine e4.trans (le_of_eq ?_)
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, show ((1 : ℝ) / 2) / 2 = 1 / 4 by norm_num, abs_of_nonneg hK3]
    calc 2 * K4k 0 * (M4 * K3 * c⁻¹) * ((3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ)) / (1 / 2)
        = (2 * K4k 0 * M4 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2)) * K3 * (c⁻¹ * c ^ (1 / 4 : ℝ)) := by ring
      _ = _ := by rw [c3]
  have hl4 : uctAlphaFl * (5 ^ (-(3 / 2 : ℝ)) * a₁ ^ (-(1 / 2 : ℝ))) * K3 * c ^ (-(3 / 4 : ℝ)) ≤ ∫ x, p4 x := by
    have hi4 : Integrable (fun x => χ (x / (3 * δ)) * (K3 * c⁻¹ * uctIfl x)) := by
      refine i4.congr (Filter.Eventually.of_forall fun x => hp4def x)
    have hlow := hat_p4_lower hχ hδ0 hK3 hc0 hi4
    have hI4 : (∫ x, p4 x) = ∫ x, χ (x / (3 * δ)) * (K3 * c⁻¹ * uctIfl x) :=
      integral_congr_ae (Filter.Eventually.of_forall hp4def)
    rw [hI4]
    refine le_trans ?_ hlow
    have hd := delta_pow_lower ha₁ hδ0 hc0 hδhi
    have hfl := uctAlphaFl_pos
    have hq' : 0 ≤ K3 * c⁻¹ * uctAlphaFl := by positivity
    calc uctAlphaFl * (5 ^ (-(3 / 2 : ℝ)) * a₁ ^ (-(1 / 2 : ℝ))) * K3 * c ^ (-(3 / 4 : ℝ))
        = (K3 * c⁻¹ * uctAlphaFl) * (5 ^ (-(3 / 2 : ℝ)) * (a₁ ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ))) := by
          rw [← c3]; ring
      _ ≤ (K3 * c⁻¹ * uctAlphaFl) * (δ * (5 * δ) ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hd hq'
      _ = _ := by ring
  rw [hsum]
  obtain ⟨f2l, f2u⟩ := abs_le.mp f2
  obtain ⟨f3l, f3u⟩ := abs_le.mp f3
  obtain ⟨f4l, f4u⟩ := abs_le.mp f4
  constructor <;> linarith [f2l, f2u, f3l, f3u, f4u, hl4, hp_lo, hp_hi]

/-- **Two-sided mass of `B_ĥ`** (`fct:ce-band`, origin matching): `∫ B_ĥ = I₀ + O_{K₄}(c^{-3/4}) + O(|K₁| c^{-3/4}) + M₃ K₃ c^{-3/4}` with
`I₀ = (π/2) α_osc - (π²/4)|C_Ai|` and `M₃ ∈ [c₃, C₃]`, in the two-sided form
`I₀ + (c₃ K₃ - C₀(1 + |K₁|)) c^{-3/4} ≤ ∫ B_ĥ ≤ I₀ + (C₃ K₃ + C₀(1 + |K₁|)) c^{-3/4}` for every `K₁` and `K₃ ≥ 0`, `c ≥ c₀`,
with `c₃ > 0`, `C₃, C₀, c₀` independent of `K₁, K₃, c`. -/
theorem ceHhatMass {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ c₃ C₃ C₀ c₀ : ℝ, 0 < c₃ ∧ 0 ≤ C₃ ∧ 0 ≤ C₀ ∧ 1 ≤ c₀ ∧ ∀ {K1 K3 c : ℝ}, 0 ≤ K3 → c₀ ≤ c →
      (π / 2 * uctAlphaOsc - π ^ 2 / 4 * |uctCAi|) + (c₃ * K3 - C₀ * (1 + |K1|)) * c ^ (-(3 / 4 : ℝ)) ≤
          ∫ x, ceHhatBump χ h K1 K3 c x ∧
      ∫ x, ceHhatBump χ h K1 K3 c x ≤
        (π / 2 * uctAlphaOsc - π ^ 2 / 4 * |uctCAi|) + (C₃ * K3 + C₀ * (1 + |K1|)) * c ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨c_d, a₀, a₁, M1, M2_0, M3_0, M4_0, K1_k, K2_k, K3_k, K4_k, K_B, hcd2, ha₀, ha₁, hM1, hM2, hM3, hM4, hKB,
    hdec⟩ := ceHhatBump_decomp hχ hK4 h
  obtain ⟨Cp, cp, hCp, hcp1, hp1⟩ := ceHat_p1_mass hχ hK4 h ha₀ ha₁
  set U : ℝ := 2 * K2_k 0 * M2_0 * (3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) / (5 / 2) +
    2 * K3_k 0 * M3_0 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2) with hU
  set V : ℝ := 2 * K4_k 0 * M4_0 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2) with hV
  have hfl := uctAlphaFl_pos
  refine ⟨uctAlphaFl * (5 ^ (-(3 / 2 : ℝ)) * a₁ ^ (-(1 / 2 : ℝ))), |V|, Cp + |U|, max c_d cp, by positivity,
    abs_nonneg _, by positivity, le_max_of_le_left (by linarith), fun {K1 K3 c} hK3 hc => ?_⟩
  have hcd : c_d ≤ c := (le_max_left _ _).trans hc
  have hcp : cp ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  obtain ⟨⟨hδlo, hδhi, -, hδ0, -, hδ32, -, hs, -⟩, hB, -, -, -, -, -, b1, b2, b3, b4, -⟩ := hdec K1 K3 c hcd
  have hcore := ceHat_mass_core hχ h ha₀ ha₁ (Cp := Cp) (cp := cp) hp1 hcp hc0 hK3 hδlo hδhi hδ32 hs hM1 hM2 hM3 hM4 hB
    (fun x => rfl) (fun x => rfl) b1 b2 b3 b4
  obtain ⟨hlo, hhi⟩ := hcore
  have hlo' : (π / 2 * uctAlphaOsc - π ^ 2 / 4 * |uctCAi|) - Cp * c ^ (-(3 / 4 : ℝ)) - U * |K1| * c ^ (-(3 / 4 : ℝ)) +
      uctAlphaFl * (5 ^ (-(3 / 2 : ℝ)) * a₁ ^ (-(1 / 2 : ℝ))) * K3 * c ^ (-(3 / 4 : ℝ)) ≤ ∫ x, ceHhatBump χ h K1 K3 c x := hlo
  have hhi' : ∫ x, ceHhatBump χ h K1 K3 c x ≤ (π / 2 * uctAlphaOsc - π ^ 2 / 4 * |uctCAi|) + Cp * c ^ (-(3 / 4 : ℝ)) +
      U * |K1| * c ^ (-(3 / 4 : ℝ)) + V * K3 * c ^ (-(3 / 4 : ℝ)) := hhi
  have hq : 0 ≤ c ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hc0.le _
  clear hlo hhi hdec hp1
  generalize ∫ x, ceHhatBump χ h K1 K3 c x = J at *
  generalize c ^ (-(3 / 4 : ℝ)) = q at *
  generalize π / 2 * uctAlphaOsc - π ^ 2 / 4 * |uctCAi| = I0 at *
  generalize uctAlphaFl * (5 ^ (-(3 / 2 : ℝ)) * a₁ ^ (-(1 / 2 : ℝ))) = c3 at *
  have hK1 : 0 ≤ |K1| := abs_nonneg _
  have hUa : 0 ≤ |U| - U := by linarith [le_abs_self U]
  have hUb : 0 ≤ |U| + U := by linarith [neg_abs_le U]
  have hVa : 0 ≤ |V| - V := by linarith [le_abs_self V]
  have e1 : 0 ≤ Cp * |K1| * q := by positivity
  have e2 : 0 ≤ (|U| - U) * |K1| * q := by positivity
  have e3 : 0 ≤ |U| * q := by positivity
  have e4 : 0 ≤ (|V| - V) * K3 * q := by positivity
  constructor
  · linarith
  · linarith

/-- info: 'FormalResearch.SignUncertainty.ceHhatMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceHhatMass

end FormalResearch.SignUncertainty
