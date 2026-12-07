/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCeOriginHatG

/-!
# The vacuum piece `∫ p₁` of the bump `B_ĥ` (component (E), origin matching, item (b))

`ceHat_p1_mass`: `p₁(x) = χ(x/3δ) γ(L̃) (I_osc^{ĥ,D^{CE}}(L̃) - I_fl^{ĥ}(L̃))` (`L̃ = x - s`) integrates to
`(π/2) α_osc - (π²/4)|C_Ai| + O(c^{-3/4})`, for `δ ∈ [a₀, a₁] c^{-1/2}`, `4δ ≤ 1`, `|s| ≤ 3δ/4`.
The mass of `ceHat_G`, the truncation `hat_trunc_mass` (cutoff/shift on `(0, 4δ]`, `γ - 1` on `[4δ, ∞)`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

lemma rpow_scale_le {a₁ δ c q : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hδb : δ ≤ a₁ * c ^ (-(1 / 2 : ℝ))) (hq : 0 ≤ q) :
    (4 * δ) ^ q ≤ (4 * a₁) ^ q * c ^ (-(q / 2)) := by
  have h1 : (4 * δ) ^ q ≤ (4 * (a₁ * c ^ (-(1 / 2 : ℝ)))) ^ q :=
    Real.rpow_le_rpow (by positivity) (by linarith) hq
  have ha₁ : 0 ≤ a₁ := by
    by_contra hneg; push Not at hneg
    have := Real.rpow_pos_of_pos hc (-(1 / 2 : ℝ))
    nlinarith
  rw [show 4 * (a₁ * c ^ (-(1 / 2 : ℝ))) = (4 * a₁) * c ^ (-(1 / 2 : ℝ)) by ring,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hc.le] at h1
  rwa [show -(1 / 2 : ℝ) * q = -(q / 2) by ring] at h1

lemma rpow_scale_ge {a₀ δ c q : ℝ} (hc : 0 < c) (ha₀ : 0 < a₀) (hδb : a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ) (hq : 0 ≤ q) :
    (4 * δ) ^ (-q) ≤ (4 * a₀) ^ (-q) * c ^ (q / 2) := by
  have hy : 0 < 4 * (a₀ * c ^ (-(1 / 2 : ℝ))) := by have := Real.rpow_pos_of_pos hc (-(1 / 2 : ℝ)); positivity
  have h1 : (4 * δ) ^ (-q) ≤ (4 * (a₀ * c ^ (-(1 / 2 : ℝ)))) ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos hy (by linarith) (by linarith)
  rw [show 4 * (a₀ * c ^ (-(1 / 2 : ℝ))) = (4 * a₀) * c ^ (-(1 / 2 : ℝ)) by ring,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hc.le] at h1
  rwa [show -(1 / 2 : ℝ) * -q = q / 2 by ring] at h1

/-- **The vacuum piece of `B_ĥ`**: `∫ χ(x/3δ) γ(x-s) (D(x - s) - F(x - s)) dx = (π/2) α_osc - (π²/4)|C_Ai| + O(c^{-3/4})`. -/
theorem ceHat_p1_mass {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∀ {c δ s : ℝ}, c₀ ≤ c → a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ →
      δ ≤ a₁ * c ^ (-(1 / 2 : ℝ)) → |s| ≤ 3 / 2 * δ / 2 →
      |(∫ x, χ (x / (3 * δ)) * physGamma c s x * (hhatIoscD h c (x - s) - uctIflHhat (x - s))) -
          (π / 2 * uctAlphaOsc - π ^ 2 / 4 * |uctCAi|)| ≤ C * c ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨cG, Bf, Bn, Bm, Mz, hBf, hBn, hBm, hMz, hcG1, hG⟩ := ceHat_G hK4 h
  obtain ⟨cγ, hcγ1, hγ⟩ := physGamma_ge_half (half_pos ha₀)
  -- δ small: `4 δ ≤ 1` for large `c`
  obtain ⟨cδ, hcδ, hδ1⟩ : ∃ cδ : ℝ, 1 ≤ cδ ∧ ∀ {c : ℝ}, cδ ≤ c → 4 * (a₁ * c ^ (-(1 / 2 : ℝ))) ≤ 1 := by
    obtain ⟨c₀, hc₀, hc₀'⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2) (η := 1 / (4 * a₁)) (by norm_num) (by positivity)
    refine ⟨c₀, hc₀, fun {c} hc => ?_⟩
    have := hc₀' c hc
    calc 4 * (a₁ * c ^ (-(1 / 2 : ℝ))) = (4 * a₁) * c ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ (4 * a₁) * (1 / (4 * a₁)) := by gcongr
      _ = 1 := by field_simp
  refine ⟨Mz + Bn * (2 / 3 * (4 * a₁) ^ (3 / 2 : ℝ)) + Bm * (2 * (4 * a₁) ^ (1 / 2 : ℝ)) +
      (5 * π ^ 2 / 96) * Bf * (2 / 5 * (4 * a₀) ^ (-(5 / 2 : ℝ))), max (max cG cγ) cδ, by positivity,
    le_max_of_le_left (le_max_of_le_left hcG1), fun {c δ s} hc hδa hδb hs => ?_⟩
  have hcG : cG ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcγ : cγ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcd : cδ ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hcp : 0 < c ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδa
  have h4 : 4 * δ ≤ 1 := by
    have := hδ1 hcd
    nlinarith
  obtain ⟨hGfar, hGnear, hGint, hGmass⟩ := hG hcG
  set κ : ℝ := (5 * π ^ 2 / 96) * c⁻¹ ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hγ' : ∀ u, 3 / 4 * δ ≤ u → 1 / 2 ≤ 1 - κ * u ^ (-3 : ℝ) := by
    intro u hu
    have := hγ (c := c) (δ := δ / 2) (s := 0) (x := u) hcγ (by linarith) (by simp; positivity) (by linarith)
    simpa [physGamma, hκ] using this
  -- translate
  have hshift : (∫ x, χ (x / (3 * δ)) * physGamma c s x * (hhatIoscD h c (x - s) - uctIflHhat (x - s))) =
      ∫ u, χ ((u + s) / (3 * δ)) * (1 - κ * u ^ (-3 : ℝ)) * (hhatIoscD h c u - uctIflHhat u) := by
    rw [← integral_add_right_eq_self _ s]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [physGamma, add_sub_cancel_right, hκ]
  rw [hshift]
  have hmain := hat_trunc_mass hχ (δ := δ) (s := s) (κ := κ) (A := Mz * c ^ (-(3 / 4 : ℝ)))
    (Bn := Bn) (Bm := Bm * c ^ (-(1 / 2 : ℝ))) (Bf := Bf) hδ0 hs hκ0 hBn (by positivity) hBf hγ' hGint hGmass
    (fun u hu => hGnear u ⟨hu.1, hu.2.trans h4⟩) hGfar
  refine hmain.trans ?_
  -- arithmetic
  have e1 : (4 * δ) ^ (3 / 2 : ℝ) ≤ (4 * a₁) ^ (3 / 2 : ℝ) * c ^ (-(3 / 4 : ℝ)) := by
    have := rpow_scale_le hc0 hδ0 hδb (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    rwa [show -((3 : ℝ) / 2 / 2) = -(3 / 4) by norm_num] at this
  have e2 : (4 * δ) ^ (1 / 2 : ℝ) ≤ (4 * a₁) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ)) := by
    have := rpow_scale_le hc0 hδ0 hδb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [show -((1 : ℝ) / 2 / 2) = -(1 / 4) by norm_num] at this
  have e3 : (4 * δ) ^ (-(5 / 2 : ℝ)) ≤ (4 * a₀) ^ (-(5 / 2 : ℝ)) * c ^ (5 / 4 : ℝ) := by
    have := rpow_scale_ge hc0 ha₀ hδa (show (0 : ℝ) ≤ 5 / 2 by norm_num)
    rwa [show (5 : ℝ) / 2 / 2 = 5 / 4 by norm_num] at this
  have c1 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 4 : ℝ)) = c ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hc0]; norm_num
  have c2 : c⁻¹ ^ 2 * c ^ (5 / 4 : ℝ) = c ^ (-(3 / 4 : ℝ)) := by
    rw [show c⁻¹ ^ 2 = c ^ (-(2 : ℝ)) by rw [Real.rpow_neg hc0.le, Real.rpow_two]; simp, ← Real.rpow_add hc0]
    norm_num
  have hq := Real.rpow_nonneg hc0.le (-(3 / 4 : ℝ))
  have t1 : Bn * (2 / 3 * (4 * δ) ^ (3 / 2 : ℝ)) ≤ Bn * (2 / 3 * (4 * a₁) ^ (3 / 2 : ℝ)) * c ^ (-(3 / 4 : ℝ)) := by
    calc Bn * (2 / 3 * (4 * δ) ^ (3 / 2 : ℝ)) ≤ Bn * (2 / 3 * ((4 * a₁) ^ (3 / 2 : ℝ) * c ^ (-(3 / 4 : ℝ)))) := by gcongr
      _ = _ := by ring
  have t2 : Bm * c ^ (-(1 / 2 : ℝ)) * (2 * (4 * δ) ^ (1 / 2 : ℝ)) ≤ Bm * (2 * (4 * a₁) ^ (1 / 2 : ℝ)) * c ^ (-(3 / 4 : ℝ)) := by
    calc Bm * c ^ (-(1 / 2 : ℝ)) * (2 * (4 * δ) ^ (1 / 2 : ℝ))
        ≤ Bm * c ^ (-(1 / 2 : ℝ)) * (2 * ((4 * a₁) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ)))) := by gcongr
      _ = Bm * (2 * (4 * a₁) ^ (1 / 2 : ℝ)) * (c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 4 : ℝ))) := by ring
      _ = _ := by rw [c1]
  have t3 : κ * Bf * (2 / 5 * (4 * δ) ^ (-(5 / 2 : ℝ))) ≤
      (5 * π ^ 2 / 96) * Bf * (2 / 5 * (4 * a₀) ^ (-(5 / 2 : ℝ))) * c ^ (-(3 / 4 : ℝ)) := by
    calc κ * Bf * (2 / 5 * (4 * δ) ^ (-(5 / 2 : ℝ)))
        ≤ κ * Bf * (2 / 5 * ((4 * a₀) ^ (-(5 / 2 : ℝ)) * c ^ (5 / 4 : ℝ))) := by gcongr
      _ = (5 * π ^ 2 / 96) * Bf * (2 / 5 * (4 * a₀) ^ (-(5 / 2 : ℝ))) * (c⁻¹ ^ 2 * c ^ (5 / 4 : ℝ)) := by rw [hκ]; ring
      _ = _ := by rw [c2]
  nlinarith [t1, t2, t3]

/-- info: 'FormalResearch.SignUncertainty.ceHat_p1_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceHat_p1_mass

end FormalResearch.SignUncertainty
