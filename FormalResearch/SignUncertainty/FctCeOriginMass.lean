/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCeOriginMassAux

/-!
# Two-sided mass of the physical bump `B_{-h}` for the Cohn--Elkies kernel (component (E), origin matching, item (a))

`ceNeghMass` (`fct:physical-budget` for `H_0 = H_CE`, `fct:ce-band` origin matching): for the bump `B_{-h} = cePhysBump χ h c K₁`
(with its `n_c = fctNinvK` factor)
`∫ B_{-h} = -(π/2) α_osc + (M₁(c) K₁ + O_{K₄}(1)) c^{-3/4}`, in the two-sided form
`C_fl + (c₁ K₁ - C₀) c^{-3/4} ≤ ∫ B_{-h} ≤ C_fl + (C₁ K₁ + C₀) c^{-3/4}` for every `K₁ ≥ 0` and large `c`, with `c₁ > 0`, `C₁`, `C₀`
independent of `K₁` and `c`, `C_fl = stripCfl .ce = -(π/2) α_osc`.

Proof: `B = n (p₁ + p₂ + p₃ + p₄)` (`physBump_decompK`); `∫ p₁` is the vacuum integral (`physDatum_hvac_two`, two-sided
`vac_core_two`: `C_fl + O(c^{-3/4})`); `p₂, p₃ ≥ 0` margin pieces with `∫ ≤ C K₁ c^{-3/4}` (`BSym` and `l1_profile_eq`) and
`∫ p₃ ≥ c₁' K₁ c^{-3/4}` (`margin_integral_lower`, mass on `[3δ, 4δ]`); `p₄ ≥ 0` the transition bump with `∫ = O(δ^{3/2})`;
`n = 1 + O(c⁻¹)` (`fctNinvK_sub_one`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The four pieces of `physBump` (`physBump_decompK`): `p₁ = χ γ (O - F)` (vacuum), `p₂, p₃` the margin pieces, `p₄` the transition bump. -/
noncomputable def physP1 (χ : ℝ → ℝ) (c δ s L1 : ℝ) (O : ℝ → ℝ) (x : ℝ) : ℝ :=
  χ (x / (3 * δ)) * physGamma c s x * (physF s L1 x * (O x / physF s L1 x) - physF s L1 x)

/-- See `physP1`. -/
noncomputable def physP2 (χ : ℝ → ℝ) (c δ s L1 K1 : ℝ) (O : ℝ → ℝ) (x : ℝ) : ℝ :=
  χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ ^ 2 * x ^ (-2 : ℝ) * (physF s L1 x * (O x / physF s L1 x) + physF s L1 x))

/-- See `physP1`. -/
noncomputable def physP3 (χ : ℝ → ℝ) (c δ s L1 K1 : ℝ) (O : ℝ → ℝ) (x : ℝ) : ℝ :=
  χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ * (physF s L1 x * (O x / physF s L1 x) + physF s L1 x))

/-- `p₁` is the vacuum integrand `χ γ (O - F)`. -/
lemma physP1_eq {χ : ℝ → ℝ} (hχ : IsCutoff χ) {c δ s L1 : ℝ} {O : ℝ → ℝ} (hδ : 0 < δ) (hs : |s| ≤ 3 / 2 * δ / 2)
    (hL1 : |L1| ≤ 3 / 2 * δ / 2) (x : ℝ) :
    physP1 χ c δ s L1 O x = χ (x / (3 * δ)) * physGamma c s x * (O x - physF s L1 x) := by
  unfold physP1
  by_cases hx : 3 / 2 * δ ≤ x
  · rw [mul_div_cancel₀ _ (physF_pos (x₀ := 3 / 2 * δ) (by positivity) hs hL1 hx).ne']
  · have hx3 : x / (3 * δ) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [not_le.mp hx]
    rw [hχ.zero _ hx3]; simp

/-- Upper bound of the margin: `∫ p₂ + ∫ p₃ ≤ C_m K₁ c^{-3/4}` (`BSym` of the two pieces, `δ ≥ a₀ c^{-1/2}`). -/
lemma margin_upper {δ c K1 a₀ M2 M3 : ℝ} {K2 K3 : ℕ → ℝ} {p2 p3 : ℝ → ℝ} (hc : 0 < c) (ha₀ : 0 < a₀) (hK1 : 0 ≤ K1)
    (hδ : 0 < δ) (hδ32 : 3 / 2 * δ ≤ 1) (hδa : a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3)
    (h2 : BSym δ (M2 * K1 * c ^ (-2 : ℝ)) (7 / 2) (7 / 2) K2 p2) (h3 : BSym δ (M3 * K1 * c⁻¹) (3 / 2) (3 / 2) K3 p3) :
    Integrable p2 ∧ Integrable p3 ∧ (∫ x, p2 x) + (∫ x, p3 x) ≤
      ((2 * K2 0 * M2 * (3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) / (5 / 2)) + (2 * K3 0 * M3 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2))) *
        K1 * c ^ (-(3 / 4 : ℝ)) := by
  have hMp2 : 0 ≤ M2 * K1 * c ^ (-2 : ℝ) := mul_nonneg (mul_nonneg hM2 hK1) (Real.rpow_nonneg hc.le _)
  have hMp3 : 0 ≤ M3 * K1 * c⁻¹ := mul_nonneg (mul_nonneg hM3 hK1) (inv_nonneg.mpr hc.le)
  obtain ⟨i2, l2⟩ := l1_profile_eq (h2.profile hMp2) (h2.K_nonneg 0) hMp2 hδ hδ32 (by norm_num)
  obtain ⟨i3, l3⟩ := l1_profile_eq (h3.profile hMp3) (h3.K_nonneg 0) hMp3 hδ hδ32 (by norm_num)
  refine ⟨i2, i3, ?_⟩
  have hcc1 : c ^ (-(2 : ℝ)) * c ^ (5 / 4 : ℝ) = c ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add hc]; norm_num
  have hcc2 : c⁻¹ * c ^ (1 / 4 : ℝ) = c ^ (-(3 / 4 : ℝ)) := by
    rw [show c⁻¹ = c ^ (-(1 : ℝ)) by rw [Real.rpow_neg hc.le, Real.rpow_one], ← Real.rpow_add hc]; norm_num
  have hY1 := half_pow_le ha₀ hc hδa (show (0 : ℝ) ≤ 5 / 2 by norm_num)
  have hY2 := half_pow_le ha₀ hc hδa (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hK2 := h2.K_nonneg 0
  have hK3 := h3.K_nonneg 0
  have hZ1 : 0 ≤ (3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hZ2 : 0 ≤ (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hU2 : ∫ x, p2 x ≤ (2 * K2 0 * M2 * (3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) / (5 / 2)) * K1 * c ^ (-(3 / 4 : ℝ)) := by
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans (l2.trans ?_))
    rw [show (1 - 7 / 2 : ℝ) = -(5 / 2) by norm_num, show (7 / 2 - 1 : ℝ) = 5 / 2 by norm_num]
    calc 2 * K2 0 * (M2 * K1 * c ^ (-2 : ℝ)) * (3 / 2 * δ) ^ (-(5 / 2 : ℝ)) / (5 / 2)
        ≤ 2 * K2 0 * (M2 * K1 * c ^ (-2 : ℝ)) * ((3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) * c ^ (5 / 2 / 2 : ℝ)) / (5 / 2) := by
          gcongr
      _ = (2 * K2 0 * M2 * (3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) / (5 / 2)) * K1 * (c ^ (-(2 : ℝ)) * c ^ (5 / 4 : ℝ)) := by
          rw [show (5 / 2 / 2 : ℝ) = 5 / 4 by norm_num]; ring
      _ = _ := by rw [hcc1]
  have hU3 : ∫ x, p3 x ≤ (2 * K3 0 * M3 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2)) * K1 * c ^ (-(3 / 4 : ℝ)) := by
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans (l3.trans ?_))
    rw [show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]
    calc 2 * K3 0 * (M3 * K1 * c⁻¹) * (3 / 2 * δ) ^ (-(1 / 2 : ℝ)) / (1 / 2)
        ≤ 2 * K3 0 * (M3 * K1 * c⁻¹) * ((3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 2 / 2 : ℝ)) / (1 / 2) := by
          gcongr
      _ = (2 * K3 0 * M3 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2)) * K1 * (c⁻¹ * c ^ (1 / 4 : ℝ)) := by
          rw [show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num]; ring
      _ = _ := by rw [hcc2]
  linarith

/-- Lower bound of the margin: `c₁' K₁ c^{-3/4} ≤ ∫ p₂ + ∫ p₃` for `δ ≤ a₁ c^{-1/2}` (positive mass of `p₃` on `[3δ, 4δ]`). -/
lemma margin_lower {χ : ℝ → ℝ} (hχ : IsCutoff χ) {c δ s L1 K1 a₁ : ℝ} {O : ℝ → ℝ} (hc : 0 < c) (ha₁ : 0 < a₁)
    (hK1 : 0 ≤ K1) (hδ : 0 < δ) (hδb : δ ≤ a₁ * c ^ (-(1 / 2 : ℝ))) (hs : |s| ≤ 3 / 2 * δ / 2) (hL1 : |L1| ≤ 3 / 2 * δ / 2)
    (hγ : ∀ x, 3 / 2 * δ ≤ x → 1 / 2 ≤ physGamma c s x) (hO : ∀ x, 3 / 2 * δ ≤ x → 0 ≤ O x)
    (i3 : Integrable (physP3 χ c δ s L1 K1 O)) :
    ((1 / 4) * uctAlphaFl * 5 ^ (-(3 / 2 : ℝ)) * a₁ ^ (-(1 / 2 : ℝ)) * K1) * c ^ (-(3 / 4 : ℝ)) ≤
      (∫ x, physP2 χ c δ s L1 K1 O x) + ∫ x, physP3 χ c δ s L1 K1 O x := by
  have hw2 : ∀ x, 3 / 2 * δ ≤ x → 0 ≤ K1 * c⁻¹ ^ 2 * x ^ (-2 : ℝ) :=
    fun x hx => mul_nonneg (mul_nonneg hK1 (by positivity)) (Real.rpow_nonneg (by linarith) _)
  have hw3 : ∀ x, 3 / 2 * δ ≤ x → 0 ≤ K1 * c⁻¹ := fun x _ => mul_nonneg hK1 (inv_nonneg.mpr hc.le)
  have hL2 : 0 ≤ ∫ x, physP2 χ c δ s L1 K1 O x :=
    integral_nonneg (margin_nonneg hχ (c := c) (O := O) (w := fun x => K1 * c⁻¹ ^ 2 * x ^ (-2 : ℝ)) hδ hs hL1 hγ hO hw2)
  have hL3 := margin_integral_lower hχ (c := c) (O := O) (w := fun _ => K1 * c⁻¹) (w₀ := K1 * c⁻¹) hδ hs hL1 hγ hO hw3
    (mul_nonneg hK1 (inv_nonneg.mpr hc.le)) (fun _ _ _ => le_rfl) i3
  have hδp := delta_pow_lower ha₁ hδ hc hδb
  have hcc2 : c⁻¹ * c ^ (1 / 4 : ℝ) = c ^ (-(3 / 4 : ℝ)) := by
    rw [show c⁻¹ = c ^ (-(1 : ℝ)) by rw [Real.rpow_neg hc.le, Real.rpow_one], ← Real.rpow_add hc]; norm_num
  have hfl := uctAlphaFl_pos
  have hq : 0 ≤ K1 * c⁻¹ * ((1 / 4) * uctAlphaFl) := by positivity
  have h3 : ((1 / 4) * uctAlphaFl * 5 ^ (-(3 / 2 : ℝ)) * a₁ ^ (-(1 / 2 : ℝ)) * K1) * c ^ (-(3 / 4 : ℝ)) ≤
      ∫ x, physP3 χ c δ s L1 K1 O x := by
    refine le_trans ?_ hL3
    calc ((1 / 4) * uctAlphaFl * 5 ^ (-(3 / 2 : ℝ)) * a₁ ^ (-(1 / 2 : ℝ)) * K1) * c ^ (-(3 / 4 : ℝ))
        = (K1 * c⁻¹ * ((1 / 4) * uctAlphaFl)) * (5 ^ (-(3 / 2 : ℝ)) * (a₁ ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ))) := by
          rw [← hcc2]; ring
      _ ≤ (K1 * c⁻¹ * ((1 / 4) * uctAlphaFl)) * (δ * (5 * δ) ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hδp hq
      _ = _ := by ring
  linarith

/-- The transition bump: `0 ≤ ∫ p₄ ≤ C_t c^{-3/4}`. -/
lemma transition_total {δ c a₁ M4 : ℝ} {K4k : ℕ → ℝ} {p4 : ℝ → ℝ} (hc : 0 < c) (ha₁ : 0 < a₁) (hδ : 0 < δ)
    (hδb : δ ≤ a₁ * c ^ (-(1 / 2 : ℝ))) (hM4 : 0 ≤ M4) (h4 : BSym δ M4 (-(1 / 2)) (3 / 2) K4k p4)
    (hp4 : ∀ x, 0 ≤ p4 x) (hp4s : ∀ x, 6 * δ ≤ x → p4 x = 0) :
    0 ≤ ∫ x, p4 x ∧ ∫ x, p4 x ≤ (K4k 0 * M4 * (6 * a₁) ^ (1 / 2 : ℝ) * (9 / 2 * a₁)) * c ^ (-(3 / 4 : ℝ)) := by
  have hK := h4.K_nonneg 0
  obtain ⟨hT0, hT1⟩ := transition_integral_le (p := p4) (K := K4k 0) (M := M4) hδ hM4 hK h4.smooth.continuous hp4
    h4.support hp4s (fun x hx => by
      have := h4.bound 0 x hx
      simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, neg_neg] at this
      exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hK hM4))))
  refine ⟨hT0, hT1.trans ?_⟩
  have := trans_const ha₁ hδ hc hδb
  calc K4k 0 * M4 * (6 * δ) ^ (1 / 2 : ℝ) * (9 / 2 * δ) = (K4k 0 * M4) * ((6 * δ) ^ (1 / 2 : ℝ) * (9 / 2 * δ)) := by ring
    _ ≤ (K4k 0 * M4) * ((6 * a₁) ^ (1 / 2 : ℝ) * (9 / 2 * a₁) * c ^ (-(3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left this (mul_nonneg hK hM4)
    _ = _ := by ring

/-- Real arithmetic of the assembly: `n (C + e + M + T)` with `n ∈ [1/2, 2]`, `|n - 1| ≤ C_n c⁻¹`, `|e| ≤ A X`,
`c₁' K₁ X ≤ M ≤ C_m K₁ X`, `0 ≤ T ≤ C_t X`, `c⁻¹ ≤ X`. -/
lemma mass_arith {n Cfl e M T X K1 Cn A Cm Ct c1 cinv : ℝ} (hn1 : 1 / 2 ≤ n) (hn2 : n ≤ 2) (hnC : |n - 1| ≤ Cn * cinv)
    (hX : 0 < X) (hcinv : cinv ≤ X) (hCn : 0 ≤ Cn) (he : |e| ≤ A * X) (_hA : 0 ≤ A) (hK1 : 0 ≤ K1) (hc1 : 0 < c1)
    (hMlo : c1 * K1 * X ≤ M) (hMhi : M ≤ Cm * K1 * X) (hT0 : 0 ≤ T) (hT1 : T ≤ Ct * X) :
    Cfl + (c1 / 2 * K1 - (2 * A + |Cfl| * Cn + 2 * Ct)) * X ≤ n * (Cfl + e + M + T) ∧
      n * (Cfl + e + M + T) ≤ Cfl + (2 * Cm * K1 + (2 * A + |Cfl| * Cn + 2 * Ct)) * X := by
  have hKX : 0 ≤ c1 * K1 * X := by positivity
  have hM0 : 0 ≤ M := hKX.trans hMlo
  have hCfl : |(n - 1) * Cfl| ≤ Cn * |Cfl| * X := by
    rw [abs_mul]
    calc |n - 1| * |Cfl| ≤ (Cn * cinv) * |Cfl| := by gcongr
      _ ≤ (Cn * X) * |Cfl| := by gcongr
      _ = _ := by ring
  have hne : |n * e| ≤ 2 * (A * X) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < n)]
    nlinarith [abs_nonneg e]
  have hnM1 : 1 / 2 * M ≤ n * M := mul_le_mul_of_nonneg_right hn1 hM0
  have hnM2 : n * M ≤ 2 * M := mul_le_mul_of_nonneg_right hn2 hM0
  have hnT1 : 0 ≤ n * T := mul_nonneg (by linarith) hT0
  have hnT2 : n * T ≤ 2 * T := mul_le_mul_of_nonneg_right hn2 hT0
  have e1 : n * (Cfl + e + M + T) = Cfl + (n - 1) * Cfl + n * e + n * M + n * T := by ring
  rw [e1]
  have a1 := abs_le.mp hCfl
  have a2 := abs_le.mp hne
  constructor
  · nlinarith
  · nlinarith

/-- The fixed-`c` assembly of `ceNeghMass`: `B = n (p₁ + p₂ + p₃ + p₄)` with the vacuum, margin and transition estimates. -/
lemma mass_fixed {χ : ℝ → ℝ} (hχ : IsCutoff χ) {c δ s L1 K1 n Cfl A Cn a₀ a₁ M2 M3 M4 : ℝ} {O B p4 : ℝ → ℝ}
    {K2 K3 K4k : ℕ → ℝ} (hc0 : 0 < c) (hc1 : 1 ≤ c) (hK1 : 0 ≤ K1) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hδ : 0 < δ)
    (hδ32 : 3 / 2 * δ ≤ 1) (hδa : a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ) (hδb : δ ≤ a₁ * c ^ (-(1 / 2 : ℝ)))
    (hs : |s| ≤ 3 / 2 * δ / 2) (hL1 : |L1| ≤ 3 / 2 * δ / 2) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3) (hM4 : 0 ≤ M4)
    (hγ : ∀ x, 3 / 2 * δ ≤ x → 1 / 2 ≤ physGamma c s x) (hO : ∀ x, 3 / 2 * δ ≤ x → 0 ≤ O x)
    (hBeq : B = fun x => n * (physP1 χ c δ s L1 O x + physP2 χ c δ s L1 K1 O x + physP3 χ c δ s L1 K1 O x + p4 x))
    (hBint : Integrable B) (hn1 : 1 / 2 ≤ n) (hn2 : n ≤ 2) (hnC : |n - 1| ≤ Cn * c⁻¹)
    (h2 : BSym δ (M2 * K1 * c ^ (-2 : ℝ)) (7 / 2) (7 / 2) K2 (physP2 χ c δ s L1 K1 O))
    (h3 : BSym δ (M3 * K1 * c⁻¹) (3 / 2) (3 / 2) K3 (physP3 χ c δ s L1 K1 O))
    (h4 : BSym δ M4 (-(1 / 2)) (3 / 2) K4k p4) (hp4 : ∀ x, 0 ≤ p4 x) (hp4s : ∀ x, 6 * δ ≤ x → p4 x = 0)
    (hvac : |(∫ x, χ (x / (3 * δ)) * physGamma c s x * (O x - physF s L1 x)) - Cfl| ≤ A * c ^ (-(3 / 4 : ℝ))) :
    Cfl + ((1 / 4 * uctAlphaFl * 5 ^ (-(3 / 2 : ℝ)) * a₁ ^ (-(1 / 2 : ℝ))) / 2 * K1 -
        (2 * A + |Cfl| * Cn + 2 * (K4k 0 * M4 * (6 * a₁) ^ (1 / 2 : ℝ) * (9 / 2 * a₁)))) * c ^ (-(3 / 4 : ℝ)) ≤
      ∫ x, B x ∧
    ∫ x, B x ≤ Cfl + (2 * ((2 * K2 0 * M2 * (3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) / (5 / 2)) +
          (2 * K3 0 * M3 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2))) * K1 +
        (2 * A + |Cfl| * Cn + 2 * (K4k 0 * M4 * (6 * a₁) ^ (1 / 2 : ℝ) * (9 / 2 * a₁)))) * c ^ (-(3 / 4 : ℝ)) := by
  have hXp : 0 < c ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hinvX : c⁻¹ ≤ c ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  obtain ⟨i2, i3, hmu⟩ := margin_upper hc0 ha₀ hK1 hδ hδ32 hδa hM2 hM3 h2 h3
  have hml := margin_lower hχ hc0 ha₁ hK1 hδ hδb hs hL1 hγ hO i3
  obtain ⟨hT0, hT1⟩ := transition_total hc0 ha₁ hδ hδb hM4 h4 hp4 hp4s
  have i4 : Integrable p4 := by
    have := (h4.profile hM4).integrable_iteratedDeriv hδ32 (by norm_num : (1 : ℝ) < 3 / 2) 0
    simpa using this
  have hn0 : n ≠ 0 := by linarith
  have i1 : Integrable (physP1 χ c δ s L1 O) := by
    have e : physP1 χ c δ s L1 O = fun x =>
        (n⁻¹ * B x) - physP2 χ c δ s L1 K1 O x - physP3 χ c δ s L1 K1 O x - p4 x := by
      funext x
      have h' : B x = n * (physP1 χ c δ s L1 O x + physP2 χ c δ s L1 K1 O x + physP3 χ c δ s L1 K1 O x + p4 x) :=
        congrFun hBeq x
      rw [h']; field_simp; ring
    rw [e]
    exact (((hBint.const_mul n⁻¹).sub i2).sub i3).sub i4
  have hBi : ∫ x, B x = n * ((∫ x, physP1 χ c δ s L1 O x) + ((∫ x, physP2 χ c δ s L1 K1 O x) +
      ∫ x, physP3 χ c δ s L1 K1 O x) + ∫ x, p4 x) := by
    rw [hBeq, integral_const_mul]
    congr 1
    have e1 : ∫ x, (physP2 χ c δ s L1 K1 O x + physP3 χ c δ s L1 K1 O x) =
        (∫ x, physP2 χ c δ s L1 K1 O x) + ∫ x, physP3 χ c δ s L1 K1 O x := integral_add i2 i3
    have e2 : ∫ x, (physP1 χ c δ s L1 O x + (physP2 χ c δ s L1 K1 O x + physP3 χ c δ s L1 K1 O x)) =
        (∫ x, physP1 χ c δ s L1 O x) + ∫ x, (physP2 χ c δ s L1 K1 O x + physP3 χ c δ s L1 K1 O x) :=
      integral_add i1 (i2.add i3)
    have e3 : ∫ x, (physP1 χ c δ s L1 O x + (physP2 χ c δ s L1 K1 O x + physP3 χ c δ s L1 K1 O x) + p4 x) =
        (∫ x, (physP1 χ c δ s L1 O x + (physP2 χ c δ s L1 K1 O x + physP3 χ c δ s L1 K1 O x))) + ∫ x, p4 x :=
      integral_add (i1.add (i2.add i3)) i4
    have e4 : ∀ x, physP1 χ c δ s L1 O x + physP2 χ c δ s L1 K1 O x + physP3 χ c δ s L1 K1 O x + p4 x =
        physP1 χ c δ s L1 O x + (physP2 χ c δ s L1 K1 O x + physP3 χ c δ s L1 K1 O x) + p4 x := fun x => by ring
    simp_rw [e4]
    rw [e3, e2, e1]
  have hvac' : |(∫ x, physP1 χ c δ s L1 O x) - Cfl| ≤ A * c ^ (-(3 / 4 : ℝ)) := by
    have : (∫ x, physP1 χ c δ s L1 O x) = ∫ x, χ (x / (3 * δ)) * physGamma c s x * (O x - physF s L1 x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => physP1_eq hχ hδ hs hL1 x)
    rw [this]; exact hvac
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hvac) hXp
  have hCn : 0 ≤ Cn := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hnC) (inv_pos.mpr hc0)
  have hc1' : 0 < 1 / 4 * uctAlphaFl * 5 ^ (-(3 / 2 : ℝ)) * a₁ ^ (-(1 / 2 : ℝ)) := by
    have := uctAlphaFl_pos; positivity
  rw [hBi]
  have := mass_arith (n := n) (Cfl := Cfl) (e := (∫ x, physP1 χ c δ s L1 O x) - Cfl)
    (M := (∫ x, physP2 χ c δ s L1 K1 O x) + ∫ x, physP3 χ c δ s L1 K1 O x) (T := ∫ x, p4 x) (X := c ^ (-(3 / 4 : ℝ)))
    (K1 := K1) (Cn := Cn) (A := A) (Cm := (2 * K2 0 * M2 * (3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) / (5 / 2)) +
          (2 * K3 0 * M3 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2)))
    (Ct := K4k 0 * M4 * (6 * a₁) ^ (1 / 2 : ℝ) * (9 / 2 * a₁)) (c1 := 1 / 4 * uctAlphaFl * 5 ^ (-(3 / 2 : ℝ)) * a₁ ^ (-(1 / 2 : ℝ)))
    (cinv := c⁻¹) hn1 hn2 hnC hXp hinvX hCn hvac' hA0 hK1 hc1' hml hmu hT0 hT1
  have e : Cfl + ((∫ x, physP1 χ c δ s L1 O x) - Cfl) + ((∫ x, physP2 χ c δ s L1 K1 O x) + ∫ x, physP3 χ c δ s L1 K1 O x) +
      ∫ x, p4 x = (∫ x, physP1 χ c δ s L1 O x) + ((∫ x, physP2 χ c δ s L1 K1 O x) + ∫ x, physP3 χ c δ s L1 K1 O x) +
      ∫ x, p4 x := by ring
  rw [e] at this
  exact this

/-- **Two-sided mass of `B_{-h}` for the Cohn--Elkies kernel** (`fct:physical-budget` for `H_CE`; proved): there are `c₁ > 0`, `C₁`, `C₀`
(depending on `K₄`, `h`, `χ`, not on `K₁`) such that for every `K₁ ≥ 0` and large `c`,
`C_fl + (c₁ K₁ - C₀) c^{-3/4} ≤ ∫ B_{-h} ≤ C_fl + (C₁ K₁ + C₀) c^{-3/4}`, `C_fl = -(π/2) α_osc`. -/
theorem ceNeghMass {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ c1 C1 C0 : ℝ, 0 < c1 ∧ ∀ K1 : ℝ, 0 ≤ K1 → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      stripCfl .ce + (c1 * K1 - C0) * c ^ (-(3 / 4 : ℝ)) ≤ ∫ x, cePhysBump χ h c K1 x ∧
      ∫ x, cePhysBump χ h c K1 x ≤ stripCfl .ce + (C1 * K1 + C0) * c ^ (-(3 / 4 : ℝ)) := by
  have hwz := fctWarpZeroK_of_solve .ce h
  have hD := fctDescent_uncondK .ce hK4 h
  have hnf := fctNinvK_half_two .ce hD
  obtain ⟨Cn, cn, hn1⟩ := fctNinvK_sub_one .ce hD
  obtain ⟨Cw, cw, hw⟩ := hwz
  have hT1 : ∃ C c₀ : ℝ, ∀ ε c : ℝ, (kindEps .ce ε) → c₀ ≤ c → |fctWarpT1K .ce h ε c - ctDelta5 ε c| ≤ C * c⁻¹ :=
    ⟨Cw, cw, fun ε c hε hc => (hw ε c hε hc).1⟩
  have hα : ∃ Kα c₀ : ℝ, ∀ ε c : ℝ, (kindEps .ce ε) → c₀ ≤ c → |fctWarpAlphaK .ce h ε c| ≤ Kα * c ^ (-(2 / 3 : ℝ)) :=
    ⟨Cw, cw, fun ε c hε hc => (hw ε c hε hc).2⟩
  obtain ⟨A, cA, hV⟩ := physDatum_hvac_two hχ .ce hK4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) hT1 hα
  obtain ⟨cP, hP⟩ := physOscDatum_nonneg .ce hK4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) hα
  obtain ⟨c_d, a₀, a₁, M1, M2_0, M3_0, M4, M_B0, M_BK, K1_k, K2_k, K3_k, K4_k, K_B, hcd2, ha₀, ha₁, hM1, hM2, hM3, hM4,
    hMB0, hMBK, hKk, hdec⟩ := physBump_decompK .ce hχ hK4 (fctNinvK .ce h) ⟨Cw, cw, hw⟩ hnf
  obtain ⟨cg, hcg1, hg⟩ := physGamma_ge_half ha₀
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  set Cm : ℝ := (2 * K2_k 0 * M2_0 * (3 * a₀ / 2) ^ (-(5 / 2 : ℝ)) / (5 / 2)) +
    (2 * K3_k 0 * M3_0 * (3 * a₀ / 2) ^ (-(1 / 2 : ℝ)) / (1 / 2)) with hCm
  set c1' : ℝ := (1 / 4) * uctAlphaFl * 5 ^ (-(3 / 2 : ℝ)) * a₁ ^ (-(1 / 2 : ℝ)) with hc1'
  set Ct : ℝ := K4_k 0 * M4 * (6 * a₁) ^ (1 / 2 : ℝ) * (9 / 2 * a₁) with hCt
  have hc1'0 : 0 < c1' := by rw [hc1']; have := uctAlphaFl_pos; positivity
  refine ⟨c1' / 2, 2 * Cm, 2 * A + |stripCfl .ce| * Cn + 2 * Ct, by positivity, fun K1 hK1 => ?_⟩
  refine ⟨max (max (max c_d cn) (max cA cP)) cg, fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcd, hcn⟩, hcA, hcP⟩, hcg⟩ := hc
  have hc0 : 0 < c := by linarith
  obtain ⟨hc1, hnC⟩ := hn1 (-1) c hε hcn
  obtain ⟨hsc, hB, -, h2, h3, h4, hp4, hp4s, hprof⟩ := hdec K1 (-1) c hK1 hε hcd
  obtain ⟨hδa, hδb, -, hδ, -, hδ32, -, hnlo, hnhi, hs, hL1⟩ := hsc
  have hXp : 0 < c ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hinvX : c⁻¹ ≤ c ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hγ : ∀ x, 3 / 2 * physDelta c ≤ x → 1 / 2 ≤ physGamma c (physShift (-1) c) x :=
    fun x hx => hg c _ _ x hcg hδa hs hx
  have hO : ∀ x, 3 / 2 * physDelta c ≤ x →
      0 ≤ physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x := fun x hx =>
    hP (-1) c x hε hcP (by linarith [(abs_le.mp hs).2]) (by linarith [(abs_le.mp hL1).2])
  have hBeq' : cePhysBump χ h c K1 = fun x => fctNinvK .ce h (-1) c *
      (physP1 χ c (physDelta c) (physShift (-1) c) (physL1 (fctWarpT1K .ce h) (-1) c)
          (physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c) x +
        physP2 χ c (physDelta c) (physShift (-1) c) (physL1 (fctWarpT1K .ce h) (-1) c) K1
          (physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c) x +
        physP3 χ c (physDelta c) (physShift (-1) c) (physL1 (fctWarpT1K .ce h) (-1) c) K1
          (physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c) x +
        2 * K4 * (χ (x / (3 * physDelta c)) * ((1 - χ (x / (6 * physDelta c))) * (tau0 x ^ 4 * uctIfl x)))) := hB
  have hBint : Integrable (cePhysBump χ h c K1) := by
    have := hprof.integrable_iteratedDeriv hδ32 (by norm_num : (1 : ℝ) < 3 / 2) 0
    unfold cePhysBump
    simpa using this
  exact mass_fixed hχ hc0 hc1 hK1 ha₀ ha₁ hδ hδ32 hδa hδb hs hL1 hM2 hM3 hM4 hγ hO hBeq' hBint hnlo hnhi hnC h2 h3 h4 hp4 hp4s
    (hV (-1) c hε hcA)

/-- info: 'FormalResearch.SignUncertainty.ceNeghMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceNeghMass

end FormalResearch.SignUncertainty
