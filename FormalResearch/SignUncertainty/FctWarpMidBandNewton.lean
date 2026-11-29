/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidConcrete
public import FormalResearch.SignUncertainty.FctWarpMidBandAlg
public import FormalResearch.SignUncertainty.FctWarpMidDJ
public import FormalResearch.SignUncertainty.FctWarpMidWJCut

/-!
# Middle band: the Newton remainder of the cut-off amplitude, whole band (`fct:warp-mid`, `fct:newton-rem`)

Leaf module for `fct:warp-asymp` (2).

* `modelAt u₀ m`: the quadratic model `1 + (Re m - 1)/u₀² u² + i (Im m/u₀) u` through `0 ↦ 1`, `u₀ ↦ m`;
* `cut_model_eq`: `χ (F + q u² + 1 - modelAt u₀ (F(u₀) + q u₀² + 1)) = modelRem u₀ (χ F) (χ u²) (χ u)` after the cut-off;
* `mid_cut_newton_Q`: `mid_cut_newton` with one extra weighted-jet piece `A_Q` (the two-scale part `δJ · W`);
* `mid_newton_band`: the Newton remainder `‖𝒮_{-v}[χ(e^{-s₀}μ - modelAt)]‖ ≤ C_n (C_u c^{-17/12} u₀⁴ + C c^{-4/3} u₀² +
  C c^{-5/3} u₀⁴)` for the concrete amplitude `μ = winMuMix` on the whole middle band `0 ≤ ℓ ≤ 13/5`, `ℓ ≲ c^{-1/6} u₀²`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctSymA FormalResearch.Special
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
  FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctPhiKill

namespace FormalResearch.SignUncertainty
namespace MidPieces

/-- The quadratic model through `0 ↦ 1` and `u₀ ↦ m`. -/
noncomputable def modelAt (u0 : ℝ) (m : ℂ) : ℝ → ℂ := fun u =>
  1 + (((m.re - 1) / u0 ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ 2 + Complex.I * ((m.im / u0 : ℝ) : ℂ) * (u : ℂ)

lemma cut_model_eq {c u0 : ℝ} {V : ℝ → ℝ} (hu0p : 0 < u0) (hu0 : u0 ≤ fctUc c)
    (hχu0 : fctInnerChi outerChiIn c V u0 = 1) (F : ℝ → ℂ) (q : ℝ) :
    extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
      ((F u + (q : ℂ) * (u : ℂ) ^ 2 + 1) - modelAt u0 (F u0 + (q : ℂ) * (u0 : ℂ) ^ 2 + 1) u)) =
    MidWJ.modelRem u0 (cutF c V F) (cutF c V (fun u => (u : ℂ) ^ 2)) (cutF c V (fun u => (u : ℂ))) := by
  funext u
  unfold MidWJ.modelRem
  by_cases hu : u ≤ fctUc c
  · have e1 : cutF c V F u0 = F u0 := by simp [cutF, extUc, hu0, hχu0]
    have e2 : cutF c V F u = ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * F u := by simp [cutF, extUc, hu]
    have e3 : cutF c V (fun u => (u : ℂ) ^ 2) u = ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * (u : ℂ) ^ 2 := by
      simp [cutF, extUc, hu]
    have e4 : cutF c V (fun u => (u : ℂ)) u = ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * (u : ℂ) := by
      simp [cutF, extUc, hu]
    rw [e1, e2, e3, e4]
    simp only [extUc, hu, ↓reduceIte, modelAt]
    have hre : (F u0 + (q : ℂ) * (u0 : ℂ) ^ 2 + 1).re - 1 = (F u0).re + q * u0 ^ 2 := by
      simp [Complex.add_re, pow_two]
    have him : (F u0 + (q : ℂ) * (u0 : ℂ) ^ 2 + 1).im = (F u0).im := by
      simp [Complex.add_im, pow_two]
    rw [hre, him]
    have : (((F u0).re + q * u0 ^ 2) / u0 ^ 2 : ℝ) = (F u0).re / u0 ^ 2 + q := by
      field_simp
    rw [this]; push_cast; ring
  · have e1 : cutF c V F u = 0 := by simp [cutF, extUc, hu]
    have e3 : cutF c V (fun u => (u : ℂ) ^ 2) u = 0 := by simp [cutF, extUc, hu]
    have e4 : cutF c V (fun u => (u : ℂ)) u = 0 := by simp [cutF, extUc, hu]
    rw [e1, e3, e4]
    simp [extUc, hu]

theorem mid_cut_newton_Q (Cχ : ℝ) (hCχ : 0 ≤ Cχ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c v : ℝ} {V : ℝ → ℝ} {f : Fin 7 → ℝ → ℂ} {B : Fin 7 → ℝ} {AQ : ℝ → ℂ} {EQ : ℝ},
      1 ≤ c → 100 ≤ v → 2.1 * Real.sqrt v ≤ 2.95 * c ^ ((1 : ℝ) / 12) →
      2 * Real.sqrt v ≤ fctUstar c →
      FctSymClsOn (Icc 0 (fctUc c)) 4 0 Cχ (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ)) →
      (∀ u ∈ Icc (2.95 * c ^ ((1 : ℝ) / 12)) (fctUc c), fctInnerChi outerChiIn c V u = 0) →
      (∀ u ∈ Icc 0 (fctUstar c), fctInnerChi outerChiIn c V u = 1) →
      (∀ i, f i 0 = 0 ∧ FctSymClsOn (Icc 0 (fctUc c)) 4 (pcsP i) (B i) (f i)) →
      0 ≤ EQ → MidWJ.WJ (2 * Real.sqrt v) EQ 7 AQ → AQ (2 * Real.sqrt v) = 0 →
      (∀ u, 2.95 * c ^ ((1 : ℝ) / 12) ≤ u → AQ u = 0) →
      (∃ L, FctSLimit (-v) (fun u => cutRem c v V f u + AQ u) L) ∧
      ‖fctS (-v) (fun u => cutRem c v V f u + AQ u)‖ ≤
        C * ((∑ i, B i * (2 * Real.sqrt v) ^ (pcsP i - 8)) + EQ) *
        ((2 * Real.sqrt v) ^ (4 : ℝ) + (2.95 * c ^ ((1 : ℝ) / 12) + 1) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨CN, hCN0, hCN⟩ := MidWJ.midWJ_newton 7 (by norm_num) (by norm_num)
  set Ccut : ℝ := 2 ^ 4 * Cχ with hCcut
  have hCcut0 : 0 ≤ Ccut := by positivity
  set Kp : ℝ := 1 + 2 * (Ccut * 2) + Ccut * 1 with hKp
  have hKp0 : 0 ≤ Kp := by positivity
  refine ⟨CN * max (2 ^ 7 * Ccut * Kp) 1,
    mul_nonneg hCN0 (le_trans zero_le_one (le_max_right _ _)), ?_⟩
  intro c v V f B AQ EQ hc hv hU hu0s hχs hχz hχ1 hf hEQ hAQ hAQ0 hAQU
  have hc0 : 0 < c := by linarith
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  have hDu := uniqueDiffOn_Icc hUc0
  have hsv : 10 ≤ Real.sqrt v := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hv
  set u0 : ℝ := 2 * Real.sqrt v with hu0def
  have hu01 : 1 ≤ u0 := by rw [hu0def]; linarith
  have hu0pos : 0 < u0 := by linarith
  have hx0 : 0 ≤ c ^ ((1 : ℝ) / 12) := by positivity
  have hUstar_le : fctUstar c ≤ fctUc c := by
    unfold fctUstar fctUc; nlinarith only [hx0]
  have hu0Uc : u0 ≤ fctUc c := hu0s.trans hUstar_le
  have hχu0 : fctInnerChi outerChiIn c V u0 = 1 := hχ1 u0 ⟨hu0pos.le, hu0s⟩
  -- the cut-off classes
  have hB : ∀ i, 0 ≤ B i := fun i =>
    sym_nonneg_B (hf i).2 ⟨le_rfl, hUc0.le⟩ Icc_subset_Ici_self
  have hcls : ∀ i, FctSymCls 4 (pcsP i) (Ccut * B i) (cutF c V (f i)) := fun i => by
    have := extUc_chi_symCls (n := 4) hc (hB i) hCχ hχs hχz (hf i).2
    simpa [cutF, hCcut, mul_assoc] using this
  have hu2 : FctSymClsOn (Icc 0 (fctUc c)) 4 2 2 (fun u => (u : ℂ) ^ 2) := by
    have := (powSymN 4 2).mono_set (Icc_subset_Ici_self : Icc (0 : ℝ) (fctUc c) ⊆ Ici 0) hDu
      (uniqueDiffOn_Ici 0)
    have e : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    simpa [e] using this
  have hu1 : FctSymClsOn (Icc 0 (fctUc c)) 4 1 1 (fun u => (u : ℂ)) := by
    have := (powSymN 4 1).mono_set (Icc_subset_Ici_self : Icc (0 : ℝ) (fctUc c) ⊆ Ici 0) hDu
      (uniqueDiffOn_Ici 0)
    simpa using this
  have hG2 : FctSymCls 4 2 (Ccut * 2) (cutF c V (fun u => (u : ℂ) ^ 2)) := by
    have := extUc_chi_symCls (n := 4) hc (by norm_num) hCχ hχs hχz hu2
    simpa [cutF, hCcut, mul_assoc] using this
  have hG1 : FctSymCls 4 1 (Ccut * 1) (cutF c V (fun u => (u : ℂ))) := by
    have := extUc_chi_symCls (n := 4) hc (by norm_num) hCχ hχs hχz hu1
    simpa [cutF, hCcut, mul_assoc] using this
  have hG20 : cutF c V (fun u => (u : ℂ) ^ 2) 0 = 0 := by
    simp [cutF, extUc, hUc0.le]
  have hG10 : cutF c V (fun u => (u : ℂ)) 0 = 0 := by
    simp [cutF, extUc, hUc0.le]
  have hF0 : ∀ i, cutF c V (f i) 0 = 0 := fun i => by
    simp [cutF, extUc, hUc0.le, (hf i).1]
  have hG2u : cutF c V (fun u => (u : ℂ) ^ 2) u0 = ((u0 ^ 2 : ℝ) : ℂ) := by
    simp [cutF, extUc, hu0Uc, hχu0]
  have hG1u : cutF c V (fun u => (u : ℂ)) u0 = (u0 : ℂ) := by
    simp [cutF, extUc, hu0Uc, hχu0]
  -- pieces
  have hpiece : ∀ i, MidWJ.WJ u0 (2 ^ (pcsP i - 1) * (Ccut * B i) * Kp) (pcsP i - 1)
      (MidWJ.modelRem u0 (cutF c V (f i)) (cutF c V (fun u => (u : ℂ) ^ 2))
        (cutF c V (fun u => (u : ℂ)))) := fun i => by
    have := MidWJ.piece_model (u0 := u0) (hcls i) (pcsP_ge i) (by simp [hF0 i]) hG2 hG20 hG1 hG10 hu01
    simpa [hKp, mul_assoc] using this
  have hmono : ∀ i, MidWJ.WJ u0 (2 ^ (pcsP i - 1) * (Ccut * B i) * Kp * u0 ^ ((pcsP i - 1) - 7)) 7
      (MidWJ.modelRem u0 (cutF c V (f i)) (cutF c V (fun u => (u : ℂ) ^ 2))
        (cutF c V (fun u => (u : ℂ)))) := fun i =>
    (hpiece i).mono_q hu0pos (by linarith [pcsP_le i])
  -- sum of the seven pieces
  have hsum : MidWJ.WJ u0 (∑ i, 2 ^ (pcsP i - 1) * (Ccut * B i) * Kp * u0 ^ ((pcsP i - 1) - 7)) 7
      (cutRem c v V f) := by
    have h0 := hmono 0
    have h1 := hmono 1
    have h2 := hmono 2
    have h3 := hmono 3
    have h4 := hmono 4
    have h5 := hmono 5
    have h6 := hmono 6
    have hall := ((((((h0.add h1).add h2).add h3).add h4).add h5).add h6)
    have hfun : cutRem c v V f = fun u => ∑ i, MidWJ.modelRem u0 (cutF c V (f i))
        (cutF c V (fun u => (u : ℂ) ^ 2)) (cutF c V (fun u => (u : ℂ))) u := by
      funext u
      exact modelRem_sum7 u0 (fun i => cutF c V (f i)) _ _ u
    rw [hfun]
    simp only [Fin.sum_univ_seven]
    exact hall
  have hEnn : 0 ≤ ∑ i, 2 ^ (pcsP i - 1) * (Ccut * B i) * Kp * u0 ^ ((pcsP i - 1) - 7) :=
    Finset.sum_nonneg fun i _ => by
      have := hB i
      positivity
  have hA0 : cutRem c v V f u0 = 0 := by
    unfold cutRem
    exact MidWJ.modelRem_u0 hu0pos hG2u hG1u
  have hAU : ∀ u : ℝ, 2.95 * c ^ ((1 : ℝ) / 12) ≤ u → cutRem c v V f u = 0 := by
    intro u hu
    have hz : ∀ g : ℝ → ℂ, (∀ x, x ∈ Icc (2.95 * c ^ ((1 : ℝ) / 12)) (fctUc c) →
        ((fctInnerChi outerChiIn c V x : ℝ) : ℂ) * g x = 0) → cutF c V g u = 0 := by
      intro g hg
      unfold cutF extUc
      by_cases hle : u ≤ fctUc c
      · simp only [hle, ↓reduceIte]; exact hg u ⟨hu, hle⟩
      · simp [hle]
    have hχ0 : ∀ g : ℝ → ℂ, cutF c V g u = 0 := fun g => hz g (fun x hx => by
      rw [hχz x hx]; simp)
    unfold cutRem MidWJ.modelRem
    simp [hχ0]
  have hsumT := hsum.add hAQ
  have hA0T : (fun u => cutRem c v V f u + AQ u) u0 = 0 := by
    simp only [hA0, hAQ0, add_zero]
  have hAUT : ∀ u : ℝ, 2.95 * c ^ ((1 : ℝ) / 12) ≤ u → (fun u => cutRem c v V f u + AQ u) u = 0 := by
    intro u hu; simp only [hAU u hu, hAQU u hu, add_zero]
  obtain ⟨hlim, hbd⟩ := hCN (v := v) (E := (∑ i, 2 ^ (pcsP i - 1) * (Ccut * B i) * Kp *
      u0 ^ ((pcsP i - 1) - 7)) + EQ) (U := 2.95 * c ^ ((1 : ℝ) / 12))
    (A := fun u => cutRem c v V f u + AQ u)
    hv (by linarith only [hEnn, hEQ]) hU hsumT hA0T hAUT
  refine ⟨hlim, hbd.trans ?_⟩
  have hE_le : (∑ i, 2 ^ (pcsP i - 1) * (Ccut * B i) * Kp * u0 ^ ((pcsP i - 1) - 7)) ≤
      2 ^ 7 * Ccut * Kp * ∑ i, B i * u0 ^ (pcsP i - 8) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 : (2 : ℝ) ^ (pcsP i - 1) ≤ 2 ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [pcsP_le i])
    have h27 : (2 : ℝ) ^ (7 : ℝ) = 2 ^ 7 := by norm_num
    rw [h27] at h2
    have e : (pcsP i - 1) - 7 = pcsP i - 8 := by ring
    rw [e]
    have hb := hB i
    have hp : 0 ≤ u0 ^ (pcsP i - 8) := (Real.rpow_pos_of_pos hu0pos _).le
    calc 2 ^ (pcsP i - 1) * (Ccut * B i) * Kp * u0 ^ (pcsP i - 8)
        = (2 ^ (pcsP i - 1)) * (Ccut * Kp * (B i * u0 ^ (pcsP i - 8))) := by ring
      _ ≤ (2 ^ 7) * (Ccut * Kp * (B i * u0 ^ (pcsP i - 8))) := by gcongr
      _ = _ := by ring
  have hu4 : 0 ≤ u0 ^ (7 - 3 : ℝ) + (2.95 * c ^ ((1 : ℝ) / 12) + 1) ^ (7 - 15 / 2 : ℝ) := by positivity
  have e43 : (7 : ℝ) - 3 = 4 := by norm_num
  have e12 : (7 : ℝ) - 15 / 2 = -(1 / 2) := by norm_num
  rw [e43, e12] at hbd ⊢
  have hSig0 : 0 ≤ ∑ i, B i * u0 ^ (pcsP i - 8) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hB i) (Real.rpow_pos_of_pos hu0pos _).le
  have hE2 : (∑ i, 2 ^ (pcsP i - 1) * (Ccut * B i) * Kp * u0 ^ ((pcsP i - 1) - 7)) + EQ ≤
      max (2 ^ 7 * Ccut * Kp) 1 * ((∑ i, B i * u0 ^ (pcsP i - 8)) + EQ) := by
    have m1 : 2 ^ 7 * Ccut * Kp ≤ max (2 ^ 7 * Ccut * Kp) 1 := le_max_left _ _
    have m2 : (1 : ℝ) ≤ max (2 ^ 7 * Ccut * Kp) 1 := le_max_right _ _
    nlinarith only [hE_le, m1, m2, hSig0, hEQ]
  calc CN * ((∑ i, 2 ^ (pcsP i - 1) * (Ccut * B i) * Kp * u0 ^ ((pcsP i - 1) - 7)) + EQ) *
        (u0 ^ (4 : ℝ) + (2.95 * c ^ ((1 : ℝ) / 12) + 1) ^ (-(1 / 2 : ℝ)))
      ≤ CN * (max (2 ^ 7 * Ccut * Kp) 1 * ((∑ i, B i * u0 ^ (pcsP i - 8)) + EQ)) *
        (u0 ^ (4 : ℝ) + (2.95 * c ^ ((1 : ℝ) / 12) + 1) ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = _ := by ring

/-- info: 'FormalResearch.SignUncertainty.MidPieces.mid_cut_newton_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_cut_newton_Q

end MidPieces
end FormalResearch.SignUncertainty
