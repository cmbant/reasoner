/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidConcrete
public import FormalResearch.SignUncertainty.FctWarpMidBandAlg
public import FormalResearch.SignUncertainty.FctWarpMidDJ
public import FormalResearch.SignUncertainty.FctWarpMidWJCut
public import FormalResearch.SignUncertainty.FctWarpMidBandPieces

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

/-- The two-scale jet bound of `δJ` in the weighted-jet form `E u^{1-r} max(u, u₀)^7`. -/
lemma dJ_wj_bound {c u u0 ell CD : ℝ} {r : ℕ} (hc : 1 ≤ c) (hCD : 0 ≤ CD) (hu : 0 < u)
    (hu01 : 1 ≤ u0) (hell0 : 0 ≤ ell) (hell : 2 * ell ≤ 4 * (c ^ (-(1 / 6 : ℝ)) * u0 ^ 2)) :
    CD * c ^ (-(3 / 4 : ℝ)) * c ^ (-(1 / 6 : ℝ)) *
        max (max (8 * c ^ (-(1 / 6 : ℝ))) (2 * ell)) (c ^ (-(1 / 6 : ℝ)) * u ^ 2) ^ 3 *
        u ^ ((2 : ℝ) - r) ≤
      (512 * CD * c ^ (-(17 / 12 : ℝ))) * u ^ ((1 : ℝ) - r) * max u u0 ^ (7 : ℝ) := by
  have hc0 : 0 < c := by linarith
  set a : ℝ := c ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hc0 _
  set m : ℝ := max u u0 with hm
  have hmu : u ≤ m := le_max_left _ _
  have hmu0 : u0 ≤ m := le_max_right _ _
  have hm1 : 1 ≤ m := le_trans hu01 hmu0
  have hm0 : 0 < m := by linarith
  have hm2 : (1 : ℝ) ≤ m ^ 2 := by nlinarith
  have hM : max (max (8 * a) (2 * ell)) (a * u ^ 2) ≤ 8 * a * m ^ 2 := by
    refine max_le (max_le ?_ ?_) ?_
    · nlinarith [mul_pos ha0 ha0]
    · have : u0 ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by linarith) hmu0 2
      nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr this)]
    · have : u ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hu.le hmu 2
      nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr this)]
  have hM0 : 0 ≤ max (max (8 * a) (2 * ell)) (a * u ^ 2) :=
    le_trans (by positivity) (le_max_right _ _)
  have hM3 := pow_le_pow_left₀ hM0 hM 3
  have hur : u ^ ((2 : ℝ) - r) = u ^ ((1 : ℝ) - r) * u := by
    rw [show (2 : ℝ) - r = ((1 : ℝ) - r) + 1 by ring, Real.rpow_add hu, Real.rpow_one]
  have hur1 : 0 < u ^ ((1 : ℝ) - r) := Real.rpow_pos_of_pos hu _
  have hm7 : m ^ (7 : ℝ) = m ^ 6 * m := by
    rw [show (7 : ℝ) = ((6 : ℕ) : ℝ) + 1 by norm_num, Real.rpow_add hm0, Real.rpow_natCast, Real.rpow_one]
  have hcc : c ^ (-(3 / 4 : ℝ)) * a ^ 4 = c ^ (-(17 / 12 : ℝ)) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; congr 1; norm_num
  have hpre : 0 ≤ CD * c ^ (-(3 / 4 : ℝ)) * a := by positivity
  calc CD * c ^ (-(3 / 4 : ℝ)) * a * max (max (8 * a) (2 * ell)) (a * u ^ 2) ^ 3 * u ^ ((2 : ℝ) - r)
      ≤ CD * c ^ (-(3 / 4 : ℝ)) * a * (8 * a * m ^ 2) ^ 3 * (u ^ ((1 : ℝ) - r) * m) := by
        rw [hur]
        gcongr
    _ = (512 * CD * (c ^ (-(3 / 4 : ℝ)) * a ^ 4)) * u ^ ((1 : ℝ) - r) * (m ^ 6 * m) := by ring
    _ = _ := by rw [hcc, hm7]

/-- Kind-indexed **Newton remainder of the cut-off amplitude on the whole middle band**
(`fct:warp-mid`, `fct:newton-rem`). -/
theorem mid_newton_bandK (kind : StripKernelChoice) :
    ∃ Cu Cn : ℝ, 0 ≤ Cu ∧ 0 ≤ Cn ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∃ C c₀ : ℝ, 0 ≤ C ∧ 10000 ≤ c₀ ∧
      ∀ {ε c α L L1 v : ℝ}, kindEps kind ε → c₀ ≤ c → c ^ (-(1 / 4 : ℝ)) ≤ pbTauLimK kind →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ c ^ (-(1 / 2 : ℝ)) → |L1| ≤ 1 →
        0 ≤ concreteEll1 ε c L → concreteEll1 ε c L ≤ 13 / 5 →
        pbKVK kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 →
        FctVJets (pbKVK kind) c (concreteInnerVK kind K4 ε c L α) →
        concreteInnerVK kind K4 ε c L α 0 ≤ 1.1 →
        (concreteBoxSK kind K4 ε c).V ((concreteEll1 ε c L, (1 : ℝ), α), 0) = concreteInnerVK kind K4 ε c L α 0 →
        100 ≤ v → 2 * Real.sqrt v ≤ fctUstar c → 2.1 * Real.sqrt v ≤ 2.95 * c ^ ((1 : ℝ) / 12) →
        2 * concreteEll1 ε c L ≤ 4 * (c ^ (-(1 / 6 : ℝ)) * (2 * Real.sqrt v) ^ 2) →
        ∃ s0 : ℝ, |s0| ≤ Cu * c ^ (-(17 / 12 : ℝ)) ∧
          (∃ L', FctSLimit (-v) (extUc c (fun u =>
            ((fctInnerChi outerChiIn c (concreteInnerVK kind K4 ε c L α) u : ℝ) : ℂ) *
              (((Real.exp (-s0) : ℝ) : ℂ) * winMuMixK kind K4 ε c L1 L α u -
                modelAt (2 * Real.sqrt v) (((Real.exp (-s0) : ℝ) : ℂ) *
                  winMuMixK kind K4 ε c L1 L α (2 * Real.sqrt v)) u))) L') ∧
          ‖fctS (-v) (extUc c (fun u =>
            ((fctInnerChi outerChiIn c (concreteInnerVK kind K4 ε c L α) u : ℝ) : ℂ) *
              (((Real.exp (-s0) : ℝ) : ℂ) * winMuMixK kind K4 ε c L1 L α u -
                modelAt (2 * Real.sqrt v) (((Real.exp (-s0) : ℝ) : ℂ) *
                  winMuMixK kind K4 ε c L1 L α (2 * Real.sqrt v)) u)))‖ ≤
            Cn * (Cu * c ^ (-(17 / 12 : ℝ)) * (2 * Real.sqrt v) ^ (4 : ℝ) +
              C * c ^ (-(4 / 3 : ℝ)) * (2 * Real.sqrt v) ^ (2 : ℝ) +
              C * c ^ (-(5 / 3 : ℝ)) * (2 * Real.sqrt v) ^ (4 : ℝ)) := by
  obtain ⟨Cv, CD, hCv0, hCD0, hBP⟩ := mid_band_piecesK kind
  obtain ⟨Cχ0, cχ, hχall⟩ := fctInnerB2 (χin := outerChiIn) outerChiIn_cutoff (K := pbKVK kind) (pbKV_nonnegK kind)
  set Cχ : ℝ := max Cχ0 0 with hCχ
  have hCχ0 : 0 ≤ Cχ := le_max_right _ _
  obtain ⟨CN, hCN0, hCN⟩ := mid_cut_newton_Q Cχ hCχ0
  set Ccut : ℝ := 2 ^ 4 * Cχ with hCcut
  have hCcut0 : 0 ≤ Ccut := by positivity
  set Kp : ℝ := 1 + 2 * (Ccut * 2) + Ccut * 1 with hKp
  have hKp0 : 0 ≤ Kp := by positivity
  set KQ : ℝ := 2 ^ 4 * (512 * CD) * (2 ^ 4 * Cχ * 64) * Kp with hKQ
  have hKQ0 : 0 ≤ KQ := by positivity
  refine ⟨2 * Cv + KQ, 10 * CN, by positivity, by positivity, fun {K4} hK4 => ?_⟩
  obtain ⟨C, c₁, hC0, hc₁, hQ⟩ := hBP hK4
  refine ⟨C, max (max c₁ cχ) 10000, hC0, le_max_right _ _, ?_⟩
  intro ε c α L L1 v hε hc hτ hK4t hα hL1 hℓ0 hℓ1 hKV hVj hV0le hVeq hv hu0s hU hℓu
  have hc₁' : c₁ ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcχ' : cχ ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc10000 : (10000 : ℝ) ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 ≤ c := by linarith only [hc10000]
  have hc0 : 0 < c := by linarith only [hc10000]
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  have hD0 : Icc (0 : ℝ) (fctUc c) ⊆ Ici 0 := Icc_subset_Ici_self
  have hDu := uniqueDiffOn_Icc hUc0
  obtain ⟨s0, q, f, δ, W, hs0, hid, hz, k0, k1, k2, k3, k4, k5, k6, hδcd, hδ0, hδb, hW⟩ :=
    hQ hε hc₁' hτ hK4t hα hL1 hℓ0 hℓ1 hKV hVj hV0le hVeq
  set V : ℝ → ℝ := concreteInnerVK kind K4 ε c L α with hVdef
  obtain ⟨hz2, -, hs, -, h1⟩ := hχall c hcχ' _ hVj
  have hχs : FctSymClsOn (Icc 0 (fctUc c)) 4 0 Cχ
      (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ)) :=
    (hs.mono_n (by norm_num : 4 ≤ 8)).mono_B hD0 (le_max_left _ _)
  have hχ1 : ∀ u ∈ Icc 0 (fctUstar c), fctInnerChi outerChiIn c V u = 1 := fun u hu => by
    have := h1 u hu
    linarith only [this]
  have hf : ∀ i, f i 0 = 0 ∧ FctSymClsOn (Icc 0 (fctUc c)) 4 (pcsP i)
      (![2 * Cv * c ^ (-(17 / 12 : ℝ)), C * c ^ (-(4 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
        C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
        C * c ^ (-(4 / 3 : ℝ))] i) (f i) := by
    intro i
    refine ⟨hz i, ?_⟩
    fin_cases i
    · simpa [pcsP] using k0
    · simpa [pcsP] using k1
    · simpa [pcsP] using k2
    · simpa [pcsP] using k3
    · simpa [pcsP] using k4
    · simpa [pcsP] using k5
    · simpa [pcsP] using k6
  -- sizes of `u₀`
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
  -- the cut-off classes of `u²`, `u`
  have hu2 : FctSymClsOn (Icc 0 (fctUc c)) 4 2 2 (fun u => (u : ℂ) ^ 2) := sq_cls4 hUc0
  have hu1 : FctSymClsOn (Icc 0 (fctUc c)) 4 1 1 (fun u => (u : ℂ)) := by
    have := (powSymN 4 1).mono_set (Icc_subset_Ici_self : Icc (0 : ℝ) (fctUc c) ⊆ Ici 0) hDu
      (uniqueDiffOn_Ici 0)
    simpa using this
  have hG2 : FctSymCls 4 2 (Ccut * 2) (cutF c V (fun u => (u : ℂ) ^ 2)) := by
    have := extUc_chi_symCls (n := 4) hc1 (by norm_num) hCχ0 hχs hz2 hu2
    simpa [cutF, hCcut, mul_assoc] using this
  have hG1 : FctSymCls 4 1 (Ccut * 1) (cutF c V (fun u => (u : ℂ))) := by
    have := extUc_chi_symCls (n := 4) hc1 (by norm_num) hCχ0 hχs hz2 hu1
    simpa [cutF, hCcut, mul_assoc] using this
  have hG20 : cutF c V (fun u => (u : ℂ) ^ 2) 0 = 0 := by simp [cutF, extUc, hUc0.le]
  have hG10 : cutF c V (fun u => (u : ℂ)) 0 = 0 := by simp [cutF, extUc, hUc0.le]
  have hG2u : cutF c V (fun u => (u : ℂ) ^ 2) u0 = ((u0 ^ 2 : ℝ) : ℂ) := by
    simp [cutF, extUc, hu0Uc, hχu0]
  have hG1u : cutF c V (fun u => (u : ℂ)) u0 = (u0 : ℂ) := by
    simp [cutF, extUc, hu0Uc, hχu0]
  -- the weighted jets of `δ`
  have hδwj : ∀ r : ℕ, r ≤ 4 → ∀ u ∈ Icc 0 (fctUc c), 0 < u →
      ‖iteratedDerivWithin r δ (Icc 0 (fctUc c)) u‖ ≤
        (512 * CD * c ^ (-(17 / 12 : ℝ))) * u ^ ((1 : ℝ) - r) * max u u0 ^ (7 : ℝ) := fun r hr u hu hu0 =>
    (hδb r hr u hu hu0).trans (dJ_wj_bound hc1 hCD0 hu0 hu01 hℓ0 hℓu)
  -- the product with the cut-off symbol
  have hχW : FctSymClsOn (Icc 0 (fctUc c)) 4 0 (2 ^ 4 * Cχ * 64)
      (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * W u) :=
    (hχs.mul hD0 hDu hW).mono_p hD0 (by positivity) (by norm_num : (0 : ℝ) + 0 ≤ 0)
  have hχWz : ∀ u ∈ Icc (2.95 * c ^ ((1 : ℝ) / 12)) (fctUc c),
      ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * W u = 0 := fun u hu => by
    rw [hz2 u hu]; simp
  have hEδ0 : 0 ≤ 512 * CD * c ^ (-(17 / 12 : ℝ)) := by positivity
  have hwj1 := MidWJ.wj_ext_mul (u0 := u0) (q := 7) hc1 hEδ0 (by positivity) hδcd hδwj hχW hχWz
  have hcutQ : cutF c V (fun u => δ u * W u) =
      extUc c (fun u => δ u * (((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * W u)) := by
    funext u
    simp only [cutF, extUc]
    split_ifs
    · ring
    · rfl
  have hFQ : MidWJ.WJ u0 (2 ^ 4 * (512 * CD * c ^ (-(17 / 12 : ℝ))) * (2 ^ 4 * Cχ * 64)) 7
      (cutF c V (fun u => δ u * W u)) := by
    rw [hcutQ]; exact hwj1
  have hAQwj := MidWJ.wj_model hFQ (by norm_num) hG2 hG20 hG1 hG10 hu01
  set AQ : ℝ → ℂ := MidWJ.modelRem u0 (cutF c V (fun u => δ u * W u))
    (cutF c V (fun u => (u : ℂ) ^ 2)) (cutF c V (fun u => (u : ℂ))) with hAQdef
  have hEQeq : 2 ^ 4 * (512 * CD * c ^ (-(17 / 12 : ℝ))) * (2 ^ 4 * Cχ * 64) *
      (1 + 2 * (Ccut * 2) + Ccut * 1) = KQ * c ^ (-(17 / 12 : ℝ)) := by
    rw [hKQ, hKp]; ring
  rw [hEQeq] at hAQwj
  have hAQ0 : AQ u0 = 0 := MidWJ.modelRem_u0 hu0pos hG2u hG1u
  have hAQU : ∀ u : ℝ, 2.95 * c ^ ((1 : ℝ) / 12) ≤ u → AQ u = 0 := by
    intro u hu
    have hχ0 : ∀ g : ℝ → ℂ, cutF c V g u = 0 := fun g => by
      unfold cutF extUc
      by_cases hle : u ≤ fctUc c
      · simp only [hle, ↓reduceIte]; rw [hz2 u ⟨hu, hle⟩]; simp
      · simp [hle]
    simp only [hAQdef, MidWJ.modelRem, hχ0]; simp
  have hEQ0 : 0 ≤ KQ * c ^ (-(17 / 12 : ℝ)) := by positivity
  obtain ⟨hlim, hbd⟩ := hCN (c := c) (v := v) (V := V) (f := f)
    (B := ![2 * Cv * c ^ (-(17 / 12 : ℝ)), C * c ^ (-(4 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
        C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
        C * c ^ (-(4 / 3 : ℝ))]) hc1 hv hU hu0s hχs hz2 hχ1 hf hEQ0 hAQwj hAQ0 hAQU
  -- identification of the cut-off remainder
  have hmu' : ∀ u : ℝ, ((Real.exp (-s0) : ℝ) : ℂ) * winMuMixK kind K4 ε c L1 L α u =
      ((∑ i, f i u + δ u * W u) + (q : ℂ) * (u : ℂ) ^ 2 + 1) := by
    intro u
    rw [hid u, ← mul_assoc]
    have : ((Real.exp (-s0) : ℝ) : ℂ) * ((Real.exp s0 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    rw [this, one_mul]; ring
  have hA : (fun u : ℝ => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
        (((Real.exp (-s0) : ℝ) : ℂ) * winMuMixK kind K4 ε c L1 L α u -
          modelAt u0 (((Real.exp (-s0) : ℝ) : ℂ) * winMuMixK kind K4 ε c L1 L α u0) u)) =
      fun u : ℝ => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
        (((fun x => ∑ i, f i x + δ x * W x) u + (q : ℂ) * (u : ℂ) ^ 2 + 1) -
          modelAt u0 ((fun x => ∑ i, f i x + δ x * W x) u0 + (q : ℂ) * (u0 : ℂ) ^ 2 + 1) u) := by
    funext u
    simp only [hmu']
  have hcutF : cutF c V (fun x => ∑ i, f i x + δ x * W x) =
      fun x => (∑ i, cutF c V (f i) x) + cutF c V (fun u => δ u * W u) x := by
    funext x
    by_cases h : x ≤ fctUc c
    · simp [cutF, extUc, h, mul_add, Finset.mul_sum]
    · simp [cutF, extUc, h]
  have hAeq : extUc c (fun u : ℝ => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
        (((Real.exp (-s0) : ℝ) : ℂ) * winMuMixK kind K4 ε c L1 L α u -
          modelAt u0 (((Real.exp (-s0) : ℝ) : ℂ) * winMuMixK kind K4 ε c L1 L α u0) u)) =
      fun u => cutRem c v V f u + AQ u := by
    rw [hA, cut_model_eq hu0pos hu0Uc hχu0 (fun x => ∑ i, f i x + δ x * W x) q, hcutF]
    funext u
    exact modelRem_add u0 (fun x => ∑ i, cutF c V (f i) x) (cutF c V (fun u => δ u * W u)) _ _ u
  refine ⟨s0, ?_, ?_, ?_⟩
  · refine hs0.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith only [hCv0, hKQ0]
  · rw [hAeq]; exact hlim
  · rw [hAeq]
    refine hbd.trans ?_
    -- size bookkeeping
    have r4 : u0 ^ (-4 : ℝ) ≤ u0 ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu01 (by norm_num)
    have e43 : c ^ (-(5 / 3 : ℝ)) ≤ c ^ (-(4 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hcn : ∀ e : ℝ, 0 ≤ c ^ e := fun e => by positivity
    have hun : ∀ e : ℝ, 0 ≤ u0 ^ e := fun e => (Real.rpow_pos_of_pos hu0pos e).le
    have hsum : (∑ i, ![2 * Cv * c ^ (-(17 / 12 : ℝ)), C * c ^ (-(4 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
          C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
          C * c ^ (-(4 / 3 : ℝ))] i * u0 ^ (pcsP i - 8)) ≤
        2 * Cv * c ^ (-(17 / 12 : ℝ)) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (-2 : ℝ)) +
          C * c ^ (-(5 / 3 : ℝ)) := by
      simp only [Fin.sum_univ_seven, pcsP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      norm_num
      have w4 : (u0 ^ 4)⁻¹ ≤ (u0 ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hu01 (by norm_num))
      have w6 : (u0 ^ 6)⁻¹ ≤ (u0 ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hu01 (by norm_num))
      have hC4 : 0 ≤ C * c ^ (-(4 / 3 : ℝ)) := by positivity
      have t1 : C * c ^ (-(4 / 3 : ℝ)) * (u0 ^ 4)⁻¹ ≤ C * c ^ (-(4 / 3 : ℝ)) * (u0 ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left w4 hC4
      have t2 : C * c ^ (-(4 / 3 : ℝ)) * (u0 ^ 6)⁻¹ ≤ C * c ^ (-(4 / 3 : ℝ)) * (u0 ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left w6 hC4
      have t3 : C * c ^ (-(5 / 3 : ℝ)) * (u0 ^ 6)⁻¹ ≤ C * c ^ (-(4 / 3 : ℝ)) * (u0 ^ 2)⁻¹ := by
        calc _ ≤ C * c ^ (-(4 / 3 : ℝ)) * (u0 ^ 6)⁻¹ := by gcongr
          _ ≤ _ := t2
      linarith only [t1, t2, t3]
    have hsum0 : 0 ≤ ∑ i, ![2 * Cv * c ^ (-(17 / 12 : ℝ)), C * c ^ (-(4 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
          C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
          C * c ^ (-(4 / 3 : ℝ))] i * u0 ^ (pcsP i - 8) := by
      refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (hun _)
      fin_cases i <;> simp <;> positivity
    have hP4 : 1 ≤ u0 ^ (4 : ℝ) := Real.one_le_rpow hu01 (by norm_num)
    have hX : u0 ^ (4 : ℝ) + (2.95 * c ^ ((1 : ℝ) / 12) + 1) ^ (-(1 / 2 : ℝ)) ≤ 2 * u0 ^ (4 : ℝ) := by
      have : (2.95 * c ^ ((1 : ℝ) / 12) + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by have := hcn ((1 : ℝ) / 12); linarith only [this])
          (by norm_num)
      linarith only [this, hP4]
    have h24 : u0 ^ (-2 : ℝ) * u0 ^ (4 : ℝ) = u0 ^ (2 : ℝ) := by
      rw [← Real.rpow_add hu0pos]; norm_num
    set Cu : ℝ := 2 * Cv + KQ with hCu
    have hS1p : 0 ≤ Cu * c ^ (-(17 / 12 : ℝ)) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (-2 : ℝ)) +
          C * c ^ (-(5 / 3 : ℝ)) := by
      have := hcn (-(17 / 12 : ℝ)); have := hcn (-(4 / 3 : ℝ)); have := hcn (-(5 / 3 : ℝ))
      have := hun (-2 : ℝ); positivity
    have hCu' : 0 ≤ Cu * c ^ (-(17 / 12 : ℝ)) * u0 ^ (4 : ℝ) := by
      have := hcn (-(17 / 12 : ℝ)); positivity
    have hC' : 0 ≤ C * c ^ (-(5 / 3 : ℝ)) * u0 ^ (4 : ℝ) := by
      have := hcn (-(5 / 3 : ℝ)); positivity
    have hC2 : 0 ≤ C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (2 : ℝ) := by
      have := hcn (-(4 / 3 : ℝ)); have := hun (2 : ℝ); positivity
    have hS1 : (Cu * c ^ (-(17 / 12 : ℝ)) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (-2 : ℝ)) +
          C * c ^ (-(5 / 3 : ℝ))) * u0 ^ (4 : ℝ) ≤
        5 * (Cu * c ^ (-(17 / 12 : ℝ)) * u0 ^ (4 : ℝ) + C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (2 : ℝ) +
          C * c ^ (-(5 / 3 : ℝ)) * u0 ^ (4 : ℝ)) := by
      have e : (Cu * c ^ (-(17 / 12 : ℝ)) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (-2 : ℝ)) +
          C * c ^ (-(5 / 3 : ℝ))) * u0 ^ (4 : ℝ) =
          Cu * c ^ (-(17 / 12 : ℝ)) * u0 ^ (4 : ℝ) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (2 : ℝ)) +
            C * c ^ (-(5 / 3 : ℝ)) * u0 ^ (4 : ℝ) := by
        rw [← h24]; ring
      rw [e]; linarith only [hCu', hC', hC2]
    have hSS : (∑ i, ![2 * Cv * c ^ (-(17 / 12 : ℝ)), C * c ^ (-(4 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
          C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
          C * c ^ (-(4 / 3 : ℝ))] i * u0 ^ (pcsP i - 8)) + KQ * c ^ (-(17 / 12 : ℝ)) ≤
        Cu * c ^ (-(17 / 12 : ℝ)) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (-2 : ℝ)) +
          C * c ^ (-(5 / 3 : ℝ)) := by
      rw [hCu]; nlinarith only [hsum]
    calc _ ≤ CN * (Cu * c ^ (-(17 / 12 : ℝ)) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (-2 : ℝ)) +
          C * c ^ (-(5 / 3 : ℝ))) * (2 * u0 ^ (4 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSS hCN0) hX (by positivity)
            (mul_nonneg hCN0 hS1p)
      _ = 2 * CN * ((Cu * c ^ (-(17 / 12 : ℝ)) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (-2 : ℝ)) +
          C * c ^ (-(5 / 3 : ℝ))) * u0 ^ (4 : ℝ)) := by ring
      _ ≤ 2 * CN * (5 * (Cu * c ^ (-(17 / 12 : ℝ)) * u0 ^ (4 : ℝ) +
          C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (2 : ℝ) + C * c ^ (-(5 / 3 : ℝ)) * u0 ^ (4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = _ := by ring

/-- **The Newton remainder of the cut-off amplitude on the whole middle band** (`fct:warp-mid`, `fct:newton-rem`;
proved).  For `μ = winMuMix`, `u₀ = 2√v`, the model `modelAt u₀ (e^{-s₀} μ(u₀))` through `0 ↦ 1`, `u₀ ↦ e^{-s₀}μ(u₀)` and the
cut-off `χ`, the Abel limit exists and
`‖𝒮_{-v}[χ(e^{-s₀} μ - model)]‖ ≤ C_n (C_u c^{-17/12} u₀⁴ + C c^{-4/3} u₀² + C c^{-5/3} u₀⁴)`,
with `s₀ = v₁(T(0))`, `|s₀| ≤ C_v c^{-17/12}`; `C_u`, `C_n` absolute, `C` depends on `K₄` only. -/
theorem mid_newton_band :
    ∃ Cu Cn : ℝ, 0 ≤ Cu ∧ 0 ≤ Cn ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∃ C c₀ : ℝ, 0 ≤ C ∧ 10000 ≤ c₀ ∧
      ∀ {ε c α L L1 v : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ c ^ (-(1 / 2 : ℝ)) → |L1| ≤ 1 →
        0 ≤ concreteEll1 ε c L → concreteEll1 ε c L ≤ 13 / 5 →
        pbKV * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 →
        FctVJets pbKV c (concreteInnerV K4 ε c L α) →
        concreteInnerV K4 ε c L α 0 ≤ 1.1 →
        (concreteBoxS K4 ε c).V ((concreteEll1 ε c L, (1 : ℝ), α), 0) = concreteInnerV K4 ε c L α 0 →
        100 ≤ v → 2 * Real.sqrt v ≤ fctUstar c → 2.1 * Real.sqrt v ≤ 2.95 * c ^ ((1 : ℝ) / 12) →
        2 * concreteEll1 ε c L ≤ 4 * (c ^ (-(1 / 6 : ℝ)) * (2 * Real.sqrt v) ^ 2) →
        ∃ s0 : ℝ, |s0| ≤ Cu * c ^ (-(17 / 12 : ℝ)) ∧
          (∃ L', FctSLimit (-v) (extUc c (fun u =>
            ((fctInnerChi outerChiIn c (concreteInnerV K4 ε c L α) u : ℝ) : ℂ) *
              (((Real.exp (-s0) : ℝ) : ℂ) * winMuMix K4 ε c L1 L α u -
                modelAt (2 * Real.sqrt v) (((Real.exp (-s0) : ℝ) : ℂ) *
                  winMuMix K4 ε c L1 L α (2 * Real.sqrt v)) u))) L') ∧
          ‖fctS (-v) (extUc c (fun u =>
            ((fctInnerChi outerChiIn c (concreteInnerV K4 ε c L α) u : ℝ) : ℂ) *
              (((Real.exp (-s0) : ℝ) : ℂ) * winMuMix K4 ε c L1 L α u -
                modelAt (2 * Real.sqrt v) (((Real.exp (-s0) : ℝ) : ℂ) *
                  winMuMix K4 ε c L1 L α (2 * Real.sqrt v)) u)))‖ ≤
            Cn * (Cu * c ^ (-(17 / 12 : ℝ)) * (2 * Real.sqrt v) ^ (4 : ℝ) +
              C * c ^ (-(4 / 3 : ℝ)) * (2 * Real.sqrt v) ^ (2 : ℝ) +
              C * c ^ (-(5 / 3 : ℝ)) * (2 * Real.sqrt v) ^ (4 : ℝ)) :=
  mid_newton_bandK .star

/-- info: 'FormalResearch.SignUncertainty.MidPieces.mid_newton_bandK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_newton_bandK

/-- info: 'FormalResearch.SignUncertainty.MidPieces.mid_newton_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_newton_band

end MidPieces
end FormalResearch.SignUncertainty
