/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidBandNewton
public import FormalResearch.SignUncertainty.FctWarpMidCoeff
public import FormalResearch.SignUncertainty.FctWarpMidSaddleId
public import FormalResearch.SignUncertainty.FctWarpMidSaddle
public import FormalResearch.SignUncertainty.FctWarpWinMu

/-!
# Middle band: the Newton remainder of the cut-off amplitude in the form used by the lower bound (`fct:warp-mid`)

Leaf module for `fct:warp-asymp` (2).  `mid_newton_band_stmt` specialises `mid_newton_band` (the whole-band Newton
remainder of `χ(e^{-s₀} μ - modelAt)`) to the middle band `S_w c^{-2/3} ≤ L ≤ 3δ_L` at the solved pair `(L₁, α)`:
the geometry `MidBandGeom` supplies the hypotheses, and the model `midModelS` of the Bleistein coefficients
(`α₁ ã`, `γ₁ √ã`, rescaled by `e^{-s₀}`) is the model `modelAt u₀ (e^{-s₀} μ(u₀))` through `0 ↦ 1`, `u₀ ↦ e^{-s₀} ρ₊`
(`midModelS_eq_modelAt`, from `u₀² = 2^{4/3} c^{2/3} ã`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctSymA FormalResearch.Special FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- Kind-indexed saddle value rescaled by `e^{-s₀}`: `ρ' = e^{-s₀} ρ₊`. -/
noncomputable def midRhoScaledK (kind : StripKernelChoice) (K4 ε c L1 L α s0 : ℝ) : ℂ :=
  ((Real.exp (-s0) : ℝ) : ℂ) * midRhoPlusK kind K4 ε c L1 L α

/-- The saddle value rescaled by `e^{-s₀}`: `ρ' = e^{-s₀} ρ₊`. -/
noncomputable def midRhoScaled (K4 ε c L1 L α s0 : ℝ) : ℂ :=
  midRhoScaledK .star K4 ε c L1 L α s0

/-- Kind-indexed quadratic Bleistein model `M₀(u)` with `M₀(0) = 1`, `M₀(2√v) = ρ' = e^{-s₀} ρ₊`. -/
noncomputable def midModelSK (kind : StripKernelChoice) (K4 ε c L1 L α s0 : ℝ) : ℝ → ℂ :=
  midPoly
    ((((midRhoScaledK kind K4 ε c L1 L α s0).re - 1) /
        fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c (concreteBoxSK kind K4 ε c)) (L, α) *
      (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)
    (Complex.I * (((midRhoScaledK kind K4 ε c L1 L α s0).im /
        Real.sqrt (fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c (concreteBoxSK kind K4 ε c)) (L, α)) *
      (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ))

/-- The quadratic Bleistein model `M₀(u) = 1 + α₁' (2^{-4/3} c^{-2/3} u²) + i γ₁' (2^{-2/3} c^{-1/3} u)` with
`M₀(0) = 1`, `M₀(2√v) = ρ' = e^{-s₀} ρ₊`. -/
noncomputable def midModelS (K4 ε c L1 L α s0 : ℝ) : ℝ → ℂ :=
  midModelSK .star K4 ε c L1 L α s0

/-- Kind-indexed: `midModelSK` is the quadratic model through `0 ↦ 1` and `u₀ ↦ ρ'` when `v = 2^{-2/3} c^{2/3} ã`. -/
lemma midModelS_eq_modelAtK (kind : StripKernelChoice) {K4 ε c L1 L α s0 v : ℝ} (hc : 0 < c)
    (hã : 0 < fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c (concreteBoxSK kind K4 ε c)) (L, α))
    (hv : v = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) *
      fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c (concreteBoxSK kind K4 ε c)) (L, α)) :
    midModelSK kind K4 ε c L1 L α s0 =
      MidPieces.modelAt (2 * Real.sqrt v) (midRhoScaledK kind K4 ε c L1 L α s0) := by
  set ã := fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c (concreteBoxSK kind K4 ε c)) (L, α) with hãdef
  set b : ℝ := Real.sqrt ã with hb
  have hb0 : 0 < b := Real.sqrt_pos.mpr hã
  have hbsq : b ^ 2 = ã := Real.sq_sqrt hã.le
  set t : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ)) with ht
  set s : ℝ := c ^ (1 / 3 : ℝ) with hs
  have ht0 : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have hs0 : 0 < s := Real.rpow_pos_of_pos hc _
  have ht3 : t ^ 3 = 1 / 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ht2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ht4 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) = t ^ 4 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hs2 : c ^ (2 / 3 : ℝ) = s ^ 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hs2' : c ^ (-(2 / 3 : ℝ)) = (s ^ 2)⁻¹ := by
    rw [Real.rpow_neg hc.le, hs2]
  have hs1' : c ^ (-(1 / 3 : ℝ)) = s⁻¹ := by
    rw [Real.rpow_neg hc.le]
  have hv' : v = (t * s * b) ^ 2 := by
    rw [hv, ht2, hs2, ← hbsq]; ring
  have hsqrt : Real.sqrt v = t * s * b := by
    rw [hv']; exact Real.sqrt_sq (by positivity)
  have hu0 : 2 * Real.sqrt v = 2 * t * s * b := by rw [hsqrt]; ring
  have hu0pos : 0 < 2 * t * s * b := by positivity
  funext u
  unfold midModelSK midPoly MidPieces.modelAt
  rw [hu0, ht4, ht2, hs2', hs1', ← hãdef, ← hb, ← hbsq]
  have e1 : (((midRhoScaledK kind K4 ε c L1 L α s0).re - 1) / b ^ 2 * t ^ 4 * (s ^ 2)⁻¹ : ℝ) =
      ((midRhoScaledK kind K4 ε c L1 L α s0).re - 1) / (2 * t * s * b) ^ 2 := by
    have h6 : t ^ 6 = 1 / 4 := by
      have : t ^ 6 = (t ^ 3) ^ 2 := by ring
      rw [this, ht3]; norm_num
    field_simp
    linear_combination (4 * ((midRhoScaledK kind K4 ε c L1 L α s0).re - 1)) * h6
  have e2 : ((midRhoScaledK kind K4 ε c L1 L α s0).im / b * t ^ 2 * s⁻¹ : ℝ) =
      (midRhoScaledK kind K4 ε c L1 L α s0).im / (2 * t * s * b) := by
    field_simp
    linear_combination (2 * (midRhoScaledK kind K4 ε c L1 L α s0).im) * ht3
  rw [e1, e2]

/-- `midModelS` is the quadratic model through `0 ↦ 1` and `u₀ ↦ ρ'` when `v = 2^{-2/3} c^{2/3} ã`. -/
lemma midModelS_eq_modelAt {K4 ε c L1 L α s0 v : ℝ} (hc : 0 < c)
    (hã : 0 < fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c (concreteBoxS K4 ε c)) (L, α))
    (hv : v = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) *
      fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c (concreteBoxS K4 ε c)) (L, α)) :
    midModelS K4 ε c L1 L α s0 =
      MidPieces.modelAt (2 * Real.sqrt v) (midRhoScaled K4 ε c L1 L α s0) :=
  midModelS_eq_modelAtK .star hc hã hv

/-- Kind-indexed **Newton remainder of the cut-off amplitude on the middle band**. -/
theorem mid_newton_band_stmtK (kind : StripKernelChoice) [KernelBandFacts kind] :
    ∃ Cu Cn : ℝ, 0 ≤ Cu ∧ 0 ≤ Cn ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∀ (h : FctWarpSolveStmtK kind K4) {Sw : ℝ},
    900 ≤ Sw → ∃ C c₀ : ℝ, 0 ≤ C ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ}, kindEps kind ε → c₀ ≤ c →
      Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * FctSym.physDelta c →
      (let α := fctWarpAlphaK kind h ε c
       let L1 := fctWarpL1K kind h ε c
       let V := concreteInnerVK kind K4 ε c L α
       let v := -winUhatK kind K4 ε c α L
       ∃ s0 : ℝ, |s0| ≤ Cu * c ^ (-(17 / 12 : ℝ)) ∧
         ‖fctS (winUhatK kind K4 ε c α L) (extUc c (fun u =>
            ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
              (((Real.exp (-s0) : ℝ) : ℂ) * winMuMixK kind K4 ε c L1 L α u -
                midModelSK kind K4 ε c L1 L α s0 u)))‖ ≤
           Cn * (Cu * c ^ (-(17 / 12 : ℝ)) * (2 * Real.sqrt v) ^ (4 : ℝ) +
             C * c ^ (-(4 / 3 : ℝ)) * (2 * Real.sqrt v) ^ (2 : ℝ) +
             C * c ^ (-(5 / 3 : ℝ)) * (2 * Real.sqrt v) ^ (4 : ℝ))) := by
  obtain ⟨Cu, Cn, hCu, hCn, hNB⟩ := MidPieces.mid_newton_bandK kind
  refine ⟨Cu, Cn, hCu, hCn, fun {K4} hK4 h {Sw} hSw => ?_⟩
  obtain ⟨C, c₁, hC0, hc₁, hN⟩ := hNB hK4
  obtain ⟨c₂, hc₂, hgeom⟩ := mid_band_geom_propsK kind hK4 h hSw
  set Mθ : ℝ := max (|CtOuter.ctTheta1 1|) (|CtOuter.ctTheta1 (-1)|) with hMθ
  have hMθ0 : 0 ≤ Mθ := le_trans (abs_nonneg _) (le_max_left _ _)
  refine ⟨C, max (max (max c₁ c₂) ((Mθ + 1) ^ 3)) 15000, hC0, le_max_right _ _, ?_⟩
  intro ε c L hε hc hLlo hLhi
  have hc₁' : c₁ ≤ c := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hc₂' : c₂ ≤ c := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hc₃' : (Mθ + 1) ^ 3 ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc15 : (15000 : ℝ) ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hg := hgeom hε hc₂' hLlo hLhi
  intro α L1 V v
  have hv_lo : 100 ≤ v := hg.hv_lo
  have hv_hi : v ≤ 1.67 * c ^ (1 / 6 : ℝ) := hg.hv_hi
  have hv0 : 0 ≤ v := by linarith only [hv_lo]
  -- `ℓ ≤ 2 c^{1/2} L`
  have hs3 : Mθ + 1 ≤ c ^ (1 / 3 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h3 : (c ^ (1 / 3 : ℝ)) ^ 3 = c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    have : (c ^ (1 / 3 : ℝ)) ^ 3 < (Mθ + 1) ^ 3 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg hc0.le _) (by norm_num)
    linarith only [this, h3, hc₃']
  have hθ : |CtOuter.ctTheta1 ε| ≤ Mθ := by
    rcases kindEps_disj kind hε with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hm23 : c ^ (-(2 / 3 : ℝ)) * c = c ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add_one hc0.ne']; norm_num
  have hθc : |CtOuter.ctTheta1 ε| / c ≤ L := by
    have h1 : |CtOuter.ctTheta1 ε| / c ≤ c ^ (1 / 3 : ℝ) / c := by
      apply div_le_div_of_nonneg_right _ hc0.le
      linarith only [hθ, hs3]
    have h2 : c ^ (1 / 3 : ℝ) / c = c ^ (-(2 / 3 : ℝ)) := by
      rw [div_eq_iff hc0.ne', hm23]
    have h3 : 1 ≤ Sw := by linarith only [hSw]
    have h4 : c ^ (-(2 / 3 : ℝ)) ≤ Sw * c ^ (-(2 / 3 : ℝ)) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hc0.le _) h3
    linarith only [h1, h2, h4, hLlo]
  have hsq : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hhalf : c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hc0]; norm_num
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hLlo
  have hell_le : concreteEll1 ε c L ≤ 2 * (c ^ (1 / 2 : ℝ) * L) := by
    have hnm : 0 < c ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc0 _
    unfold concreteEll1
    rw [hsq, div_le_iff₀ hnm]
    have : 2 * (c ^ (1 / 2 : ℝ) * L) * c ^ (-(1 / 2 : ℝ)) = 2 * L := by
      calc _ = 2 * L * (c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [hhalf, mul_one]
    have hneg : -(|CtOuter.ctTheta1 ε| / c) ≤ CtOuter.ctTheta1 ε / c := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith only [neg_abs_le (CtOuter.ctTheta1 ε)]) hc0.le
    rw [this]; linarith only [hθc, hneg]
  -- comparison `2ℓ ≤ 4 c^{-1/6} (2√v)²`
  have hP : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
    have : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa [Real.rpow_neg_one] using this
  have hsqv : (2 * Real.sqrt v) ^ 2 = 4 * v := by
    rw [mul_pow, Real.sq_sqrt hv0]; ring
  have hc16 : c ^ (-(1 / 6 : ℝ)) * c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hc0]; norm_num
  have hcmp : 2 * concreteEll1 ε c L ≤ 4 * (c ^ (-(1 / 6 : ℝ)) * (2 * Real.sqrt v) ^ 2) := by
    have hvc : (1 / 2 : ℝ) * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L ≤ v :=
      hg.hv_comp.1
    have hc16p : 0 < c ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hc0 _
    have hc23p : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
    have hX : (1 / 2 : ℝ) * (1 / 2) * (100 / 95) * c ^ (2 / 3 : ℝ) * L ≤ v := by
      have : (1 / 2 : ℝ) * (100 / 95) * ((1 / 2) * c ^ (2 / 3 : ℝ) * L) ≤
          (1 / 2 : ℝ) * (100 / 95) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L) := by
        gcongr
      nlinarith only [this, hvc]
    rw [hsqv]
    have h2 : c ^ (-(1 / 6 : ℝ)) * ((1 / 2 : ℝ) * (1 / 2) * (100 / 95) * c ^ (2 / 3 : ℝ) * L) ≤
        c ^ (-(1 / 6 : ℝ)) * v := mul_le_mul_of_nonneg_left hX hc16p.le
    have h3 : c ^ (-(1 / 6 : ℝ)) * ((1 / 2 : ℝ) * (1 / 2) * (100 / 95) * c ^ (2 / 3 : ℝ) * L) =
        (1 / 4) * (100 / 95) * (c ^ (1 / 2 : ℝ) * L) := by
      rw [← hc16]; ring
    have hpos : 0 ≤ c ^ (1 / 2 : ℝ) * L := by positivity
    nlinarith only [hell_le, h2, h3, hpos]
  -- the size bounds on `u₀`
  have hs12 : Real.sqrt v ≤ 1.3 * c ^ (1 / 12 : ℝ) := by
    have h1 : Real.sqrt v ≤ Real.sqrt (1.67 * c ^ (1 / 6 : ℝ)) := Real.sqrt_le_sqrt hv_hi
    have h2 : Real.sqrt (1.67 * c ^ (1 / 6 : ℝ)) = Real.sqrt 1.67 * c ^ (1 / 12 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), show c ^ (1 / 6 : ℝ) = (c ^ (1 / 12 : ℝ)) ^ 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num,
        Real.sqrt_sq (Real.rpow_nonneg hc0.le _)]
    have h3 : Real.sqrt 1.67 ≤ 1.3 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc Real.sqrt v ≤ Real.sqrt 1.67 * c ^ (1 / 12 : ℝ) := h1.trans h2.le
      _ ≤ 1.3 * c ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hc0.le _)
  have hc12p : 0 ≤ c ^ (1 / 12 : ℝ) := Real.rpow_nonneg hc0.le _
  have hUstar : 2 * Real.sqrt v ≤ fctUstar c := by
    unfold fctUstar; linarith only [hs12, hc12p]
  have hU21 : 2.1 * Real.sqrt v ≤ 2.95 * c ^ ((1 : ℝ) / 12) := by
    have : (1 : ℝ) / 12 = 1 / 12 := rfl
    linarith only [hs12, hc12p]
  have hL1b : |L1| ≤ 1 := by
    have h12 : c ^ (-(1 / 12 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    exact hg.hL1_c12.trans h12
  have hell0 : 0 ≤ concreteEll1 ε c L :=
    (mul_pos (pbellMin_posK kind) (Real.rpow_pos_of_pos hc0 _)).le.trans hg.hell_L.1.le
  have hell1 : concreteEll1 ε c L ≤ 13 / 5 := by linarith only [hg.hell_L.2]
  have hV0le : concreteInnerVK kind K4 ε c L α 0 ≤ 1.1 := (hg.hbd_V 0 zero_mem_Yint).2
  have hVeq : (concreteBoxSK kind K4 ε c).V ((concreteEll1 ε c L, (1 : ℝ), α), 0) =
      concreteInnerVK kind K4 ε c L α 0 := (hg.heq_V 0 ⟨le_rfl, by norm_num⟩).symm
  obtain ⟨s0, hs0, -, hbd⟩ := hN hε hc₁' hg.hτD_lim hg.hK4τ hg.hα hL1b hell0 hell1
    hg.hKV_small hg.hjets_V hV0le hVeq hv_lo hUstar hU21 hcmp
  refine ⟨s0, hs0, ?_⟩
  have hã : 0 < fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c (concreteBoxSK kind K4 ε c)) (L, α) := by
    have hb := hg.hb_comp.1
    have hb0 : 0 < Real.sqrt (fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c (concreteBoxSK kind K4 ε c))
        (L, α)) := lt_of_lt_of_le (by positivity) hb
    exact Real.sqrt_pos.mp hb0
  have hvdef : v = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) *
      fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c (concreteBoxSK kind K4 ε c)) (L, α) := by
    simp only [v, winUhatK, fctKappa, neg_mul, neg_neg]
  have hmod := midModelS_eq_modelAtK kind (K4 := K4) (ε := ε) (c := c) (L1 := L1) (L := L) (α := α) (s0 := s0)
    hc0 hã hvdef
  have hwin : winUhatK kind K4 ε c α L = -v := by simp [v]
  rw [hwin, hmod]
  exact hbd

/-- **Newton remainder of the cut-off amplitude on the middle band**: the geometry `MidBandGeom` supplies the
hypotheses of `mid_newton_band`, and `midModelS` is its model `modelAt`.  Class: proved. -/
theorem mid_newton_band_stmt :
    ∃ Cu Cn : ℝ, 0 ≤ Cu ∧ 0 ≤ Cn ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∀ (h : FctWarpSolveStmt K4) {Sw : ℝ},
    900 ≤ Sw → ∃ C c₀ : ℝ, 0 ≤ C ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * FctSym.physDelta c →
      (let α := fctWarpAlpha h ε c
       let L1 := fctWarpL1 h ε c
       let V := concreteInnerV K4 ε c L α
       let v := -winUhat K4 ε c α L
       ∃ s0 : ℝ, |s0| ≤ Cu * c ^ (-(17 / 12 : ℝ)) ∧
         ‖fctS (winUhat K4 ε c α L) (extUc c (fun u =>
            ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
              (((Real.exp (-s0) : ℝ) : ℂ) * winMuMix K4 ε c L1 L α u -
                midModelS K4 ε c L1 L α s0 u)))‖ ≤
           Cn * (Cu * c ^ (-(17 / 12 : ℝ)) * (2 * Real.sqrt v) ^ (4 : ℝ) +
             C * c ^ (-(4 / 3 : ℝ)) * (2 * Real.sqrt v) ^ (2 : ℝ) +
             C * c ^ (-(5 / 3 : ℝ)) * (2 * Real.sqrt v) ^ (4 : ℝ))) :=
  mid_newton_band_stmtK .star

/-- info: 'FormalResearch.SignUncertainty.mid_newton_band_stmtK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_newton_band_stmtK

/-- info: 'FormalResearch.SignUncertainty.mid_newton_band_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_newton_band_stmt

end FormalResearch.SignUncertainty
