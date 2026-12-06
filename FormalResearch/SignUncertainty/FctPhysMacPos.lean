/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacFarStmt
public import FormalResearch.SignUncertainty.FctPhysAux
public import FormalResearch.SignUncertainty.FctWg1EdgeBounds
public import FormalResearch.SignUncertainty.FctWarpLeftMidBand
public import FormalResearch.SignUncertainty.FctWarpRightTailLarge
public import FormalResearch.SignUncertainty.FctWarpLeftTailFar
public import FormalResearch.SignUncertainty.FctWarpTailBounds

/-!
# Macroscopic-band physical positivity (`fct:physical-positive` (iii))

`fct_physical_mac_pos`, **conditional on `FctWarpMacStmt h`** (proved as `fctWarpMacStmt_proved`; `fct:warp-asymp` (3), lower-bound form):
on `3δ_L ≤ L ≤ ¼ log c` the bump `physBump_mac_lower` compensates the warp expansion, leaving the margin
`½ c^{-1} n γ η (O + F) ≥ (K₁/32) c^{-1} I_fl (c^{-1} + c^{-2} L^{-2})`, which beats the warp/bump errors for
`K₁ ≥ K₁^{mac}` (independent of `K_d`) and the `g₁` term `K_d c^{-13/12} h_{g₁} = O(K_d c^{-1/4}) · c^{-2} L^{-3/2}`.

Class: proved under the explicit hypothesis `FctWarpMacStmt h`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `c^{-1/2} (¼ log c)^{3/2} ≤ δ` for large `c`. -/
lemma eventually_log_pow_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c : ℝ in atTop, 1 ≤ c ∧ (∀ {L : ℝ}, 0 < L → L ≤ 1 / 4 * Real.log c →
      c ^ (-(1 / 2 : ℝ)) * L ^ (3 / 2 : ℝ) ≤ δ) := by
  have h3 : (0 : ℝ) < 3 ^ (3 / 2 : ℝ) := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le (3 ^ (3 / 2 : ℝ)) (by norm_num : (0 : ℝ) < 3 / 8) hδ] with c hc1 hsm
  refine ⟨hc1, fun {L} hL0 hLub => ?_⟩
  have hc0 : 0 < c := by linarith only [hc1]
  have hlog : Real.log c ≤ c ^ (1 / 12 : ℝ) / (1 / 12 : ℝ) := Real.log_le_rpow_div hc0.le (by norm_num)
  have hL3 : L ≤ 3 * c ^ (1 / 12 : ℝ) := by
    have : 1 / 4 * Real.log c ≤ 3 * c ^ (1 / 12 : ℝ) := by
      have := hlog; rw [div_eq_mul_inv] at this; norm_num at this; linarith only [this]
    linarith only [hLub, this]
  have h1 : L ^ (3 / 2 : ℝ) ≤ (3 * c ^ (1 / 12 : ℝ)) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hL0.le hL3 (by norm_num)
  have h2 : (3 * c ^ (1 / 12 : ℝ)) ^ (3 / 2 : ℝ) = 3 ^ (3 / 2 : ℝ) * c ^ (1 / 8 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le]; norm_num
  have h4 : c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 8 : ℝ) = c ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_add hc0]; norm_num
  calc c ^ (-(1 / 2 : ℝ)) * L ^ (3 / 2 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) * (3 ^ (3 / 2 : ℝ) * c ^ (1 / 8 : ℝ)) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 3 ^ (3 / 2 : ℝ) * c ^ (-(3 / 8 : ℝ)) := by rw [← h4]; ring
    _ ≤ δ := hsm

/-- **The real arithmetic of the macroscopic band** (shared by the star `fct_physical_mac_pos` and the CE `-h_c`
macroscopic band).  With `n, γ ≥ 1/2`, the bump margin `c⁻¹ n γ · ½ η (O + F)`, `η = K₁ D_m`, `D_m = c⁻¹ + c⁻² L⁻²`,
`F ≥ ¼ I_fl`, `O ≥ 0`, beats the warp, bump and tail errors once `K₁ ≥ 64 A`, `A ≥ C_w + C_b + 1 + (C_r + C_l)/α_fl`:
`α_fl c⁻² L^{-3/2} ≤ W_main + W_r + W_l + B_d`.  Pure real arithmetic. -/
lemma mac_warp_bump_real {c L n γ η O F Wmain Wr Wl Bd K1 Cw Cb Cr Cl A : ℝ} (hc0 : 0 < c) (hL : 0 < L)
    (hK1 : 64 * A ≤ K1) (hA1 : 1 ≤ A) (hCw : 0 ≤ Cw) (hCr : 0 ≤ Cr) (hCl : 0 ≤ Cl)
    (hAd : Cw + Cb + 1 + (Cr + Cl) / uctAlphaFl ≤ A)
    (hn : 1 / 2 ≤ n) (hγ : 1 / 2 ≤ γ) (hO : 0 ≤ O) (hF : 1 / 4 * uctIfl L ≤ F)
    (hη : η = K1 * (c⁻¹ + c ^ (-2 : ℝ) * L ^ (-2 : ℝ)))
    (hw : c⁻¹ * n * γ * (F - O) - Cw * (c⁻¹ * uctIfl L * (c⁻¹ + c ^ (-2 : ℝ) * L ^ (-2 : ℝ))) ≤ Wmain)
    (hb : c⁻¹ * n * γ * ((O - F) + 1 / 2 * η * (O + F)) -
        Cb * (c⁻¹ * uctIfl L * (c⁻¹ + c ^ (-2 : ℝ) * L ^ (-2 : ℝ)) + c ^ (-(5 / 2 : ℝ))) - c ^ (-(5 / 2 : ℝ)) ≤ Bd)
    (hrr : |Wr| ≤ Cr * (c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)))) (hll : |Wl| ≤ Cl * (c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ))))
    (hEa : c ^ (-(1 / 2 : ℝ)) * L ^ (3 / 2 : ℝ) ≤ uctAlphaFl) :
    uctAlphaFl * (c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ))) ≤ Wmain + Wr + Wl + Bd := by
  have hαfl := uctAlphaFl_pos
  set Ifl : ℝ := uctIfl L with hIfl
  have hIfl_pos : 0 < Ifl := by simp only [Ifl, uctIfl]; positivity
  set Dm : ℝ := c⁻¹ + c ^ (-2 : ℝ) * L ^ (-2 : ℝ) with hDm
  have hDm_pos : 0 < Dm := by positivity
  set E : ℝ := c⁻¹ * Ifl * Dm with hE
  have hE_pos : 0 < E := by positivity
  set Ψ : ℝ := c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)) with hΨ
  have hΨ_pos : 0 < Ψ := by positivity
  have hE_ge : uctAlphaFl * Ψ ≤ E := by
    have e : c⁻¹ * c⁻¹ = c ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    have : uctAlphaFl * Ψ = c⁻¹ * Ifl * c⁻¹ := by
      simp only [Ψ, Ifl, uctIfl]; rw [← e]; ring
    rw [this]
    have hc_inv : c⁻¹ ≤ Dm := by
      have : 0 ≤ c ^ (-2 : ℝ) * L ^ (-2 : ℝ) := by positivity
      simp only [Dm]; linarith only [this]
    simp only [E]
    have := mul_le_mul_of_nonneg_left hc_inv (by positivity : 0 ≤ c⁻¹ * Ifl)
    linarith only [this]
  have hM : (K1 / 32) * E ≤ (c⁻¹ * n * γ) * (1 / 2 * η * (O + F)) := by
    rw [hη]
    have hK10 : 0 ≤ K1 := by linarith only [hK1, hA1]
    have hS : c⁻¹ / 4 ≤ c⁻¹ * n * γ := by
      have h1 : (1 / 2 : ℝ) * (1 / 2) ≤ n * γ := mul_le_mul hn hγ (by norm_num) (by linarith only [hn])
      calc c⁻¹ / 4 = c⁻¹ * ((1 / 2 : ℝ) * (1 / 2)) := by ring
        _ ≤ c⁻¹ * (n * γ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c⁻¹ * n * γ := by ring
    have hOF : Ifl / 4 ≤ O + F := by linarith only [hF, hO]
    have h2 : (c⁻¹ / 4) * (1 / 2 * (K1 * Dm) * (Ifl / 4)) ≤
        (c⁻¹ * n * γ) * (1 / 2 * (K1 * Dm) * (O + F)) := by
      apply mul_le_mul hS _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hOF (by positivity)
    calc (K1 / 32) * E = (c⁻¹ / 4) * (1 / 2 * (K1 * Dm) * (Ifl / 4)) := by simp only [E]; ring
      _ ≤ _ := h2
  have h52 : c ^ (-(5 / 2 : ℝ)) ≤ uctAlphaFl * Ψ := by
    have e : c ^ (-(5 / 2 : ℝ)) = (c ^ (-(1 / 2 : ℝ)) * L ^ (3 / 2 : ℝ)) * Ψ := by
      simp only [Ψ]
      have e1 : L ^ (3 / 2 : ℝ) * L ^ (-(3 / 2 : ℝ)) = 1 := by rw [← Real.rpow_add hL]; simp
      have e2 : c ^ (-(1 / 2 : ℝ)) * c ^ (-2 : ℝ) = c ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_add hc0]; norm_num
      calc c ^ (-(5 / 2 : ℝ)) = (c ^ (-(1 / 2 : ℝ)) * c ^ (-2 : ℝ)) * (L ^ (3 / 2 : ℝ) * L ^ (-(3 / 2 : ℝ))) := by
            rw [e1, e2]; ring
        _ = _ := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hEa hΨ_pos.le
  have hsum : (c⁻¹ * n * γ) * (1 / 2 * η * (O + F)) - (Cw + Cb) * E - (Cb + 1) * c ^ (-(5 / 2 : ℝ)) -
      (Cr + Cl) * Ψ ≤ Wmain + Wr + Wl + Bd := by
    have hrr' := (abs_le.mp hrr).1
    have hll' := (abs_le.mp hll).1
    simp only [E, Ifl, Dm, Ψ] at *
    nlinarith only [hw, hb, hrr', hll']
  have hTα : 0 ≤ (Cr + Cl) / uctAlphaFl := by positivity
  have hTΨ : (Cr + Cl) * Ψ ≤ ((Cr + Cl) / uctAlphaFl) * E := by
    have : (Cr + Cl) * Ψ = ((Cr + Cl) / uctAlphaFl) * (uctAlphaFl * Ψ) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hE_ge hTα
  have hCE : (Cw + Cb) * E + (Cr + Cl) * Ψ ≤ (A - 1) * E := by
    have h1 : (Cw + Cb) * E + ((Cr + Cl) / uctAlphaFl) * E = (Cw + Cb + (Cr + Cl) / uctAlphaFl) * E := by ring
    have h2 : (Cw + Cb + (Cr + Cl) / uctAlphaFl) * E ≤ (A - 1) * E :=
      mul_le_mul_of_nonneg_right (by linarith only [hAd]) hE_pos.le
    linarith only [hTΨ, h1, h2]
  have hCbΨ : (Cb + 1) * c ^ (-(5 / 2 : ℝ)) ≤ A * c ^ (-(5 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hAd, hCw, hTα]) (by positivity)
  have hAΨ : A * c ^ (-(5 / 2 : ℝ)) ≤ A * (uctAlphaFl * Ψ) := mul_le_mul_of_nonneg_left h52 (by linarith only [hA1])
  have hAE : A * (uctAlphaFl * Ψ) ≤ A * E := mul_le_mul_of_nonneg_left hE_ge (by linarith only [hA1])
  have hK1E : 2 * A * E ≤ (K1 / 32) * E := by
    have : 2 * A ≤ K1 / 32 := by linarith only [hK1]
    exact mul_le_mul_of_nonneg_right this hE_pos.le
  nlinarith only [hsum, hM, hK1E, hAΨ, hAE, hCE, hCbΨ, hE_ge, hE_pos]

/-- **`fct:physical-positive` (iii), macroscopic band**, conditional on `FctWarpMacStmt h`. -/
theorem fct_physical_mac_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmt K4) (Hmac : FctWarpMacStmt h) {Kfl : ℝ} (hKfl : 1 ≤ Kfl)
    (hfl_floor : ∃ cfl c_fl : ℝ, 0 < cfl ∧ 8 ≤ c_fl ∧ ∀ ε c : ℝ, (ε = 1 ∨ ε = -1) → c_fl ≤ c →
      ∀ ξ : ℝ, 0 < ξ → -(1 : ℝ) ≤ hbS c ξ →
        1 / 2 * cfl * (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) ≤ normDensity (ctWfl Kfl ε c) c ξ) :
    ∃ K1mac : ℝ, 0 < K1mac ∧ ∀ {K0 K1 Kd : ℝ}, 0 ≤ K0 → K1mac ≤ K1 → 0 < Kd →
      ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {ε c Δ : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        fctWarpT1 h ε c + 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) ≤ Δ →
        3 * physDelta c ≤ Real.log (π ^ 2 * Δ / c) →
        Real.log (π ^ 2 * Δ / c) ≤ 1 / 4 * Real.log c →
        0 ≤ normDensity (ctWtot (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h))
          (fun ε c K1 => physBump χ (1 / fctNc h ε c) c (physDelta c) (physShift ε c) K1 K4
            (physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c)
            (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L))
          ε c Kfl K0 K1 Kd) c (Δ / c) := by
  obtain ⟨Cw, c_w, hCw0, hcw2, hw⟩ := Hmac
  have hwz := fctWarpZero_of_solve h
  have hNcs := fctSplittingNorm_of_descent (fctDescent_uncond hK4 h)
  obtain ⟨Cb, hCb0, hbmac⟩ := physBump_mac_lower hχ hK4 hwz hNcs
  obtain ⟨c_pos, _, hpos⟩ := phys_mac_positivity hK4 hwz
  obtain ⟨c_g, Cg, hcg64, hCg0, hg1⟩ := ctWg1_mac_bound
  obtain ⟨c_Nc, _, hNc'⟩ := fctNcC_eq_fctNc hK4 h
  obtain ⟨cfl, c_fl, hcfl_pos, hcfl8, hfl_bd⟩ := hfl_floor
  obtain ⟨Cr, Sw, c_r, hCr0, hSw1, hcr32, hrt⟩ := warpRightTailDensity_large_bound hK4 h
  obtain ⟨Cl, c_l, hCl0, hcl32, hlt⟩ := warpLeftTailDensity_far_bound hK4 h
  obtain ⟨c_ns, _, hns⟩ := normDensity_ctWwarp_split hK4 h
  have hαfl := uctAlphaFl_pos
  set A : ℝ := Cw + Cb + 1 + (Cr + Cl) / uctAlphaFl with hA
  have hTα : 0 ≤ (Cr + Cl) / uctAlphaFl := by positivity
  have hA1 : 1 ≤ A := by linarith only [hCw0, hCb0, hTα]
  refine ⟨64 * A, by positivity, fun {K0 K1 Kd} hK0 hK1 hKd => ?_⟩
  have hK1nn : 0 ≤ K1 := by linarith only [hK1, hA1]
  obtain ⟨c_split, hs15, hsplit⟩ := phys_tot_split hχ hK4 h hKfl hK1nn
  obtain ⟨c_bm, _, hbm⟩ := hbmac K1 hK1nn
  have ev_a := eventually_log_pow_small hαfl
  have ev_b : ∀ᶠ c : ℝ in atTop, 2 * Kd * Cg * c ^ (-(1 / 4 : ℝ)) ≤ uctAlphaFl :=
    eventually_const_mul_rpow_le (2 * Kd * Cg) (by norm_num : (0 : ℝ) < 1 / 4) hαfl
  have ev_c : ∀ᶠ c : ℝ in atTop, Sw * c ^ (-(1 / 6 : ℝ)) ≤ 1 :=
    eventually_const_mul_rpow_le Sw (by norm_num : (0 : ℝ) < 1 / 6) zero_lt_one
  obtain ⟨cE, hcE⟩ := eventually_atTop.mp (ev_a.and (ev_b.and ev_c))
  refine ⟨max (32 ^ 4) (max c_w (max c_pos (max c_g (max c_Nc (max c_split (max c_bm (max c_fl
    (max c_r (max c_l (max c_ns cE)))))))))),
    (by norm_num : (15000 : ℝ) ≤ 32 ^ 4).trans (le_max_left _ _), fun {ε c Δ} hε hc hΔ hL_lo hL_hi => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc32, hcw, hcpos, hcg, hcNc, hcsplit, hcbm, hcfl, hcr, hcl, hcns, hcE'⟩ := hc
  obtain ⟨⟨_, hEa⟩, hEb, hEc⟩ := hcE c hcE'
  have hc15 : (15000 : ℝ) ≤ c := le_trans (by norm_num) hc32
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hT1_pos : 0 < fctWarpT1 h ε c := by unfold fctWarpT1; positivity
  have hgap_pos : 0 < 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) := by
    unfold hankelBeta1; positivity
  have hΔ_pos : 0 < Δ := by linarith only [hT1_pos, hgap_pos, hΔ]
  set ξ : ℝ := Δ / c with hξdef
  have hξ_pos : 0 < ξ := div_pos hΔ_pos hc0
  set L : ℝ := Real.log (π ^ 2 * ξ) with hLdef
  have hL_eq_Δ : L = Real.log (π ^ 2 * Δ / c) := by
    dsimp only [L, ξ]; congr 1; ring
  have hL_lo' : 3 * physDelta c ≤ L := by rw [hL_eq_Δ]; exact hL_lo
  have hL_hi' : L ≤ 1 / 4 * Real.log c := by rw [hL_eq_Δ]; exact hL_hi
  have hL_ge : (3 / 2 : ℝ) * c ^ (-(1 / 2 : ℝ)) ≤ L := by
    have := physDelta_ge hc32; linarith only [this, hL_lo']
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  -- the edge tails
  have hSwL : Sw * c ^ (-(2 / 3 : ℝ)) ≤ L := by
    have e : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have h1 : Sw * c ^ (-(2 / 3 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) := by
      rw [e, ← mul_assoc]
      calc Sw * c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) ≤ 1 * c ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hEc (by positivity)
        _ = _ := one_mul _
    have : 0 < c ^ (-(1 / 2 : ℝ)) := by positivity
    linarith only [h1, hL_ge, this]
  have hΨ0 : 0 < c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)) := by positivity
  have hrt_c : |warpRightTailDensity h ε c ξ| ≤ Cr * (c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ))) := by
    obtain ⟨h1, h2, _⟩ := hrt hε (hcr) hξ_pos hSwL
    rw [← hLdef] at h1 h2
    by_cases hL1 : L ≤ 1
    · refine (h1 hL1).trans ?_
      have : L⁻¹ ≤ L ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge hL_pos hL1 (by norm_num)
      calc Cr * c ^ (-2 : ℝ) * L⁻¹ ≤ Cr * c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)) := by gcongr
        _ = _ := by ring
    · refine (h2 (not_le.mp hL1).le).trans (le_of_eq ?_); ring
  have hlt_c : |warpLeftTailDensity h ε c ξ| ≤ Cl * (c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ))) := by
    have := hlt ε c ξ hε hcl hξ_pos hL_lo'
    rw [← hLdef] at this; refine this.trans (le_of_eq ?_); ring
  obtain ⟨hns1, hns2⟩ := hns ε c ξ hε hcns hξ_pos
  -- hbS and the floor
  have hL_hbS : L = π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ := by
    have he := hb_L_eq (ξ := ξ) hc0
    unfold liftEps at he
    have hsq' : (c ^ (-(1 / 3 : ℝ))) ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [hsq'] at he
    exact he
  have hc23pos : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hS_pos : 0 < hbS c ξ := by
    by_contra hneg
    have : π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hneg)
    linarith only [hL_hbS, hL_pos, this]
  have hfl_nn : 0 ≤ normDensity (ctWfl Kfl ε c) c ξ := by
    have h1 := hfl_bd ε c hε (by linarith only [hcfl8, hcfl]) ξ hξ_pos (by linarith only [hS_pos])
    have : 0 ≤ 1 / 2 * cfl * (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) := by
      have : 0 ≤ 1 + max (hbS c ξ) 0 := by linarith only [le_max_right (hbS c ξ) 0]
      positivity
    linarith only [h1, this]
  -- the pieces
  have hw_c := hw hε hcw hξ_pos hL_lo' hL_hi'
  obtain ⟨hO, hF, hγ1, hγ2⟩ := hpos ε c L hε hcpos hL_lo'
  have hb_c := hbm ε c ξ hε hcbm hξ_pos hL_lo' hL_hi'
  obtain ⟨_, hNc_lo, hNc_hi, _⟩ := hNc' ε c hε hcNc
  have hg1_c := hg1 hε hcg hξ_pos (by linarith only [hL_pos])
  rw [← hLdef] at hg1_c
  set O : ℝ := physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c L with hOdef
  set F : ℝ := physF (physShift ε c) (physL1 (fctWarpT1 h) ε c) L with hFdef
  set γ : ℝ := physGamma c (physShift ε c) L with hγdef
  set n : ℝ := 1 / fctNc h ε c with hn
  have hn_lo : 2 / 3 ≤ n := by
    rw [hn, le_div_iff₀ (by linarith only [hNc_lo])]; linarith only [hNc_hi]
  have hη : physEta c K1 L = K1 * (c⁻¹ + c ^ (-2 : ℝ) * L ^ (-2 : ℝ)) := by
    have e : c⁻¹ ^ 2 = c ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hc0.le, Real.rpow_two, inv_pow]
    unfold physEta; rw [e]; ring
  -- Psi scale
  set Ψ : ℝ := c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)) with hΨ
  have hΨ_pos : 0 < Ψ := by positivity
  -- `g₁`
  have hG : |normDensity (ctWg1 ε c) c ξ| ≤ 2 * Cg * c ^ (-(7 / 6 : ℝ)) * L ^ (-(3 / 2 : ℝ)) := by
    refine hg1_c.trans ?_
    have e1 : L ^ (-(5 / 2 : ℝ)) = L ^ (-(3 / 2 : ℝ)) * L⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hL_pos]; norm_num
    have hLinv : L⁻¹ ≤ 2 / 3 * c ^ (1 / 2 : ℝ) := by
      have hcc : c ^ (1 / 2 : ℝ) * c ^ (-(1 / 2 : ℝ)) = 1 := by rw [← Real.rpow_add hc0]; simp
      rw [inv_le_comm₀ hL_pos (by positivity)]
      have : (2 / 3 * c ^ (1 / 2 : ℝ))⁻¹ = 3 / 2 * c ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hc0.le]; field_simp
      rw [this]; exact hL_ge
    have hc12 : 1 ≤ c ^ (1 / 2 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
    have e2 : c ^ (-(5 / 3 : ℝ)) * c ^ (1 / 2 : ℝ) = c ^ (-(7 / 6 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hLp : 0 ≤ L ^ (-(3 / 2 : ℝ)) := by positivity
    calc Cg * c ^ (-(5 / 3 : ℝ)) * (L ^ (-(5 / 2 : ℝ)) + L ^ (-(3 / 2 : ℝ)))
        = Cg * c ^ (-(5 / 3 : ℝ)) * (L ^ (-(3 / 2 : ℝ)) * (L⁻¹ + 1)) := by rw [e1]; ring
      _ ≤ Cg * c ^ (-(5 / 3 : ℝ)) * (L ^ (-(3 / 2 : ℝ)) * (2 / 3 * c ^ (1 / 2 : ℝ) + c ^ (1 / 2 : ℝ))) := by
          gcongr
      _ ≤ Cg * c ^ (-(5 / 3 : ℝ)) * (L ^ (-(3 / 2 : ℝ)) * (2 * c ^ (1 / 2 : ℝ))) := by
          gcongr; linarith only [hc12]
      _ = 2 * Cg * (c ^ (-(5 / 3 : ℝ)) * c ^ (1 / 2 : ℝ)) * L ^ (-(3 / 2 : ℝ)) := by ring
      _ = 2 * Cg * c ^ (-(7 / 6 : ℝ)) * L ^ (-(3 / 2 : ℝ)) := by rw [e2]
  have hKdc : 0 ≤ Kd * c ^ (-(13 / 12 : ℝ)) := by positivity
  have hG_Ψ : Kd * c ^ (-(13 / 12 : ℝ)) * |normDensity (ctWg1 ε c) c ξ| ≤ 2 * Kd * Cg * c ^ (-(1 / 4 : ℝ)) * Ψ := by
    have e : c ^ (-(13 / 12 : ℝ)) * c ^ (-(7 / 6 : ℝ)) = c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
    calc Kd * c ^ (-(13 / 12 : ℝ)) * |normDensity (ctWg1 ε c) c ξ|
        ≤ Kd * c ^ (-(13 / 12 : ℝ)) * (2 * Cg * c ^ (-(7 / 6 : ℝ)) * L ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hG hKdc
      _ = 2 * Kd * Cg * (c ^ (-(13 / 12 : ℝ)) * c ^ (-(7 / 6 : ℝ))) * L ^ (-(3 / 2 : ℝ)) := by ring
      _ = 2 * Kd * Cg * c ^ (-(1 / 4 : ℝ)) * Ψ := by rw [e]; simp only [Ψ]; ring
  -- combine
  rw [hsplit hε hcsplit hξ_pos]
  have hwb : uctAlphaFl * Ψ ≤ normDensity (ctWwarp (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h)) ε c) c ξ +
      normDensity (ctWbump (physBump χ (1 / fctNc h ε c) c (physDelta c) (physShift ε c) K1 K4
        (physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c)
        (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L)) ε c) c ξ := by
    rw [hns1, hns2]
    exact mac_warp_bump_real hc0 hL_pos hK1 hA1 hCw0 hCr0 hCl0 hA.ge (by linarith only [hn_lo]) hγ1 hO hF hη hw_c hb_c
      hrt_c hlt_c (hEa (L := L) hL_pos hL_hi')
  have hG_up : Kd * c ^ (-(13 / 12 : ℝ)) * normDensity (ctWg1 ε c) c ξ ≤
      2 * Kd * Cg * c ^ (-(1 / 4 : ℝ)) * Ψ :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hKdc).trans hG_Ψ
  have hfl_term : 0 ≤ K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWfl Kfl ε c) c ξ := by positivity
  have hgΨ : 2 * Kd * Cg * c ^ (-(1 / 4 : ℝ)) * Ψ ≤ uctAlphaFl * Ψ := mul_le_mul_of_nonneg_right hEb hΨ_pos.le
  linarith only [hwb, hG_up, hgΨ, hfl_term]

/-- info: 'FormalResearch.SignUncertainty.fct_physical_mac_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fct_physical_mac_pos

end FormalResearch.SignUncertainty
