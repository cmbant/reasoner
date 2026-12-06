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
# Far-band physical positivity (`fct:physical-positive` (iv))

`fct_physical_far_pos`, **conditional on `FctWarpFarStmt h`** (proved as `fctWarpFar_proved`; `fct:warp-asymp` (4), lower-bound form; for `K₁` above a threshold `K1far` that absorbs the floor-scale left tail):
for every `K₁ > 0`, `K₀ ≥ 0`, `K_d > 0` and large `c`, the total density is nonnegative on `L ≥ ¼ log c`.
The margin is `c^{-1} n γ η F ≥ (K₁ α_fl / 12) c^{-2} L^{-3/2}` (`η ≥ K₁ c^{-1}`), which beats the warp and bump errors
`O_{K₁}(c^{-2} L^{-2})` because `L^{-1/2} ≤ (¼ log c)^{-1/2} → 0`, and the `g₁` term `O(K_d c^{-3/4}) · c^{-2} L^{-3/2}`.

Class: proved under the explicit hypothesis `FctWarpFarStmt h`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `K (¼ log c)^{-1/2} ≤ δ` and `1 ≤ ¼ log c` for large `c`. -/
lemma eventually_inv_log_small (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c : ℝ in atTop, 1 ≤ 1 / 4 * Real.log c ∧ K * (1 / 4 * Real.log c) ^ (-(1 / 2 : ℝ)) ≤ δ := by
  have hlog : Tendsto (fun c : ℝ => 1 / 4 * Real.log c) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog).const_mul K
  rw [mul_zero] at ht
  exact (hlog.eventually_ge_atTop 1).and (ht.eventually (Iic_mem_nhds hδ))

/-- **The real-number core of the far-band lower bound** (`fct:physical-positive` (iv), any kernel): the margin
`c⁻¹ n γ η F ≥ (K₁ α_fl / 16) c⁻² L^{-3/2}` (`n ≥ 1/2`, `γ ≥ 1/2`, `η ≥ K₁ c⁻¹`, `F ≥ ¼ I_fl`) beats the warp, bump,
right-tail and left-tail errors once `(C_w + C_f + C_r) L^{-1/2}` and `C_l` are at most `K₁ α_fl / 64`, so that
`(K₁ α_fl / 32) c⁻² L^{-3/2} ≤ W_main + W_r + W_l + B`.  Pure real arithmetic, shared by the star and CE far headlines. -/
lemma far_warp_bump_real {c L n γ η F O Wmain Wr Wl Bd K1 Cw Cf Cr Cl : ℝ} (hc0 : 0 < c) (hL : 0 < L) (hK1 : 0 ≤ K1)
    (hn : 1 / 2 ≤ n) (hγ1 : 1 / 2 ≤ γ) (hγ2 : γ ≤ 1) (hF : 1 / 4 * uctIfl L ≤ F) (hO : 0 ≤ O)
    (hη : K1 * c⁻¹ ≤ η)
    (hw : c⁻¹ * n * F - Cw * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ ≤ Wmain)
    (hb : c⁻¹ * n * γ * ((1 + η) * O - (1 - η) * F) - Cf * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ ≤ Bd)
    (hrr : |Wr| ≤ Cr * (c ^ 2)⁻¹ * (L ^ 2)⁻¹) (hll : |Wl| ≤ Cl * (c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ))))
    (hEa : (Cw + Cf + Cr) * L ^ (-(1 / 2 : ℝ)) ≤ K1 * uctAlphaFl / 64) (hCl : Cl ≤ K1 * uctAlphaFl / 64) :
    K1 * uctAlphaFl / 32 * (c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ))) ≤ Wmain + Wr + Wl + Bd := by
  have hαfl := uctAlphaFl_pos
  set Ψ : ℝ := c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)) with hΨ
  have hΨ_pos : 0 < Ψ := by positivity
  set Ifl : ℝ := uctIfl L with hIfl
  have hIfl_pos : 0 < Ifl := by simp only [Ifl, uctIfl]; positivity
  have hn_pos : 0 < n := by linarith only [hn]
  have hη_nn : 0 ≤ η := le_trans (by positivity) hη
  have hmargin : (K1 * uctAlphaFl / 16) * Ψ ≤ c⁻¹ * n * γ * η * F := by
    have e : c⁻¹ * c⁻¹ = c ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    have h1 : (1 / 2 : ℝ) * (1 / 2) ≤ n * γ := mul_le_mul hn hγ1 (by norm_num) hn_pos.le
    have h2 : (n * γ) * (K1 * c⁻¹) * (Ifl / 4) ≤ (n * γ) * η * F := by
      have hF' : Ifl / 4 ≤ F := by linarith only [hF]
      have hηF : (K1 * c⁻¹) * (Ifl / 4) ≤ η * F := mul_le_mul hη hF' (by positivity) hη_nn
      calc (n * γ) * (K1 * c⁻¹) * (Ifl / 4) = (n * γ) * ((K1 * c⁻¹) * (Ifl / 4)) := by ring
        _ ≤ (n * γ) * (η * F) := mul_le_mul_of_nonneg_left hηF (by positivity)
        _ = _ := by ring
    have hval : (K1 * uctAlphaFl / 16) * Ψ = c⁻¹ * ((1 / 2 : ℝ) * (1 / 2)) * (K1 * c⁻¹) * (Ifl / 4) := by
      simp only [Ψ, Ifl, uctIfl]; rw [← e]; ring
    calc (K1 * uctAlphaFl / 16) * Ψ = c⁻¹ * ((1 / 2 : ℝ) * (1 / 2)) * (K1 * c⁻¹) * (Ifl / 4) := hval
      _ ≤ c⁻¹ * (n * γ) * (K1 * c⁻¹) * (Ifl / 4) := by
          have : c⁻¹ * ((1 / 2 : ℝ) * (1 / 2)) ≤ c⁻¹ * (n * γ) := mul_le_mul_of_nonneg_left h1 (by positivity)
          gcongr
      _ = c⁻¹ * ((n * γ) * (K1 * c⁻¹) * (Ifl / 4)) := by ring
      _ ≤ c⁻¹ * ((n * γ) * η * F) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = c⁻¹ * n * γ * η * F := by ring
  have hL2 : (c ^ 2)⁻¹ * (L ^ 2)⁻¹ = Ψ * L ^ (-(1 / 2 : ℝ)) := by
    have e1 : (c ^ 2)⁻¹ = c ^ (-2 : ℝ) := by rw [Real.rpow_neg hc0.le, Real.rpow_two]
    have e2 : (L ^ 2)⁻¹ = L ^ (-(3 / 2 : ℝ)) * L ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hL, show -(3 / 2 : ℝ) + -(1 / 2) = -(2 : ℝ) by norm_num,
        Real.rpow_neg hL.le, Real.rpow_two]
    rw [e1, e2]; simp only [Ψ]; ring
  have herr : (Cw + Cf + Cr) * ((c ^ 2)⁻¹ * (L ^ 2)⁻¹) ≤ (K1 * uctAlphaFl / 64) * Ψ := by
    rw [hL2]
    calc (Cw + Cf + Cr) * (Ψ * L ^ (-(1 / 2 : ℝ))) = ((Cw + Cf + Cr) * L ^ (-(1 / 2 : ℝ))) * Ψ := by ring
      _ ≤ (K1 * uctAlphaFl / 64) * Ψ := mul_le_mul_of_nonneg_right hEa hΨ_pos.le
  have hid : c⁻¹ * n * F + c⁻¹ * n * γ * ((1 + η) * O - (1 - η) * F) =
      c⁻¹ * n * γ * η * F + c⁻¹ * n * ((1 - γ) * F + γ * (1 + η) * O) := by ring
  have hnn : 0 ≤ c⁻¹ * n * ((1 - γ) * F + γ * (1 + η) * O) := by
    have h1 : 0 ≤ (1 - γ) * F := mul_nonneg (by linarith only [hγ2]) (by linarith only [hF, hIfl_pos])
    have h2 : 0 ≤ γ * (1 + η) * O := by
      have : 0 ≤ γ := by linarith only [hγ1]
      positivity
    positivity
  have e3 : (Cw + Cf) * ((c ^ 2)⁻¹ * (L ^ 2)⁻¹) = Cw * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ + Cf * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ := by ring
  have e4 : (Cw + Cf + Cr) * ((c ^ 2)⁻¹ * (L ^ 2)⁻¹) = (Cw + Cf) * ((c ^ 2)⁻¹ * (L ^ 2)⁻¹) + Cr * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ := by ring
  have hrr' := (abs_le.mp hrr).1
  have hll' := (abs_le.mp hll).1
  have hClΨ : Cl * Ψ ≤ (K1 * uctAlphaFl / 64) * Ψ := mul_le_mul_of_nonneg_right hCl hΨ_pos.le
  nlinarith only [hw, hb, hid, hnn, e3, e4, hrr', hll', hmargin, herr, hClΨ]

/-- **`fct:physical-positive` (iv), far band**, conditional on `FctWarpFarStmt h`. -/
theorem fct_physical_far_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmt K4) (Hfar : FctWarpFarStmt h) {Kfl : ℝ} (hKfl : 1 ≤ Kfl)
    (hfl_floor : ∃ cfl c_fl : ℝ, 0 < cfl ∧ 8 ≤ c_fl ∧ ∀ ε c : ℝ, (ε = 1 ∨ ε = -1) → c_fl ≤ c →
      ∀ ξ : ℝ, 0 < ξ → -(1 : ℝ) ≤ hbS c ξ →
        1 / 2 * cfl * (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) ≤ normDensity (ctWfl Kfl ε c) c ξ)
    :
    ∃ K1far : ℝ, 0 < K1far ∧ ∀ {K0 K1 Kd : ℝ}, 0 ≤ K0 → K1far ≤ K1 → 0 < Kd →
    ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {ε c Δ : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      fctWarpT1 h ε c + 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) ≤ Δ →
      1 / 4 * Real.log c ≤ Real.log (π ^ 2 * Δ / c) →
      0 ≤ normDensity (ctWtot (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h))
        (fun ε c K1 => physBump χ (1 / fctNc h ε c) c (physDelta c) (physShift ε c) K1 K4
          (physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c)
          (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L))
        ε c Kfl K0 K1 Kd) c (Δ / c) := by
  obtain ⟨Cw, c_w, hCw0, hcw2, hw⟩ := Hfar
  obtain ⟨Cr, Sw, c_r, hCr0, hSw1, hcr32, hrt⟩ := warpRightTailDensity_large_bound hK4 h
  obtain ⟨Cl, c_l, hCl0, hcl32, hlt⟩ := warpLeftTailDensity_far_bound hK4 h
  obtain ⟨c_ns, _, hns⟩ := normDensity_ctWwarp_split hK4 h
  have hαfl := uctAlphaFl_pos
  refine ⟨64 * Cl / uctAlphaFl + 1, by positivity, fun {K0 K1 Kd} hK0 hK1far hKd => ?_⟩
  have hK1 : 0 < K1 := by have : 0 ≤ 64 * Cl / uctAlphaFl := by positivity
                          linarith only [hK1far, this]
  have hClK : Cl ≤ K1 * uctAlphaFl / 64 := by
    have h1 : 64 * Cl / uctAlphaFl ≤ K1 := by linarith only [hK1far]
    rw [div_le_iff₀ hαfl] at h1
    linarith only [h1]
  have hwz := fctWarpZero_of_solve h
  have hNcs := fctSplittingNorm_of_descent (fctDescent_uncond hK4 h)
  obtain ⟨Cf, c_f, hCf0, hcf2, hfar⟩ := physBump_far_lower hχ hK4 hwz hNcs K1 hK1.le
  obtain ⟨c_pos, _, hpos⟩ := phys_mac_positivity hK4 hwz
  obtain ⟨c_g, Cg, hcg64, hCg0, hg1⟩ := ctWg1_mac_bound
  obtain ⟨c_Nc, _, hNc'⟩ := fctNcC_eq_fctNc hK4 h
  obtain ⟨a₀, a₁, c_δ, ha₀, ha₁, hc_δ, hδ_bds⟩ := FctSym.physDelta_bounds
  obtain ⟨cfl, c_fl, hcfl_pos, hcfl8, hfl_bd⟩ := hfl_floor
  obtain ⟨c_split, hs15, hsplit⟩ := phys_tot_split hχ hK4 h hKfl hK1.le
  have hδ12 : 0 < K1 * uctAlphaFl / 64 := by positivity
  have ev_a := eventually_inv_log_small (Cw + Cf + Cr) hδ12
  have ev_b : ∀ᶠ c : ℝ in atTop, 2 * Kd * Cg * c ^ (-(3 / 4 : ℝ)) ≤ K1 * uctAlphaFl / 64 :=
    eventually_const_mul_rpow_le (2 * Kd * Cg) (by norm_num : (0 : ℝ) < 3 / 4) hδ12
  have ev_c : ∀ᶠ c : ℝ in atTop, 3 * a₁ * c ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    by simpa using eventually_const_mul_rpow_le (3 * a₁) (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  have ev_d : ∀ᶠ c : ℝ in atTop, Sw * c ^ (-(2 / 3 : ℝ)) ≤ 1 :=
    eventually_const_mul_rpow_le Sw (by norm_num : (0 : ℝ) < 2 / 3) zero_lt_one
  obtain ⟨cE, hcE⟩ := eventually_atTop.mp (ev_a.and (ev_b.and (ev_c.and ev_d)))
  refine ⟨max 15000 (max c_w (max c_f (max c_pos (max c_g (max c_Nc (max c_δ (max c_split
    (max c_fl (max c_r (max c_l (max c_ns cE))))))))))), le_max_left _ _, fun {ε c Δ} hε hc hΔ hL_lo => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc15, hcw, hcf, hcpos, hcg, hcNc, hcδ, hcsplit, hcfl, hcr, hcl, hcns, hcE'⟩ := hc
  obtain ⟨⟨hlog1, hEa⟩, hEb, hEc, hEc'⟩ := hcE c hcE'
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
  have hL_lo' : 1 / 4 * Real.log c ≤ L := by rw [hL_eq_Δ]; exact hL_lo
  have hL1 : 1 ≤ L := by linarith only [hlog1, hL_lo']
  have hL_pos : 0 < L := by linarith only [hL1]
  -- `L ≥ 3 δ`
  have h3δ : 3 * physDelta c ≤ L := by
    have h1 := (hδ_bds c hcδ).2
    have : 3 * a₁ * c ^ (-(1 / 2 : ℝ)) ≤ 1 := hEc
    linarith only [h1, this, hL1]
  -- hbS and the floor
  have hL_hbS : L = π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ := by
    have he := hb_L_eq (ξ := ξ) hc0
    unfold liftEps at he
    have hsq' : (c ^ (-(1 / 3 : ℝ))) ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [hsq'] at he
    exact he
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
  -- pieces
  have hw_c := hw hε hcw hξ_pos hL_lo'
  have hb_c := hfar ε c ξ hε hcf hξ_pos hL_lo'
  obtain ⟨hO, hF, hγ1, hγ2⟩ := hpos ε c L hε hcpos h3δ
  obtain ⟨_, hNc_lo, hNc_hi, _⟩ := hNc' ε c hε hcNc
  have hg1_c := hg1 hε hcg hξ_pos hL_pos
  rw [← hLdef] at hg1_c
  set Ifl : ℝ := uctIfl L with hIfl
  have hIfl_pos : 0 < Ifl := by simp only [Ifl, uctIfl]; positivity
  set O : ℝ := physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c L with hOdef
  set F : ℝ := physF (physShift ε c) (physL1 (fctWarpT1 h) ε c) L with hFdef
  set γ : ℝ := physGamma c (physShift ε c) L with hγdef
  set n : ℝ := 1 / fctNc h ε c with hn
  have hn_lo : 2 / 3 ≤ n := by
    rw [hn, le_div_iff₀ (by linarith only [hNc_lo])]; linarith only [hNc_hi]
  have hn_pos : 0 < n := by linarith only [hn_lo]
  set η : ℝ := physEta c K1 L with hηdef
  have hη_lo : K1 * c⁻¹ ≤ η := by
    rw [hηdef]; unfold physEta
    have : 0 ≤ K1 * (c⁻¹ ^ 2 * L ^ (-2 : ℝ)) := by positivity
    nlinarith only [this]
  have hη_nn : 0 ≤ η := le_trans (by positivity) hη_lo
  set Ψ : ℝ := c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)) with hΨ
  have hΨ_pos : 0 < Ψ := by positivity
  have hLhalf : L ^ (-(1 / 2 : ℝ)) ≤ (1 / 4 * Real.log c) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith only [hlog1]) hL_lo' (by norm_num)
  have herr : (Cw + Cf + Cr) * L ^ (-(1 / 2 : ℝ)) ≤ K1 * uctAlphaFl / 64 :=
    (mul_le_mul_of_nonneg_left hLhalf (by positivity)).trans hEa
  -- `g₁`
  have hG : |normDensity (ctWg1 ε c) c ξ| ≤ 2 * Cg * c ^ (-(5 / 3 : ℝ)) * L ^ (-(3 / 2 : ℝ)) := by
    refine hg1_c.trans ?_
    have hLm : L ^ (-(5 / 2 : ℝ)) ≤ L ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hLp : 0 ≤ L ^ (-(3 / 2 : ℝ)) := by positivity
    calc Cg * c ^ (-(5 / 3 : ℝ)) * (L ^ (-(5 / 2 : ℝ)) + L ^ (-(3 / 2 : ℝ)))
        ≤ Cg * c ^ (-(5 / 3 : ℝ)) * (L ^ (-(3 / 2 : ℝ)) + L ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = 2 * Cg * c ^ (-(5 / 3 : ℝ)) * L ^ (-(3 / 2 : ℝ)) := by ring
  have hKdc : 0 ≤ Kd * c ^ (-(13 / 12 : ℝ)) := by positivity
  have hG_Ψ : Kd * c ^ (-(13 / 12 : ℝ)) * normDensity (ctWg1 ε c) c ξ ≤ (K1 * uctAlphaFl / 64) * Ψ := by
    have e : c ^ (-(13 / 12 : ℝ)) * c ^ (-(5 / 3 : ℝ)) = c ^ (-(3 / 4 : ℝ)) * c ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
    calc Kd * c ^ (-(13 / 12 : ℝ)) * normDensity (ctWg1 ε c) c ξ
        ≤ Kd * c ^ (-(13 / 12 : ℝ)) * |normDensity (ctWg1 ε c) c ξ| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hKdc
      _ ≤ Kd * c ^ (-(13 / 12 : ℝ)) * (2 * Cg * c ^ (-(5 / 3 : ℝ)) * L ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hG hKdc
      _ = 2 * Kd * Cg * (c ^ (-(13 / 12 : ℝ)) * c ^ (-(5 / 3 : ℝ))) * L ^ (-(3 / 2 : ℝ)) := by ring
      _ = (2 * Kd * Cg * c ^ (-(3 / 4 : ℝ))) * Ψ := by rw [e]; simp only [Ψ]; ring
      _ ≤ (K1 * uctAlphaFl / 64) * Ψ := mul_le_mul_of_nonneg_right hEb hΨ_pos.le
  -- the algebraic identity for warp + bump
  have hSwL : Sw * c ^ (-(2 / 3 : ℝ)) ≤ L := by
    have h1 : Sw * c ^ (-(2 / 3 : ℝ)) ≤ 1 := hEc'
    linarith only [h1, hL1]
  have hrt_c : |warpRightTailDensity h ε c ξ| ≤ Cr * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ := by
    obtain ⟨_, _, h3⟩ := hrt hε hcr hξ_pos hSwL
    rw [← hLdef] at h3
    have := h3 hL_lo'
    refine this.trans (le_of_eq ?_)
    rw [Real.rpow_neg hc0.le, Real.rpow_neg hL_pos.le, Real.rpow_two, Real.rpow_two]
  have hlt_c : |warpLeftTailDensity h ε c ξ| ≤ Cl * Ψ := by
    have := hlt ε c ξ hε hcl hξ_pos h3δ
    rw [← hLdef] at this; exact this.trans (le_of_eq (by simp only [Ψ]; ring))
  obtain ⟨hns1, hns2⟩ := hns ε c ξ hε hcns hξ_pos
  rw [hsplit hε hcsplit hξ_pos, hns1, hns2]
  have hcore := far_warp_bump_real hc0 hL_pos hK1.le (by linarith only [hn_lo]) hγ1 hγ2 hF hO hη_lo
    hw_c hb_c hrt_c hlt_c herr hClK
  rw [← hΨ, hn] at hcore
  have hfl_term : 0 ≤ K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWfl Kfl ε c) c ξ := by positivity
  have hpos' : 0 ≤ K1 * uctAlphaFl / 64 * Ψ := by have := uctAlphaFl_pos; positivity
  linarith only [hcore, hG_Ψ, hfl_term, hpos']


/-- info: 'FormalResearch.SignUncertainty.fct_physical_far_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fct_physical_far_pos

end FormalResearch.SignUncertainty
