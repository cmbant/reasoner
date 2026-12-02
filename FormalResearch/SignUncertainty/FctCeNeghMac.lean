module

public import FormalResearch.SignUncertainty.FctBhatProfile
public import FormalResearch.SignUncertainty.FctCeNeghMid
public import FormalResearch.SignUncertainty.FctCEG1Edge
public import FormalResearch.SignUncertainty.FctPhysFarPos
public import FormalResearch.SignUncertainty.FctPhysMacPos
public import FormalResearch.SignUncertainty.FctWarpMacGlue
public import FormalResearch.SignUncertainty.FctCeAssemblyBands

/-!
# The Cohn--Elkies `-h_c` macroscopic band

`fct_ce_negh_mac_pos`: `CeNeghMacBand χ`, i.e. for the concrete objects `ceWnegh` (`ctWg1K .ce (-1)`, `cePhysBump`,
`ceHhatBump`) the density and `admissF` of `W̃_{-h_c}` are strictly positive on the macroscopic band
`3 δ_L ≤ log(π² Δ / c) ≤ ¼ log c` for every `d ∈ [0, K_d c^{-13/12}]` (`fct:ce-band`, macroscopic band, the CE case of
`fct:physical-positive` (iii)).  The warp/bump part is the real-number core `mac_warp_bump_real` (shared with the star
macroscopic headline `fct_physical_mac_pos`) fed by the CE macroscopic inputs `fctWarpMacStmtK_ce`,
`warpRightTailDensity_large_boundK`, `warpLeftTailDensity_far_boundK`, `physBump_mac_lowerK`; the `g₁` term is
`ctWg1K_ce_mac_bound`, the reflected floor is `uct_pos_floor_main` and the reflected bump is `reflBump_cube`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **`-h_c` macroscopic-band strict positivity for the concrete objects** (`fct:ce-band`, macroscopic band; proved):
`CeNeghMacBand χ`. -/
theorem fct_ce_negh_mac_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) : CeNeghMacBand χ := by
  obtain ⟨Kst, hKst1, C_dual, hCdual0, hfloor_all⟩ := uct_pos_floor_main
  obtain ⟨cfl, CU, hcfl_pos, hCU_pos, hfloor_K⟩ := hfloor_all 1 le_rfl
  refine ⟨1, Kst, le_rfl, hKst1, fun {K4} hK4 h {Kfl} hKfl => ?_⟩
  have hKfl_pos : 0 < Kfl := by linarith only [hKst1, hKfl]
  obtain ⟨c_fl, hfl_bd⟩ := hfloor_K Kfl hKfl
  have hαfl := uctAlphaFl_pos
  have hwz := fctWarpZeroK_of_solve .ce h
  have hD := fctDescent_uncondK .ce hK4 h
  have hnf := fctNinvK_half_two .ce hD
  obtain ⟨Cw, c_w, hCw0, hcw2, hw⟩ := fctWarpMacStmtK_ce hK4 h
  obtain ⟨Cr, Sw, c_r, hCr0, hSw1, hcr32, hrt⟩ := warpRightTailDensity_large_boundK .ce hK4 h
  obtain ⟨Cl, c_l, hCl0, hcl32, hlt⟩ := warpLeftTailDensity_far_boundK .ce hK4 h
  obtain ⟨c_ns, _, hns⟩ := normDensity_ctWwarp_splitK .ce hK4 h
  obtain ⟨c_pos, _, hpos⟩ := phys_mac_positivityK .ce hK4 hwz
  obtain ⟨Cg, hCg0, hg1⟩ := ctWg1K_ce_mac_bound
  obtain ⟨c_nf, hnf'⟩ := hnf
  -- admissibility of the warped seed
  obtain ⟨cS, hS⟩ := fctSplitting_uncondK .ce hK4 h
  obtain ⟨cF, hF⟩ := fctWarp_far_of_restK .ce hK4 hD
  obtain ⟨Cz, cz, hCz⟩ := hwz
  obtain ⟨cD, hDc⟩ := fctDcomp_compDataK .ce hK4 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  obtain ⟨MD, cQ, hDq⟩ := fctDcomp_quadK .ce hK4 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  have hwz' : FctWarpZeroStmtK .ce (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) := ⟨Cz, cz, hCz⟩
  obtain ⟨Cb, hCb0, hbmac⟩ := physBump_mac_lowerK .ce hχ hK4 (fctNinvK .ce h) hwz' ⟨c_nf, hnf'⟩
  set A : ℝ := Cw + Cb + 1 + (Cr + Cl) / uctAlphaFl with hA
  have hTα : 0 ≤ (Cr + Cl) / uctAlphaFl := by positivity
  have hA1 : 1 ≤ A := by linarith only [hCw0, hCb0, hTα]
  refine ⟨64 * A + 1, by positivity, fun {K0 K1 K2 K3 Kd} hK0 hK1mac hK2 hK3 hKd => ?_⟩
  have hK1A : 64 * A ≤ K1 := by linarith only [hK1mac]
  have hK1 : 0 < K1 := by linarith only [hK1A, hA1]
  obtain ⟨Cbr, c_bm, hCbr0, hcbm2, hbm⟩ := hbmac K1 hK1.le
  obtain ⟨c_d, a₀, _, _, _, _, _, M_B0, M_BK, _, _, _, _, K_B, _, ha₀, _, _, _, _, _,
    hMB0, hMBK, _, hdec⟩ := physBump_decompK .ce hχ hK4 (fctNinvK .ce h) hwz' ⟨c_nf, hnf'⟩
  obtain ⟨ε₀, hε₀⟩ := kindEps_wit StripKernelChoice.ce
  have hδ_scales : ∀ {c : ℝ}, c_d ≤ c →
      a₀ ≤ Real.sqrt c * physDelta c ∧ 0 < physDelta c ∧ physDelta c ≤ 1 ∧ 3 / 2 * physDelta c ≤ 1 := by
    intro c hc
    have hsc := (hdec 0 ε₀ c le_rfl hε₀ hc).1
    exact ⟨hsc.2.2.1, hsc.2.2.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2.1⟩
  have hBhat := ceHhatBump_reflBumpProfileHyp hχ hK4 h K1 K3
  obtain ⟨E_bh, c_bh, hEbh0, _, hbh⟩ := reflBump_cube hBhat ha₀ hδ_scales
  obtain ⟨c_hat, _, hhat_adm⟩ := ceHhatBump_stripAdmissFull hχ hK4 h K1 K3
  set Sc : ℝ := Cbr + E_bh + 1 with hSc
  have hSc0 : 0 < Sc := by positivity
  have hδ8 : 0 < uctAlphaFl / 8 := by positivity
  have hδSc : 0 < uctAlphaFl / (8 * Sc) := by positivity
  have ev_a := eventually_log_pow_small hδSc
  have ev_b : ∀ᶠ c : ℝ in atTop, Kd * Cg * c ^ (-(1 / 4 : ℝ)) ≤ uctAlphaFl / 8 :=
    eventually_const_mul_rpow_le (Kd * Cg) (by norm_num : (0 : ℝ) < 1 / 4) hδ8
  have ev_d : ∀ᶠ c : ℝ in atTop, (Sw + π ^ 2) * c ^ (-(1 / 6 : ℝ)) ≤ 1 :=
    eventually_const_mul_rpow_le (Sw + π ^ 2) (by norm_num : (0 : ℝ) < 1 / 6) zero_lt_one
  have ev_e : ∀ᶠ c : ℝ in atTop,
      K2 * C_dual * Kfl ^ (-(4 : ℝ)) * c ^ (-(1 / 3 : ℝ)) ≤ uctAlphaFl / 8 :=
    eventually_const_mul_rpow_le (K2 * C_dual * Kfl ^ (-(4 : ℝ))) (by norm_num : (0 : ℝ) < 1 / 3) hδ8
  have ev_f : ∀ᶠ c : ℝ in atTop, uctAlphaFl * 1 ≤ uctAlphaFl * (c ^ (1 / 6 : ℝ) / 2) :=
    eventually_atTop.mpr ⟨2 ^ 6, fun c hc => by
      have : (2 : ℝ) ≤ c ^ (1 / 6 : ℝ) := by
        calc (2 : ℝ) = ((2 : ℝ) ^ 6) ^ (1 / 6 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ c ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) hc (by norm_num)
      nlinarith only [this, hαfl]⟩
  obtain ⟨cE, hcE⟩ := eventually_atTop.mp (ev_a.and (ev_b.and (ev_d.and (ev_e.and ev_f))))
  refine ⟨max (32 ^ 4) (max c_w (max c_pos (max c_nf (max c_fl (max c_r (max c_l (max c_ns (max c_bm
    (max c_bh (max c_hat (max c_d (max cS (max cF (max cD (max cQ cE))))))))))))))),
    (by norm_num : (15000 : ℝ) ≤ 32 ^ 4).trans (le_max_left _ _),
    fun {c Δ d} hc hΔ hd0 hd1 hL_lo hL_hi => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc32, hcw, hcpos, hcnf, hcfl, hcr, hcl, hcns, hcbm, hcbh, hchat, hcd, hcS, hcF, hcD, hcQ, hcE'⟩ := hc
  obtain ⟨⟨hc1', hEa⟩, hEb, hEd, hEe, _⟩ := hcE c hcE'
  have hc15 : (15000 : ℝ) ≤ c := le_trans (by norm_num) hc32
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hc2 : 2 ≤ c := by linarith only [hc15]
  have hc8 : 8 ≤ c := by linarith only [hc15]
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  set ξ : ℝ := Δ / c with hξdef
  have hξ_pos : 0 < ξ := div_pos hΔ hc0
  set L : ℝ := Real.log (π ^ 2 * ξ) with hLdef
  have hL_eq_Δ : L = Real.log (π ^ 2 * Δ / c) := by
    dsimp only [L, ξ]; congr 1; ring
  have h3δ : 3 * physDelta c ≤ L := by rw [hL_eq_Δ]; exact hL_lo
  have hL_hi' : L ≤ 1 / 4 * Real.log c := by rw [hL_eq_Δ]; exact hL_hi
  have hL_ge : (3 / 2 : ℝ) * c ^ (-(1 / 2 : ℝ)) ≤ L := by
    have := physDelta_ge hc32; linarith only [this, h3δ]
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hc12 : 0 < c ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hc23 : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hSw_le : Sw * c ^ (-(2 / 3 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) ∧ π ^ 2 * c ^ (-(2 / 3 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) := by
    have e : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hSw0 : 0 < Sw := by linarith only [hSw1]
    have hpi0 : 0 < π ^ 2 := by positivity
    have h6 : 0 < c ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hc0 _
    have hsum : (Sw + π ^ 2) * c ^ (-(1 / 6 : ℝ)) = Sw * c ^ (-(1 / 6 : ℝ)) + π ^ 2 * c ^ (-(1 / 6 : ℝ)) := by ring
    have hA6 : Sw * c ^ (-(1 / 6 : ℝ)) ≤ 1 := by nlinarith only [hEd, hsum, mul_pos hpi0 h6]
    have hB6 : π ^ 2 * c ^ (-(1 / 6 : ℝ)) ≤ 1 := by nlinarith only [hEd, hsum, mul_pos hSw0 h6]
    constructor
    · rw [e, ← mul_assoc]; exact mul_le_of_le_one_left hc12.le hA6
    · rw [e, ← mul_assoc]; exact mul_le_of_le_one_left hc12.le hB6
  -- hbS and the floors
  have hL_hbS : L = π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ := by
    have he := hb_L_eq (ξ := ξ) hc0
    unfold liftEps at he
    have hsq' : (c ^ (-(1 / 3 : ℝ))) ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [hsq'] at he
    exact he
  have hbS1 : 1 ≤ hbS c ξ := by
    by_contra hneg
    have hlt := not_le.mp hneg
    have hc23' : 0 < π ^ 2 * c ^ (-(2 / 3 : ℝ)) := by positivity
    have : π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ < π ^ 2 * c ^ (-(2 / 3 : ℝ)) * 1 :=
      mul_lt_mul_of_pos_left hlt hc23'
    linarith only [hL_hbS, this, hSw_le.2, hL_ge, hc12]
  obtain ⟨hfl_main_raw, _, hfl_far⟩ := hfl_bd c ξ hcfl hξ_pos (by linarith only [hbS1])
  have hflM_nn : 0 ≤ normDensity (ctWflMain Kfl c) c ξ := by
    rw [normDensity_ctWflMain hKfl_pos hc8 hξ_pos]
    have : 0 ≤ cfl * (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) := by positivity
    linarith only [hfl_main_raw, this]
  -- pieces of the warp and bump
  have hw_c := hw hε hcw hξ_pos h3δ hL_hi'
  have hb_c := (hbm (-1) c ξ hε hcbm hξ_pos h3δ hL_hi').1
  obtain ⟨hO, hF', hγ1, hγ2⟩ := hpos (-1) c L hε hcpos h3δ
  obtain ⟨hn_lo, hn_hi⟩ := hnf' (-1) c hε hcnf
  have hg1_c := (hg1 (ε := -1) hc1 hξ_pos).2 hL_pos
  rw [← hLdef] at hg1_c
  set η : ℝ := physEta c K1 L with hηdef
  have hη : η = K1 * (c⁻¹ + c ^ (-2 : ℝ) * L ^ (-2 : ℝ)) := by
    have e : c⁻¹ ^ 2 = c ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hc0.le, Real.rpow_two, inv_pow]
    rw [hηdef]; unfold physEta; rw [e]; ring
  set Ψ : ℝ := c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)) with hΨ
  have hΨ_pos : 0 < Ψ := by positivity
  have hSwL : Sw * c ^ (-(2 / 3 : ℝ)) ≤ L := by linarith only [hSw_le.1, hL_ge, hc12]
  have hrt_c : |warpRightTailDensityK .ce h (-1) c ξ| ≤ Cr * Ψ := by
    obtain ⟨h1, h2, _⟩ := hrt hε hcr hξ_pos hSwL
    rw [← hLdef] at h1 h2
    by_cases hL1 : L ≤ 1
    · refine (h1 hL1).trans ?_
      have : L⁻¹ ≤ L ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge hL_pos hL1 (by norm_num)
      calc Cr * c ^ (-2 : ℝ) * L⁻¹ ≤ Cr * c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)) := by gcongr
        _ = Cr * Ψ := by simp only [Ψ]; ring
    · refine (h2 (not_le.mp hL1).le).trans (le_of_eq ?_)
      simp only [Ψ]; ring
  have hlt_c : |warpLeftTailDensityK .ce h (-1) c ξ| ≤ Cl * Ψ := by
    have := hlt (-1) c ξ hε hcl hξ_pos h3δ
    rw [← hLdef] at this; exact this.trans (le_of_eq (by simp only [Ψ]; ring))
  obtain ⟨hns1, hns2⟩ := hns (-1) c ξ hε hcns hξ_pos
  -- the bump density
  have hbump_eq : normDensity (bumpDW c (cePhysBump χ h c K1)) c ξ = (bumpHmain c (cePhysBump χ h c K1) ξ).re :=
    normDensity_bumpDW c _ ξ
  have hcr3 : Sc * c ^ (-3 : ℝ) ≤ uctAlphaFl / 8 * Ψ := by
    have hlp := hEa (L := L) hL_pos hL_hi'
    have e : c ^ (-3 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) * c ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hc0]
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have h1 : Sc * (c ^ (-(1 / 2 : ℝ)) * c ^ (-2 : ℝ)) =
        Sc * (c ^ (-(1 / 2 : ℝ)) * L ^ (3 / 2 : ℝ)) * Ψ := by
      have e1 : L ^ (3 / 2 : ℝ) * L ^ (-(3 / 2 : ℝ)) = 1 := by rw [← Real.rpow_add hL_pos]; simp
      simp only [Ψ]
      calc Sc * (c ^ (-(1 / 2 : ℝ)) * c ^ (-2 : ℝ)) =
          Sc * (c ^ (-(1 / 2 : ℝ)) * c ^ (-2 : ℝ)) * (L ^ (3 / 2 : ℝ) * L ^ (-(3 / 2 : ℝ))) := by rw [e1]; ring
        _ = _ := by ring
    calc Sc * c ^ (-3 : ℝ) ≤ Sc * (c ^ (-(1 / 2 : ℝ)) * c ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left e hSc0.le
      _ = Sc * (c ^ (-(1 / 2 : ℝ)) * L ^ (3 / 2 : ℝ)) * Ψ := h1
      _ ≤ Sc * (uctAlphaFl / (8 * Sc)) * Ψ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlp hSc0.le) hΨ_pos.le
      _ = uctAlphaFl / 8 * Ψ := by field_simp
  have hb' : c⁻¹ * fctNinvK .ce h (-1) c * physGamma c (physShift (-1) c) L *
        ((physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c L -
            physF (physShift (-1) c) (physL1 (fctWarpT1K .ce h) (-1) c) L) +
          1 / 2 * η * (physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c L +
            physF (physShift (-1) c) (physL1 (fctWarpT1K .ce h) (-1) c) L)) -
        Cb * (c⁻¹ * uctIfl L * (c⁻¹ + c ^ (-2 : ℝ) * L ^ (-2 : ℝ)) + c ^ (-(5 / 2 : ℝ))) - c ^ (-(5 / 2 : ℝ)) ≤
      normDensity (bumpDW c (cePhysBump χ h c K1)) c ξ + Cbr * c ^ (-3 : ℝ) := by
    rw [hbump_eq]
    have := hb_c
    rw [← hLdef] at this
    change _ ≤ (bumpHmain c (cePhysBump χ h c K1) ξ).re at this
    linarith only [this]
  have hcore := mac_warp_bump_real (Wmain := warpMainNoRightDensityK .ce h (-1) c ξ)
    (Wr := warpRightTailDensityK .ce h (-1) c ξ) (Wl := warpLeftTailDensityK .ce h (-1) c ξ)
    (Bd := normDensity (bumpDW c (cePhysBump χ h c K1)) c ξ + Cbr * c ^ (-3 : ℝ))
    hc0 hL_pos hK1A hA1 hCw0 hCr0 hCl0 hA.ge (by linarith only [hn_lo]) (by linarith only [hγ1]) hO hF' hη
    hw_c hb' hrt_c hlt_c ((hEa (L := L) hL_pos hL_hi').trans (div_le_self hαfl.le (by
      have : 0 ≤ Cbr + E_bh := by linarith only [hCbr0, hEbh0]
      simp only [Sc]; linarith only [this])))
  have hCbr3 : Cbr * c ^ (-3 : ℝ) ≤ uctAlphaFl / 8 * Ψ := by
    have : Cbr * c ^ (-3 : ℝ) ≤ Sc * c ^ (-3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by simp only [Sc]; linarith only [hEbh0]) (by positivity)
    linarith only [this, hcr3]
  -- the `g₁` term
  have hG : d * normDensity (ctWg1K .ce (-1) c) c ξ ≤ uctAlphaFl / 8 * Ψ := by
    have hdk : 0 ≤ Kd * c ^ (-(13 / 12 : ℝ)) := by positivity
    have hLinv : L⁻¹ ≤ 2 / 3 * c ^ (1 / 2 : ℝ) := by
      have hcc : c ^ (1 / 2 : ℝ) * c ^ (-(1 / 2 : ℝ)) = 1 := by rw [← Real.rpow_add hc0]; simp
      rw [inv_le_comm₀ hL_pos (by positivity)]
      have : (2 / 3 * c ^ (1 / 2 : ℝ))⁻¹ = 3 / 2 * c ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hc0.le]; field_simp
      rw [this]; exact hL_ge
    have e1 : L ^ (-(5 / 2 : ℝ)) = L ^ (-(3 / 2 : ℝ)) * L⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hL_pos]; norm_num
    have e : c ^ (-(13 / 12 : ℝ)) * (c ^ (-(5 / 3 : ℝ)) * c ^ (1 / 2 : ℝ)) = c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
    have hLp : 0 ≤ L ^ (-(3 / 2 : ℝ)) := by positivity
    calc d * normDensity (ctWg1K .ce (-1) c) c ξ ≤ d * |normDensity (ctWg1K .ce (-1) c) c ξ| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hd0
      _ ≤ (Kd * c ^ (-(13 / 12 : ℝ))) * (Cg * c ^ (-(5 / 3 : ℝ)) * L ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul hd1 hg1_c (abs_nonneg _) hdk
      _ = (Kd * c ^ (-(13 / 12 : ℝ))) * (Cg * c ^ (-(5 / 3 : ℝ)) * (L ^ (-(3 / 2 : ℝ)) * L⁻¹)) := by rw [e1]
      _ ≤ (Kd * c ^ (-(13 / 12 : ℝ))) * (Cg * c ^ (-(5 / 3 : ℝ)) * (L ^ (-(3 / 2 : ℝ)) * (2 / 3 * c ^ (1 / 2 : ℝ)))) := by
          gcongr
      _ ≤ (Kd * c ^ (-(13 / 12 : ℝ))) * (Cg * c ^ (-(5 / 3 : ℝ)) * (L ^ (-(3 / 2 : ℝ)) * c ^ (1 / 2 : ℝ))) := by
          have : 0 ≤ Cg * c ^ (-(5 / 3 : ℝ)) * (L ^ (-(3 / 2 : ℝ)) * c ^ (1 / 2 : ℝ)) := by positivity
          nlinarith only [this, hdk, mul_nonneg hdk this]
      _ = (Kd * Cg * c ^ (-(1 / 4 : ℝ))) * Ψ := by
          have : (Kd * c ^ (-(13 / 12 : ℝ))) * (Cg * c ^ (-(5 / 3 : ℝ)) * (L ^ (-(3 / 2 : ℝ)) * c ^ (1 / 2 : ℝ))) =
              Kd * Cg * (c ^ (-(13 / 12 : ℝ)) * (c ^ (-(5 / 3 : ℝ)) * c ^ (1 / 2 : ℝ))) * L ^ (-(3 / 2 : ℝ)) := by ring
          rw [this, e]; simp only [Ψ]; ring
      _ ≤ (uctAlphaFl / 8) * Ψ := mul_le_mul_of_nonneg_right hEb hΨ_pos.le
  -- the reflected floor
  have hfl_refl : K2 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c ξ ≤
      uctAlphaFl / 8 * Ψ := by
    rw [normDensity_ctWflRefl hKfl_pos hc8 hξ_pos]
    have hre := (Complex.re_le_norm _).trans ((hfl_far hbS1).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)))
    rw [← hLdef] at hre
    have hc43 : 0 ≤ K2 * c ^ (-(4 / 3 : ℝ)) := by positivity
    have e : c ^ (-(4 / 3 : ℝ)) * c⁻¹ = c ^ (-(1 / 3 : ℝ)) * c ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
    calc K2 * c ^ (-(4 / 3 : ℝ)) * _ ≤ K2 * c ^ (-(4 / 3 : ℝ)) * (C_dual * Kfl ^ (-(4 : ℝ)) * c⁻¹ * L ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hre hc43
      _ = (K2 * C_dual * Kfl ^ (-(4 : ℝ)) * c ^ (-(1 / 3 : ℝ))) * Ψ := by
          have : K2 * c ^ (-(4 / 3 : ℝ)) * (C_dual * Kfl ^ (-(4 : ℝ)) * c⁻¹ * L ^ (-(3 / 2 : ℝ))) =
              K2 * C_dual * Kfl ^ (-(4 : ℝ)) * (c ^ (-(4 / 3 : ℝ)) * c⁻¹) * L ^ (-(3 / 2 : ℝ)) := by ring
          rw [this, e]; simp only [Ψ]; ring
      _ ≤ (uctAlphaFl / 8) * Ψ := mul_le_mul_of_nonneg_right hEe hΨ_pos.le
  -- the reflected bump
  have hbump_refl : normDensity (fun ζ => bumpDW c (ceHhatBump χ h K1 K3 c) (1 - ζ)) c ξ ≤
      uctAlphaFl / 8 * Ψ := by
    rw [normDensity_bumpDW_refl]
    have h1 := (Complex.re_le_norm _).trans (hbh hcbh hξ_pos).1
    have : E_bh * c ^ (-3 : ℝ) ≤ Sc * c ^ (-3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by simp only [Sc]; linarith only [hCbr0]) (by positivity)
    linarith only [h1, this, hcr3]
  -- admissibility and the sum
  have hw_adm := ctWwarpK_ce_admissible hc1 (hS (-1) c hε hcS) (hDc (-1) c hε hcD)
    ⟨MD, fun ζ hζ => (hDq (-1) c hε hcQ ζ hζ).2⟩ (hF (-1) c hε hcF)
  have hg_adm := ctWg1K_ce_admissible (-1) hc0
  have hflM_adm := ctWflMain_stripAdmissFull hKfl_pos hc8
  have hflR_adm := ctWflRefl_stripAdmissFull hKfl_pos hc8
  have hdec_c := hdec K1 (-1) c hK1.le hε hcd
  obtain ⟨_, _, _, hδ0, hδ1, hδ32, _, _, _, _, _⟩ := hdec_c.1
  have hprof_m := hdec_c.2.2.2.2.2.2.2.2
  have hM_m : 0 ≤ M_B0 + M_BK * K1 * c⁻¹ := by
    have := hMB0; have := hMBK; positivity
  have hbM_adm : StripAdmissFullData (1 / 2) (bumpDW c (cePhysBump χ h c K1)) :=
    bump_stripAdmissFull (b := 3 / 2) (by norm_num) le_rfl K_B hδ0 hδ1 hδ32 hM_m hc0 hprof_m
  have hbR_adm := (hhat_adm hchat).2
  have hsplit := normDensity_ceWnegh_split h (ctWg1K .ce (-1)) (cePhysBump χ h c K1)
    (ceHhatBump χ h K1 K3 c) (K0 := K0) (K2 := K2) (d := d) hc1 hξ_pos hw_adm hg_adm hflM_adm hflR_adm
    hbM_adm hbR_adm
  have hfl_term : 0 ≤ K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflMain Kfl c) c ξ := by positivity
  have hpos8 : 0 < uctAlphaFl / 8 * Ψ := by positivity
  have hdens_pos : 0 < normDensity (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1)
      (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c ξ := by
    rw [hsplit, hns1, hns2]
    have hcore' : uctAlphaFl * Ψ ≤ warpMainNoRightDensityK .ce h (-1) c ξ +
        warpRightTailDensityK .ce h (-1) c ξ + warpLeftTailDensityK .ce h (-1) c ξ +
        normDensity (bumpDW c (cePhysBump χ h c K1)) c ξ + Cbr * c ^ (-3 : ℝ) := by linarith only [hcore]
    linarith only [hcore', hG, hfl_term, hfl_refl, hbump_refl, hCbr3, hpos8]
  exact ⟨hdens_pos, ceWnegh_admissF_pos h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) hc2
    hΔ hw_adm hg_adm hflM_adm hflR_adm hbM_adm hbR_adm hdens_pos⟩

/-- info: 'FormalResearch.SignUncertainty.fct_ce_negh_mac_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_negh_mac_pos

/-- **Band cover of `-h_c`, unconditional** (`fct:ce-band`; proved): `ceNegh_pos_of_mac` with the macroscopic band
`fct_ce_negh_mac_pos`. -/
theorem ceNegh_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) :
    ∃ K4s : ℝ, 1 ≤ K4s ∧ ∀ {K4 : ℝ}, K4s ≤ K4 → ∀ h : FctWarpSolveStmtK .ce K4,
      ∃ Kfls : ℝ, 0 < Kfls ∧ ∀ {Kfl : ℝ}, Kfls ≤ Kfl → ∃ K0s K1s : ℝ, 0 < K0s ∧ 0 < K1s ∧
      ∀ {K0 K1 : ℝ}, K0s ≤ K0 → K1s ≤ K1 → ∀ {K2 K3 : ℝ}, 0 ≤ K2 → 0 ≤ K3 → ∀ {Kd : ℝ}, 0 < Kd →
        ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
          fctWarpT1K .ce h (-1) c + 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) ≤ Δ →
          0 < admissF c (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c)
            c Kfl K0 K2 d) Δ :=
  ceNegh_pos_of_mac hχ (fct_ce_negh_mac_pos hχ)

/-- info: 'FormalResearch.SignUncertainty.ceNegh_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ceNegh_pos

end FormalResearch.SignUncertainty
