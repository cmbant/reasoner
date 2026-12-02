module

public import FormalResearch.SignUncertainty.FctBhatProfile
public import FormalResearch.SignUncertainty.FctCeNeghMid
public import FormalResearch.SignUncertainty.FctCEG1Edge
public import FormalResearch.SignUncertainty.FctPhysFarPos

/-!
# The Cohn--Elkies `-h_c` far band

`fct_ce_negh_far_pos`: for the concrete objects `ceWnegh` (`ctWg1K .ce (-1)`, `cePhysBump`, `ceHhatBump`) the
density and `admissF` of `W̃_{-h_c}` (`(fct:Wce-negh)`) are strictly positive on the far band
`¼ log c ≤ log(π² Δ / c)`, for every `d ∈ [0, K_d c^{-13/12}]` (`fct:ce-band`, far band, the CE case of
`fct:physical-positive` (iv)).  The warp/bump part is the real-number core `far_warp_bump_real` (shared with the star
far headline `fct_physical_far_pos`) fed by the CE far-band inputs `fctWarpFar_ce`,
`warpRightTailDensity_large_boundK`, `warpLeftTailDensity_far_boundK`, `physBump_far_lowerK`; the `g₁` term is
`ctWg1K_ce_mac_bound`, the reflected floor is `uct_pos_floor_main` and the reflected bump is `reflBump_cube`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **`-h_c` far-band strict positivity for the concrete objects** (`fct:ce-band`, far band; proved): for
`K_fl ≥ K_*` there is `K₁^{far}` such that for `K₁ ≥ K₁^{far}`, `K₀, K₂, K₃ ≥ 0`, `K_d > 0` and large `c`, on
`¼ log c ≤ log(π² Δ / c)` and for every `d ∈ [0, K_d c^{-13/12}]`, `W̃_{-h_c}` built from the warped seed,
`g₁ = ctWg1K .ce (-1)`, the physical bump `cePhysBump` and the reflected bump `ceHhatBump` has strictly positive
density and `admissF`. -/
theorem fct_ce_negh_far_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) :
    ∃ Kst : ℝ, 1 ≤ Kst ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∀ (h : FctWarpSolveStmtK .ce K4) {Kfl : ℝ}, Kst ≤ Kfl →
      ∃ K1far : ℝ, 0 < K1far ∧ ∀ {K0 K1 K2 K3 Kd : ℝ}, 0 ≤ K0 → K1far ≤ K1 → 0 ≤ K2 → 0 ≤ K3 → 0 < Kd →
        ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 < Δ → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
          1 / 4 * Real.log c ≤ Real.log (π ^ 2 * Δ / c) →
          0 < normDensity (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c)
            c Kfl K0 K2 d) c (Δ / c) ∧
          0 < admissF c (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c)
            c Kfl K0 K2 d) Δ := by
  obtain ⟨Kst, hKst1, C_dual, hCdual0, hfloor_all⟩ := uct_pos_floor_main
  obtain ⟨cfl, CU, hcfl_pos, hCU_pos, hfloor_K⟩ := hfloor_all 1 le_rfl
  refine ⟨Kst, hKst1, fun {K4} hK4 h {Kfl} hKfl => ?_⟩
  have hKfl_pos : 0 < Kfl := by linarith only [hKst1, hKfl]
  obtain ⟨c_fl, hfl_bd⟩ := hfloor_K Kfl hKfl
  have hαfl := uctAlphaFl_pos
  have hwz := fctWarpZeroK_of_solve .ce h
  have hD := fctDescent_uncondK .ce hK4 h
  have hnf := fctNinvK_half_two .ce hD
  obtain ⟨Cw, c_w, hCw0, hcw2, hw⟩ := fctWarpFar_ce hK4 h
  obtain ⟨Cr, Sw, c_r, hCr0, hSw1, hcr32, hrt⟩ := warpRightTailDensity_large_boundK .ce hK4 h
  obtain ⟨Cl, c_l, hCl0, hcl32, hlt⟩ := warpLeftTailDensity_far_boundK .ce hK4 h
  obtain ⟨c_ns, _, hns⟩ := normDensity_ctWwarp_splitK .ce hK4 h
  obtain ⟨c_pos, _, hpos⟩ := phys_mac_positivityK .ce hK4 hwz
  obtain ⟨Cg, hCg0, hg1⟩ := ctWg1K_ce_mac_bound
  obtain ⟨a₀', a₁, c_δ, ha₀', ha₁, hc_δ, hδ_bds⟩ := FctSym.physDelta_bounds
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
  refine ⟨64 * Cl / uctAlphaFl + 1, by positivity, fun {K0 K1 K2 K3 Kd} hK0 hK1far hK2 hK3 hKd => ?_⟩
  have hK1 : 0 < K1 := by
    have : 0 ≤ 64 * Cl / uctAlphaFl := by positivity
    linarith only [hK1far, this]
  have hClK : Cl ≤ K1 * uctAlphaFl / 64 := by
    have h1 : 64 * Cl / uctAlphaFl ≤ K1 := by linarith only [hK1far]
    rw [div_le_iff₀ hαfl] at h1
    linarith only [h1]
  obtain ⟨Cf, c_f, hCf0, hcf2, hfar⟩ := physBump_far_lowerK .ce hχ hK4 (fctNinvK .ce h) hwz' ⟨c_nf, hnf'⟩ K1 hK1.le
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
  have hδ64 : 0 < K1 * uctAlphaFl / 64 := by positivity
  have hδ128 : 0 < K1 * uctAlphaFl / 128 := by positivity
  have ev_a := eventually_inv_log_small (Cw + Cf + Cr) hδ64
  have ev_b : ∀ᶠ c : ℝ in atTop, Kd * Cg * c ^ (-(3 / 4 : ℝ)) ≤ K1 * uctAlphaFl / 128 :=
    eventually_const_mul_rpow_le (Kd * Cg) (by norm_num : (0 : ℝ) < 3 / 4) hδ128
  have ev_c : ∀ᶠ c : ℝ in atTop, 3 * a₁ * c ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    simpa using eventually_const_mul_rpow_le (3 * a₁) (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  have ev_d : ∀ᶠ c : ℝ in atTop, (Sw + π ^ 2) * c ^ (-(2 / 3 : ℝ)) ≤ 1 :=
    eventually_const_mul_rpow_le (Sw + π ^ 2) (by norm_num : (0 : ℝ) < 2 / 3) zero_lt_one
  have ev_e : ∀ᶠ c : ℝ in atTop,
      K2 * C_dual * Kfl ^ (-(4 : ℝ)) * c ^ (-(1 / 3 : ℝ)) ≤ K1 * uctAlphaFl / 128 :=
    eventually_const_mul_rpow_le (K2 * C_dual * Kfl ^ (-(4 : ℝ))) (by norm_num : (0 : ℝ) < 1 / 3) hδ128
  have ev_f : ∀ᶠ c : ℝ in atTop, E_bh * c ^ (-(1 : ℝ)) ≤ K1 * uctAlphaFl / 128 :=
    eventually_const_mul_rpow_le E_bh (by norm_num : (0 : ℝ) < 1) hδ128
  obtain ⟨cE, hcE⟩ := eventually_atTop.mp (ev_a.and (ev_b.and (ev_c.and (ev_d.and (ev_e.and ev_f)))))
  refine ⟨max 15000 (max c_w (max c_f (max c_pos (max c_nf (max c_δ (max c_fl (max c_r (max c_l
    (max c_ns (max c_bh (max c_hat (max c_d (max cS (max cF (max cD (max cQ cE)))))))))))))))),
    le_max_left _ _, fun {c Δ d} hc hΔ hd0 hd1 hL_lo => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc15, hcw, hcf, hcpos, hcnf, hcδ, hcfl, hcr, hcl, hcns, hcbh, hchat, hcd, hcS, hcF, hcD, hcQ, hcE'⟩ := hc
  obtain ⟨⟨hlog1, hEa⟩, hEb, hEc, hEd, hEe, hEf⟩ := hcE c hcE'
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
  have hL_lo' : 1 / 4 * Real.log c ≤ L := by rw [hL_eq_Δ]; exact hL_lo
  have hL1 : 1 ≤ L := by linarith only [hlog1, hL_lo']
  have hL_pos : 0 < L := by linarith only [hL1]
  have h3δ : 3 * physDelta c ≤ L := by
    have h1 := (hδ_bds c hcδ).2
    have : 3 * a₁ * c ^ (-(1 / 2 : ℝ)) ≤ 1 := hEc
    linarith only [h1, this, hL1]
  have hSw_le : Sw * c ^ (-(2 / 3 : ℝ)) ≤ 1 ∧ π ^ 2 * c ^ (-(2 / 3 : ℝ)) ≤ 1 := by
    have hc23 : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
    have hSw0 : 0 < Sw := by linarith only [hSw1]
    have hpi0 : 0 < π ^ 2 := by positivity
    have : (Sw + π ^ 2) * c ^ (-(2 / 3 : ℝ)) = Sw * c ^ (-(2 / 3 : ℝ)) + π ^ 2 * c ^ (-(2 / 3 : ℝ)) := by ring
    constructor <;> nlinarith only [hEd, this, mul_pos hSw0 hc23, mul_pos hpi0 hc23]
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
    have hc23 : 0 < π ^ 2 * c ^ (-(2 / 3 : ℝ)) := by positivity
    have : π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ < π ^ 2 * c ^ (-(2 / 3 : ℝ)) * 1 :=
      mul_lt_mul_of_pos_left hlt hc23
    linarith only [hL_hbS, this, hSw_le.2, hL1]
  obtain ⟨hfl_main_raw, _, hfl_far⟩ := hfl_bd c ξ hcfl hξ_pos (by linarith only [hbS1])
  have hflM_nn : 0 ≤ normDensity (ctWflMain Kfl c) c ξ := by
    rw [normDensity_ctWflMain hKfl_pos hc8 hξ_pos]
    have : 0 ≤ cfl * (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) := by positivity
    linarith only [hfl_main_raw, this]
  -- pieces of the warp and bump
  have hw_c := hw hε hcw hξ_pos hL_lo'
  have hb_c := (hfar (-1) c ξ hε hcf hξ_pos hL_lo').1
  obtain ⟨hO, hF', hγ1, hγ2⟩ := hpos (-1) c L hε hcpos h3δ
  obtain ⟨hn_lo, hn_hi⟩ := hnf' (-1) c hε hcnf
  have hg1_c := (hg1 (ε := -1) hc1 hξ_pos).2 hL_pos
  rw [← hLdef] at hg1_c
  set η : ℝ := physEta c K1 L with hηdef
  have hη_lo : K1 * c⁻¹ ≤ η := by
    rw [hηdef]; unfold physEta
    have : 0 ≤ K1 * (c⁻¹ ^ 2 * L ^ (-2 : ℝ)) := by positivity
    nlinarith only [this]
  set Ψ : ℝ := c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)) with hΨ
  have hΨ_pos : 0 < Ψ := by positivity
  have hLhalf : L ^ (-(1 / 2 : ℝ)) ≤ (1 / 4 * Real.log c) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith only [hlog1]) hL_lo' (by norm_num)
  have herr : (Cw + Cf + Cr) * L ^ (-(1 / 2 : ℝ)) ≤ K1 * uctAlphaFl / 64 :=
    (mul_le_mul_of_nonneg_left hLhalf (by positivity)).trans hEa
  have hSwL : Sw * c ^ (-(2 / 3 : ℝ)) ≤ L := by linarith only [hSw_le.1, hL1]
  have hrt_c : |warpRightTailDensityK .ce h (-1) c ξ| ≤ Cr * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ := by
    obtain ⟨_, _, h3⟩ := hrt hε hcr hξ_pos hSwL
    rw [← hLdef] at h3
    refine (h3 hL_lo').trans (le_of_eq ?_)
    rw [Real.rpow_neg hc0.le, Real.rpow_neg hL_pos.le, Real.rpow_two, Real.rpow_two]
  have hlt_c : |warpLeftTailDensityK .ce h (-1) c ξ| ≤ Cl * Ψ := by
    have := hlt (-1) c ξ hε hcl hξ_pos h3δ
    rw [← hLdef] at this; exact this.trans (le_of_eq (by simp only [Ψ]; ring))
  obtain ⟨hns1, hns2⟩ := hns (-1) c ξ hε hcns hξ_pos
  -- the bump density
  have hbump_eq : normDensity (bumpDW c (cePhysBump χ h c K1)) c ξ = (bumpHmain c (cePhysBump χ h c K1) ξ).re :=
    normDensity_bumpDW c _ ξ
  have hb_c' : c⁻¹ * fctNinvK .ce h (-1) c * physGamma c (physShift (-1) c) L *
        ((1 + η) * physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c L -
          (1 - η) * physF (physShift (-1) c) (physL1 (fctWarpT1K .ce h) (-1) c) L) -
        Cf * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ ≤ normDensity (bumpDW c (cePhysBump χ h c K1)) c ξ := by
    rw [hbump_eq]; exact hb_c
  have hcore := far_warp_bump_real hc0 hL_pos hK1.le hn_lo hγ1 hγ2 hF' hO hη_lo hw_c hb_c' hrt_c hlt_c herr hClK
  rw [← hΨ] at hcore
  -- the `g₁` term
  have hG : d * normDensity (ctWg1K .ce (-1) c) c ξ ≤ K1 * uctAlphaFl / 128 * Ψ := by
    have hLm : L ^ (-(5 / 2 : ℝ)) ≤ L ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hdk : 0 ≤ Kd * c ^ (-(13 / 12 : ℝ)) := by positivity
    have e : c ^ (-(13 / 12 : ℝ)) * c ^ (-(5 / 3 : ℝ)) = c ^ (-(3 / 4 : ℝ)) * c ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
    calc d * normDensity (ctWg1K .ce (-1) c) c ξ ≤ d * |normDensity (ctWg1K .ce (-1) c) c ξ| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hd0
      _ ≤ (Kd * c ^ (-(13 / 12 : ℝ))) * (Cg * c ^ (-(5 / 3 : ℝ)) * L ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul hd1 hg1_c (abs_nonneg _) hdk
      _ ≤ (Kd * c ^ (-(13 / 12 : ℝ))) * (Cg * c ^ (-(5 / 3 : ℝ)) * L ^ (-(3 / 2 : ℝ))) := by
          gcongr
      _ = (Kd * Cg * c ^ (-(3 / 4 : ℝ))) * Ψ := by
          have : (Kd * c ^ (-(13 / 12 : ℝ))) * (Cg * c ^ (-(5 / 3 : ℝ)) * L ^ (-(3 / 2 : ℝ))) =
              Kd * Cg * (c ^ (-(13 / 12 : ℝ)) * c ^ (-(5 / 3 : ℝ))) * L ^ (-(3 / 2 : ℝ)) := by ring
          rw [this, e]; simp only [Ψ]; ring
      _ ≤ (K1 * uctAlphaFl / 128) * Ψ := mul_le_mul_of_nonneg_right hEb hΨ_pos.le
  -- the reflected floor
  have hfl_refl : K2 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c ξ ≤
      K1 * uctAlphaFl / 128 * Ψ := by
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
      _ ≤ (K1 * uctAlphaFl / 128) * Ψ := mul_le_mul_of_nonneg_right hEe hΨ_pos.le
  -- the reflected bump
  have hbump_refl : normDensity (fun ζ => bumpDW c (ceHhatBump χ h K1 K3 c) (1 - ζ)) c ξ ≤
      K1 * uctAlphaFl / 128 * Ψ := by
    rw [normDensity_bumpDW_refl]
    have h1 := (Complex.re_le_norm _).trans ((hbh hcbh hξ_pos).2 (by rw [← hLdef]; exact hL1))
    rw [← hLdef] at h1
    have e : E_bh * c ^ (-3 : ℝ) / L ^ 2 = (E_bh * c ^ (-(1 : ℝ))) * (c ^ (-2 : ℝ) * (L ^ (-(3 / 2 : ℝ)) * L ^ (-(1 / 2 : ℝ)))) := by
      have e1 : c ^ (-3 : ℝ) = c ^ (-(1 : ℝ)) * c ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hc0]; norm_num
      have e2 : (L ^ 2)⁻¹ = L ^ (-(3 / 2 : ℝ)) * L ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hL_pos, show -(3 / 2 : ℝ) + -(1 / 2) = -(2 : ℝ) by norm_num,
          Real.rpow_neg hL_pos.le, Real.rpow_two]
      rw [div_eq_mul_inv, e1, e2]; ring
    have hLh : L ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    calc _ ≤ E_bh * c ^ (-3 : ℝ) / L ^ 2 := h1
      _ = (E_bh * c ^ (-(1 : ℝ))) * (c ^ (-2 : ℝ) * (L ^ (-(3 / 2 : ℝ)) * L ^ (-(1 / 2 : ℝ)))) := e
      _ ≤ (K1 * uctAlphaFl / 128) * Ψ := by
          have hnn : 0 ≤ c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ)) := hΨ_pos.le
          have hE0 : 0 ≤ E_bh * c ^ (-(1 : ℝ)) := by positivity
          calc (E_bh * c ^ (-(1 : ℝ))) * (c ^ (-2 : ℝ) * (L ^ (-(3 / 2 : ℝ)) * L ^ (-(1 / 2 : ℝ))))
              = (E_bh * c ^ (-(1 : ℝ))) * ((c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ))) * L ^ (-(1 / 2 : ℝ))) := by ring
            _ ≤ (E_bh * c ^ (-(1 : ℝ))) * ((c ^ (-2 : ℝ) * L ^ (-(3 / 2 : ℝ))) * 1) := by gcongr
            _ = (E_bh * c ^ (-(1 : ℝ))) * Ψ := by simp only [Ψ]; ring
            _ ≤ (K1 * uctAlphaFl / 128) * Ψ := mul_le_mul_of_nonneg_right hEf hΨ_pos.le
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
  have hpos128 : 0 < K1 * uctAlphaFl / 128 * Ψ := by positivity
  have hdens_pos : 0 < normDensity (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1)
      (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c ξ := by
    rw [hsplit, hns1, hns2]
    have hcore' : K1 * uctAlphaFl / 128 * Ψ * 4 ≤ warpMainNoRightDensityK .ce h (-1) c ξ +
        warpRightTailDensityK .ce h (-1) c ξ + warpLeftTailDensityK .ce h (-1) c ξ +
        normDensity (bumpDW c (cePhysBump χ h c K1)) c ξ := by linarith only [hcore]
    linarith only [hcore', hG, hfl_term, hfl_refl, hbump_refl, hpos128]
  exact ⟨hdens_pos, ceWnegh_admissF_pos h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) hc2
    hΔ hw_adm hg_adm hflM_adm hflR_adm hbM_adm hbR_adm hdens_pos⟩

/-- info: 'FormalResearch.SignUncertainty.fct_ce_negh_far_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_negh_far_pos

end FormalResearch.SignUncertainty
