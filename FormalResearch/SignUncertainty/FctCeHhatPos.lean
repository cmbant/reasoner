/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctBhatInv
public import FormalResearch.SignUncertainty.FctHhatCurvAbsorb
public import FormalResearch.SignUncertainty.FctHhatAmpReg
public import FormalResearch.SignUncertainty.FctHhatMidDual
public import FormalResearch.SignUncertainty.FctCEG1Refl
public import FormalResearch.SignUncertainty.FctWarpAdmissCEEdge
public import FormalResearch.SignUncertainty.FctSplittingLogLog
public import FormalResearch.SignUncertainty.FctSplittingRest
public import FormalResearch.SignUncertainty.FctHhatDQuad
public import FormalResearch.SignUncertainty.FctTau0Global

/-!
# Cohn--Elkies `ĥ_c` positivity on the transition, macroscopic, and far bands (`fct:ce-band`, `¾ δ_L ≤ L`)

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, proof of Proposition FCT.8 (`fct:ce-band`),
paragraph "Band and Airy-window positivity of `ĥ_c`", items "Transition and macroscopic band" and "Far band".

* `ceWhat`: total Fourier-side multiplier `W̃_{ĥ_c}(ζ) := -W̃_{-h_c}(1 - ζ)` (`(fct:Wce-hhat)`), the reflection
  and negation of `ceWnegh` with the CE `g₁` multiplier `ctWg1K .ce (-1)`.
* `ctWwarpK_ce_admissible_uncond`: unconditional `StripAdmissFullData (1 / 2)` for `ctWwarpK .ce` (combining
  `ctWwarpK_ce_admissible`, `fctSplitting_uncondK`, `fctDcomp_compDataK`, `fctDcomp_quadK`, and
  `fctWarp_far_of_restK`).
* `ceWhat_stripAdmissFull` & `normDensity_ceWhat_split`: unconditional admissibility and six-summand linear
  density splitting of `ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c)`.
* `hhatIoscD_exp_decay`: super-exponential decay `e^L I_osc^{ĥ,D^{CE}}(L̃) ≤ C_dec I_fl(L)` on `L ≥ 1`
  (combining `tau0_ge_exp`, `uctIoscH_decay`, and `vTotal_bounds`), used to absorb the corrected saddle error
  `c⁻² e^L I_osc^{ĥ,D^{CE}}(L̃)` of `FctHhatMacStmt` into `K₃ c⁻² I_fl(L)`.
* `hhat_trans_dual_gap`: transition-zone dual gap `c⁻¹ γ(L̃)(I_fl^{ĥ}(L̃) - I_osc^{ĥ,D^{CE}}(L̃)) ≥ c_gap c^{-5/4}`
  on `¾ δ_L ≤ L ≤ 3 δ_L` (via `hhatIoscD_ratio_le` and `fct_comp_D_part1`).
* `ceWhat_refl_errors_bound`: unified `O((K_d + K_0 + 1 + K_1) c^{-1/8} · c⁻² I_fl(L))` upper bound on the
  three reflected error terms (`-d W̃_ĥ^{g_1}`, `-η₀ W_{pos}(c^{1/3}(1-ζ))`, `-c^{-1/3} B̂_{-h}(c(1-ζ))`)
  and nonnegativity of `+η_ĥ W_{pos}(c^{1/3} ζ)` for all `L ≥ ¾ δ_L`.
* Headline positivity theorems (all unconditional on admissibility):
  - `fct_ce_hhat_trans_pos`: transition zone `¾ δ_L ≤ L ≤ 3 δ_L`;
  - `fct_ce_hhat_mac_pos`: macroscopic band `3 δ_L ≤ L ≤ ¼ log c` (with `K₁, K₃` depending only on `χ, K₄, h`);
  - `fct_ce_hhat_far_pos`: far band `¼ log c ≤ L`;
  - `fct_ce_hhat_upper_bands_pos`: combined positivity on all `¾ δ_L ≤ L` (both `normDensity` and `admissF`).

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-! ### 1. Total Fourier-side multiplier `ceWhat`, admissibility, and linear density splitting -/

/-- Total Cohn--Elkies Fourier-side multiplier `W̃_{ĥ_c}(ζ) := -W̃_{-h_c}(1 - ζ)` of `(fct:Wce-hhat)`,
formed by reflecting and negating `ceWnegh` with `Wg1 = ctWg1K .ce (-1)`. -/
noncomputable def ceWhat {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4)
    (B_negh B_hat : ℝ → ℝ) (c Kfl K0 K2 d : ℝ) (ζ : ℂ) : ℂ :=
  -ceWnegh h (ctWg1K .ce (-1)) B_negh B_hat c Kfl K0 K2 d (1 - ζ)

lemma ceWhat_eq_sum {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4)
    (B_negh B_hat : ℝ → ℝ) (c Kfl K0 K2 d : ℝ) (ζ : ℂ) :
    ceWhat h B_negh B_hat c Kfl K0 K2 d ζ =
      (((((-ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c (1 - ζ)) +
          ((-d : ℝ) : ℂ) * ceWg1Hat (-1) c ζ) +
        ((K2 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c ζ) +
        ((-(K0 * c ^ (-(4 / 3 : ℝ))) : ℝ) : ℂ) * ctWflRefl Kfl c ζ) +
        bumpDW c B_hat ζ) +
        ((-1 : ℝ) : ℂ) * bumpDW c B_negh (1 - ζ) := by
  unfold ceWhat ceWnegh ceWg1Hat ctWflRefl
  rw [sub_sub_cancel]
  push_cast
  ring

/-- Unconditional `StripAdmissFullData (1 / 2)` and `CompData` for the CE warp multiplier `ctWwarpK .ce`. -/
theorem ctWwarpK_ce_admissible_uncond {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      StripAdmissFullData (1 / 2 : ℝ)
        (ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c) ∧
      CompData (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c) := by
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  have hD := fctDescent_uncondK .ce hK4 h
  obtain ⟨cΦ, hΦ⟩ := fctSplitting_uncondK .ce hK4 h
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  have hα : ∃ Kα c₀ : ℝ, ∀ ε c : ℝ, kindEps .ce ε → c₀ ≤ c → |fctWarpAlphaK .ce h ε c| ≤ Kα * c ^ (-(2 / 3 : ℝ)) :=
    ⟨Cz, cz, fun ε c hε' hc => (hCz ε c hε' hc).2⟩
  obtain ⟨cDc, hDc⟩ := fctDcomp_compDataK .ce hK4 hα
  obtain ⟨Mq, cDq, hDq⟩ := fctDcomp_quadK .ce hK4 hα
  obtain ⟨cfar, hfar⟩ := fctWarp_far_of_restK .ce hK4 hD
  refine ⟨max (max (max cΦ cDc) (max cDq cfar)) 1, le_max_right _ _, fun {c} hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcΦ, hcDc⟩, ⟨hcDq, hcfar⟩⟩, hc1⟩ := hc
  have hΦc := hΦ (-1) c hε hcΦ
  have hDcc := hDc (-1) c hε hcDc
  have hDqc : ∃ M : ℝ, ∀ ζ ∈ closedStrip,
      ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c ζ - 1‖ ≤ M * ‖1 - ζ‖ ^ 2 :=
    ⟨Mq, fun ζ hζ => (hDq (-1) c hε hcDq ζ hζ).2⟩
  have hfarc := hfar (-1) c hε hcfar
  exact ⟨ctWwarpK_ce_admissible hc1 hΦc hDcc hDqc hfarc, hDcc⟩

/-- Normalised density of the reflected CE warp seed `-ctWwarpK .ce ... (1 - ζ)` equals `(hhatWarpC h c L).re`. -/
lemma normDensity_ceWwarpHat_eq_hhatWarpC {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) {c ξ : ℝ}
    (hc : 0 < c) (hξ : 0 < ξ) (hD : CompData (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c)) :
    normDensity
        (fun ζ => -ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c (1 - ζ))
        c ξ =
      (hhatWarpC h c (Real.log (π ^ 2 * ξ))).re := by
  have hedge : ∀ τ : ℝ,
      mellinK0 c ((τ : ℂ) * Complex.I) ξ *
          (-ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c
            (1 - (τ : ℂ) * Complex.I)) =
        ((π ^ 2 / 4 * |uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((c * edgePhi (Real.log (π ^ 2 * ξ)) τ - outerTheta (-1) τ : ℝ) : ℂ)) *
          hhatAmpCE h c τ * regSqrt (1 / c) τ := by
    intro τ
    have hcl : (1 - (τ : ℂ) * Complex.I) ∈ closedStrip := ⟨by simp, by simp⟩
    rw [ctWwarpK_ce_eq_neg_whatMul hc hD hcl, sub_sub_cancel, neg_neg]
    exact whatMul_edge hc (fctPhiHatK .ce h (-1) c) (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c) hξ τ
  have hm := uctHnormCE_eq_mellin (L := Real.log (π ^ 2 * ξ)) hc
    (W := fun ζ => -ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c (1 - ζ))
    (A := hhatAmpCE h c) hedge
  unfold normDensity hhatWarpC
  rw [← Complex.re_ofReal_mul, hm]

/-- Normalised density of `ceWg1Hat (-1) c` equals `(ceG1HatDens c L).re`. -/
lemma normDensity_ceWg1Hat_eq {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    normDensity (ceWg1Hat (-1) c) c ξ = (ceG1HatDens c (Real.log (π ^ 2 * ξ))).re := by
  unfold normDensity
  rw [← Complex.re_ofReal_mul, ceG1HatDens_eq_mellin (-1) hc hξ]

/-- Unconditional `StripAdmissFullData (1 / 2)` and six-summand linear density splitting of `ceWhat`. -/
lemma ceWhat_admiss_and_split {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) (K1 K3 : ℝ) :
    ∃ c₀ : ℝ, 8 ≤ c₀ ∧ ∀ {Kfl c : ℝ} (K0 K2 d : ℝ), 0 < Kfl → 0 ≤ K1 → c₀ ≤ c →
      StripAdmissFullData (1 / 2 : ℝ)
        (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) ∧
      ∀ {ξ : ℝ}, 0 < ξ →
        let L := Real.log (π ^ 2 * ξ)
        normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c ξ =
          (hhatWarpC h c L).re - d * (ceG1HatDens c L).re +
          K2 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflMain Kfl c) c ξ -
          K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c ξ +
          normDensity (bumpDW c (ceHhatBump χ h K1 K3 c)) c ξ -
          normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c ξ := by
  obtain ⟨cw, hcw1, hwadm⟩ := ctWwarpK_ce_admissible_uncond hK4 h
  obtain ⟨cb, hcb2, hbadm⟩ := ceHhatBump_stripAdmissFull hχ hK4 h K1 K3
  have hwz := fctWarpZeroK_of_solve .ce h
  have hnf := fctNinvK_half_two .ce (fctDescent_uncondK .ce hK4 h)
  obtain ⟨cd, _, _, _, _, _, _, M_B0, M_BK, _, _, _, _, K_B,
    _, _, _, _, _, _, _, hMB0, hMBK, _, hdec⟩ :=
    physBump_decompK .ce hχ hK4 (fctNinvK .ce h) hwz hnf
  refine ⟨max (max (max cw cb) cd) 8, le_max_right _ _, fun {Kfl c} K0 K2 d hKfl hK1 hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcw', hcb'⟩, hcd'⟩, hc8⟩ := hc
  have hc1 : 1 ≤ c := by linarith only [hc8]
  have hc0 : 0 < c := by linarith only [hc8]
  obtain ⟨hw_orig, hD_comp⟩ := hwadm hcw'
  have hw_hat : StripAdmissFullData (1 / 2 : ℝ)
      (fun ζ => -ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c (1 - ζ)) := by
    have h1 := hw_orig.reflect.smul_real (-1)
    have heq : (fun ζ => ((-1 : ℝ) : ℂ) * ctWwarpK .ce (fctPhiHatK .ce h)
        (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c (1 - ζ)) =
        (fun ζ => -ctWwarpK .ce (fctPhiHatK .ce h)
          (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c (1 - ζ)) := by
      funext ζ; push_cast; ring
    rwa [heq] at h1
  have hg_hat : StripAdmissFullData (1 / 2 : ℝ) (ceWg1Hat (-1) c) := by
    have h1 := (ctWg1K_ce_admissible (-1) hc0).reflect.smul_real (-1)
    have heq : (fun ζ => ((-1 : ℝ) : ℂ) * ctWg1K .ce (-1) c (1 - ζ)) = ceWg1Hat (-1) c := by
      funext ζ; unfold ceWg1Hat; push_cast; ring
    rwa [heq] at h1
  have hflM := ctWflMain_stripAdmissFull hKfl hc8
  have hflR := ctWflRefl_stripAdmissFull hKfl hc8
  have hbH := (hbadm hcb').1
  have hdec_c := hdec K1 (-1) c hK1 rfl hcd'
  obtain ⟨_, _, _, hδ0, hδ1, hδ32, _, _, _, _, _⟩ := hdec_c.1
  have hprof_p := hdec_c.2.2.2.2.2.2.2.2
  have hMp : 0 ≤ M_B0 + M_BK * K1 * c⁻¹ := by positivity
  have hbP_refl : StripAdmissFullData (1 / 2 : ℝ) (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) :=
    (bump_stripAdmissFull (b := 3 / 2) (by norm_num) le_rfl K_B hδ0 hδ1 hδ32 hMp hc0 hprof_p).reflect
  have hcongr : ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d = fun ζ =>
      (((((-ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c (1 - ζ)) +
          ((-d : ℝ) : ℂ) * ceWg1Hat (-1) c ζ) +
        ((K2 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c ζ) +
        ((-(K0 * c ^ (-(4 / 3 : ℝ))) : ℝ) : ℂ) * ctWflRefl Kfl c ζ) +
        bumpDW c (ceHhatBump χ h K1 K3 c) ζ) +
        ((-1 : ℝ) : ℂ) * bumpDW c (cePhysBump χ h c K1) (1 - ζ) :=
    funext (ceWhat_eq_sum h _ _ c Kfl K0 K2 d)
  have h12 := hw_hat.add (hg_hat.smul_real (-d))
  have h123 := h12.add (hflM.smul_real (K2 * c ^ (-(4 / 3 : ℝ))))
  have h1234 := h123.add (hflR.smul_real (-(K0 * c ^ (-(4 / 3 : ℝ)))))
  have h12345 := h1234.add hbH
  have htot := h12345.add (hbP_refl.smul_real (-1))
  refine ⟨hcongr ▸ htot, fun {ξ} hξ => ?_⟩
  rw [hcongr, normDensity_add hc1 hξ h12345 (hbP_refl.smul_real (-1)),
    normDensity_add hc1 hξ h1234 hbH,
    normDensity_add hc1 hξ h123 (hflR.smul_real (-(K0 * c ^ (-(4 / 3 : ℝ))))),
    normDensity_add hc1 hξ h12 (hflM.smul_real (K2 * c ^ (-(4 / 3 : ℝ)))),
    normDensity_add hc1 hξ hw_hat (hg_hat.smul_real (-d)),
    normDensity_smul_real, normDensity_smul_real, normDensity_smul_real, normDensity_smul_real,
    normDensity_ceWwarpHat_eq_hhatWarpC h hc0 hξ hD_comp,
    normDensity_ceWg1Hat_eq hc0 hξ]
  ring

/-! ### 2. Super-exponential decay of `e^L I_osc^{ĥ,D}(L̃)` on `L ≥ 1` -/

/-- Super-exponential decay of the oscillatory datum for `L ≥ 1`:
`e^L * I_osc^{ĥ,D^{CE}}(L - θ₁⁻/c) ≤ C_dec * I_fl(L)`, with `C_dec, c₀` depending only on `K₄, h`. -/
theorem hhatIoscD_exp_decay {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ C_dec c₀ : ℝ, 0 ≤ C_dec ∧ 2 ≤ c₀ ∧ ∀ {c L : ℝ}, c₀ ≤ c → 1 ≤ L →
      Real.exp L * hhatIoscD h c (L - physShift (-1) c) ≤ C_dec * uctIfl L := by
  obtain ⟨τv, hτv, hvb⟩ := vTotal_bounds StripKernelChoice.ce
  obtain ⟨Mv, hMv0, hvbd⟩ := hvb K4 hK4
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨cv, _, hcv⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4) (η := τv) (by norm_num) hτv
  obtain ⟨cα, _, hcα⟩ := FctSym.exists_rpow_neg_le (p := 1 / 6) (η := 1 / (|Cz| + 1)) (by norm_num) (by positivity)
  obtain ⟨Kθ, hKθ⟩ := ctTheta1_bound
  have hKθ0 : 0 ≤ Kθ := (abs_nonneg _).trans (hKθ (-1))
  have hαfl : 0 < uctAlphaFl := uctAlphaFl_pos
  set C_dec : ℝ := Real.exp Mv * uctAlphaOsc * π ^ 2 * 2 * 384 / uctAlphaFl with hCdec
  have hCdec0 : 0 ≤ C_dec := by rw [hCdec]; unfold uctAlphaOsc; positivity
  refine ⟨C_dec, max (max (max cz cv) (max cα (4 * Kθ + 1))) 2, hCdec0, le_max_right _ _, fun {c L} hc hL1 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcz', hcv'⟩, ⟨hcα', hcθ⟩⟩, hc2⟩ := hc
  have hc0 : 0 < c := by linarith only [hc2]
  have hc1 : 1 ≤ c := by linarith only [hc2]
  have hL0 : 0 < L := by linarith only [hL1]
  set s := physShift (-1) c with hsdef
  have hs_abs : |s| ≤ 1 / 4 := by
    unfold physShift at hsdef
    rw [hsdef, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    have := hKθ (-1)
    linarith only [this, hcθ]
  set u : ℝ := L - s with hudef
  have hu34 : 3 / 4 ≤ u := by linarith only [hL1, (abs_le.mp hs_abs).2]
  have hu0 : 0 < u := by linarith only [hu34]
  set τ : ℝ := tau0 u with hτdef
  have hτ0 : 0 < τ := tau0_pos hu0
  have hτ_exp : 2 / π * (Real.exp u - 1) ≤ τ := tau0_ge_exp hu0
  have heu2 : 2 ≤ Real.exp u := by
    have h1 := Real.sum_le_exp_of_nonneg hu0.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at h1
    nlinarith only [h1, hu34]
  have hπτ_ge_eu : Real.exp u ≤ π * τ := by
    have h1 : 2 * (Real.exp u - 1) ≤ π * τ := by
      have := mul_le_mul_of_nonneg_left hτ_exp Real.pi_pos.le
      have e : π * (2 / π * (Real.exp u - 1)) = 2 * (Real.exp u - 1) := by field_simp
      linarith only [this, e]
    linarith only [h1, heu2]
  have hτ_half : 1 / 2 ≤ τ := by
    have : 2 ≤ π * τ := by linarith only [heu2, hπτ_ge_eu]
    nlinarith only [this, Real.pi_lt_four, hτ0]
  have heu_ge_eL : 1 / 2 * Real.exp L ≤ Real.exp u := by
    have hs1 : Real.exp (-s) ≥ 1 / 2 := by
      have h1 : Real.exp s ≤ 2 := by
        have h1' : Real.exp s ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (abs_le.mp hs_abs).2
        have h2' : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        have h3' : Real.exp 1 < 16 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h4' : 0 < Real.exp (1 / 4) := Real.exp_pos _
        by_contra hgt
        push Not at hgt
        have h5' : (2 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 :=
          pow_lt_pow_left₀ (lt_of_lt_of_le hgt h1') (by norm_num) (by decide)
        nlinarith only [h2', h3', h5']
      rw [Real.exp_neg]
      rw [ge_iff_le, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos s)]
      exact h1
    rw [hudef, sub_eq_add_neg, Real.exp_add]
    nlinarith only [hs1, Real.exp_pos L]
  have hπτ_ge_eL : 1 / 2 * Real.exp L ≤ π * τ := heu_ge_eL.trans hπτ_ge_eu
  -- Uniform bound on `exp(vTotal)`
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hτ₁4 : τ₁ ^ 4 * c = 1 := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hc0.ne']
  have hα_le : |fctWarpAlphaK .ce h (-1) c| ≤ τ₁ ^ 2 := by
    have hα1 := (hCz (-1) c (by simp [kindEps]) hcz').2
    have hsplit : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * τ₁ ^ 2 := by
      rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; congr 1; norm_num
    have hsmall : Cz * c ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      calc Cz * c ^ (-(1 / 6 : ℝ)) ≤ |Cz| * c ^ (-(1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self Cz) (Real.rpow_nonneg hc0.le _)
        _ ≤ |Cz| * (1 / (|Cz| + 1)) := mul_le_mul_of_nonneg_left (hcα c hcα') (abs_nonneg _)
        _ ≤ 1 := by rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; linarith
    rw [hsplit, ← mul_assoc] at hα1
    exact hα1.trans (by nlinarith [sq_nonneg τ₁])
  have hvle : Real.exp (vTotal StripKernelChoice.ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁ τ) ≤ Real.exp Mv := by
    refine Real.exp_le_exp.mpr ?_
    have hv := (abs_le.mp ((hvbd hc0 hτ₁0 (hcv c hcv') hτ₁4 hα_le).2.1 τ)).2
    have hsq : τ₁ ^ 2 ≤ 1 := pow_le_one₀ hτ₁0.le hτ₁1
    nlinarith only [hv, hsq, hMv0]
  -- Decay of `uctIoscH u`: `((1 + τ²)/τ) e^{-πτ} ≤ 2 e^{-(1/4) e^L}`
  have hdec := uctIoscH_decay hu0
  rw [← hτdef] at hdec
  have hrat_tau : (1 + τ ^ 2) / τ ≤ 2 * (1 + τ) := by
    rw [div_le_iff₀ hτ0]
    nlinarith only [hτ_half, sq_nonneg τ, hτ0]
  have h1t_exp : (1 + τ) * Real.exp (-(π / 2 * τ)) ≤ 1 := by
    have h1 : 1 + τ ≤ Real.exp (π / 2 * τ) :=
      (by nlinarith only [Real.pi_gt_three, hτ0] : 1 + τ ≤ π / 2 * τ + 1).trans (Real.add_one_le_exp _)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(π / 2 * τ))).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have hexp_split : Real.exp (-(π * τ)) = Real.exp (-(π / 2 * τ)) * Real.exp (-(π / 2 * τ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hosc_eL : uctIoscH u ≤ uctAlphaOsc * π ^ 2 * 2 * Real.exp (-(1 / 4 * Real.exp L)) := by
    have hαo : 0 ≤ uctAlphaOsc := by unfold uctAlphaOsc; positivity
    have he2 : Real.exp (-(π / 2 * τ)) ≤ Real.exp (-(1 / 4 * Real.exp L)) :=
      Real.exp_le_exp.mpr (by linarith only [hπτ_ge_eL])
    calc uctIoscH u ≤ uctAlphaOsc * π ^ 2 * ((1 + τ ^ 2) / τ) * Real.exp (-(π * τ)) := hdec
      _ ≤ uctAlphaOsc * π ^ 2 * (2 * (1 + τ)) * (Real.exp (-(π / 2 * τ)) * Real.exp (-(π / 2 * τ))) := by
            rw [hexp_split]; gcongr
      _ = uctAlphaOsc * π ^ 2 * 2 * ((1 + τ) * Real.exp (-(π / 2 * τ))) * Real.exp (-(π / 2 * τ)) := by ring
      _ ≤ uctAlphaOsc * π ^ 2 * 2 * 1 * Real.exp (-(1 / 4 * Real.exp L)) := by gcongr
      _ = uctAlphaOsc * π ^ 2 * 2 * Real.exp (-(1 / 4 * Real.exp L)) := by ring
  -- Absorb `L^{3/2} * e^L * e^{-(1/4) e^L} ≤ 384`
  have hL32_le : L ^ (3 / 2 : ℝ) ≤ Real.exp L ^ 2 := by
    have h1 : L ^ (3 / 2 : ℝ) ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 : L ^ (2 : ℝ) = L ^ 2 := by norm_cast
    have h3 : L ≤ Real.exp L := by linarith only [Real.add_one_le_exp L]
    exact h1.trans (h2 ▸ pow_le_pow_left₀ hL0.le h3 2)
  have hcube_exp : Real.exp L ^ 3 * Real.exp (-(1 / 4 * Real.exp L)) ≤ 384 := by
    have h1 := Real.pow_div_factorial_le_exp (1 / 4 * Real.exp L) (by positivity) 3
    have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac, div_le_iff₀ (by norm_num)] at h1
    have h2 : Real.exp L ^ 3 ≤ 384 * Real.exp (1 / 4 * Real.exp L) := by
      have e : (1 / 4 * Real.exp L) ^ 3 = Real.exp L ^ 3 / 64 := by ring
      rw [e] at h1; linarith only [h1]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(1 / 4 * Real.exp L))).le
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h3
  have hL_eL_exp : Real.exp L * Real.exp (-(1 / 4 * Real.exp L)) ≤ 384 * L ^ (-(3 / 2 : ℝ)) := by
    have hL32_pos : 0 < L ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, le_div_iff₀ hL32_pos]
    calc Real.exp L * Real.exp (-(1 / 4 * Real.exp L)) * L ^ (3 / 2 : ℝ)
        ≤ Real.exp L * Real.exp (-(1 / 4 * Real.exp L)) * Real.exp L ^ 2 := by gcongr
      _ = Real.exp L ^ 3 * Real.exp (-(1 / 4 * Real.exp L)) := by ring
      _ ≤ 384 := hcube_exp
  -- Combine
  have hIosc_nn : 0 ≤ uctIoscH u := uctIoscH_nonneg hu0
  have hD_le : hhatIoscD h c u ≤ Real.exp Mv * (uctAlphaOsc * π ^ 2 * 2 * Real.exp (-(1 / 4 * Real.exp L))) := by
    unfold hhatIoscD
    rw [← hτ₁def, ← hτdef]
    exact mul_le_mul hvle hosc_eL hIosc_nn (Real.exp_pos Mv).le
  calc Real.exp L * hhatIoscD h c u
      ≤ Real.exp L * (Real.exp Mv * (uctAlphaOsc * π ^ 2 * 2 * Real.exp (-(1 / 4 * Real.exp L)))) :=
        mul_le_mul_of_nonneg_left hD_le (Real.exp_pos L).le
    _ = Real.exp Mv * uctAlphaOsc * π ^ 2 * 2 * (Real.exp L * Real.exp (-(1 / 4 * Real.exp L))) := by ring
    _ ≤ Real.exp Mv * uctAlphaOsc * π ^ 2 * 2 * (384 * L ^ (-(3 / 2 : ℝ))) := by
        gcongr; unfold uctAlphaOsc; positivity
    _ = C_dec * uctIfl L := by
        unfold uctIfl; rw [hCdec]; field_simp [hαfl.ne']

/-- info: 'FormalResearch.SignUncertainty.hhatIoscD_exp_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatIoscD_exp_decay

/-! ### 3. Transition-zone dual gap (`¾ δ_L ≤ L ≤ 3 δ_L`) -/

/-- Helper: `physGamma c (physShift (-1) c) L ∈ [1 / 2, 1]` and `L / 2 ≤ L - physShift (-1) c ≤ 2 * L`
for all `L ≥ 3 / 4 * physDelta c` and `c ≥ c₀`. -/
private lemma hhat_gamma_shift_bounds :
    ∃ a₀ a₁ c₀ : ℝ, 0 < a₀ ∧ 0 < a₁ ∧ 60 ≤ c₀ ∧ ∀ {c L : ℝ}, c₀ ≤ c → 3 / 4 * physDelta c ≤ L →
      let s := physShift (-1) c
      let u := L - s
      a₀ * c ^ (-(1 / 2 : ℝ)) ≤ physDelta c ∧ physDelta c ≤ a₁ * c ^ (-(1 / 2 : ℝ)) ∧
      |s| ≤ (3 / 8 * a₀) * c ^ (-(1 / 2 : ℝ)) ∧ |s| ≤ 1 / 4 ∧
      L / 2 ≤ u ∧ u ≤ 2 * L ∧ (3 / 8 * a₀) * c ^ (-(1 / 2 : ℝ)) ≤ u ∧
      1 / 2 ≤ physGamma c s L ∧ physGamma c s L ≤ 1 := by
  obtain ⟨a₀, a₁, cδ, ha₀, ha₁, _, hδb⟩ := physDelta_bounds
  obtain ⟨Kθ, hKθ⟩ := ctTheta1_bound
  have hKθ0 : 0 ≤ Kθ := (abs_nonneg _).trans (hKθ (-1))
  obtain ⟨c1, _, hc1⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2) (η := (3 / 8 * a₀) / (Kθ + 1)) (by norm_num) (by positivity)
  set Cg : ℝ := (5 * π ^ 2 / 96) * (3 / 8 * a₀) ^ (-3 : ℝ) with hCg
  obtain ⟨c2, _, hc2⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2) (η := 1 / (2 * (Cg + 1))) (by norm_num) (by positivity)
  refine ⟨a₀, a₁, max (max (max cδ c1) (max c2 (4 * Kθ + 1))) 60, ha₀, ha₁, le_max_right _ _, fun {c L} hc h34 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcδ', hc1'⟩, ⟨hc2', hcθ'⟩⟩, hc60⟩ := hc
  have hc0 : 0 < c := by linarith only [hc60]
  have hδ_lo : a₀ * c ^ (-(1 / 2 : ℝ)) ≤ physDelta c := (hδb c hcδ').1
  have hδ_hi : physDelta c ≤ a₁ * c ^ (-(1 / 2 : ℝ)) := (hδb c hcδ').2
  have hL_lo : (3 / 4 * a₀) * c ^ (-(1 / 2 : ℝ)) ≤ L := by linarith only [h34, hδ_lo]
  set s := physShift (-1) c with hsdef
  have hs_abs1 : |s| ≤ (3 / 8 * a₀) * c ^ (-(1 / 2 : ℝ)) := by
    unfold physShift at hsdef
    rw [hsdef, abs_div, abs_of_pos hc0]
    have hsplit : c⁻¹ = c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_neg_one]; norm_num
    rw [div_eq_mul_inv, hsplit, ← mul_assoc]
    have h1 : |ctTheta1 (-1)| * c ^ (-(1 / 2 : ℝ)) ≤ 3 / 8 * a₀ := by
      calc |ctTheta1 (-1)| * c ^ (-(1 / 2 : ℝ))
          ≤ Kθ * ((3 / 8 * a₀) / (Kθ + 1)) :=
            mul_le_mul (hKθ (-1)) (hc1 c hc1') (Real.rpow_pos_of_pos hc0 _).le hKθ0
        _ ≤ 3 / 8 * a₀ := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hc0 _).le
  have hs_abs4 : |s| ≤ 1 / 4 := by
    unfold physShift at hsdef
    rw [hsdef, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    linarith only [hKθ (-1), hcθ']
  have hs_L : |s| ≤ L / 2 := by linarith only [hs_abs1, hL_lo]
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  have hu_lo1 : L / 2 ≤ L - s := by linarith only [(abs_le.mp hs_L).2]
  have hu_hi : L - s ≤ 2 * L := by linarith only [(abs_le.mp hs_L).1, hL0]
  have hu_lo2 : (3 / 8 * a₀) * c ^ (-(1 / 2 : ℝ)) ≤ L - s := by linarith only [hu_lo1, hL_lo]
  have hu0 : 0 < L - s := lt_of_lt_of_le (by positivity) hu_lo2
  have hγ_le1 : physGamma c s L ≤ 1 := by
    unfold physGamma
    have : 0 ≤ (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * (L - s) ^ (-3 : ℝ) := by positivity
    linarith only [this]
  have hγ_ge : 1 / 2 ≤ physGamma c s L := by
    unfold physGamma
    have hu3 : (L - s) ^ (-3 : ℝ) ≤ ((3 / 8 * a₀) * c ^ (-(1 / 2 : ℝ))) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hu_lo2 (by norm_num)
    rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hc0 _).le, ← Real.rpow_mul hc0.le] at hu3
    have hpow : c⁻¹ ^ 2 * c ^ (-(1 / 2 : ℝ) * (-3 : ℝ)) = c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]
      congr 1; norm_num
    have hterm : (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * (L - s) ^ (-3 : ℝ) ≤ Cg * c ^ (-(1 / 2 : ℝ)) := by
      calc (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * (L - s) ^ (-3 : ℝ)
          ≤ (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * ((3 / 8 * a₀) ^ (-3 : ℝ) * c ^ (-(1 / 2 : ℝ) * (-3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hu3 (by positivity)
        _ = Cg * (c⁻¹ ^ 2 * c ^ (-(1 / 2 : ℝ) * (-3 : ℝ))) := by rw [hCg]; ring
        _ = Cg * c ^ (-(1 / 2 : ℝ)) := by rw [hpow]
    have hCg0 : 0 ≤ Cg := by rw [hCg]; positivity
    have hsmall : Cg * c ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      calc Cg * c ^ (-(1 / 2 : ℝ)) ≤ Cg * (1 / (2 * (Cg + 1))) := mul_le_mul_of_nonneg_left (hc2 c hc2') hCg0
        _ ≤ 1 / 2 := by rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith only [hterm, hsmall]
  exact ⟨hδ_lo, hδ_hi, hs_abs1, hs_abs4, hu_lo1, hu_hi, hu_lo2, hγ_ge, hγ_le1⟩

/-- Positive dual-ratio gap on the transition zone `¾ δ_L ≤ L ≤ 3 δ_L`:
`c_gap * c^{-5/4} ≤ c⁻¹ * γ(L̃) * (I_fl^{ĥ}(L̃) - I_osc^{ĥ,D^{CE}}(L̃))`, using `hhatIoscD_ratio_le`. -/
theorem hhat_trans_dual_gap {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ c_gap c₀ : ℝ, 0 < c_gap ∧ 60 ≤ c₀ ∧ ∀ {c L : ℝ}, c₀ ≤ c →
      3 / 4 * physDelta c ≤ L → L ≤ 3 * physDelta c →
      let s := physShift (-1) c
      c_gap * c ^ (-(5 / 4 : ℝ)) ≤
        c⁻¹ * physGamma c s L * (uctIflHhat (L - s) - hhatIoscD h c (L - s)) := by
  obtain ⟨a₀, a₁, cg0, ha₀, ha₁, hcg60, hgs⟩ := hhat_gamma_shift_bounds
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨Kq, hKq0, hquad⟩ := quad_rel
  have hτD_pos : 0 < (fct_comp_D_part1 StripKernelChoice.ce).choose := (fct_comp_D_part1 StripKernelChoice.ce).choose_spec.1
  obtain ⟨τ₀, hτ₀_pos, _, _, _, _, Cv1b, Cv1m, _, _, _, _, _, _, _, _, _, _, _, _, hCv_nn, _, _, _, hpart1⟩ :=
    fct_comp_D_part1 StripKernelChoice.ce
  have hCv1b0 : 0 ≤ Cv1b 0 := (hCv_nn 0).2.2.2.1
  have hCv1m0 : 0 ≤ Cv1m 0 := (hCv_nn 0).2.2.2.2
  set Cex : ℝ := Cv1b 0 + K4 * Cv1m 0 + 4 * |Cz| with hCex
  have hCex0 : 0 ≤ Cex := by rw [hCex]; positivity
  obtain ⟨c1, _, hc1⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4)
    (η := min (min τ₀ (fct_comp_D_part1 StripKernelChoice.ce).choose) (min (1 / 16) (1 / (5 * π))))
    (by norm_num) (lt_min (lt_min hτ₀_pos hτD_pos) (lt_min (by norm_num) (by positivity)))
  obtain ⟨c2, _, hc2⟩ := FctSym.exists_rpow_neg_le (p := 1 / 6) (η := 1 / (|Cz| + 1)) (by norm_num) (by positivity)
  obtain ⟨c3, _, hc3⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2)
    (η := min (π ^ 2 / (24 * (16 * Kq + 1))) (1 / (4 * a₁ + 1)))
    (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨c4, _, hc4⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4)
    (η := min ((3 / 8 * a₀) / (60 * (Cex + 1))) (1 / (Cex + 1)))
    (by norm_num) (lt_min (by positivity) (by positivity))
  have hαh : 0 < uctAlphaHhat := uctAlphaHhat_pos
  set c_gap : ℝ := (1 / 2) * (uctAlphaHhat / 90) * (3 / 8 * a₀) ^ (1 / 2 : ℝ) with hcgap
  have hcgap0 : 0 < c_gap := by rw [hcgap]; positivity
  refine ⟨c_gap, max (max (max cg0 cz) (max c1 c2)) (max c3 c4), hcgap0,
    le_trans hcg60 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun {c L} hc h34 hL3 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcg', hcz'⟩, ⟨hc1', hc2'⟩⟩, ⟨hc3', hc4'⟩⟩ := hc
  have hc60 : 60 ≤ c := hcg60.trans hcg'
  have hc0 : 0 < c := by linarith only [hc60]
  have hc1_le : 1 ≤ c := by linarith only [hc60]
  obtain ⟨hδ_lo, hδ_hi, hs_abs1, _, hu_lo1, hu_hi, hu_lo2, hγ_ge, _⟩ := hgs hcg' h34
  set s := physShift (-1) c with hsdef
  set u := L - s with hudef
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu_lo2
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1_le (by norm_num)
  have hτ₁2_eq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; norm_num
  have hτ₁3_eq : τ₁ ^ 3 = c ^ (-(3 / 4 : ℝ)) := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; norm_num
  have hτ₁4 : τ₁ ^ 4 * c = 1 := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hc0.ne']
  have hτ₁_bd := hc1 c hc1'
  rw [← hτ₁def] at hτ₁_bd
  have hτ₁_τ₀ : τ₁ ≤ τ₀ := (hτ₁_bd.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hτ₁_τD : τ₁ ≤ (fct_comp_D_part1 StripKernelChoice.ce).choose := (hτ₁_bd.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hτ₁_16 : τ₁ ≤ 1 / 16 := (hτ₁_bd.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hτ₁_5π : τ₁ ≤ 1 / (5 * π) := (hτ₁_bd.trans (min_le_right _ _)).trans (min_le_right _ _)
  -- Bound `|α| ≤ |Cz| c^{-2/3} ≤ τ₁²`
  have hα_Cz : |fctWarpAlphaK .ce h (-1) c| ≤ |Cz| * c ^ (-(2 / 3 : ℝ)) :=
    ((hCz (-1) c (by simp [kindEps]) hcz').2).trans (mul_le_mul_of_nonneg_right (le_abs_self Cz) (Real.rpow_nonneg hc0.le _))
  have hα_le : |fctWarpAlphaK .ce h (-1) c| ≤ τ₁ ^ 2 := by
    have hsplit : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * τ₁ ^ 2 := by
      rw [hτ₁2_eq, ← Real.rpow_add hc0]; congr 1; norm_num
    have hsmall : |Cz| * c ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      calc |Cz| * c ^ (-(1 / 6 : ℝ)) ≤ |Cz| * (1 / (|Cz| + 1)) := mul_le_mul_of_nonneg_left (hc2 c hc2') (abs_nonneg _)
        _ ≤ 1 := by rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; linarith only [abs_nonneg Cz]
    rw [hsplit, ← mul_assoc] at hα_Cz
    exact hα_Cz.trans (mul_le_of_le_one_left (sq_nonneg τ₁) hsmall)
  -- Prove `τ = tau0 u ≤ 2 τ₁`
  set τ : ℝ := tau0 u with hτdef
  have hτ0 : 0 < τ := tau0_pos hu0
  have hτ_le_2τ₁ : τ ≤ 2 * τ₁ := by
    have hδ_le_quad : physDelta c ≤ (π ^ 2 / 12) * τ₁ ^ 2 := by
      have hlt := ceEll_lt_sq_div_three (show 0 < π * τ₁ / 2 by positivity)
      have heq : (π * τ₁ / 2) ^ 2 / 3 = (π ^ 2 / 12) * τ₁ ^ 2 := by ring
      unfold physDelta uctM
      rw [← hτ₁def]; linarith only [hlt, heq]
    have hq2 := (hquad (show 0 < 2 * τ₁ by positivity) (by linarith only [hτ₁_16])).1
    have hK_small : Kq * (2 * τ₁) ^ 4 ≤ (π ^ 2 / 24) * τ₁ ^ 2 := by
      have h1 : τ₁ ^ 2 ≤ π ^ 2 / (24 * (16 * Kq + 1)) := by
        rw [hτ₁2_eq]; exact (hc3 c hc3').trans (min_le_left _ _)
      have h2 : 16 * Kq * τ₁ ^ 2 ≤ π ^ 2 / 24 := by
        calc 16 * Kq * τ₁ ^ 2 ≤ 16 * Kq * (π ^ 2 / (24 * (16 * Kq + 1))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ π ^ 2 / 24 := by
              rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith only [sq_nonneg π, hKq0]
      have h3 : Kq * (2 * τ₁) ^ 4 = (16 * Kq * τ₁ ^ 2) * τ₁ ^ 2 := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg τ₁)
    have hm2_ge : (7 / 2) * physDelta c ≤ uctM (2 * τ₁) := by
      have h1 := (abs_le.mp hq2).1
      have h2 : (7 / 2) * ((π ^ 2 / 12) * τ₁ ^ 2) ≤ (π ^ 2 / 12) * (2 * τ₁) ^ 2 - (π ^ 2 / 24) * τ₁ ^ 2 := by
        nlinarith only [sq_nonneg π, sq_nonneg τ₁]
      linarith only [h1, hK_small, h2, hδ_le_quad]
    have hu_le_72 : u ≤ (7 / 2) * physDelta c := by
      have h1 : |s| ≤ (1 / 2) * physDelta c := by
        have hpos : 0 ≤ a₀ * c ^ (-(1 / 2 : ℝ)) := by positivity
        linarith only [hs_abs1, hδ_lo, hpos]
      have h2 := (abs_le.mp h1).1
      linarith only [hL3, h2]
    have hu_le_m2 : uctM τ ≤ uctM (2 * τ₁) := by
      have htu : uctM τ = u := by rw [hτdef]; unfold uctM; exact ceEll_tau0 hu0
      rw [htu]
      exact hu_le_72.trans hm2_ge
    by_contra hgt
    push Not at hgt
    have := uctM_strictMonoOn (mem_Ioi.mpr (by positivity : 0 < 2 * τ₁)) (mem_Ioi.mpr hτ0) hgt
    linarith only [hu_le_m2, this]
  -- Apply `hhatIoscD_ratio_le`
  have hy5 : π * τ / 2 ≤ 1 / 5 := by
    have h1 : π * τ / 2 ≤ π * τ₁ := by nlinarith only [hτ_le_2τ₁, Real.pi_pos]
    have h2 : π * τ₁ ≤ 1 / 5 := by
      calc π * τ₁ ≤ π * (1 / (5 * π)) := mul_le_mul_of_nonneg_left hτ₁_5π Real.pi_pos.le
        _ = 1 / 5 := by field_simp [Real.pi_pos.ne']
    linarith only [h1, h2]
  have hrat := hhatIoscD_ratio_le h hK4 hc0 hτ₁_τD hα_le hτ0 hτ_le_2τ₁ hy5
  have htu : uctM τ = u := by rw [hτdef]; unfold uctM; exact ceEll_tau0 hu0
  rw [htu] at hrat
  -- Bound `|v1(τ) + α τ²| ≤ Cex * c^{-3/4}`
  have hderivs := (hpart1 hK4 hc0 hτ₁0 hτ₁_τ₀ hτ₁4 hα_le).2.2.2.2.2.2.1 0 τ
  simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hderivs
  have hv1b : |v1Base StripKernelChoice.ce c τ₁ τ| ≤ Cv1b 0 * τ₁ ^ 3 := by
    refine hderivs.2.2.2.1.trans_eq ?_
    have hc_inv : c⁻¹ = τ₁ ^ 4 := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hc0.ne']; exact hτ₁4
    rw [hc_inv, zpow_neg_one]; field_simp [hτ₁0.ne']
  have hv1m : |v1Marg c τ₁ τ| ≤ Cv1m 0 * τ₁ ^ 3 := by
    refine hderivs.2.2.2.2.trans ?_
    have hc_inv : c⁻¹ = τ₁ ^ 4 := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hc0.ne']; exact hτ₁4
    rw [hc_inv, zpow_one]
    have h53 : τ₁ ^ 4 * τ₁ ≤ τ₁ ^ 3 := by
      have : τ₁ ^ 5 ≤ τ₁ ^ 3 := pow_le_pow_of_le_one hτ₁0.le hτ₁1 (by norm_num)
      linarith only [this, show τ₁ ^ 4 * τ₁ = τ₁ ^ 5 by ring]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h53 hCv1m0
  have hv1_abs : |v1 StripKernelChoice.ce K4 c τ₁ τ| ≤ (Cv1b 0 + K4 * Cv1m 0) * τ₁ ^ 3 := by
    unfold v1
    calc |v1Base StripKernelChoice.ce c τ₁ τ + K4 * v1Marg c τ₁ τ|
        ≤ |v1Base StripKernelChoice.ce c τ₁ τ| + |K4 * v1Marg c τ₁ τ| := abs_add_le _ _
      _ = |v1Base StripKernelChoice.ce c τ₁ τ| + K4 * |v1Marg c τ₁ τ| := by
            rw [abs_mul, abs_of_pos (show 0 < K4 by linarith only [hK4])]
      _ ≤ Cv1b 0 * τ₁ ^ 3 + K4 * (Cv1m 0 * τ₁ ^ 3) := by gcongr
      _ = (Cv1b 0 + K4 * Cv1m 0) * τ₁ ^ 3 := by ring
  have hατ2_abs : |fctWarpAlphaK .ce h (-1) c * τ ^ 2| ≤ 4 * |Cz| * τ₁ ^ 3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg τ)]
    have hτ2 : τ ^ 2 ≤ 4 * τ₁ ^ 2 := by nlinarith only [pow_le_pow_left₀ hτ0.le hτ_le_2τ₁ 2]
    have hpow : c ^ (-(2 / 3 : ℝ)) * τ₁ ^ 2 ≤ τ₁ ^ 3 := by
      rw [hτ₁2_eq, hτ₁3_eq, ← Real.rpow_add hc0]
      exact Real.rpow_le_rpow_of_exponent_le hc1_le (by norm_num)
    calc |fctWarpAlphaK .ce h (-1) c| * τ ^ 2
        ≤ (|Cz| * c ^ (-(2 / 3 : ℝ))) * (4 * τ₁ ^ 2) := mul_le_mul hα_Cz hτ2 (sq_nonneg τ) (by positivity)
      _ = 4 * |Cz| * (c ^ (-(2 / 3 : ℝ)) * τ₁ ^ 2) := by ring
      _ ≤ 4 * |Cz| * τ₁ ^ 3 := mul_le_mul_of_nonneg_left hpow (by positivity)
  set E_ex : ℝ := v1 StripKernelChoice.ce K4 c τ₁ τ + fctWarpAlphaK .ce h (-1) c * τ ^ 2 with hEex
  have hE_abs : |E_ex| ≤ Cex * τ₁ ^ 3 := by
    calc |E_ex| ≤ |v1 StripKernelChoice.ce K4 c τ₁ τ| + |fctWarpAlphaK .ce h (-1) c * τ ^ 2| := abs_add_le _ _
      _ ≤ (Cv1b 0 + K4 * Cv1m 0) * τ₁ ^ 3 + 4 * |Cz| * τ₁ ^ 3 := add_le_add hv1_abs hατ2_abs
      _ = Cex * τ₁ ^ 3 := by rw [hCex]; ring
  have hE_le_1 : |E_ex| ≤ 1 := by
    have h1 : τ₁ ≤ 1 / (Cex + 1) := by rw [hτ₁def]; exact (hc4 c hc4').trans (min_le_right _ _)
    have h31 : τ₁ ^ 3 ≤ τ₁ := pow_le_of_le_one hτ₁0.le hτ₁1 (by norm_num)
    calc |E_ex| ≤ Cex * τ₁ ^ 3 := hE_abs
      _ ≤ Cex * τ₁ := mul_le_mul_of_nonneg_left h31 hCex0
      _ ≤ Cex * (1 / (Cex + 1)) := mul_le_mul_of_nonneg_left h1 hCex0
      _ ≤ 1 := by rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; linarith only [hCex0]
  have hE_le_u : 2 * |E_ex| ≤ u / 30 := by
    have h1 : τ₁ ≤ (3 / 8 * a₀) / (60 * (Cex + 1)) := by rw [hτ₁def]; exact (hc4 c hc4').trans (min_le_left _ _)
    have h2 : Cex * τ₁ ≤ (3 / 8 * a₀) / 60 := by
      calc Cex * τ₁ ≤ Cex * ((3 / 8 * a₀) / (60 * (Cex + 1))) := mul_le_mul_of_nonneg_left h1 hCex0
        _ ≤ (3 / 8 * a₀) / 60 := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hCex0, ha₀]
    have h3 : 2 * (Cex * τ₁ ^ 3) ≤ ((3 / 8 * a₀) * c ^ (-(1 / 2 : ℝ))) / 30 := by
      have e : Cex * τ₁ ^ 3 = (Cex * τ₁) * c ^ (-(1 / 2 : ℝ)) := by rw [← hτ₁2_eq]; ring
      rw [e]
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hc0 (-(1 / 2 : ℝ))).le
      linarith only [hmul]
    linarith only [hE_abs, h3, hu_lo2]
  have hexp_E : Real.exp E_ex ≤ 1 + u / 30 := by
    have h1 := (abs_le.mp (Real.abs_exp_sub_one_le hE_le_1)).2
    linarith only [h1, hE_le_u]
  -- Deduce `hhatIoscD h c u / uctIflHhat u ≤ 1 - u / 30`
  have hu_le_1 : u ≤ 1 := by
    have h1 : c ^ (-(1 / 2 : ℝ)) ≤ 1 / (4 * a₁ + 1) := (hc3 c hc3').trans (min_le_right _ _)
    have h2 : u ≤ 4 * a₁ * c ^ (-(1 / 2 : ℝ)) := by
      have hs_δ : |s| ≤ physDelta c := by
        have hpos : 0 ≤ a₀ * c ^ (-(1 / 2 : ℝ)) := by positivity
        linarith only [hs_abs1, hδ_lo, hpos]
      have hs1 := (abs_le.mp hs_δ).1
      linarith only [hL3, hδ_hi, hs1]
    calc u ≤ 4 * a₁ * c ^ (-(1 / 2 : ℝ)) := h2
      _ ≤ 4 * a₁ * (1 / (4 * a₁ + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := by rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; linarith only [ha₁]
  have hrat_30 : hhatIoscD h c u / uctIflHhat u ≤ 1 - u / 30 := by
    have h1u : 0 ≤ 1 - u / 15 := by linarith only [hu_le_1]
    have h1 : (1 - u / 15) * Real.exp E_ex ≤ (1 - u / 15) * (1 + u / 30) :=
      mul_le_mul_of_nonneg_left hexp_E h1u
    have h2 : (1 - u / 15) * (1 + u / 30) ≤ 1 - u / 30 := by nlinarith only [sq_nonneg u]
    have hrat' : hhatIoscD h c u / uctIflHhat u ≤ (1 - u / 15) * Real.exp E_ex := by
      simpa [hEex, hτ₁def, hτdef] using hrat
    exact hrat'.trans (h1.trans h2)
  have hIfl_pos : 0 < uctIflHhat u := uctIflHhat_pos hu0
  have hdiff : (u / 30) * uctIflHhat u ≤ uctIflHhat u - hhatIoscD h c u := by
    have h1 := (div_le_iff₀ hIfl_pos).mp hrat_30
    linarith only [h1]
  have hprod_eq : (u / 30) * uctIflHhat u = (uctAlphaHhat / 30) * u ^ (1 / 2 : ℝ) * Real.exp (-u) := by
    unfold uctIflHhat
    have hu_half : u * u ^ (-(1 / 2 : ℝ)) = u ^ (1 / 2 : ℝ) := by
      calc u * u ^ (-(1 / 2 : ℝ)) = u ^ (1 : ℝ) * u ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = u ^ ((1 : ℝ) + (-(1 / 2 : ℝ))) := (Real.rpow_add hu0 _ _).symm
        _ = u ^ (1 / 2 : ℝ) := by congr 1; norm_num
    calc (u / 30) * (uctAlphaHhat * u ^ (-(1 / 2 : ℝ)) * Real.exp (-u))
        = (uctAlphaHhat / 30) * (u * u ^ (-(1 / 2 : ℝ))) * Real.exp (-u) := by ring
      _ = (uctAlphaHhat / 30) * u ^ (1 / 2 : ℝ) * Real.exp (-u) := by rw [hu_half]
  have hexp_u : 1 / 3 ≤ Real.exp (-u) := by
    have h1 := one_le_three_mul_exp_neg hu_le_1
    linarith only [h1]
  have hu_rpow : (3 / 8 * a₀) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ)) ≤ u ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hu_lo2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hc0 _).le, ← Real.rpow_mul hc0.le] at h1
    rw [show (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num] at h1
    exact h1
  have hdiff_lb : (uctAlphaHhat / 90) * (3 / 8 * a₀) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ)) ≤
      uctIflHhat u - hhatIoscD h c u := by
    calc (uctAlphaHhat / 90) * (3 / 8 * a₀) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ))
        = (uctAlphaHhat / 30) * ((3 / 8 * a₀) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ))) * (1 / 3) := by ring
      _ ≤ (uctAlphaHhat / 30) * u ^ (1 / 2 : ℝ) * Real.exp (-u) := by gcongr
      _ = (u / 30) * uctIflHhat u := hprod_eq.symm
      _ ≤ uctIflHhat u - hhatIoscD h c u := hdiff
  have hc54 : c⁻¹ * c ^ (-(1 / 4 : ℝ)) = c ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; congr 1; norm_num
  have hcg_lb : 0 ≤ c⁻¹ * physGamma c s L := by positivity
  calc c_gap * c ^ (-(5 / 4 : ℝ))
      = (c⁻¹ * (1 / 2)) * ((uctAlphaHhat / 90) * (3 / 8 * a₀) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ))) := by
          rw [hcgap, ← hc54]; ring
    _ ≤ (c⁻¹ * physGamma c s L) * (uctIflHhat u - hhatIoscD h c u) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hγ_ge (by positivity)) hdiff_lb (by positivity) hcg_lb

/-- info: 'FormalResearch.SignUncertainty.hhat_trans_dual_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhat_trans_dual_gap

/-! ### 4. Unified upper bound on the three reflected error terms and main-floor nonnegativity -/

/-- Unified bound for `L ≥ 3 / 4 * physDelta c`:
1. The main Fourier positive floor `K₂ c^{-4/3} normDensity (ctWflMain Kfl c) c ξ` is nonnegative (`K₂ ≥ 0`);
2. The sum of the three reflected error terms (`-d * (ceG1HatDens c L).re`, `-K₀ c^{-4/3} normDensity (ctWflRefl Kfl c)`,
   and `-normDensity (refl B_{-h})`) is bounded in magnitude by
   `C_refl * (Kd + K0 + 1 + K1) * c^{-1/8} * (c ^ 2)⁻¹ * uctIfl L`. -/
lemma ceWhat_refl_errors_bound {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) :
    ∃ Kst C_refl : ℝ, 1 ≤ Kst ∧ 0 ≤ C_refl ∧
      ∀ {Kfl : ℝ}, Kst ≤ Kfl →
      ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {K0 K1 K2 Kd c ξ d : ℝ},
        0 ≤ K0 → 0 ≤ K1 → 0 ≤ K2 → 0 ≤ Kd →
        c₀ ≤ c → 0 < ξ → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
        3 / 4 * physDelta c ≤ Real.log (π ^ 2 * ξ) →
        0 ≤ K2 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflMain Kfl c) c ξ ∧
        |d * (ceG1HatDens c (Real.log (π ^ 2 * ξ))).re| +
          |K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c ξ| +
          |normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c ξ| ≤
          C_refl * (Kd + K0 + 1 + K1) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl (Real.log (π ^ 2 * ξ)) := by
  obtain ⟨Kst, hKst1, C_dual, hCdual0, hfloor_all⟩ := uct_pos_floor_main
  obtain ⟨cfl, _, hcfl_pos, _, hfloor_U⟩ := hfloor_all 1 le_rfl
  obtain ⟨Cg, cg, hCg0, hcg64, hg1⟩ := ceG1Hat_refl_bound
  have hwz := fctWarpZeroK_of_solve .ce h
  have hnf := fctNinvK_half_two .ce (fctDescent_uncondK .ce hK4 h)
  obtain ⟨cd, a₀, _, _, _, _, _, M_B0, M_BK, _, _, _, _, K_B,
    hcd2, ha₀, _, _, _, _, _, hMB0, hMBK, _, hdec⟩ :=
    physBump_decompK .ce hχ hK4 (fctNinvK .ce h) hwz hnf
  obtain ⟨Cr, κr, hCr0, hκr0, hrefl_b⟩ := fct_bump5_refl (α := 7 / 2) (β := 3 / 2) le_rfl K_B ha₀
  have hαfl : 0 < uctAlphaFl := uctAlphaFl_pos
  set C_g1 : ℝ := max (Cg * 27 / uctAlphaFl) (2 * Cg / uctAlphaFl) with hCg1
  set C_fl : ℝ := C_dual / uctAlphaFl with hCfl
  set C_bp : ℝ := Cr * (Nat.factorial 6 : ℝ) * (κr ^ 6)⁻¹ * (M_B0 + M_BK) / uctAlphaFl with hCbp
  set C_refl : ℝ := max (max C_g1 C_fl) C_bp with hCrefl
  have hCg1_nn : 0 ≤ C_g1 := by rw [hCg1]; positivity
  have hCfl_nn : 0 ≤ C_fl := by rw [hCfl]; positivity
  have hCbp_nn : 0 ≤ C_bp := by rw [hCbp]; positivity
  have hCrefl_nn : 0 ≤ C_refl := by rw [hCrefl]; positivity
  refine ⟨Kst, C_refl, hKst1, hCrefl_nn, fun {Kfl} hKfl => ?_⟩
  have hKfl1 : 1 ≤ Kfl := hKst1.trans hKfl
  have hKfl_pos : 0 < Kfl := by linarith only [hKfl1]
  obtain ⟨c_fl, hfl_bd⟩ := hfloor_U Kfl hKfl
  obtain ⟨c_S, _, hcS⟩ := FctSym.exists_rpow_neg_le (p := 1 / 6) (η := 3 / 4 * a₀ / π ^ 2) (by norm_num) (by positivity)
  set c_a0 : ℝ := (1 / a₀ + 1) ^ 2
  refine ⟨max (max (max cg cd) (max c_fl c_S)) (max c_a0 64),
    le_max_of_le_right (le_max_right _ _), fun {K0 K1 K2 Kd c ξ d} hK0 hK1 hK2 hKd hc hξ hd0 hd_hi h34 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcg', hcd'⟩, ⟨hcfl', hcS'⟩⟩, ⟨hca0', hc64⟩⟩ := hc
  have hc0 : 0 < c := by linarith only [hc64]
  have hc1 : 1 ≤ c := by linarith only [hc64]
  have hc2 : 2 ≤ c := by linarith only [hc64]
  have hc8 : 8 ≤ c := by linarith only [hc64]
  set L : ℝ := Real.log (π ^ 2 * ξ) with hLdef
  have hdec_c := hdec K1 (-1) c hK1 rfl hcd'
  obtain ⟨hδ_lo, _, hsqrt_δ, hδ0, hδ1, hδ32, _, _, _, _, _⟩ := hdec_c.1
  have hprof_p := hdec_c.2.2.2.2.2.2.2.2
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) h34
  have hIfl_pos : 0 < uctIfl L := by unfold uctIfl; positivity
  -- Verify `1 ≤ hbS c ξ`
  have hS_ge1 : 1 ≤ hbS c ξ := by
    have he := hb_L_eq (ξ := ξ) hc0
    rw [← hLdef] at he
    have hL_ge : (3 / 4 * a₀) * c ^ (-(1 / 2 : ℝ)) ≤ L := by linarith only [h34, hδ_lo]
    have hπ2 : 0 < π ^ 2 := by positivity
    have hε2 : liftEps c ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
      unfold liftEps; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; norm_num
    have hS_eq : hbS c ξ = c ^ (2 / 3 : ℝ) * L / π ^ 2 := by
      rw [he, hε2]
      have hinv : c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hc0]; simp
      have hmul : c ^ (2 / 3 : ℝ) * (π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ) = π ^ 2 * hbS c ξ := by
        calc c ^ (2 / 3 : ℝ) * (π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ)
            = π ^ 2 * hbS c ξ * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) := by ring
          _ = π ^ 2 * hbS c ξ := by rw [hinv, mul_one]
      rw [hmul, mul_div_cancel_left₀ _ hπ2.ne']
    rw [hS_eq, one_le_div hπ2]
    have h1 : c ^ (-(1 / 6 : ℝ)) ≤ 3 / 4 * a₀ / π ^ 2 := hcS c hcS'
    have h2 : π ^ 2 ≤ (3 / 4 * a₀) * c ^ (1 / 6 : ℝ) := by
      have hpos16 : 0 < c ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hc0 _
      rw [le_div_iff₀ hπ2] at h1
      have h3 := mul_le_mul_of_nonneg_right h1 hpos16.le
      have hinv : c ^ (-(1 / 6 : ℝ)) * c ^ (1 / 6 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; simp
      have e : c ^ (-(1 / 6 : ℝ)) * π ^ 2 * c ^ (1 / 6 : ℝ) = π ^ 2 * (c ^ (-(1 / 6 : ℝ)) * c ^ (1 / 6 : ℝ)) := by ring
      rw [e, hinv, mul_one] at h3
      linarith only [h3]
    have hpow : c ^ (2 / 3 : ℝ) * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    calc π ^ 2 ≤ (3 / 4 * a₀) * c ^ (1 / 6 : ℝ) := h2
      _ = c ^ (2 / 3 : ℝ) * ((3 / 4 * a₀) * c ^ (-(1 / 2 : ℝ))) := by rw [← hpow]; ring
      _ ≤ c ^ (2 / 3 : ℝ) * L := mul_le_mul_of_nonneg_left hL_ge (Real.rpow_pos_of_pos hc0 _).le
  -- Floor bounds from `uct_pos_floor_main`
  obtain ⟨hmain_fl, _, hdual_fl⟩ := hfl_bd c ξ hcfl' hξ (by linarith only [hS_ge1])
  have hmain_nn : 0 ≤ K2 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflMain Kfl c) c ξ := by
    rw [normDensity_ctWflMain hKfl_pos hc8 hξ]
    have h1 : 0 ≤ cfl * (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) := by
      have : 0 ≤ max (hbS c ξ) 0 := le_max_right _ _
      positivity
    exact mul_nonneg (by positivity) (h1.trans hmain_fl)
  refine ⟨hmain_nn, ?_⟩
  -- Piece 1: reflected g₁ bound
  obtain ⟨hg_glob, hg_far⟩ := hg1 hcg'
  have hpiece1 : |d * (ceG1HatDens c L).re| ≤ C_g1 * Kd * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by
    rw [abs_mul, abs_of_nonneg hd0]
    have hre_le : |(ceG1HatDens c L).re| ≤ ‖ceG1HatDens c L‖ := Complex.abs_re_le_norm _
    rcases le_or_gt L (1 / 4 * Real.log c) with hL_le | hL_gt
    · -- `L ≤ 1/4 log c`: `d * ‖ceG1HatDens‖ ≤ Kd * Cg * c^{-9/4} ≤ (Cg * 27 / α_fl) * Kd * c^{-1/8} * c^{-2} * I_fl(L)`
      have h1 : d * |(ceG1HatDens c L).re| ≤ Kd * Cg * c ^ (-(9 / 4 : ℝ)) := by
        calc d * |(ceG1HatDens c L).re|
            ≤ (Kd * c ^ (-(13 / 12 : ℝ))) * (Cg * c ^ (-(7 / 6 : ℝ))) :=
              mul_le_mul hd_hi (hre_le.trans (hg_glob L)) (abs_nonneg _) (by positivity)
          _ = Kd * Cg * (c ^ (-(13 / 12 : ℝ)) * c ^ (-(7 / 6 : ℝ))) := by ring
          _ = Kd * Cg * c ^ (-(9 / 4 : ℝ)) := by rw [← Real.rpow_add hc0]; congr 2; norm_num
      have hL32 : L ^ (3 / 2 : ℝ) ≤ 27 * c ^ (1 / 8 : ℝ) := by
        have hlog : Real.log c ≤ 12 * c ^ (1 / 12 : ℝ) := by
          have := Real.log_le_rpow_div (x := c) (ε := 1 / 12) hc0.le (by norm_num)
          have e : c ^ (1 / 12 : ℝ) / (1 / 12) = 12 * c ^ (1 / 12 : ℝ) := by field_simp
          linarith only [this, e]
        have hL_le3 : L ≤ 3 * c ^ (1 / 12 : ℝ) := by linarith only [hL_le, hlog]
        calc L ^ (3 / 2 : ℝ) ≤ (3 * c ^ (1 / 12 : ℝ)) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow hL0.le hL_le3 (by norm_num)
          _ = (3 : ℝ) ^ (3 / 2 : ℝ) * c ^ (1 / 8 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hc0 _).le, ← Real.rpow_mul hc0.le]
              congr 2; norm_num
          _ ≤ 27 * c ^ (1 / 8 : ℝ) := by
              have h3 : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 27 := by
                have : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ (3 : ℝ) ^ (3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                have h33 : (3 : ℝ) ^ (3 : ℝ) = 27 := by norm_num
                linarith only [this, h33]
              exact mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hc0 _).le
      have hc_inv : c ^ (-(9 / 4 : ℝ)) ≤ 27 * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
        have hL32_pos : 0 < L ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
        rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, le_div_iff₀ hL32_pos]
        have hpow : c ^ (-(9 / 4 : ℝ)) * c ^ (1 / 8 : ℝ) = c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ := by
          rw [show (c ^ 2)⁻¹ = c ^ (-2 : ℝ) by rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; norm_num
        calc c ^ (-(9 / 4 : ℝ)) * L ^ (3 / 2 : ℝ)
            ≤ c ^ (-(9 / 4 : ℝ)) * (27 * c ^ (1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left hL32 (Real.rpow_pos_of_pos hc0 _).le
          _ = 27 * (c ^ (-(9 / 4 : ℝ)) * c ^ (1 / 8 : ℝ)) := by ring
          _ = 27 * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ := by rw [hpow]; ring
      calc d * |(ceG1HatDens c L).re| ≤ Kd * Cg * c ^ (-(9 / 4 : ℝ)) := h1
        _ ≤ Kd * Cg * (27 * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hc_inv (by positivity)
        _ = (Cg * 27 / uctAlphaFl) * Kd * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by
            unfold uctIfl; field_simp [hαfl.ne']
        _ ≤ C_g1 * Kd * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by
            gcongr; exact le_max_left _ _
    · -- `1/4 log c < L`: `L ≥ 1`, use `hg_far`
      have hlog4 : 4 ≤ Real.log c := by
        have h64 : 4 ≤ Real.log 64 := by
          rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
        exact h64.trans (Real.log_le_log (by norm_num) hc64)
      have hL1 : 1 ≤ L := by linarith only [hL_gt, hlog4]
      have h1 : d * |(ceG1HatDens c L).re| ≤
          Kd * Cg * (c ^ (-(11 / 4 : ℝ)) * L ^ (-(1 / 2 : ℝ)) * Real.exp (-L) + c ^ (-(15 / 4 : ℝ)) * L ^ (-2 : ℝ)) := by
        calc d * |(ceG1HatDens c L).re|
            ≤ (Kd * c ^ (-(13 / 12 : ℝ))) * (Cg * (c ^ (-(5 / 3 : ℝ)) * L ^ (-(1 / 2 : ℝ)) * Real.exp (-L) +
                c ^ (-(8 / 3 : ℝ)) * L ^ (-2 : ℝ))) :=
              mul_le_mul hd_hi (hre_le.trans (hg_far L hL_gt.le)) (abs_nonneg _) (by positivity)
          _ = Kd * Cg * ((c ^ (-(13 / 12 : ℝ)) * c ^ (-(5 / 3 : ℝ))) * L ^ (-(1 / 2 : ℝ)) * Real.exp (-L) +
                (c ^ (-(13 / 12 : ℝ)) * c ^ (-(8 / 3 : ℝ))) * L ^ (-2 : ℝ)) := by ring
          _ = _ := by
              rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
      have ht1 : c ^ (-(11 / 4 : ℝ)) * L ^ (-(1 / 2 : ℝ)) * Real.exp (-L) ≤
          c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
        have hLe : L * Real.exp (-L) ≤ 1 := by
          have h1' : L ≤ Real.exp L := by linarith only [Real.add_one_le_exp L]
          have h2' := mul_le_mul_of_nonneg_right h1' (Real.exp_pos (-L)).le
          rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2'
        have hLsplit : L ^ (-(1 / 2 : ℝ)) * Real.exp (-L) ≤ L ^ (-(3 / 2 : ℝ)) := by
          have e : L ^ (-(1 / 2 : ℝ)) = L ^ (-(3 / 2 : ℝ)) * L := by
            calc L ^ (-(1 / 2 : ℝ)) = L ^ (-(3 / 2 : ℝ) + (1 : ℝ)) := by congr 1; norm_num
              _ = L ^ (-(3 / 2 : ℝ)) * L ^ (1 : ℝ) := Real.rpow_add hL0 _ _
              _ = L ^ (-(3 / 2 : ℝ)) * L := by rw [Real.rpow_one]
          rw [e, mul_assoc]
          exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hL0 _).le hLe
        have hc_le : c ^ (-(11 / 4 : ℝ)) ≤ c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ := by
          rw [show (c ^ 2)⁻¹ = c ^ (-2 : ℝ) by rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hc0]
          exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
        rw [mul_assoc]
        exact mul_le_mul hc_le hLsplit (by positivity) (by positivity)
      have ht2 : c ^ (-(15 / 4 : ℝ)) * L ^ (-2 : ℝ) ≤ c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
        have hc_le : c ^ (-(15 / 4 : ℝ)) ≤ c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ := by
          rw [show (c ^ 2)⁻¹ = c ^ (-2 : ℝ) by rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hc0]
          exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
        have hL_le' : L ^ (-2 : ℝ) ≤ L ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        exact mul_le_mul hc_le hL_le' (Real.rpow_nonneg hL0.le _) (by positivity)
      calc d * |(ceG1HatDens c L).re|
          ≤ Kd * Cg * (2 * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)))) :=
            h1.trans (mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2]) (by positivity))
        _ = (2 * Cg / uctAlphaFl) * Kd * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by
            unfold uctIfl; field_simp [hαfl.ne']
        _ ≤ C_g1 * Kd * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by
            gcongr; exact le_max_right _ _
  -- Piece 2: reflected floor bound
  have hpiece2 : |K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c ξ| ≤
      C_fl * K0 * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by
    rw [normDensity_ctWflRefl hKfl_pos hc8 hξ, abs_mul, abs_of_nonneg (by positivity : 0 ≤ K0 * c ^ (-(4 / 3 : ℝ)))]
    have hre_le : |((ξ : ℂ) * iDual uctSpos (ceBeta1 * Kfl * liftEps c / 2) 4 c ξ).re| ≤
        ‖(ξ : ℂ) * iDual uctSpos (ceBeta1 * Kfl * liftEps c / 2) 4 c ξ‖ := Complex.abs_re_le_norm _
    have hd := (hdual_fl hS_ge1).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    rw [← hLdef] at hd
    have hKfl4 : Kfl ^ (-(4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hKfl1 (by norm_num)
    have hcp : c ^ (-(4 / 3 : ℝ)) * c⁻¹ ≤ c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ := by
      rw [← Real.rpow_neg_one c, show (c ^ 2)⁻¹ = c ^ (-2 : ℝ) by rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
        ← Real.rpow_add hc0, ← Real.rpow_add hc0]
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    calc K0 * c ^ (-(4 / 3 : ℝ)) * |((ξ : ℂ) * iDual uctSpos (ceBeta1 * Kfl * liftEps c / 2) 4 c ξ).re|
        ≤ K0 * c ^ (-(4 / 3 : ℝ)) * (C_dual * Kfl ^ (-(4 : ℝ)) * c⁻¹ * L ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hre_le.trans hd) (by positivity)
      _ ≤ K0 * c ^ (-(4 / 3 : ℝ)) * (C_dual * 1 * c⁻¹ * L ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = C_dual * K0 * (c ^ (-(4 / 3 : ℝ)) * c⁻¹) * L ^ (-(3 / 2 : ℝ)) := by ring
      _ ≤ C_dual * K0 * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹) * L ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = C_fl * K0 * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by
          unfold uctIfl; rw [hCfl]; field_simp [hαfl.ne']
  -- Piece 3: reflected physical bump bound
  have hpiece3 : |normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c ξ| ≤
      C_bp * (1 + K1) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by
    rw [normDensity_bumpDW_refl]
    have hre_le : |(bumpHrefl c (cePhysBump χ h c K1) ξ).re| ≤ ‖bumpHrefl c (cePhysBump χ h c K1) ξ‖ :=
      Complex.abs_re_le_norm _
    have ha0_sq : 1 ≤ a₀ * Real.sqrt c := by
      have h1 : 1 / a₀ + 1 ≤ Real.sqrt c := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / a₀ + 1)]
        exact Real.sqrt_le_sqrt hca0'
      have h2 : 1 ≤ a₀ * (1 / a₀ + 1) := by field_simp; linarith only [ha₀]
      exact h2.trans (mul_le_mul_of_nonneg_left h1 ha₀.le)
    have hMp : 0 ≤ M_B0 + M_BK * K1 * c⁻¹ := by positivity
    obtain ⟨hr1, hr2⟩ := hrefl_b (cePhysBump χ h c K1) (physDelta c) (M_B0 + M_BK * K1 * c⁻¹) c ξ
      hδ0 hδ1 hδ32 hMp hc2 ha0_sq hsqrt_δ hξ hprof_p
    have hM_le : M_B0 + M_BK * K1 * c⁻¹ ≤ (M_B0 + M_BK) * (1 + K1) := by
      have hci : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
      have h1 : M_BK * K1 * c⁻¹ ≤ M_BK * K1 := mul_le_of_le_one_right (mul_nonneg hMBK hK1) hci
      have h2 : 0 ≤ M_B0 * K1 := mul_nonneg hMB0 hK1
      linarith only [h1, h2, hMBK]
    have hexp_c3 : Real.exp (-(κr * Real.sqrt c)) ≤ (Nat.factorial 6 : ℝ) * (κr ^ 6)⁻¹ * (c ^ 3)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity : 0 < c ^ 3)]
      exact exp_half_absorb hκr0 hc0
    have hfac_le : Cr * (M_B0 + M_BK * K1 * c⁻¹) * Real.exp (-(κr * Real.sqrt c)) ≤
        C_bp * uctAlphaFl * (1 + K1) * (c ^ 3)⁻¹ := by
      have e : C_bp * uctAlphaFl = Cr * (Nat.factorial 6 : ℝ) * (κr ^ 6)⁻¹ * (M_B0 + M_BK) := by
        rw [hCbp]; field_simp [hαfl.ne']
      rw [e]
      calc Cr * (M_B0 + M_BK * K1 * c⁻¹) * Real.exp (-(κr * Real.sqrt c))
          ≤ Cr * ((M_B0 + M_BK) * (1 + K1)) * ((Nat.factorial 6 : ℝ) * (κr ^ 6)⁻¹ * (c ^ 3)⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM_le hCr0) hexp_c3 (Real.exp_pos _).le (by positivity)
        _ = Cr * (Nat.factorial 6 : ℝ) * (κr ^ 6)⁻¹ * (M_B0 + M_BK) * (1 + K1) * (c ^ 3)⁻¹ := by ring
    have hc3_le : (c ^ 3)⁻¹ ≤ c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ := by
      rw [show (c ^ 3)⁻¹ = c ^ (-3 : ℝ) by rw [Real.rpow_neg hc0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
        show (c ^ 2)⁻¹ = c ^ (-2 : ℝ) by rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
        ← Real.rpow_add hc0]
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    rcases le_or_gt L 1 with hL1 | hL1
    · have h1L : 1 ≤ L ^ (-(3 / 2 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hL0 hL1 (by norm_num)
      calc |(bumpHrefl c (cePhysBump χ h c K1) ξ).re|
          ≤ Cr * (M_B0 + M_BK * K1 * c⁻¹) * Real.exp (-(κr * Real.sqrt c)) := hre_le.trans hr1
        _ ≤ C_bp * uctAlphaFl * (1 + K1) * (c ^ 3)⁻¹ := hfac_le
        _ ≤ C_bp * uctAlphaFl * (1 + K1) * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹) := by gcongr
        _ ≤ C_bp * uctAlphaFl * (1 + K1) * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹) * L ^ (-(3 / 2 : ℝ)) :=
            le_mul_of_one_le_right (by positivity) h1L
        _ = C_bp * (1 + K1) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by unfold uctIfl; ring
    · have hL2 : (L ^ 2)⁻¹ ≤ L ^ (-(3 / 2 : ℝ)) := by
        rw [show (L ^ 2)⁻¹ = L ^ (-2 : ℝ) by rw [Real.rpow_neg hL0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
        exact Real.rpow_le_rpow_of_exponent_le hL1.le (by norm_num)
      have hr2' := hr2 hL1.le
      rw [← hLdef, div_eq_mul_inv] at hr2'
      calc |(bumpHrefl c (cePhysBump χ h c K1) ξ).re|
          ≤ Cr * (M_B0 + M_BK * K1 * c⁻¹) * Real.exp (-(κr * Real.sqrt c)) * (L ^ 2)⁻¹ := hre_le.trans hr2'
        _ ≤ (C_bp * uctAlphaFl * (1 + K1) * (c ^ 3)⁻¹) * L ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul hfac_le hL2 (by positivity) (by positivity)
        _ ≤ (C_bp * uctAlphaFl * (1 + K1) * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹)) * L ^ (-(3 / 2 : ℝ)) := by gcongr
        _ = C_bp * (1 + K1) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by unfold uctIfl; ring
  -- Sum the three pieces
  have hB : 0 ≤ c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by positivity
  have h1 : C_g1 * Kd * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L) ≤
      C_refl * Kd * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L) := by
    gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  have h2 : C_fl * K0 * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L) ≤
      C_refl * K0 * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L) := by
    gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
  have h3 : C_bp * (1 + K1) * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L) ≤
      C_refl * (1 + K1) * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L) := by
    gcongr; exact le_max_right _ _
  linarith only [hpiece1, hpiece2, hpiece3, h1, h2, h3]

/-! ### 5. Positivity conversion and headline band theorems -/

/-- Sign conversion: strict positivity of `normDensity (ceWhat ...)` implies `0 < admissF c (ceWhat ...) Δ`
and `admissF c (fun ζ => ceWnegh ... (1 - ζ)) Δ < 0` (in particular `≤ 0`, i.e., `ĥ_c(Δ) ≥ 0`). -/
private lemma admissF_pos_and_refl_neg {K4 : ℝ} {h : FctWarpSolveStmtK .ce K4}
    {B_negh B_hat : ℝ → ℝ} {c Kfl K0 K2 d Δ : ℝ} (hc : 2 ≤ c) (hΔ : 0 < Δ)
    (hadm : StripAdmissFullData (1 / 2 : ℝ) (ceWhat h B_negh B_hat c Kfl K0 K2 d))
    (hpos : 0 < normDensity (ceWhat h B_negh B_hat c Kfl K0 K2 d) c (Δ / c)) :
    0 < admissF c (ceWhat h B_negh B_hat c Kfl K0 K2 d) Δ ∧
      admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) B_negh B_hat c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0 := by
  have hc0 : 0 < c := by linarith only [hc]
  have hξ : 0 < Δ / c := div_pos hΔ hc0
  have hr : 0 < hankelRho0 c Δ := by
    unfold hankelRho0
    have := Real.Gamma_pos_of_pos hc0
    have := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) c
    have := Real.rpow_pos_of_pos hΔ (c - 1)
    positivity
  have hpref : 0 < c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ := by
    have := Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)
    positivity
  have heq1 := normDensity_eq_admissF hc hξ hadm.toStripAdmissData
  rw [mul_div_cancel₀ Δ hc0.ne'] at heq1
  have hpos1 : 0 < admissF c (ceWhat h B_negh B_hat c Kfl K0 K2 d) Δ := by
    have hmul : 0 < (c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ) *
        admissF c (ceWhat h B_negh B_hat c Kfl K0 K2 d) Δ := by linarith only [hpos, heq1]
    exact pos_of_mul_pos_right hmul hpref.le
  have hcongr : (fun ζ => ceWnegh h (ctWg1K .ce (-1)) B_negh B_hat c Kfl K0 K2 d (1 - ζ)) =
      fun ζ => ((-1 : ℝ) : ℂ) * ceWhat h B_negh B_hat c Kfl K0 K2 d ζ := by
    funext ζ; unfold ceWhat; push_cast; ring
  have hadm_refl : StripAdmissFullData (1 / 2 : ℝ)
      (fun ζ => ceWnegh h (ctWg1K .ce (-1)) B_negh B_hat c Kfl K0 K2 d (1 - ζ)) := by
    rw [hcongr]; exact hadm.smul_real (-1)
  have heq2 := normDensity_eq_admissF hc hξ hadm_refl.toStripAdmissData
  rw [mul_div_cancel₀ Δ hc0.ne'] at heq2
  have hnd_neg : normDensity (fun ζ => ceWnegh h (ctWg1K .ce (-1)) B_negh B_hat c Kfl K0 K2 d (1 - ζ)) c (Δ / c) < 0 := by
    rw [hcongr, normDensity_smul_real]; linarith only [hpos]
  have hneg2 : admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) B_negh B_hat c Kfl K0 K2 d (1 - ζ)) Δ < 0 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ (c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ) *
        admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) B_negh B_hat c Kfl K0 K2 d (1 - ζ)) Δ :=
      mul_nonneg hpref.le hge
    linarith only [hnd_neg, heq2, this]
  exact ⟨hpos1, hneg2.le⟩

/-- **Transition-zone positivity of `ĥ_c`** (`¾ δ_L ≤ L ≤ 3 δ_L`, Proposition FCT.8):
for `1 ≤ K₄`, `K_* ≤ K_fl`, `0 ≤ K₀, K₁, K₂, K_d`, `0 < K₃`, and all sufficiently large `c`,
the Fourier-side density is strictly positive and `admissF c (W̃_{-h_c}(1 - ·)) Δ ≤ 0` on
`¾ δ_L ≤ log(π² Δ / c) ≤ 3 δ_L`, uniformly for `d ∈ [0, K_d c^{-13/12}]`. -/
theorem fct_ce_hhat_trans_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) :
    ∃ Kst : ℝ, 1 ≤ Kst ∧
      ∀ {Kfl K0 K1 K2 K3 Kd : ℝ}, Kst ≤ Kfl → 0 ≤ K0 → 0 ≤ K1 → 0 ≤ K2 → 0 < K3 → 0 ≤ Kd →
      ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 < Δ → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
        3 / 4 * physDelta c ≤ Real.log (π ^ 2 * Δ / c) →
        Real.log (π ^ 2 * Δ / c) ≤ 3 * physDelta c →
        0 < normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) ∧
        0 < admissF c (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ ∧
        admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0 := by
  obtain ⟨Kst, C_refl, hKst1, hCrefl0, hrefl_all⟩ := ceWhat_refl_errors_bound hχ hK4 h
  obtain ⟨Cw, c_w, hCw0, hcw60, hw⟩ := fctHhatMac_ce hK4 h
  obtain ⟨C0t, C1t, C3t, c_t, hC0t, hC1t, hC3t, _, htinv⟩ := ceHhatBump_trans_inv hχ hK4 h
  obtain ⟨c_gap, c_g, hcgap0, _, hgap⟩ := hhat_trans_dual_gap hK4 h
  obtain ⟨a₀, a₁, c_gs, ha₀, ha₁, _, hgs⟩ := hhat_gamma_shift_bounds
  obtain ⟨CD, c_D, hCD0, _, hDbd⟩ := hhatIoscD_le_rpow hK4 h
  refine ⟨Kst, hKst1, fun {Kfl K0 K1 K2 K3 Kd} hKfl hK0 hK1 hK2 hK3 hKd => ?_⟩
  have hKfl_pos : 0 < Kfl := lt_of_lt_of_le (by norm_num) (hKst1.trans hKfl)
  obtain ⟨c_adm, _, hadm_split⟩ := ceWhat_admiss_and_split hχ hK4 h K1 K3
  obtain ⟨c_r, hcr64, hrefl⟩ := hrefl_all hKfl
  have hαfl : 0 < uctAlphaFl := uctAlphaFl_pos
  have hαh : 0 < uctAlphaHhat := uctAlphaHhat_pos
  -- Margin constant `m_tr * c^{-5/4}`
  set m_tr : ℝ := min c_gap (K3 * uctAlphaFl * (3 * a₁) ^ (-(3 / 2 : ℝ))) with hmtr
  have hmtr0 : 0 < m_tr := lt_min hcgap0 (by positivity)
  -- Error constant against `c^{-11/8}` (all errors are `O(c^{-11/8})` or smaller)
  set K_L32 : ℝ := uctAlphaFl * (3 / 4 * a₀) ^ (-(3 / 2 : ℝ)) with hKL32
  set K_w : ℝ := Cw * (uctAlphaHhat * (3 / 4 * a₀) ^ (-(1 / 2 : ℝ)) * ((3 / 4 * a₀) ^ (-2 : ℝ) + 1) +
      3 * CD * (3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) + 1 + K_L32) with hKw
  set K_err : ℝ := K_w + (C0t + C1t * K1 + C3t * K3) + C_refl * (Kd + K0 + 1 + K1) * K_L32 with hKerr
  have hKerr0 : 0 ≤ K_err := by rw [hKerr, hKw, hKL32]; positivity
  obtain ⟨c_err, _, hcerr⟩ := FctSym.exists_rpow_neg_le (p := 1 / 8) (η := m_tr / (2 * (K_err + 1))) (by norm_num) (by positivity)
  obtain ⟨c_1, _, hc1⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2) (η := 1 / (3 * a₁ + 1)) (by norm_num) (by positivity)
  refine ⟨max (max (max (max c_adm c_w) (max c_t c_g)) (max (max c_gs c_D) (max c_r c_err))) (max c_1 (Real.exp 4)),
    le_trans hcr64 (le_trans (le_max_left c_r c_err) (le_trans (le_max_right (max c_gs c_D) _)
      (le_trans (le_max_right _ _) (le_max_left _ _)))),
    fun {c Δ d} hc hΔ hd0 hd_hi hLlo hLhi => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcadm', hcw'⟩, ⟨hct', hcg'⟩⟩, ⟨⟨hcgs', hcD'⟩, ⟨hcr', hcerr'⟩⟩⟩, ⟨hc1', hce4⟩⟩ := hc
  have hc64 : 64 ≤ c := hcr64.trans hcr'
  have hc0 : 0 < c := by linarith only [hc64]
  have hc1_le : 1 ≤ c := by linarith only [hc64]
  have hc2 : 2 ≤ c := by linarith only [hc64]
  have hξ : 0 < Δ / c := div_pos hΔ hc0
  have hlog_eq : Real.log (π ^ 2 * (Δ / c)) = Real.log (π ^ 2 * Δ / c) := by congr 1; ring
  set L : ℝ := Real.log (π ^ 2 * Δ / c) with hLdef
  have hL_le_1 : L ≤ 1 := by
    have hδ_hi := (hgs hcgs' hLlo).2.1
    have h1 : c ^ (-(1 / 2 : ℝ)) ≤ 1 / (3 * a₁ + 1) := hc1 c hc1'
    calc L ≤ 3 * physDelta c := hLhi
      _ ≤ 3 * (a₁ * c ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hδ_hi (by norm_num)
      _ ≤ 3 * a₁ * (1 / (3 * a₁ + 1)) := by
            have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * a₁); linarith only [this]
      _ ≤ 1 := by rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; linarith only [ha₁]
  have hL_le_4log : L ≤ 1 / 4 * Real.log c := by
    have h4 : 4 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr hce4
    linarith only [hL_le_1, h4]
  obtain ⟨hadm, hsplit⟩ := hadm_split K0 K2 d hKfl_pos hK1 hcadm'
  have hsp := hsplit hξ
  rw [hlog_eq] at hsp
  obtain ⟨hfl_nn, hrefl_bd⟩ := hrefl hK0 hK1 hK2 hKd hcr' hξ hd0 hd_hi (by rwa [hlog_eq])
  rw [hlog_eq] at hrefl_bd
  obtain ⟨hδ_lo, hδ_hi, _, _, _, _, hu_lo, hγ_ge, _⟩ := hgs hcgs' hLlo
  have hL_lo_c : (3 / 4 * a₀) * c ^ (-(1 / 2 : ℝ)) ≤ L := by linarith only [hLlo, hδ_lo]
  have hL_hi_c : L ≤ (3 * a₁) * c ^ (-(1 / 2 : ℝ)) := by linarith only [hLhi, hδ_hi]
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL_lo_c
  have hu0 : 0 < L - physShift (-1) c := lt_of_lt_of_le (by positivity) hu_lo
  -- Warp + transition bump inversion + convex combination
  have hw_c := hw hcw' hLlo hL_le_4log
  have htb := htinv K1 K3 c (Δ / c) hct' hξ (by rwa [hlog_eq]) (by rwa [hlog_eq])
  rw [hlog_eq, abs_of_nonneg hK1, abs_of_nonneg hK3.le] at htb
  have hb_re : c⁻¹ * ceHhatBump χ h K1 K3 c L -
      (C0t + C1t * K1 * c ^ (-(1 / 2 : ℝ)) + C3t * K3) * c ^ (-(7 / 4 : ℝ)) ≤
      normDensity (bumpDW c (ceHhatBump χ h K1 K3 c)) c (Δ / c) := by
    rw [normDensity_bumpDW]
    have h1 := (Complex.abs_re_le_norm _).trans htb
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith [(abs_le.mp h1).1]
  have hsum := ceHhatBump_mac_sum_eq χ h K1 K3 c L
  -- Positive convex combination lower bound `m_tr * c^{-5/4}`
  set s := physShift (-1) c
  set γ := physGamma c s L
  set χv := χ (L / (3 * physDelta c))
  have hχ01 : 0 ≤ χv ∧ χv ≤ 1 := hχ.mem _
  have hleft_lb : c_gap * c ^ (-(5 / 4 : ℝ)) ≤ c⁻¹ * γ * (uctIflHhat (L - s) - hhatIoscD h c (L - s)) :=
    hgap hcg' hLlo hLhi
  have hright_lb : K3 * uctAlphaFl * (3 * a₁) ^ (-(3 / 2 : ℝ)) * c ^ (-(5 / 4 : ℝ)) ≤
      c⁻¹ * γ * physEta c K1 L * (hhatIoscD h c (L - s) + uctIflHhat (L - s)) + K3 * (c ^ 2)⁻¹ * uctIfl L := by
    have hη_nn : 0 ≤ physEta c K1 L := by unfold physEta; positivity
    have hD_nn : 0 ≤ hhatIoscD h c (L - s) := mul_nonneg (Real.exp_pos _).le (uctIoscH_nonneg hu0)
    have hF_nn : 0 ≤ uctIflHhat (L - s) := (uctIflHhat_pos hu0).le
    have ht1 : 0 ≤ c⁻¹ * γ * physEta c K1 L * (hhatIoscD h c (L - s) + uctIflHhat (L - s)) := by
      have : 0 ≤ γ := by linarith only [hγ_ge]
      positivity
    have hL32 : (3 * a₁) ^ (-(3 / 2 : ℝ)) * c ^ (3 / 4 : ℝ) ≤ L ^ (-(3 / 2 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hL0 hL_hi_c (by norm_num : -(3 / 2 : ℝ) ≤ 0)
      rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hc0 _).le, ← Real.rpow_mul hc0.le] at h1
      rw [show (-(1 / 2 : ℝ)) * (-(3 / 2 : ℝ)) = 3 / 4 by norm_num] at h1
      exact h1
    have hc54 : (c ^ 2)⁻¹ * c ^ (3 / 4 : ℝ) = c ^ (-(5 / 4 : ℝ)) := by
      rw [show (c ^ 2)⁻¹ = c ^ (-2 : ℝ) by rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
        ← Real.rpow_add hc0]; congr 1; norm_num
    have ht2 : K3 * uctAlphaFl * (3 * a₁) ^ (-(3 / 2 : ℝ)) * c ^ (-(5 / 4 : ℝ)) ≤ K3 * (c ^ 2)⁻¹ * uctIfl L := by
      unfold uctIfl
      calc K3 * uctAlphaFl * (3 * a₁) ^ (-(3 / 2 : ℝ)) * c ^ (-(5 / 4 : ℝ))
          = K3 * uctAlphaFl * (c ^ 2)⁻¹ * ((3 * a₁) ^ (-(3 / 2 : ℝ)) * c ^ (3 / 4 : ℝ)) := by rw [← hc54]; ring
        _ ≤ K3 * uctAlphaFl * (c ^ 2)⁻¹ * L ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hL32 (by positivity)
        _ = K3 * (c ^ 2)⁻¹ * (uctAlphaFl * L ^ (-(3 / 2 : ℝ))) := by ring
    linarith only [ht1, ht2]
  have hconv_lb : m_tr * c ^ (-(5 / 4 : ℝ)) ≤
      (1 - χv) * (c⁻¹ * γ * (uctIflHhat (L - s) - hhatIoscD h c (L - s))) +
      χv * (c⁻¹ * γ * physEta c K1 L * (hhatIoscD h c (L - s) + uctIflHhat (L - s)) +
        K3 * (c ^ 2)⁻¹ * uctIfl L) := by
    have h1 : m_tr * c ^ (-(5 / 4 : ℝ)) ≤ c⁻¹ * γ * (uctIflHhat (L - s) - hhatIoscD h c (L - s)) :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_pos_of_pos hc0 _).le).trans hleft_lb
    have h2 : m_tr * c ^ (-(5 / 4 : ℝ)) ≤
        c⁻¹ * γ * physEta c K1 L * (hhatIoscD h c (L - s) + uctIflHhat (L - s)) + K3 * (c ^ 2)⁻¹ * uctIfl L :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos hc0 _).le).trans hright_lb
    nlinarith only [h1, h2, hχ01.1, hχ01.2]
  -- Bound all errors by `K_err * c^{-11/8}`
  have hIfl_hi : uctIfl L ≤ K_L32 * c ^ (3 / 4 : ℝ) := by
    unfold uctIfl
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hL_lo_c (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hc0 _).le, ← Real.rpow_mul hc0.le] at h1
    rw [show (-(1 / 2 : ℝ)) * (-(3 / 2 : ℝ)) = 3 / 4 by norm_num] at h1
    rw [hKL32]
    exact (mul_le_mul_of_nonneg_left h1 hαfl.le).trans_eq (by ring)
  have hw_err : Cw * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) +
        c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - s) +
        c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then 1 else 0) +
        c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L) ≤ K_w * c ^ (-(11 / 8 : ℝ)) := by
    have hc_pow : ∀ p : ℝ, p ≤ -(11 / 8 : ℝ) → c ^ p ≤ c ^ (-(11 / 8 : ℝ)) := fun p hp =>
      Real.rpow_le_rpow_of_exponent_le hc1_le hp
    -- Term 1
    have ht1 : c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) ≤
        uctAlphaHhat * (3 / 4 * a₀) ^ (-(1 / 2 : ℝ)) * ((3 / 4 * a₀) ^ (-2 : ℝ) + 1) * c ^ (-(11 / 8 : ℝ)) := by
      have hL12 : L ^ (-(1 / 2 : ℝ)) ≤ (3 / 4 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hL_lo_c (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hc0 _).le, ← Real.rpow_mul hc0.le] at h1
        rw [show (-(1 / 2 : ℝ)) * (-(1 / 2 : ℝ)) = 1 / 4 by norm_num] at h1
        exact h1
      have hL2 : L ^ (-2 : ℝ) ≤ (3 / 4 * a₀) ^ (-2 : ℝ) * c := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hL_lo_c (by norm_num : (-2 : ℝ) ≤ 0)
        rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hc0 _).le, ← Real.rpow_mul hc0.le] at h1
        rw [show (-(1 / 2 : ℝ)) * (-2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
        exact h1
      have hfl_le : uctIflHhat L ≤ uctAlphaHhat * (3 / 4 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ) := by
        unfold uctIflHhat
        have he1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hL0])
        calc uctAlphaHhat * L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)
            ≤ uctAlphaHhat * ((3 / 4 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ)) * 1 := by gcongr
          _ = _ := by ring
      have hq_le : c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ ≤ ((3 / 4 * a₀) ^ (-2 : ℝ) + 1) * c⁻¹ := by
        have h1 : c ^ (-2 : ℝ) * L ^ (-2 : ℝ) ≤ (3 / 4 * a₀) ^ (-2 : ℝ) * c⁻¹ := by
          have e : c ^ (-2 : ℝ) * c = c⁻¹ := by
            calc c ^ (-2 : ℝ) * c = c ^ (-2 : ℝ) * c ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = c ^ ((-2 : ℝ) + 1) := (Real.rpow_add hc0 _ _).symm
              _ = c⁻¹ := by norm_num; exact Real.rpow_neg_one c
          calc c ^ (-2 : ℝ) * L ^ (-2 : ℝ) ≤ c ^ (-2 : ℝ) * ((3 / 4 * a₀) ^ (-2 : ℝ) * c) :=
                mul_le_mul_of_nonneg_left hL2 (Real.rpow_pos_of_pos hc0 _).le
            _ = (3 / 4 * a₀) ^ (-2 : ℝ) * (c ^ (-2 : ℝ) * c) := by ring
            _ = (3 / 4 * a₀) ^ (-2 : ℝ) * c⁻¹ := by rw [e]
        linarith only [h1]
      have h74 : c⁻¹ * c ^ (1 / 4 : ℝ) * c⁻¹ ≤ c ^ (-(11 / 8 : ℝ)) := by
        rw [← Real.rpow_neg_one c, ← Real.rpow_add hc0, ← Real.rpow_add hc0]
        exact hc_pow _ (by norm_num)
      calc c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹)
          ≤ c⁻¹ * (uctAlphaHhat * (3 / 4 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ)) *
              (((3 / 4 * a₀) ^ (-2 : ℝ) + 1) * c⁻¹) := by gcongr
        _ = uctAlphaHhat * (3 / 4 * a₀) ^ (-(1 / 2 : ℝ)) * ((3 / 4 * a₀) ^ (-2 : ℝ) + 1) *
              (c⁻¹ * c ^ (1 / 4 : ℝ) * c⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h74 (by positivity)
    -- Term 2
    have ht2 : c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - s) ≤
        3 * CD * (3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (-(11 / 8 : ℝ)) := by
      have hexp3 : Real.exp L ≤ 3 :=
        (Real.exp_le_exp.mpr hL_le_1).trans (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
      have hu12 : (L - s) ^ (-(1 / 2 : ℝ)) ≤ (3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hu_lo (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hc0 _).le, ← Real.rpow_mul hc0.le] at h1
        rw [show (-(1 / 2 : ℝ)) * (-(1 / 2 : ℝ)) = 1 / 4 by norm_num] at h1
        exact h1
      have hD_le : hhatIoscD h c (L - s) ≤ CD * ((3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ)) :=
        (hDbd hcD' hu0).trans (mul_le_mul_of_nonneg_left hu12 hCD0.le)
      have h74 : c ^ (-2 : ℝ) * c ^ (1 / 4 : ℝ) ≤ c ^ (-(11 / 8 : ℝ)) := by
        rw [← Real.rpow_add hc0]; exact hc_pow _ (by norm_num)
      calc c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - s)
          ≤ c ^ (-2 : ℝ) * 3 * (CD * ((3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ))) := by
            gcongr; exact mul_nonneg (Real.exp_pos _).le (uctIoscH_nonneg hu0)
        _ = 3 * CD * (3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) * (c ^ (-2 : ℝ) * c ^ (1 / 4 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h74 (by positivity)
    -- Term 3
    have ht3 : c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then (1 : ℝ) else 0) ≤ c ^ (-(11 / 8 : ℝ)) := by
      have hite : (if L ≤ 144 * physDelta c then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      calc c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then (1 : ℝ) else 0)
          ≤ c ^ (-(3 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hite (Real.rpow_pos_of_pos hc0 _).le
        _ = c ^ (-(3 / 2 : ℝ)) := mul_one _
        _ ≤ c ^ (-(11 / 8 : ℝ)) := hc_pow _ (by norm_num)
    -- Term 4
    have ht4 : c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L ≤ K_L32 * c ^ (-(11 / 8 : ℝ)) := by
      have h32 : c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * c ^ (3 / 4 : ℝ) ≤ c ^ (-(11 / 8 : ℝ)) := by
        rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; exact hc_pow _ (by norm_num)
      calc c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L
          ≤ c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * (K_L32 * c ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hIfl_hi (by positivity)
        _ = K_L32 * (c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * c ^ (3 / 4 : ℝ)) := by ring
        _ ≤ K_L32 * c ^ (-(11 / 8 : ℝ)) := mul_le_mul_of_nonneg_left h32 (by rw [hKL32]; positivity)
    rw [hKw]
    have hsum4 : c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) +
          c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - s) +
          c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then 1 else 0) +
          c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L ≤
        (uctAlphaHhat * (3 / 4 * a₀) ^ (-(1 / 2 : ℝ)) * ((3 / 4 * a₀) ^ (-2 : ℝ) + 1) +
          3 * CD * (3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) + 1 + K_L32) * c ^ (-(11 / 8 : ℝ)) := by
      linarith only [ht1, ht2, ht3, ht4]
    exact (mul_le_mul_of_nonneg_left hsum4 hCw0).trans_eq (by ring)
  have hb_err : (C0t + C1t * K1 * c ^ (-(1 / 2 : ℝ)) + C3t * K3) * c ^ (-(7 / 4 : ℝ)) ≤
      (C0t + C1t * K1 + C3t * K3) * c ^ (-(11 / 8 : ℝ)) := by
    have h1 : c ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1_le (by norm_num)
    have h2 : c ^ (-(7 / 4 : ℝ)) ≤ c ^ (-(11 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1_le (by norm_num)
    have h3 : C0t + C1t * K1 * c ^ (-(1 / 2 : ℝ)) + C3t * K3 ≤ C0t + C1t * K1 + C3t * K3 := by
      have hm : C1t * K1 * c ^ (-(1 / 2 : ℝ)) ≤ C1t * K1 := mul_le_of_le_one_right (mul_nonneg hC1t hK1) h1
      linarith only [hm]
    exact mul_le_mul h3 h2 (Real.rpow_pos_of_pos hc0 _).le (by positivity)
  have hr_err : C_refl * (Kd + K0 + 1 + K1) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L ≤
      C_refl * (Kd + K0 + 1 + K1) * K_L32 * c ^ (-(11 / 8 : ℝ)) := by
    have hc118 : c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * c ^ (3 / 4 : ℝ) = c ^ (-(11 / 8 : ℝ)) := by
      rw [show (c ^ 2)⁻¹ = c ^ (-2 : ℝ) by rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
        ← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; norm_num
    calc C_refl * (Kd + K0 + 1 + K1) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L
        ≤ C_refl * (Kd + K0 + 1 + K1) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * (K_L32 * c ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hIfl_hi (by positivity)
      _ = C_refl * (Kd + K0 + 1 + K1) * K_L32 * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * c ^ (3 / 4 : ℝ)) := by ring
      _ = _ := by rw [hc118]
  -- Compare `K_err * c^{-11/8}` against `m_tr * c^{-5/4}`
  have hKerr_small : K_err * c ^ (-(11 / 8 : ℝ)) ≤ (m_tr / 2) * c ^ (-(5 / 4 : ℝ)) := by
    have hsplit : c ^ (-(11 / 8 : ℝ)) = c ^ (-(1 / 8 : ℝ)) * c ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have h1 : K_err * c ^ (-(1 / 8 : ℝ)) ≤ m_tr / 2 := by
      calc K_err * c ^ (-(1 / 8 : ℝ)) ≤ K_err * (m_tr / (2 * (K_err + 1))) :=
            mul_le_mul_of_nonneg_left (hcerr c hcerr') hKerr0
        _ ≤ m_tr / 2 := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hKerr0, hmtr0]
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hc0 _).le
  have hnd_lb : (m_tr / 2) * c ^ (-(5 / 4 : ℝ)) ≤
      normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) := by
    have h1 : -(d * (ceG1HatDens c L).re) - K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c) -
        normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c (Δ / c) ≥
        -(|d * (ceG1HatDens c L).re| + |K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c)| +
          |normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c (Δ / c)|) := by
      have ha := le_abs_self (d * (ceG1HatDens c L).re)
      have hb := le_abs_self (K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c))
      have hc' := le_abs_self (normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c (Δ / c))
      linarith only [ha, hb, hc']
    have hKerr_sum : K_w * c ^ (-(11 / 8 : ℝ)) +
        (C0t + C1t * K1 + C3t * K3) * c ^ (-(11 / 8 : ℝ)) +
        C_refl * (Kd + K0 + 1 + K1) * K_L32 * c ^ (-(11 / 8 : ℝ)) =
        K_err * c ^ (-(11 / 8 : ℝ)) := by rw [hKerr]; ring
    linarith only [hsp, hfl_nn, h1, hrefl_bd, hr_err, hw_c, hb_re, hsum, hconv_lb, hw_err, hb_err, hKerr_small, hKerr_sum]
  have hnd_pos : 0 < normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) :=
    lt_of_lt_of_le (by positivity) hnd_lb
  exact ⟨hnd_pos, admissF_pos_and_refl_neg hc2 hΔ hadm hnd_pos⟩

/-- info: 'FormalResearch.SignUncertainty.fct_ce_hhat_trans_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_hhat_trans_pos

/-- **Macroscopic-band positivity of `ĥ_c`** (`3 δ_L ≤ L ≤ ¼ log c`, Proposition FCT.8):
for `1 ≤ K₄` and `h : FctWarpSolveStmtK .ce K4`, there exist `K_* ≥ 1`, `K₁_min > 0`, and `K₃_min > 0`
(with `K₁_min, K₃_min` depending only on `χ, K₄, h`) such that for all `K_fl ≥ K_*`, `K₁ ≥ K₁_min`,
`K₃ ≥ K₃_min`, `K₀, K₂, K_d ≥ 0`, and all sufficiently large `c`, on `3 δ_L ≤ log(π² Δ / c) ≤ ¼ log c`
and `d ∈ [0, K_d c^{-13/12}]`,
`(K₃ / 4) c⁻² I_fl(L) ≤ normDensity (ceWhat ...) c (Δ / c)` and `admissF c (W̃_{-h_c}(1 - ·)) Δ ≤ 0`. -/
theorem fct_ce_hhat_mac_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) :
    ∃ Kst K1_min K3_min : ℝ, 1 ≤ Kst ∧ 0 < K1_min ∧ 0 < K3_min ∧
      ∀ {Kfl K0 K1 K2 K3 Kd : ℝ}, Kst ≤ Kfl → 0 ≤ K0 → K1_min ≤ K1 → 0 ≤ K2 → K3_min ≤ K3 → 0 ≤ Kd →
      ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 < Δ → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
        3 * physDelta c ≤ Real.log (π ^ 2 * Δ / c) →
        Real.log (π ^ 2 * Δ / c) ≤ 1 / 4 * Real.log c →
        (K3 / 4) * (c ^ 2)⁻¹ * uctIfl (Real.log (π ^ 2 * Δ / c)) ≤
          normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) ∧
        0 < normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) ∧
        0 < admissF c (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ ∧
        admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0 := by
  obtain ⟨Kst, C_refl, hKst1, hCrefl0, hrefl_all⟩ := ceWhat_refl_errors_bound hχ hK4 h
  obtain ⟨Cw, C0b, C1b, C3b, c_mw, hCw0, hC0b, hC1b, hC3b, _, hmw⟩ :=
    ceHhatBump_mac_warp_lower hχ hK4 h (fctHhatMac_ce hK4 h)
  obtain ⟨C_dec, c_dec, hCdec0, _, hdec⟩ := hhatIoscD_exp_decay hK4 h
  obtain ⟨a₀, a₁, c_gs, ha₀, ha₁, _, hgs⟩ := hhat_gamma_shift_bounds
  set K1_min : ℝ := 8 * Cw + 1 with hK1min
  set K3_min : ℝ := 4 * (Cw * C_dec + C0b) + 1 with hK3min
  refine ⟨Kst, K1_min, K3_min, hKst1, by rw [hK1min]; positivity, by rw [hK3min]; positivity,
    fun {Kfl K0 K1 K2 K3 Kd} hKfl hK0 hK1 hK2 hK3 hKd => ?_⟩
  have hKfl_pos : 0 < Kfl := lt_of_lt_of_le (by norm_num) (hKst1.trans hKfl)
  have hK1_nn : 0 ≤ K1 := by rw [hK1min] at hK1; linarith only [hK1, hCw0]
  have hK3_pos : 0 < K3 := by
    rw [hK3min] at hK3
    have : 0 ≤ Cw * C_dec + C0b := by positivity
    linarith only [hK3, this]
  obtain ⟨c_adm, _, hadm_split⟩ := ceWhat_admiss_and_split hχ hK4 h K1 K3
  obtain ⟨c_r, hcr64, hrefl⟩ := hrefl_all hKfl
  have hαfl : 0 < uctAlphaFl := uctAlphaFl_pos
  -- Smallness thresholds for `o(c⁻² I_fl(L))` terms against `(K3 / 2) c⁻² I_fl(L)`
  set K_o : ℝ := Cw * (144 * a₁) ^ (3 / 2 : ℝ) / uctAlphaFl + Cw + C1b * K1 + C3b * K3 +
      C_refl * (Kd + K0 + 1 + K1) with hKo
  have hKo0 : 0 ≤ K_o := by rw [hKo]; positivity
  obtain ⟨c_o, _, hco⟩ := FctSym.exists_rpow_neg_le (p := 1 / 8) (η := K3 / (2 * (K_o + 1))) (by norm_num) (by positivity)
  refine ⟨max (max (max c_adm c_mw) (max c_dec c_gs)) (max c_r c_o),
    le_trans hcr64 (le_trans (le_max_left _ _) (le_max_right _ _)),
    fun {c Δ d} hc hΔ hd0 hd_hi hLlo hLhi => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcadm', hcmw'⟩, ⟨hcdec', hcgs'⟩⟩, ⟨hcr', hco'⟩⟩ := hc
  have hc64 : 64 ≤ c := hcr64.trans hcr'
  have hc0 : 0 < c := by linarith only [hc64]
  have hc1_le : 1 ≤ c := by linarith only [hc64]
  have hc2 : 2 ≤ c := by linarith only [hc64]
  have hξ : 0 < Δ / c := div_pos hΔ hc0
  have hlog_eq : Real.log (π ^ 2 * (Δ / c)) = Real.log (π ^ 2 * Δ / c) := by congr 1; ring
  set L : ℝ := Real.log (π ^ 2 * Δ / c) with hLdef
  have hL_ge34 : 3 / 4 * physDelta c ≤ L := by
    have hδ0 : 0 < physDelta c := uctM_pos (Real.rpow_pos_of_pos hc0 _)
    linarith only [hLlo, hδ0]
  obtain ⟨hδ_lo, hδ_hi, _, hs4, _, hu_hi, hu_lo, hγ_ge, _⟩ := hgs hcgs' hL_ge34
  have hδ0 : 0 < physDelta c := lt_of_lt_of_le (by positivity) hδ_lo
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLlo
  have hu0 : 0 < L - physShift (-1) c := lt_of_lt_of_le (by positivity) hu_lo
  have hξ_eq : Real.exp L / π ^ 2 = Δ / c := by
    rw [hLdef, Real.exp_log (by positivity : 0 < π ^ 2 * Δ / c)]
    field_simp [Real.pi_pos.ne']
  obtain ⟨hadm, hsplit⟩ := hadm_split K0 K2 d hKfl_pos hK1_nn hcadm'
  have hsp := hsplit hξ
  rw [hlog_eq] at hsp
  obtain ⟨hfl_nn, hrefl_bd⟩ := hrefl hK0 hK1_nn hK2 hKd hcr' hξ hd0 hd_hi (by rwa [hlog_eq])
  rw [hlog_eq] at hrefl_bd
  have hmw_c := hmw K1 K3 c L hcmw' hL_ge34 hLhi
  rw [hξ_eq, abs_of_nonneg hK1_nn, abs_of_nonneg hK3_pos.le] at hmw_c
  -- `χ(L / (3 δ_L)) = 1`
  have hχ1 : χ (L / (3 * physDelta c)) = 1 := hχ.one _ (by rw [le_div_iff₀ (by positivity)]; linarith only [hLlo])
  simp only [hχ1, sub_self, zero_mul, zero_add, one_mul] at hmw_c
  -- Compare `uctIflHhat (L - s) ≥ 1/4 * uctIflHhat L`
  set s := physShift (-1) c
  set γ := physGamma c s L
  have hIflH_cmp : 1 / 4 * uctIflHhat L ≤ uctIflHhat (L - s) := by
    unfold uctIflHhat
    have h1 : 1 / 2 * L ^ (-(1 / 2 : ℝ)) ≤ (L - s) ^ (-(1 / 2 : ℝ)) := by
      have ha := Real.rpow_le_rpow_of_nonpos hu0 hu_hi (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rw [Real.mul_rpow (by norm_num) hL0.le] at ha
      have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), one_div]
        apply inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        calc (2 : ℝ) ^ (2⁻¹ : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hL0 _).le).trans ha
    have h2 : 1 / 2 * Real.exp (-L) ≤ Real.exp (-(L - s)) := by
      have hs_exp : 1 / 2 ≤ Real.exp s := by
        have h1' : Real.exp (-s) ≤ 2 := by
          have ha' : Real.exp (-s) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hs4).1])
          have hb' : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
          have hc' : Real.exp 1 < 16 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          by_contra hgt; push Not at hgt
          have : (2 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 :=
            pow_lt_pow_left₀ (lt_of_lt_of_le hgt ha') (by norm_num) (by decide)
          nlinarith only [hb', hc', this]
        rw [Real.exp_neg] at h1'
        have := inv_anti₀ (inv_pos.mpr (Real.exp_pos s)) h1'
        rw [inv_inv] at this; linarith only [this]
      rw [show -(L - s) = -L + s by ring, Real.exp_add]
      nlinarith only [hs_exp, Real.exp_pos (-L)]
    have hαh0 : 0 ≤ uctAlphaHhat := uctAlphaHhat_pos.le
    calc 1 / 4 * (uctAlphaHhat * L ^ (-(1 / 2 : ℝ)) * Real.exp (-L))
        = uctAlphaHhat * (1 / 2 * L ^ (-(1 / 2 : ℝ))) * (1 / 2 * Real.exp (-L)) := by ring
      _ ≤ uctAlphaHhat * (L - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(L - s)) := by gcongr
  -- Absorb warp error term 1 (`c⁻¹ I_fl^ĥ(L)(c⁻² L⁻² + c⁻¹)`) and `L ≤ 1` part of term 2 into the `K1` reserve,
  -- and `L ≥ 1` part of term 2 into `Cw * C_dec * c⁻² * I_fl(L)`.
  have hK1_dom : Cw * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) +
        c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - s)) ≤
      c⁻¹ * γ * physEta c K1 L * (hhatIoscD h c (L - s) + uctIflHhat (L - s)) +
        Cw * C_dec * (c ^ 2)⁻¹ * uctIfl L := by
    have hη_eq : physEta c K1 L = K1 * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) := by
      unfold physEta
      have : c⁻¹ ^ 2 = c ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      rw [this]
    have hD_nn : 0 ≤ hhatIoscD h c (L - s) := mul_nonneg (Real.exp_pos _).le (uctIoscH_nonneg hu0)
    have hQ_nn : 0 ≤ c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ := by positivity
    have hpart_F : Cw * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹)) ≤
        c⁻¹ * γ * physEta c K1 L * uctIflHhat (L - s) := by
      rw [hη_eq]
      have hK1_8 : Cw ≤ K1 * (1 / 2) * (1 / 4) := by rw [hK1min] at hK1; linarith only [hK1]
      calc Cw * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹))
          ≤ (K1 * (1 / 2) * (1 / 4)) * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹)) :=
            mul_le_mul_of_nonneg_right hK1_8 (by have := (uctIflHhat_pos hL0).le; positivity)
        _ = c⁻¹ * (1 / 2) * (K1 * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹)) * (1 / 4 * uctIflHhat L) := by ring
        _ ≤ c⁻¹ * γ * (K1 * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹)) * uctIflHhat (L - s) := by
            gcongr; exact mul_nonneg (by norm_num) (uctIflHhat_pos hL0).le
    have hpart_D : Cw * (c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - s)) ≤
        c⁻¹ * γ * physEta c K1 L * hhatIoscD h c (L - s) + Cw * C_dec * (c ^ 2)⁻¹ * uctIfl L := by
      have hcn : c ^ (-2 : ℝ) = (c ^ 2)⁻¹ := by
        rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rcases le_or_gt L 1 with hL1 | hL1
      · have hexp3 : Real.exp L ≤ 3 :=
          (Real.exp_le_exp.mpr hL1).trans (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
        have hK1_3 : 3 * Cw ≤ (1 / 2) * K1 := by rw [hK1min] at hK1; linarith only [hK1, hCw0]
        have h1 : Cw * (c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - s)) ≤
            c⁻¹ * γ * physEta c K1 L * hhatIoscD h c (L - s) := by
          rw [hη_eq, hcn]
          have hq : c⁻¹ ≤ (c ^ 2)⁻¹ * L ^ (-2 : ℝ) + c⁻¹ := le_add_of_nonneg_left (by positivity)
          calc Cw * ((c ^ 2)⁻¹ * Real.exp L * hhatIoscD h c (L - s))
              ≤ Cw * ((c ^ 2)⁻¹ * 3 * hhatIoscD h c (L - s)) := by gcongr
            _ = (3 * Cw) * (c⁻¹ * c⁻¹ * hhatIoscD h c (L - s)) := by field_simp
            _ ≤ ((1 / 2) * K1) * (c⁻¹ * c⁻¹ * hhatIoscD h c (L - s)) :=
                mul_le_mul_of_nonneg_right hK1_3 (by positivity)
            _ = c⁻¹ * (1 / 2) * (K1 * c⁻¹) * hhatIoscD h c (L - s) := by ring
            _ ≤ c⁻¹ * γ * (K1 * ((c ^ 2)⁻¹ * L ^ (-2 : ℝ) + c⁻¹)) * hhatIoscD h c (L - s) := by gcongr
        have h2 : 0 ≤ Cw * C_dec * (c ^ 2)⁻¹ * uctIfl L := by unfold uctIfl; positivity
        linarith only [h1, h2]
      · have hd := hdec hcdec' hL1.le
        have h1 : Cw * (c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - s)) ≤ Cw * C_dec * (c ^ 2)⁻¹ * uctIfl L := by
          rw [hcn]
          calc Cw * ((c ^ 2)⁻¹ * Real.exp L * hhatIoscD h c (L - s))
              = Cw * (c ^ 2)⁻¹ * (Real.exp L * hhatIoscD h c (L - s)) := by ring
            _ ≤ Cw * (c ^ 2)⁻¹ * (C_dec * uctIfl L) := mul_le_mul_of_nonneg_left hd (by positivity)
            _ = Cw * C_dec * (c ^ 2)⁻¹ * uctIfl L := by ring
        have h2 : 0 ≤ c⁻¹ * γ * physEta c K1 L * hhatIoscD h c (L - s) := by
          rw [hη_eq]
          have : 0 ≤ γ := by linarith only [hγ_ge]
          positivity
        linarith only [h1, h2]
    linarith only [hpart_F, hpart_D]
  -- Absorb remaining `o(c⁻² I_fl(L))` terms into `K_o * c^{-1/8} * c⁻² * I_fl(L)`
  have hcurv_ind : Cw * (c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then 1 else 0)) ≤
      (Cw * (144 * a₁) ^ (3 / 2 : ℝ) / uctAlphaFl) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by
    split_ifs with h144
    · have hL_hi : L ≤ (144 * a₁) * c ^ (-(1 / 2 : ℝ)) := by linarith only [h144, hδ_hi]
      have hL32 : (144 * a₁) ^ (-(3 / 2 : ℝ)) * c ^ (3 / 4 : ℝ) ≤ L ^ (-(3 / 2 : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos hL0 hL_hi (by norm_num : -(3 / 2 : ℝ) ≤ 0)
        rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hc0 _).le, ← Real.rpow_mul hc0.le] at h1
        rw [show (-(1 / 2 : ℝ)) * (-(3 / 2 : ℝ)) = 3 / 4 by norm_num] at h1
        exact h1
      have hc_le : c ^ (-(3 / 2 : ℝ)) ≤ c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * c ^ (3 / 4 : ℝ) := by
        rw [show (c ^ 2)⁻¹ = c ^ (-2 : ℝ) by rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
          ← Real.rpow_add hc0, ← Real.rpow_add hc0]
        exact Real.rpow_le_rpow_of_exponent_le hc1_le (by norm_num)
      have hinv144 : (144 * a₁) ^ (3 / 2 : ℝ) * (144 * a₁) ^ (-(3 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      unfold uctIfl
      calc Cw * (c ^ (-(3 / 2 : ℝ)) * 1) = Cw * c ^ (-(3 / 2 : ℝ)) := by ring
        _ ≤ Cw * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * c ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hc_le hCw0
        _ = (Cw * (144 * a₁) ^ (3 / 2 : ℝ) / uctAlphaFl) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ *
              (uctAlphaFl * ((144 * a₁) ^ (-(3 / 2 : ℝ)) * c ^ (3 / 4 : ℝ))) := by
            have e1 : Cw * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * c ^ (3 / 4 : ℝ)) =
                Cw * (c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * c ^ (3 / 4 : ℝ)) *
                  ((144 * a₁) ^ (3 / 2 : ℝ) * (144 * a₁) ^ (-(3 / 2 : ℝ))) := by rw [hinv144, mul_one]
            rw [e1]; field_simp [hαfl.ne']
        _ ≤ _ := by gcongr
    · rw [mul_zero, mul_zero]; unfold uctIfl; positivity
  have hIfl_pos : 0 < uctIfl L := by unfold uctIfl; positivity
  have hcw14 : Cw * (c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L) ≤
      Cw * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by
    have hcn : c ^ (-2 : ℝ) = (c ^ 2)⁻¹ := by
      rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : c ^ (-(1 / 4 : ℝ)) ≤ c ^ (-(1 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1_le (by norm_num)
    calc Cw * (c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L)
        = Cw * c ^ (-(1 / 4 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by rw [hcn]; ring
      _ ≤ Cw * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by gcongr
  have hb_o : (C1b * K1 * c⁻¹ + C3b * K3 * c ^ (-(1 / 2 : ℝ))) * (c ^ 2)⁻¹ * uctIfl L ≤
      (C1b * K1 + C3b * K3) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by
    have h1 : c⁻¹ ≤ c ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hc1_le (by norm_num)
    have h2 : c ^ (-(1 / 2 : ℝ)) ≤ c ^ (-(1 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1_le (by norm_num)
    have h3 : C1b * K1 * c⁻¹ + C3b * K3 * c ^ (-(1 / 2 : ℝ)) ≤ (C1b * K1 + C3b * K3) * c ^ (-(1 / 8 : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC1b hK1_nn)
      have hb := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC3b hK3_pos.le)
      linarith only [ha, hb]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) hIfl_pos.le
  have hKo_small : K_o * c ^ (-(1 / 8 : ℝ)) ≤ K3 / 2 := by
    calc K_o * c ^ (-(1 / 8 : ℝ)) ≤ K_o * (K3 / (2 * (K_o + 1))) := mul_le_mul_of_nonneg_left (hco c hco') hKo0
      _ ≤ K3 / 2 := by rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hKo0, hK3_pos]
  have hK3_main : Cw * C_dec + C0b ≤ K3 / 4 := by rw [hK3min] at hK3; linarith only [hK3]
  have hnd_lb : (K3 / 4) * (c ^ 2)⁻¹ * uctIfl L ≤
      normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) := by
    have h1 : -(d * (ceG1HatDens c L).re) - K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c) -
        normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c (Δ / c) ≥
        -(|d * (ceG1HatDens c L).re| + |K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c)| +
          |normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c (Δ / c)|) := by
      have ha := le_abs_self (d * (ceG1HatDens c L).re)
      have hb := le_abs_self (K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c))
      have hc' := le_abs_self (normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c (Δ / c))
      linarith only [ha, hb, hc']
    have h2 : K_o * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L ≤ (K3 / 2) * (c ^ 2)⁻¹ * uctIfl L := by
      have hpos : 0 ≤ (c ^ 2)⁻¹ * uctIfl L := by positivity
      have := mul_le_mul_of_nonneg_right hKo_small hpos
      linarith only [this]
    have h3 : (Cw * C_dec + C0b) * (c ^ 2)⁻¹ * uctIfl L ≤ (K3 / 4) * (c ^ 2)⁻¹ * uctIfl L := by
      have hpos : 0 ≤ (c ^ 2)⁻¹ * uctIfl L := by positivity
      have := mul_le_mul_of_nonneg_right hK3_main hpos
      linarith only [this]
    have h4 : (C0b + C1b * K1 * c⁻¹ + C3b * K3 * c ^ (-(1 / 2 : ℝ))) * (c ^ 2)⁻¹ * uctIfl L =
        C0b * (c ^ 2)⁻¹ * uctIfl L + (C1b * K1 * c⁻¹ + C3b * K3 * c ^ (-(1 / 2 : ℝ))) * (c ^ 2)⁻¹ * uctIfl L := by ring
    have h5 : Cw * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) +
          c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - s) +
          c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then 1 else 0) +
          c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L) =
        Cw * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) +
          c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - s)) +
        Cw * (c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then 1 else 0)) +
        Cw * (c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L) := by ring
    have hKo_sum : ((Cw * (144 * a₁) ^ (3 / 2 : ℝ) / uctAlphaFl) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L) +
        (Cw * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L) +
        ((C1b * K1 + C3b * K3) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L) +
        (C_refl * (Kd + K0 + 1 + K1) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L) =
        K_o * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L := by rw [hKo]; ring
    linarith only [hsp, hfl_nn, h1, hrefl_bd, hmw_c, hK1_dom, hcurv_ind, hcw14, hb_o, h2, h3, h4, h5, hKo_sum]
  have hnd_pos : 0 < normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) :=
    lt_of_lt_of_le (by positivity) hnd_lb
  exact ⟨hnd_lb, hnd_pos, admissF_pos_and_refl_neg hc2 hΔ hadm hnd_pos⟩

/-- info: 'FormalResearch.SignUncertainty.fct_ce_hhat_mac_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_hhat_mac_pos

/-- **Far-band positivity of `ĥ_c`** (`¼ log c ≤ L`, Proposition FCT.8):
for `1 ≤ K₄`, `K_* ≤ K_fl`, `0 ≤ K₀, K₁, K₂, K_d`, `0 < K₃`, and all sufficiently large `c`,
on `¼ log c ≤ log(π² Δ / c)` and `d ∈ [0, K_d c^{-13/12}]`,
`(K₃ / 2) c⁻² I_fl(L) ≤ normDensity (ceWhat ...) c (Δ / c)` and `admissF c (W̃_{-h_c}(1 - ·)) Δ ≤ 0`. -/
theorem fct_ce_hhat_far_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) :
    ∃ Kst : ℝ, 1 ≤ Kst ∧
      ∀ {Kfl K0 K1 K2 K3 Kd : ℝ}, Kst ≤ Kfl → 0 ≤ K0 → 0 ≤ K1 → 0 ≤ K2 → 0 < K3 → 0 ≤ Kd →
      ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 < Δ → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
        1 / 4 * Real.log c ≤ Real.log (π ^ 2 * Δ / c) →
        (K3 / 2) * (c ^ 2)⁻¹ * uctIfl (Real.log (π ^ 2 * Δ / c)) ≤
          normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) ∧
        0 < normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) ∧
        0 < admissF c (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ ∧
        admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0 := by
  obtain ⟨Kst, C_refl, hKst1, hCrefl0, hrefl_all⟩ := ceWhat_refl_errors_bound hχ hK4 h
  obtain ⟨Ctot, C1f, C3f, c_fw, hCtot, hC1f, hC3f, hcfw_exp, hfw⟩ :=
    ceHhatBump_far_warp_lower hχ hK4 h (fctHhatFar_ce hK4 h)
  obtain ⟨_, a₁, c_gs, _, ha₁, _, hgs⟩ := hhat_gamma_shift_bounds
  refine ⟨Kst, hKst1, fun {Kfl K0 K1 K2 K3 Kd} hKfl hK0 hK1 hK2 hK3 hKd => ?_⟩
  have hKfl_pos : 0 < Kfl := lt_of_lt_of_le (by norm_num) (hKst1.trans hKfl)
  obtain ⟨c_adm, _, hadm_split⟩ := ceWhat_admiss_and_split hχ hK4 h K1 K3
  obtain ⟨c_r, hcr64, hrefl⟩ := hrefl_all hKfl
  have hαfl : 0 < uctAlphaFl := uctAlphaFl_pos
  set C_f : ℝ := (Ctot + C1f * K1 + C3f * K3) / uctAlphaFl with hCf
  have hCf0 : 0 ≤ C_f := by rw [hCf]; positivity
  set L_req : ℝ := (4 * C_f / K3 + 1) ^ 2 with hLreq
  obtain ⟨c_o, _, hco⟩ := FctSym.exists_rpow_neg_le (p := 1 / 8)
    (η := K3 / (4 * (C_refl * (Kd + K0 + 1 + K1) + 1))) (by norm_num) (by positivity)
  obtain ⟨c_δ, _, hcδ⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2) (η := 1 / (a₁ + 1)) (by norm_num) (by positivity)
  refine ⟨max (max (max c_adm c_fw) (max c_gs c_r)) (max (max c_o c_δ) (Real.exp (4 * L_req))),
    le_trans hcr64 (le_trans (le_max_right c_gs c_r) (le_trans (le_max_right _ _) (le_max_left _ _))),
    fun {c Δ d} hc hΔ hd0 hd_hi hLlo => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcadm', hcfw'⟩, ⟨hcgs', hcr'⟩⟩, ⟨⟨hco', hcδ'⟩, hceL⟩⟩ := hc
  have hc64 : 64 ≤ c := hcr64.trans hcr'
  have hc0 : 0 < c := by linarith only [hc64]
  have hc1_le : 1 ≤ c := by linarith only [hc64]
  have hc2 : 2 ≤ c := by linarith only [hc64]
  have hξ : 0 < Δ / c := div_pos hΔ hc0
  have hlog_eq : Real.log (π ^ 2 * (Δ / c)) = Real.log (π ^ 2 * Δ / c) := by congr 1; ring
  set L : ℝ := Real.log (π ^ 2 * Δ / c) with hLdef
  have hL_ge_req : L_req ≤ L := by
    have h1 : 4 * L_req ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr hceL
    linarith only [h1, hLlo]
  have hL1 : 1 ≤ L := by
    have : 1 ≤ L_req := by rw [hLreq]; nlinarith [show (0 : ℝ) ≤ 4 * C_f / K3 by positivity]
    linarith only [this, hL_ge_req]
  have hL0 : 0 < L := by linarith only [hL1]
  have hL_ge34 : 3 / 4 * physDelta c ≤ L := by
    have hδ_hi : physDelta c ≤ a₁ * c ^ (-(1 / 2 : ℝ)) := by
      -- From `physDelta_bounds` via `hgs` at `L' = max L (3/4 δ)`
      have hδ0 : 0 < physDelta c := uctM_pos (Real.rpow_pos_of_pos hc0 _)
      exact (hgs hcgs' (le_refl (3 / 4 * physDelta c))).2.1
    have hδ_le1 : physDelta c ≤ 1 := by
      calc physDelta c ≤ a₁ * c ^ (-(1 / 2 : ℝ)) := hδ_hi
        _ ≤ a₁ * (1 / (a₁ + 1)) := mul_le_mul_of_nonneg_left (hcδ c hcδ') ha₁.le
        _ ≤ 1 := by rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; linarith only [ha₁]
    linarith only [hL1, hδ_le1]
  have hξ_eq : Real.exp L / π ^ 2 = Δ / c := by
    rw [hLdef, Real.exp_log (by positivity : 0 < π ^ 2 * Δ / c)]
    field_simp [Real.pi_pos.ne']
  obtain ⟨hadm, hsplit⟩ := hadm_split K0 K2 d hKfl_pos hK1 hcadm'
  have hsp := hsplit hξ
  rw [hlog_eq] at hsp
  obtain ⟨hfl_nn, hrefl_bd⟩ := hrefl hK0 hK1 hK2 hKd hcr' hξ hd0 hd_hi (by rwa [hlog_eq])
  rw [hlog_eq] at hrefl_bd
  have hfw_c := hfw hK1 hK3.le hcfw' hLlo
  rw [hξ_eq] at hfw_c
  -- Far inversion error `≤ (K3 / 4) * c⁻² * I_fl(L)`
  have hfar_err : (Ctot + C1f * K1 * c⁻¹ + C3f * K3 * c⁻¹) * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ ≤
      (K3 / 4) * (c ^ 2)⁻¹ * uctIfl L := by
    have hci : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1_le
    have hC_le : Ctot + C1f * K1 * c⁻¹ + C3f * K3 * c⁻¹ ≤ C_f * uctAlphaFl := by
      have e : C_f * uctAlphaFl = Ctot + C1f * K1 + C3f * K3 := by rw [hCf]; field_simp [hαfl.ne']
      have h1 : C1f * K1 * c⁻¹ ≤ C1f * K1 := mul_le_of_le_one_right (mul_nonneg hC1f hK1) hci
      have h2 : C3f * K3 * c⁻¹ ≤ C3f * K3 := mul_le_of_le_one_right (mul_nonneg hC3f hK3.le) hci
      rw [e]; linarith only [h1, h2]
    have hL12 : C_f * L ^ (-(1 / 2 : ℝ)) ≤ K3 / 4 := by
      have hsq : 4 * C_f / K3 + 1 ≤ Real.sqrt L := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C_f / K3 + 1)]
        exact Real.sqrt_le_sqrt hL_ge_req
      have hsq0 : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
      rw [Real.rpow_neg hL0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_le_iff₀ hsq0]
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ K3 / 4)
      have e : K3 / 4 * (4 * C_f / K3 + 1) = C_f + K3 / 4 := by field_simp [hK3.ne']
      linarith only [hmul, e, hK3]
    have hL2_eq : (L ^ 2)⁻¹ = L ^ (-(1 / 2 : ℝ)) * L ^ (-(3 / 2 : ℝ)) := by
      rw [show (L ^ 2)⁻¹ = L ^ (-2 : ℝ) by rw [Real.rpow_neg hL0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
        ← Real.rpow_add hL0]; congr 1; norm_num
    unfold uctIfl
    calc (Ctot + C1f * K1 * c⁻¹ + C3f * K3 * c⁻¹) * (c ^ 2)⁻¹ * (L ^ 2)⁻¹
        ≤ (C_f * uctAlphaFl) * (c ^ 2)⁻¹ * (L ^ (-(1 / 2 : ℝ)) * L ^ (-(3 / 2 : ℝ))) := by
          rw [hL2_eq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (by positivity)) (by positivity)
      _ = (C_f * L ^ (-(1 / 2 : ℝ))) * (c ^ 2)⁻¹ * (uctAlphaFl * L ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ (K3 / 4) * (c ^ 2)⁻¹ * (uctAlphaFl * L ^ (-(3 / 2 : ℝ))) := by gcongr
  have hrefl_small : C_refl * (Kd + K0 + 1 + K1) * c ^ (-(1 / 8 : ℝ)) * (c ^ 2)⁻¹ * uctIfl L ≤
      (K3 / 4) * (c ^ 2)⁻¹ * uctIfl L := by
    have h1 : C_refl * (Kd + K0 + 1 + K1) * c ^ (-(1 / 8 : ℝ)) ≤ K3 / 4 := by
      calc C_refl * (Kd + K0 + 1 + K1) * c ^ (-(1 / 8 : ℝ))
          ≤ C_refl * (Kd + K0 + 1 + K1) * (K3 / (4 * (C_refl * (Kd + K0 + 1 + K1) + 1))) :=
            mul_le_mul_of_nonneg_left (hco c hco') (by positivity)
        _ ≤ K3 / 4 := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hnn : 0 ≤ C_refl * (Kd + K0 + 1 + K1) := by positivity
            nlinarith only [hnn, hK3]
    have hIfl_nn : 0 ≤ (c ^ 2)⁻¹ * uctIfl L := by unfold uctIfl; positivity
    have := mul_le_mul_of_nonneg_right h1 hIfl_nn
    linarith only [this]
  have hnd_lb : (K3 / 2) * (c ^ 2)⁻¹ * uctIfl L ≤
      normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) := by
    have h1 : -(d * (ceG1HatDens c L).re) - K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c) -
        normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c (Δ / c) ≥
        -(|d * (ceG1HatDens c L).re| + |K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c)| +
          |normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c (Δ / c)|) := by
      have ha := le_abs_self (d * (ceG1HatDens c L).re)
      have hb := le_abs_self (K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c))
      have hc' := le_abs_self (normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c (Δ / c))
      linarith only [ha, hb, hc']
    linarith only [hsp, hfl_nn, h1, hrefl_bd, hrefl_small, hfw_c, hfar_err]
  have hnd_pos : 0 < normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) := by
    have : 0 < uctIfl L := by unfold uctIfl; positivity
    exact lt_of_lt_of_le (by positivity) hnd_lb
  exact ⟨hnd_lb, hnd_pos, admissF_pos_and_refl_neg hc2 hΔ hadm hnd_pos⟩

/-- info: 'FormalResearch.SignUncertainty.fct_ce_hhat_far_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_hhat_far_pos

/-- **Combined positivity of `ĥ_c` across the transition, macroscopic, and far bands (`¾ δ_L ≤ L`,
Proposition FCT.8)**: for `1 ≤ K₄` and `h : FctWarpSolveStmtK .ce K4`, there exist `K_* ≥ 1`, `K₁_min > 0`,
and `K₃_min > 0` (with `K₁_min, K₃_min` depending only on `χ, K₄, h`) such that for all `K_fl ≥ K_*`,
`K₁ ≥ K₁_min`, `K₃ ≥ K₃_min`, `K₀, K₂, K_d ≥ 0`, and all sufficiently large `c`, for every `Δ > 0` with
`¾ δ_L ≤ log(π² Δ / c)` and every `d ∈ [0, K_d c^{-13/12}]`:
- `0 < normDensity (ceWhat ...) c (Δ / c)`,
- `0 < admissF c (ceWhat ...) Δ`, and
- `admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0`
  (i.e. `ĥ_c(Δ) ≥ 0` in the sign convention of the `-h_c` / `ĥ_c` reflection assembly). -/
theorem fct_ce_hhat_upper_bands_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) :
    ∃ Kst K1_min K3_min : ℝ, 1 ≤ Kst ∧ 0 < K1_min ∧ 0 < K3_min ∧
      ∀ {Kfl K0 K1 K2 K3 Kd : ℝ}, Kst ≤ Kfl → 0 ≤ K0 → K1_min ≤ K1 → 0 ≤ K2 → K3_min ≤ K3 → 0 ≤ Kd →
      ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 < Δ → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
        3 / 4 * physDelta c ≤ Real.log (π ^ 2 * Δ / c) →
        0 < normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) ∧
        0 < admissF c (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ ∧
        admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0 := by
  obtain ⟨Kst1, hKst1, htrans⟩ := fct_ce_hhat_trans_pos hχ hK4 h
  obtain ⟨Kst2, K1_min, K3_min, hKst2, hK1m, hK3m, hmac⟩ := fct_ce_hhat_mac_pos hχ hK4 h
  obtain ⟨Kst3, hKst3, hfar⟩ := fct_ce_hhat_far_pos hχ hK4 h
  refine ⟨max (max Kst1 Kst2) Kst3, K1_min, K3_min, le_trans hKst3 (le_max_right _ _), hK1m, hK3m,
    fun {Kfl K0 K1 K2 K3 Kd} hKfl hK0 hK1 hK2 hK3 hKd => ?_⟩
  have hKfl1 : Kst1 ≤ Kfl := (le_max_left _ _).trans ((le_max_left _ _).trans hKfl)
  have hKfl2 : Kst2 ≤ Kfl := (le_max_right _ _).trans ((le_max_left _ _).trans hKfl)
  have hKfl3 : Kst3 ≤ Kfl := (le_max_right _ _).trans hKfl
  have hK1_nn : 0 ≤ K1 := hK1m.le.trans hK1
  have hK3_pos : 0 < K3 := lt_of_lt_of_le hK3m hK3
  obtain ⟨c1, hc1, hT⟩ := htrans hKfl1 hK0 hK1_nn hK2 hK3_pos hKd
  obtain ⟨c2, hc2, hM⟩ := hmac hKfl2 hK0 hK1 hK2 hK3 hKd
  obtain ⟨c3, hc3, hF⟩ := hfar hKfl3 hK0 hK1_nn hK2 hK3_pos hKd
  refine ⟨max (max c1 c2) c3, le_trans hc3 (le_max_right _ _), fun {c Δ d} hc hΔ hd0 hd_hi hLlo => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc2' : c2 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc3' : c3 ≤ c := (le_max_right _ _).trans hc
  rcases le_or_gt (Real.log (π ^ 2 * Δ / c)) (3 * physDelta c) with hL3 | hL3
  · exact hT hc1' hΔ hd0 hd_hi hLlo hL3
  · rcases le_or_gt (Real.log (π ^ 2 * Δ / c)) (1 / 4 * Real.log c) with hL4 | hL4
    · exact (hM hc2' hΔ hd0 hd_hi hL3.le hL4).2
    · exact (hF hc3' hΔ hd0 hd_hi hL4.le).2

/-- info: 'FormalResearch.SignUncertainty.fct_ce_hhat_upper_bands_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_hhat_upper_bands_pos

end FormalResearch.SignUncertainty
