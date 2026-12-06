/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidBound
public import FormalResearch.SignUncertainty.FctWarpMidArg
public import FormalResearch.SignUncertainty.FctMidG1
public import FormalResearch.SignUncertainty.FctPhysAux
public import FormalResearch.SignUncertainty.FctPhysMidPos
public import FormalResearch.SignUncertainty.FctBumpMidRegime
public import FormalResearch.SignUncertainty.FctCEPairWarp
public import FormalResearch.SignUncertainty.FctKernelCEBand
public import FormalResearch.SignUncertainty.FctWarpSplitErrors

/-!
# Cohn--Elkies `-h_c` middle-band positivity (`fct:ce-band`, middle band)

Assembles the kind-indexed middle-band positivity of the physical multiplier
`W_warp - d W_{g_1} + η_0 W_{pos}(c^{1/3} ζ) - η_{ĥ} W_{pos}(c^{1/3} (1 - ζ)) + bumpDW c B_{-h} ζ - bumpDW c B_{ĥ} (1 - ζ)`
on `S_w c^{-2/3} ≤ L = log(π² Δ / c) ≤ 3 δ_L`, specialising to the Cohn--Elkies kernel
(`kind = .ce`, `ε = -1`, right factor `q_λ`, normalisation `n_c = q_λ(1) / N_c^{CE} = fctNinvK .ce`,
warped seed `ceWwarpNegh` of `(fct:Wce-warp)`, total multiplier `ceWnegh` of `(fct:Wce-negh)`).

* `FctG1MidHyp`: hypothesis for the `g₁`-shift middle-band upper bound
  `(fct:hg1-ce-mid)` (proved for the CE kernel as `fctG1MidHyp_ce`, `FctCeMidG1`; satisfied both by the paper's `κ₀(L)` + `O(c^{-1} L^{-1/2})` form
  and by the `FctWg1Mid` linear-argument + `O(c^{-13/24} + c^{-1/6} L^{3/4})` form).
* `ReflBumpProfileHyp`: uniform `BumpProfile` hypothesis for the reflected bump `B_{ĥ}` of `(fct:Bh-def)` (proved as `ceHhatBump_reflBumpProfileHyp`, `FctBhatProfile`).
* `fct_mid_pos_sumK`: kind-indexed middle-band strict positivity (with explicit `c_margin c^{-7/3} L^{-3/2}`
  positive lower bound, `K₀^{mid}` independent of `K₁, K₂, K_d, G, B_{ĥ}`, and any `d ∈ [0, K_d c^{-13/12}]`).
* `fct_ce_negh_mid_pos_sum`: Cohn--Elkies `-h_c` middle-band strict positivity at the density-sum level
  (no admissibility hypothesis on `W_{-h}^{g_1}` needed).
* `fct_ce_negh_mid_pos`: Cohn--Elkies `-h_c` middle-band strict positivity for `normDensity (ceWnegh ...)`
  and `admissF c (ceWnegh ...) Δ`, given `StripAdmissFullData (1/2)` of the warped and `g₁` summands.

Class: proved (conditional on `FctG1MidHyp` for `(fct:hg1-ce-mid)` and `ReflBumpProfileHyp` for `B_{ĥ}`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

section OneSidedHelpers

/-- The single-sided positive auxiliary floor multiplier `W_{pos}(c^{1/3} ζ)` of `(fct:Wce-negh)`. -/
noncomputable def ctWflMain (K c : ℝ) (ζ : ℂ) : ℂ :=
  liftSymbol uctSpos (ceBeta1 * K * liftEps c / 2) 4 (((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * ζ)

/-- The reflected auxiliary floor multiplier `W_{pos}(c^{1/3} (1 - ζ))` of `(fct:Wce-negh)`. -/
noncomputable def ctWflRefl (K c : ℝ) (ζ : ℂ) : ℂ :=
  ctWflMain K c (1 - ζ)

lemma ctWflMain_eq_half (K c : ℝ) (ζ : ℂ) :
    ctWflMain K c ζ = ((1 / 2 : ℝ) : ℂ) * (ctWfl K 1 c ζ + ctWfl K (-1) c ζ) := by
  unfold ctWflMain ctWfl
  push_cast
  ring

lemma ctWflRefl_eq_half (K c : ℝ) (ζ : ℂ) :
    ctWflRefl K c ζ = ((1 / 2 : ℝ) : ℂ) * (ctWfl K 1 c ζ + ((-1 : ℝ) : ℂ) * ctWfl K (-1) c ζ) := by
  unfold ctWflRefl ctWflMain ctWfl
  push_cast
  ring

lemma ctWflMain_stripAdmissFull {K c : ℝ} (hK : 0 < K) (hc : 8 ≤ c) :
    StripAdmissFullData (1 / 2) (ctWflMain K c) := by
  have h1 := ctWfl_stripAdmissFull hK 1 hc
  have h2 := ctWfl_stripAdmissFull hK (-1) hc
  have hcomb := (h1.add h2).smul_real (1 / 2)
  have heq : (fun ζ => ((1 / 2 : ℝ) : ℂ) * (ctWfl K 1 c ζ + ctWfl K (-1) c ζ)) = ctWflMain K c :=
    funext fun ζ => (ctWflMain_eq_half K c ζ).symm
  rwa [heq] at hcomb

lemma ctWflRefl_stripAdmissFull {K c : ℝ} (hK : 0 < K) (hc : 8 ≤ c) :
    StripAdmissFullData (1 / 2) (ctWflRefl K c) := by
  have h1 := ctWfl_stripAdmissFull hK 1 hc
  have h2 := (ctWfl_stripAdmissFull hK (-1) hc).smul_real (-1)
  have hcomb := (h1.add h2).smul_real (1 / 2)
  have heq : (fun ζ => ((1 / 2 : ℝ) : ℂ) * (ctWfl K 1 c ζ + ((-1 : ℝ) : ℂ) * ctWfl K (-1) c ζ)) =
      ctWflRefl K c :=
    funext fun ζ => (ctWflRefl_eq_half K c ζ).symm
  rwa [heq] at hcomb

/-- Exact normalised density of the single-sided floor `W_{pos}(c^{1/3} ζ)`: `Re(ξ · I_main)`. -/
theorem normDensity_ctWflMain {K c ξ : ℝ} (hK : 0 < K) (hc : 8 ≤ c) (hξ : 0 < ξ) :
    normDensity (ctWflMain K c) c ξ =
      ((ξ : ℂ) * iMain uctSpos (ceBeta1 * K * liftEps c / 2) 4 c ξ).re := by
  have hc1 : 1 ≤ c := by linarith only [hc]
  have h1 := ctWfl_stripAdmissFull hK 1 hc
  have h2 := ctWfl_stripAdmissFull hK (-1) hc
  have heq : ctWflMain K c = fun ζ => ((1 / 2 : ℝ) : ℂ) * (ctWfl K 1 c ζ + ctWfl K (-1) c ζ) :=
    funext (ctWflMain_eq_half K c)
  rw [heq, normDensity_smul_real, normDensity_add hc1 hξ h1 h2,
    normDensity_ctWfl_eq_iMain_iDual hK hc hξ (Or.inl rfl),
    normDensity_ctWfl_eq_iMain_iDual hK hc hξ (Or.inr rfl)]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, one_mul, neg_mul]
  ring

/-- Exact normalised density of the reflected floor `W_{pos}(c^{1/3}(1 - ζ))`: `Re(ξ · I_dual)`. -/
theorem normDensity_ctWflRefl {K c ξ : ℝ} (hK : 0 < K) (hc : 8 ≤ c) (hξ : 0 < ξ) :
    normDensity (ctWflRefl K c) c ξ =
      ((ξ : ℂ) * iDual uctSpos (ceBeta1 * K * liftEps c / 2) 4 c ξ).re := by
  have hc1 : 1 ≤ c := by linarith only [hc]
  have h1 := ctWfl_stripAdmissFull hK 1 hc
  have h2 := (ctWfl_stripAdmissFull hK (-1) hc).smul_real (-1)
  have heq : ctWflRefl K c =
      fun ζ => ((1 / 2 : ℝ) : ℂ) * (ctWfl K 1 c ζ + ((-1 : ℝ) : ℂ) * ctWfl K (-1) c ζ) :=
    funext (ctWflRefl_eq_half K c)
  rw [heq, normDensity_smul_real, normDensity_add hc1 hξ h1 h2, normDensity_smul_real,
    normDensity_ctWfl_eq_iMain_iDual hK hc hξ (Or.inl rfl),
    normDensity_ctWfl_eq_iMain_iDual hK hc hξ (Or.inr rfl)]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, one_mul, neg_mul]
  ring

/-- Exact normalised density of the one-sided bump `bumpDW c B`. -/
lemma normDensity_bumpDW (c : ℝ) (B : ℝ → ℝ) (ξ : ℝ) :
    normDensity (bumpDW c B) c ξ = (bumpHmain c B ξ).re := by
  unfold normDensity bumpHmain
  rw [Complex.re_ofReal_mul]

/-- Exact normalised density of the reflected bump `ζ ↦ bumpDW c B (1 - ζ)`. -/
lemma normDensity_bumpDW_refl (c : ℝ) (B : ℝ → ℝ) (ξ : ℝ) :
    normDensity (fun ζ => bumpDW c B (1 - ζ)) c ξ = (bumpHrefl c B ξ).re := by
  unfold normDensity bumpHrefl
  rw [Complex.re_ofReal_mul]

/-- On the imaginary edge `ζ = iτ` (where `ζ ≠ 1`), `ceWwarpNegh` agrees with `ctWwarpK .ce`. -/
lemma normDensity_ceWwarpNegh {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c ξ : ℝ) :
    normDensity (ceWwarpNegh h c) c ξ =
      normDensity (ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c) c ξ := by
  unfold normDensity
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  have hne : ((τ : ℂ) * Complex.I) ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp at hre
  dsimp only
  rw [ctWwarpK_ce h c hne]

/-- The physical bump `B_{-h}` of `(fct:Bm-def)` for the Cohn--Elkies kernel, using `n_c = q_λ(1) / N_c^{CE} = fctNinvK .ce`. -/
noncomputable def cePhysBump (χ : ℝ → ℝ) {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c K1 : ℝ) : ℝ → ℝ :=
  physBump χ (fctNinvK .ce h (-1) c) c (physDelta c) (physShift (-1) c) K1 K4
    (physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c)
    (physF (physShift (-1) c) (physL1 (fctWarpT1K .ce h) (-1) c))
    (fun L => tau0 L ^ 4 * uctIfl L)

/-- The total Cohn--Elkies `-h_c` multiplier `W̃_{-h_c}` of `(fct:Wce-negh)`, parameterised by the
`g₁`-shift multiplier `Wg1` and the two bumps `B_negh`, `B_hat`. -/
noncomputable def ceWnegh {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4)
    (Wg1 : ℝ → ℂ → ℂ) (B_negh B_hat : ℝ → ℝ) (c Kfl K0 K2 d : ℝ) (ζ : ℂ) : ℂ :=
  ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c ζ -
    (d : ℂ) * Wg1 c ζ +
    ((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c ζ -
    ((K2 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflRefl Kfl c ζ +
    bumpDW c B_negh ζ -
    bumpDW c B_hat (1 - ζ)

/-- Linear splitting of `normDensity (ceWnegh ...)` into its six summands when each summand is admissible. -/
lemma normDensity_ceWnegh_split {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4)
    (Wg1 : ℝ → ℂ → ℂ) (B_negh B_hat : ℝ → ℝ) {c Kfl K0 K2 d ξ : ℝ}
    (hc : 1 ≤ c) (hξ : 0 < ξ)
    (hw : StripAdmissFullData (1 / 2)
      (ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c))
    (hg : StripAdmissFullData (1 / 2) (Wg1 c))
    (hflM : StripAdmissFullData (1 / 2) (ctWflMain Kfl c))
    (hflR : StripAdmissFullData (1 / 2) (ctWflRefl Kfl c))
    (hbM : StripAdmissFullData (1 / 2) (bumpDW c B_negh))
    (hbR : StripAdmissFullData (1 / 2) (fun ζ => bumpDW c B_hat (1 - ζ))) :
    normDensity (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d) c ξ =
      normDensity (ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c) c ξ -
        d * normDensity (Wg1 c) c ξ +
        K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflMain Kfl c) c ξ -
        K2 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c ξ +
        normDensity (bumpDW c B_negh) c ξ -
        normDensity (fun ζ => bumpDW c B_hat (1 - ζ)) c ξ := by
  have hg' := hg.smul_real (-d)
  have hflM' := hflM.smul_real (K0 * c ^ (-(4 / 3 : ℝ)))
  have hflR' := hflR.smul_real (-(K2 * c ^ (-(4 / 3 : ℝ))))
  have hbR' := hbR.smul_real (-1)
  have h12 := hw.add hg'
  have h123 := h12.add hflM'
  have h1234 := h123.add hflR'
  have h12345 := h1234.add hbM
  have hcongr : ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d = fun ζ =>
      ((((ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c ζ +
          ((-d : ℝ) : ℂ) * Wg1 c ζ) +
        ((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c ζ) +
        ((-(K2 * c ^ (-(4 / 3 : ℝ))) : ℝ) : ℂ) * ctWflRefl Kfl c ζ) +
        bumpDW c B_negh ζ) +
        ((-1 : ℝ) : ℂ) * bumpDW c B_hat (1 - ζ) := by
    funext ζ
    unfold ceWnegh
    push_cast
    ring
  rw [hcongr, normDensity_add hc hξ h12345 hbR', normDensity_add hc hξ h1234 hbM,
    normDensity_add hc hξ h123 hflR', normDensity_add hc hξ h12 hflM',
    normDensity_add hc hξ hw hg', normDensity_smul_real, normDensity_smul_real,
    normDensity_smul_real, normDensity_smul_real]
  ring

/-- **Positivity of `admissF` from positivity of the normalised density** for `ceWnegh`: with the six summands admissible
(`StripAdmissFullData (1/2)`), `0 < normDensity (ceWnegh ...) c (Δ / c)` gives `0 < admissF c (ceWnegh ...) Δ`. -/
lemma ceWnegh_admissF_pos {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4)
    (Wg1 : ℝ → ℂ → ℂ) (B_negh B_hat : ℝ → ℝ) {c Kfl K0 K2 d Δ : ℝ}
    (hc2 : 2 ≤ c) (hΔ : 0 < Δ)
    (hw : StripAdmissFullData (1 / 2)
      (ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c))
    (hg : StripAdmissFullData (1 / 2) (Wg1 c))
    (hflM : StripAdmissFullData (1 / 2) (ctWflMain Kfl c))
    (hflR : StripAdmissFullData (1 / 2) (ctWflRefl Kfl c))
    (hbM : StripAdmissFullData (1 / 2) (bumpDW c B_negh))
    (hbR : StripAdmissFullData (1 / 2) (fun ζ => bumpDW c B_hat (1 - ζ)))
    (hdens_pos : 0 < normDensity (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d) c (Δ / c)) :
    0 < admissF c (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d) Δ := by
  have hc0 : 0 < c := by linarith only [hc2]
  have hξ_pos : 0 < Δ / c := div_pos hΔ hc0
  have htot_adm : StripAdmissFullData (1 / 2) (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d) := by
    have hcongr : ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d = fun ζ =>
        ((((ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c ζ +
            ((-d : ℝ) : ℂ) * Wg1 c ζ) +
          ((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c ζ) +
          ((-(K2 * c ^ (-(4 / 3 : ℝ))) : ℝ) : ℂ) * ctWflRefl Kfl c ζ) +
          bumpDW c B_negh ζ) +
          ((-1 : ℝ) : ℂ) * bumpDW c B_hat (1 - ζ) := by
      funext ζ; unfold ceWnegh; push_cast; ring
    rw [hcongr]
    exact ((((hw.add (hg.smul_real (-d))).add
      (hflM.smul_real (K0 * c ^ (-(4 / 3 : ℝ))))).add
      (hflR.smul_real (-(K2 * c ^ (-(4 / 3 : ℝ)))))).add hbM).add (hbR.smul_real (-1))
  have heq := normDensity_eq_admissF hc2 hξ_pos htot_adm.toStripAdmissData
  rw [mul_div_cancel₀ Δ hc0.ne'] at heq
  rw [heq] at hdens_pos
  have hr : 0 < hankelRho0 c Δ := by
    unfold hankelRho0
    have := Real.Gamma_pos_of_pos hc0
    have := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) c
    have := Real.rpow_pos_of_pos hΔ (c - 1)
    positivity
  have hpref : 0 < c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ := by
    have := Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)
    positivity
  have hmul : 0 < (c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ) *
      admissF c (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d) Δ := by
    linarith only [hdens_pos]
  exact pos_of_mul_pos_right hmul hpref.le

end OneSidedHelpers

section Hypotheses

/-- Explicitly named middle-band upper-bound hypothesis for a `g₁`-shift density `G(ε, c, ξ)`
on the physical middle band `S_eff ≥ 1`, `L ≤ 3 δ_L` (paper `(fct:hg1-ce-mid)` for `.ce`,
and `ctWg1_mid_bound` for `.star`).

It asserts that `G(ε, c, ξ)` is bounded above by `(ceK / ceCs) * ceG1 (airyZero 1) (arg ε c ξ)`
plus `C_g * (c⁻¹ L^{-1/2} + c^{-13/24} + c^{-1/6} L^{3/4})`, where `arg ε c ξ` differs from the
unwarped linear argument `-β₁ S_eff(L) + β₁ c₀^ε c^{-1/3}` by at most `C_arg * c^{1/6} * L`.
Both the paper's `κ₀(L)` argument (`|κ₀(L) - 1| ≲ L`, error `O(c⁻¹ L^{-1/2})`) and the
`FctWg1Mid` linear-argument bound (`C_arg = 0`, error `O(c^{-13/24} + c^{-1/6} L^{3/4})`)
satisfy this hypothesis. -/
def FctG1MidHyp (kind : StripKernelChoice) (G : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (arg : ℝ → ℝ → ℝ → ℝ) (C_arg C_g c_g : ℝ),
    0 ≤ C_arg ∧ 0 ≤ C_g ∧ 64 ≤ c_g ∧
    ∀ {ε c ξ : ℝ}, kindEps kind ε → c_g ≤ c → 0 < ξ →
      1 ≤ hbS c ξ → Real.log (π ^ 2 * ξ) ≤ 3 * physDelta c →
      let L := Real.log (π ^ 2 * ξ);
      |arg ε c ξ - (-(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c)| ≤
        C_arg * c ^ (1 / 6 : ℝ) * L ∧
      G ε c ξ ≤ (ceK / ceCs) * ceG1 (airyZero 1) (arg ε c ξ) +
        C_g * (c ^ (-1 : ℝ) * L ^ (-(1 / 2 : ℝ)) + c ^ (-(13 / 24 : ℝ)) +
          c ^ (-(1 / 6 : ℝ)) * L ^ (3 / 4 : ℝ))

/-- Sanity check: the star `g₁` middle-band theorem `ctWg1_mid_bound` satisfies `FctG1MidHyp .star`. -/
lemma fctG1MidHyp_star : FctG1MidHyp .star (fun ε c ξ => normDensity (ctWg1 ε c) c ξ) := by
  obtain ⟨c_g, C_g, hcg64, hCg0, hg1⟩ := ctWg1_mid_bound 1 le_rfl
  refine ⟨fun ε c ξ => -(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c,
    0, C_g, c_g, le_rfl, hCg0.le, hcg64, fun {ε c ξ} hε hc hξ hS1 hL_hi => ?_⟩
  have h1 := (abs_le.mp (hg1 hε hc hξ hS1 hL_hi)).2
  have hc0 : 0 < c := by linarith only [hcg64, hc]
  have hL_nn : 0 ≤ Real.log (π ^ 2 * ξ) := by
    have he := hb_L_eq (ξ := ξ) hc0
    rw [he]
    have := liftEps_pos hc0
    positivity
  have hterm0 : 0 ≤ C_g * (c ^ (-1 : ℝ) * Real.log (π ^ 2 * ξ) ^ (-(1 / 2 : ℝ))) := by positivity
  refine ⟨by simp, ?_⟩
  linarith only [h1, hterm0]

/-- Uniform reflected-bump profile hypothesis for the second bump `B_{ĥ}` of `(fct:Bh-def)`:
for all `c ≥ c_b`, `B_hat c` obeys `BumpProfile (3 / 2) (physDelta c) M_hat α_hat β_hat K_hat`
with `3 / 2 ≤ β_hat`. -/
def ReflBumpProfileHyp (B_hat : ℝ → ℝ → ℝ) : Prop :=
  ∃ (M_hat α_hat β_hat c_b : ℝ) (K_hat : ℕ → ℝ),
    0 ≤ M_hat ∧ 3 / 2 ≤ β_hat ∧ 2 ≤ c_b ∧
    ∀ {c : ℝ}, c_b ≤ c → BumpProfile (3 / 2) (physDelta c) M_hat α_hat β_hat K_hat (B_hat c)

/-- Exponentially small (`≤ E_bh * c^{-3}`) bound on `bumpHrefl c (B_hat c) ξ` from `ReflBumpProfileHyp`, and its `1 / L²` decay for `L = log (π² ξ) ≥ 1`. -/
lemma reflBump_cube {B_hat : ℝ → ℝ → ℝ} (hB : ReflBumpProfileHyp B_hat)
    {a₀ c_δ : ℝ} (ha₀ : 0 < a₀)
    (hδ_scales : ∀ {c : ℝ}, c_δ ≤ c →
      a₀ ≤ Real.sqrt c * physDelta c ∧ 0 < physDelta c ∧ physDelta c ≤ 1 ∧ 3 / 2 * physDelta c ≤ 1) :
    ∃ E_bh c_bh : ℝ, 0 ≤ E_bh ∧ 2 ≤ c_bh ∧ ∀ {c ξ : ℝ}, c_bh ≤ c → 0 < ξ →
      ‖bumpHrefl c (B_hat c) ξ‖ ≤ E_bh * c ^ (-3 : ℝ) ∧
      (1 ≤ Real.log (Real.pi ^ 2 * ξ) →
        ‖bumpHrefl c (B_hat c) ξ‖ ≤ E_bh * c ^ (-3 : ℝ) / Real.log (Real.pi ^ 2 * ξ) ^ 2) := by
  obtain ⟨M_hat, α_hat, β_hat, c_b, K_hat, hM0, hβ, hcb2, hprof⟩ := hB
  obtain ⟨C_r, κ_r, hCr0, hκr0, hrefl⟩ := fct_bump5_refl (α := α_hat) (β := β_hat) hβ K_hat ha₀
  set E_bh : ℝ := C_r * (Nat.factorial 6 : ℝ) * (κ_r ^ 6)⁻¹ * M_hat
  set c_r1 : ℝ := (1 / a₀ + 1) ^ 2
  refine ⟨E_bh, max (max c_b c_δ) (max c_r1 2), by positivity, le_max_of_le_right (le_max_right _ _),
    fun {c ξ} hc hξ => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcb', hcδ'⟩, ⟨hcr1', hc2⟩⟩ := hc
  have hc0 : 0 < c := by linarith only [hc2]
  have hc1 : 1 ≤ c := by linarith only [hc2]
  obtain ⟨hsqrt_δ, hδ0, hδ1, hδ32⟩ := hδ_scales hcδ'
  have ha0_sq : 1 ≤ a₀ * Real.sqrt c := by
    have h1 : 1 / a₀ + 1 ≤ Real.sqrt c := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / a₀ + 1)]
      exact Real.sqrt_le_sqrt hcr1'
    have h2 : 1 ≤ a₀ * (1 / a₀ + 1) := by field_simp; linarith only [ha₀]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 ha₀.le)
  have hrr := hrefl (B_hat c) (physDelta c) M_hat c ξ hδ0 hδ1 hδ32 hM0 hc2 ha0_sq hsqrt_δ hξ (hprof hcb')
  have hc3_pos : 0 < c ^ 3 := by positivity
  have hX : C_r * M_hat * Real.exp (-(κ_r * Real.sqrt c)) ≤ E_bh * (c ^ 3)⁻¹ := by
    rw [le_mul_inv_iff₀ hc3_pos]
    calc C_r * M_hat * Real.exp (-(κ_r * Real.sqrt c)) * c ^ 3
        = (C_r * M_hat) * (Real.exp (-(κ_r * Real.sqrt c)) * c ^ 3) := by ring
      _ ≤ (C_r * M_hat) * ((Nat.factorial 6 : ℝ) * (κ_r ^ 6)⁻¹) :=
          mul_le_mul_of_nonneg_left (exp_half_absorb hκr0 hc0) (mul_nonneg hCr0 hM0)
      _ = E_bh := by dsimp only [E_bh]; ring
  have hc3_eq : (c ^ 3)⁻¹ = c ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc0.le, Real.rpow_natCast]
  refine ⟨?_, fun hL1 => ?_⟩
  · rw [← hc3_eq]; exact hrr.1.trans hX
  · rw [← hc3_eq]
    exact (hrr.2 hL1).trans (div_le_div_of_nonneg_right hX (by positivity))

/-- Exponentially small (`≤ E_bh * c^{-7/4}`) bound on `bumpHrefl c (B_hat c) ξ` from `ReflBumpProfileHyp`. -/
lemma reflBump_seven_quarter {B_hat : ℝ → ℝ → ℝ} (hB : ReflBumpProfileHyp B_hat)
    {a₀ c_δ : ℝ} (ha₀ : 0 < a₀)
    (hδ_scales : ∀ {c : ℝ}, c_δ ≤ c →
      a₀ ≤ Real.sqrt c * physDelta c ∧ 0 < physDelta c ∧ physDelta c ≤ 1 ∧ 3 / 2 * physDelta c ≤ 1) :
    ∃ E_bh c_bh : ℝ, 0 ≤ E_bh ∧ 2 ≤ c_bh ∧ ∀ {c ξ : ℝ}, c_bh ≤ c → 0 < ξ →
      ‖bumpHrefl c (B_hat c) ξ‖ ≤ E_bh * c ^ (-(7 / 4 : ℝ)) := by
  obtain ⟨E_bh, c_bh, hE0, hc2, hbd⟩ := reflBump_cube hB ha₀ hδ_scales
  refine ⟨E_bh, c_bh, hE0, hc2, fun {c ξ} hc hξ => (hbd hc hξ).1.trans ?_⟩
  have hc1 : 1 ≤ c := by linarith only [hc2, hc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)) hE0

end Hypotheses

section MainTheorems

/-- **Kind-indexed middle-band strict positivity** (`fct:ce-band` middle band / `fct:physical-positive` (ii),
unified for any kernel `kind` with `[KernelBandFacts kind]`):

For `K₄ ≥ K₄^{(0)}` and `K_fl ≥ K_*` (from `uct_pos_floor_main`), there exist `S_w ≥ 900`, `c_margin > 0`,
and `K₀^{mid} ≥ 1` (independent of `K₁, K₂, K_d, G, B_{ĥ}`) such that for every `K₀ ≥ K₀^{mid}`, `K₁ ≥ 0`,
`K₂ ≥ 0`, `K_d > 0`, any `g₁`-density `G` obeying `FctG1MidHyp kind G`, and any reflected bump `B_{ĥ}` obeying
`ReflBumpProfileHyp B_hat`, for all sufficiently large `c`, all `d ∈ [0, K_d c^{-13/12}]`, and all `ξ > 0`
in the middle band `S_w c^{-2/3} ≤ L = log(π² ξ) ≤ 3 δ_L`, the six-term physical density sum is bounded below
by `c_margin * c^{-7/3} * L^{-3/2} > 0`. -/
theorem fct_mid_pos_sumK (kind : StripKernelChoice) [KernelBandFacts kind]
    {χ : ℝ → ℝ} (hχ : IsCutoff χ) :
    ∃ K4z Kst : ℝ, 1 ≤ K4z ∧ 1 ≤ Kst ∧
      ∀ {K4 : ℝ}, K4z ≤ K4 → ∀ (h : FctWarpSolveStmtK kind K4) {Kfl : ℝ}, Kst ≤ Kfl →
      ∃ Sw c_margin K0_mid : ℝ, 900 ≤ Sw ∧ 0 < c_margin ∧ 1 ≤ K0_mid ∧
        ∀ {K0 K1 K2 Kd : ℝ}, K0_mid ≤ K0 → 0 ≤ K1 → 0 ≤ K2 → 0 < Kd →
        ∀ {G : ℝ → ℝ → ℝ → ℝ}, FctG1MidHyp kind G →
        ∀ {B_hat : ℝ → ℝ → ℝ}, ReflBumpProfileHyp B_hat →
        ∃ c₀ : ℝ, 15000 ≤ c₀ ∧
          ∀ {ε c ξ d : ℝ}, kindEps kind ε → c₀ ≤ c → 0 < ξ →
            0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
            Sw * c ^ (-(2 / 3 : ℝ)) ≤ Real.log (π ^ 2 * ξ) →
            Real.log (π ^ 2 * ξ) ≤ 3 * physDelta c →
            c_margin * c ^ (-(7 / 3 : ℝ)) * Real.log (π ^ 2 * ξ) ^ (-(3 / 2 : ℝ)) ≤
              normDensity (ctWwarpK kind (fctPhiHatK kind h) (fctDcompK kind K4 (fctWarpAlphaK kind h)) ε c) c ξ -
                d * G ε c ξ +
                K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflMain Kfl c) c ξ -
                K2 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c ξ +
                normDensity (bumpDW c (physBump χ (fctNinvK kind h ε c) c (physDelta c) (physShift ε c) K1 K4
                  (physOscDatum kind K4 (fctWarpT1K kind h) (fctWarpAlphaK kind h) ε c)
                  (physF (physShift ε c) (physL1 (fctWarpT1K kind h) ε c))
                  (fun L => tau0 L ^ 4 * uctIfl L))) c ξ -
                normDensity (fun ζ => bumpDW c (B_hat c) (1 - ζ)) c ξ := by
  obtain ⟨K4z, hK4z1, hmid⟩ := fct_warp_mid_boundK kind
  obtain ⟨Kst, hKst1, C_dual, hCdual0, hfloor_all⟩ := uct_pos_floor_main
  obtain ⟨cfl, _, hcfl_pos, _, hfloor_K⟩ := hfloor_all 1 le_rfl
  refine ⟨K4z, Kst, hK4z1, hKst1, fun {K4} hK4z h {Kfl} hKfl => ?_⟩
  have hK41 : 1 ≤ K4 := hK4z1.trans hK4z
  have hKfl1 : 1 ≤ Kfl := hKst1.trans hKfl
  have hKfl_pos : 0 < Kfl := by linarith only [hKfl1]
  obtain ⟨c_fl, hfl_bd⟩ := hfloor_K Kfl hKfl
  obtain ⟨Sw, cm, Cmid, c_mid, hSw900, hcm0, hCmid0, _, hmidb⟩ := hmid hK4z h
  obtain ⟨C_Δ0, c_Δ, hCΔ0_nn, _, hΔarg⟩ := mid_arg_g1_sub_uhatK kind hK41 h Sw
  obtain ⟨C_sq, hCsq0, hsq⟩ := g1_mid_square
  have hwz := fctWarpZeroK_of_solve kind h
  have hnf := fctNinvK_half_two kind (fctDescent_uncondK kind hK41 h)
  obtain ⟨C0, C1, hC0, hC1, hbm⟩ := physBump_mid_lowerK kind hχ hK41 (fctNinvK kind h) hwz hnf
  obtain ⟨c_d, a₀, _, _, _, _, _, _, _, _, _, _, _, _, _, ha₀, _, _, _, _, _, _, _, _, hdec⟩ :=
    physBump_decompK kind hχ hK41 (fctNinvK kind h) hwz hnf
  have hαfl := uctAlphaFl_pos
  have hSw0 : 0 < Sw := by linarith only [hSw900]
  have hSw1 : 1 ≤ Sw := by linarith only [hSw900]
  set qfl : ℝ := (1 / 2 * cfl * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * π ^ 3) / uctAlphaFl with hqfl
  have hq : 0 < qfl := by positivity
  set c1 : ℝ := 1 / 2 * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) with hc1def
  have hc1pos : 0 < c1 := by positivity
  have hK4pos : 0 < K4 := by linarith only [hK41]
  obtain ⟨K0min, hK0min1, hyoung⟩ := young_absorb (A := Cmid) (B := Cmid) (C := Cmid / Sw) (q := qfl)
    (m := cm * K4) hCmid0 hCmid0 (by positivity) hq (by positivity)
  set δ0 : ℝ := qfl * uctAlphaFl / 16 with hδ0
  have hδ0pos : 0 < δ0 := by positivity
  refine ⟨Sw, δ0, K0min, hSw900, hδ0pos, hK0min1,
    fun {K0 K1 K2 Kd} hK0 hK1 hK2 hKd {G} hG {B_hat} hBhat => ?_⟩
  obtain ⟨arg, C_arg, C_g1, c_g, hCarg0, hCg1, hcg64, hg1⟩ := hG
  obtain ⟨c_pre, _, hpre⟩ := physBump_pretrans_boundK kind hχ hK41 (fctNinvK kind h) hwz hnf K1 hK1
  obtain ⟨c_bm, _, hbm'⟩ := hbm K1 hK1
  obtain ⟨ε₀, hε₀⟩ := kindEps_wit kind
  have hδ_scales : ∀ {c : ℝ}, c_d ≤ c →
      a₀ ≤ Real.sqrt c * physDelta c ∧ 0 < physDelta c ∧ physDelta c ≤ 1 ∧ 3 / 2 * physDelta c ≤ 1 := by
    intro c hc
    have hsc := (hdec 0 ε₀ c le_rfl hε₀ hc).1
    exact ⟨hsc.2.2.1, hsc.2.2.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2.1⟩
  obtain ⟨E_bh, c_bh, hEbh0, _, hbh⟩ := reflBump_seven_quarter hBhat ha₀ hδ_scales
  have hce_pos : 0 < (ceK / ceCs) := div_pos ceK_pos ceCs_pos
  set C_Δ : ℝ := C_arg + C_Δ0 with hCΔdef
  have hCΔ0 : 0 ≤ C_Δ := by positivity
  set Kg : ℝ := 4 * Kd * (ceK / ceCs) * C_sq * C_Δ ^ 2 * c1 ^ (-(3 / 2 : ℝ)) with hKg
  have hKg0 : 0 ≤ Kg := by positivity
  set E_fl_r : ℝ := K2 * C_dual * Kfl ^ (-(4 : ℝ)) with hEflr
  have hEflr0 : 0 ≤ E_fl_r := by positivity
  have ev1 : ∀ᶠ c : ℝ in atTop, Kd * c ^ (-(13 / 12 : ℝ)) ≤ 1 :=
    eventually_const_mul_rpow_le Kd (by norm_num : (0 : ℝ) < 13 / 12) zero_lt_one
  have ev2 : ∀ᶠ c : ℝ in atTop, (4 * C_Δ / c1) * c ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    eventually_const_mul_rpow_le (4 * C_Δ / c1) (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  have ev3 := err_small (K := Kg) (a := -(7 / 4 : ℝ)) (b := 1 / 2) (η := 5 / 12) (δ₀ := δ0) hKg0
    (by norm_num) (by norm_num) (by norm_num) hδ0pos
  have ev4a := err_small (K := Kd * C_g1) (a := -(25 / 12 : ℝ)) (b := -(1 / 2 : ℝ)) (η := 1 / 4) (δ₀ := δ0)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) hδ0pos
  have ev4b := err_small (K := Kd * C_g1) (a := -(13 / 8 : ℝ)) (b := 0) (η := 1 / 24) (δ₀ := δ0)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) hδ0pos
  have ev4c := err_small (K := Kd * C_g1) (a := -(5 / 4 : ℝ)) (b := 3 / 4) (η := 1 / 24) (δ₀ := δ0)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) hδ0pos
  have ev5 := err_small (K := 1 + C0 + C1 * K1) (a := -(7 / 4 : ℝ)) (b := 0) (η := 1 / 6) (δ₀ := δ0)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) hδ0pos
  have ev6 := err_small (K := E_fl_r) (a := -(7 / 3 : ℝ)) (b := -(1 / 4 : ℝ)) (η := 5 / 8) (δ₀ := δ0)
    hEflr0 (by norm_num) (by norm_num) (by norm_num) hδ0pos
  have ev7 := err_small (K := E_bh) (a := -(7 / 4 : ℝ)) (b := 0) (η := 1 / 6) (δ₀ := δ0)
    hEbh0 (by norm_num) (by norm_num) (by norm_num) hδ0pos
  have hEv := ev1.and (ev2.and (ev3.and (ev4a.and (ev4b.and (ev4c.and (ev5.and (ev6.and ev7)))))))
  obtain ⟨cE, hcE⟩ := eventually_atTop.mp hEv
  refine ⟨max 15000 (max c_mid (max c_g (max c_Δ (max c_pre (max c_bm (max c_fl (max c_bh cE))))))),
    le_max_left _ _, fun {ε c ξ d} hε hc hξ_pos hd0 hd_hi hL_lo hL_hi => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc15, hcmid, hcg, hcΔ, hcpre, hcbm, hcfl, hcbh, hcE'⟩ := hc
  obtain ⟨hE1, hE2, ⟨_, hEg⟩, ⟨_, hE4a⟩, ⟨_, hE4b⟩, ⟨_, hE4c⟩, ⟨_, hEb⟩, ⟨_, hEflr_bd⟩, ⟨_, hEbh_bd⟩⟩ :=
    hcE c hcE'
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hc8 : 8 ≤ c := by linarith only [hc15]
  set L : ℝ := Real.log (π ^ 2 * ξ) with hLdef
  have hξ_eq : ξ = fctXi1 L := by
    unfold fctXi1
    dsimp only [L]
    rw [Real.exp_log (by positivity), show π ^ 2 * ξ / π ^ 2 = ξ by field_simp [Real.pi_pos.ne']]
  obtain ⟨hgeom, hwarp⟩ := hmidb hε hcmid hL_lo hL_hi
  rw [← hξ_eq] at hwarp
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  have hLub : L ≤ 2.468 * c ^ (-(1 / 2 : ℝ)) := hgeom.hL_ub
  -- `hbS c ξ`
  have hL_hbS : L = π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ := by
    have he := hb_L_eq (ξ := ξ) hc0
    unfold liftEps at he
    have hsq' : (c ^ (-(1 / 3 : ℝ))) ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [hsq'] at he
    exact he
  have hc23pos : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hpi10 : π ^ 2 ≤ 16 := by
    have h4 := Real.pi_lt_four; have h0 := Real.pi_pos; nlinarith only [h4, h0]
  have hS_ge : 56 ≤ hbS c ξ := by
    have h1 : Sw * c ^ (-(2 / 3 : ℝ)) ≤ π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ := by
      rw [← hL_hbS]; exact hL_lo
    have h2 : Sw ≤ π ^ 2 * hbS c ξ := by
      have : Sw * c ^ (-(2 / 3 : ℝ)) ≤ (π ^ 2 * hbS c ξ) * c ^ (-(2 / 3 : ℝ)) := by linarith only [h1]
      exact (mul_le_mul_iff_left₀ hc23pos).mp this
    have hSpos : 0 < hbS c ξ := by
      by_contra hneg
      have : π ^ 2 * hbS c ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hneg)
      linarith only [h2, this, hSw900]
    nlinarith only [h2, hSw900, hpi10, hSpos]
  have hS1 : 1 ≤ hbS c ξ := by linarith only [hS_ge]
  -- main and reflected floor bounds
  obtain ⟨hfl_main_raw, _, hfl_dual_raw⟩ := hfl_bd c ξ hcfl hξ_pos (by linarith only [hS1])
  have hfl_main_half : 1 / 2 * cfl * (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) ≤
      normDensity (ctWflMain Kfl c) c ξ := by
    rw [normDensity_ctWflMain hKfl_pos hc8 hξ_pos]
    have hnn : 0 ≤ (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) := by
      have : 0 ≤ 1 + max (hbS c ξ) 0 := by linarith only [le_max_right (hbS c ξ) 0]
      positivity
    linarith only [hfl_main_raw, mul_nonneg hcfl_pos.le hnn]
  have hfl_lower := floor_mid_lower hc0 hL_pos hcfl_pos hS1 hL_hbS
  set Ifl : ℝ := uctIfl L with hIfl
  have hIfl_pos : 0 < Ifl := by simp only [Ifl, uctIfl]; positivity
  set T : ℝ := c⁻¹ * Ifl with hT
  have hT_pos : 0 < T := by positivity
  have hfl_T : qfl * T ≤ normDensity (ctWflMain Kfl c) c ξ := by
    refine le_trans (le_of_eq ?_) (hfl_lower.trans hfl_main_half)
    simp only [T, Ifl, uctIfl, qfl]
    field_simp
  -- reflected floor bound
  have hfl_refl_bd : K2 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c ξ ≤
      E_fl_r * c ^ (-(7 / 3 : ℝ)) * L ^ (-(1 / 4 : ℝ)) := by
    rw [normDensity_ctWflRefl hKfl_pos hc8 hξ_pos]
    have hdual := hfl_dual_raw hS1
    rw [← hLdef] at hdual
    have hre_le : ((ξ : ℂ) * iDual uctSpos (ceBeta1 * Kfl * liftEps c / 2) 4 c ξ).re ≤
        C_dual * Kfl ^ (-(4 : ℝ)) * c⁻¹ * L ^ (-(1 / 4 : ℝ)) := by
      refine (Complex.re_le_norm _).trans (hdual.trans ?_)
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    have hc43_1 : c ^ (-(4 / 3 : ℝ)) * c⁻¹ = c ^ (-(7 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    calc K2 * c ^ (-(4 / 3 : ℝ)) * ((ξ : ℂ) * iDual uctSpos (ceBeta1 * Kfl * liftEps c / 2) 4 c ξ).re
        ≤ K2 * c ^ (-(4 / 3 : ℝ)) * (C_dual * Kfl ^ (-(4 : ℝ)) * c⁻¹ * L ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hre_le (by positivity)
      _ = E_fl_r * (c ^ (-(4 / 3 : ℝ)) * c⁻¹) * L ^ (-(1 / 4 : ℝ)) := by dsimp only [E_fl_r]; ring
      _ = E_fl_r * c ^ (-(7 / 3 : ℝ)) * L ^ (-(1 / 4 : ℝ)) := by rw [hc43_1]
  -- scale `Φ`
  set Φ : ℝ := c ^ (-(7 / 3 : ℝ)) * L ^ (-(3 / 2 : ℝ)) with hΦ
  have hΦ_pos : 0 < Φ := by positivity
  have hcT : c ^ (-(4 / 3 : ℝ)) * T = uctAlphaFl * Φ := by
    simp only [T, Ifl, uctIfl, Φ]
    have e : c ^ (-(4 / 3 : ℝ)) * c⁻¹ = c ^ (-(7 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    calc c ^ (-(4 / 3 : ℝ)) * (c⁻¹ * (uctAlphaFl * L ^ (-(3 / 2 : ℝ))))
        = (c ^ (-(4 / 3 : ℝ)) * c⁻¹) * (uctAlphaFl * L ^ (-(3 / 2 : ℝ))) := by ring
      _ = _ := by rw [e]; ring
  -- `g₁` comparison
  obtain ⟨harg_diff, hG_up⟩ := hg1 hε hcg hξ_pos hS1 hL_hi
  rw [← hLdef] at harg_diff hG_up
  have hΔ_c := hΔarg hε hcΔ hgeom hSw1
  rw [← hξ_eq] at hΔ_c
  set û := winUhatK kind K4 ε c (fctWarpAlphaK kind h ε c) L with hûdef
  set v : ℝ := -û with hvdef
  set arg_g1 := arg ε c ξ with hargdef
  set Δ' : ℝ := arg_g1 - û with hΔ'def
  have hΔ'_bd : |Δ'| ≤ C_Δ * c ^ (1 / 6 : ℝ) * L := by
    have hsplit_arg : Δ' =
        (arg ε c ξ - (-(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c)) +
        (-(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c - û) := by
      dsimp only [Δ', arg_g1]; ring
    rw [hsplit_arg]
    calc _ ≤ |arg ε c ξ - (-(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c)| +
          |-(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c - û| :=
          abs_add_le _ _
      _ ≤ C_arg * c ^ (1 / 6 : ℝ) * L + C_Δ0 * c ^ (1 / 6 : ℝ) * L := add_le_add harg_diff hΔ_c
      _ = C_Δ * c ^ (1 / 6 : ℝ) * L := by dsimp only [C_Δ]; ring
  have hv100 : 100 ≤ v := hgeom.hv_lo
  have hvlo := hgeom.hv_comp.1
  have hv_ge : c1 * c ^ (2 / 3 : ℝ) * L ≤ v := by
    have : c1 * c ^ (2 / 3 : ℝ) * L = 1 / 2 * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := by
      simp only [c1]
    rw [this]; exact hvlo
  have hΔv : |Δ'| ≤ v / 4 := by
    have h2 : C_Δ * c ^ (1 / 6 : ℝ) ≤ c1 / 4 * c ^ (2 / 3 : ℝ) := by
      have e : c ^ (2 / 3 : ℝ) = c ^ (1 / 6 : ℝ) * c ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hc0]; congr 1; norm_num
      have hcc : c ^ (1 / 2 : ℝ) * c ^ (-(1 / 2 : ℝ)) = 1 := by rw [← Real.rpow_add hc0]; simp
      have h4 : 4 * C_Δ ≤ c1 * c ^ (1 / 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hE2 (Real.rpow_pos_of_pos hc0 (1 / 2 : ℝ)).le
        have e2 : 4 * C_Δ / c1 * c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 2 : ℝ) = 4 * C_Δ / c1 := by
          rw [mul_assoc, mul_comm (c ^ (-(1 / 2 : ℝ))), hcc, mul_one]
        rw [e2, one_mul] at this
        rw [div_le_iff₀ hc1pos] at this
        linarith only [this]
      rw [e]
      have hc16 : 0 < c ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hc0 _
      nlinarith only [h4, hc16]
    calc |Δ'| ≤ C_Δ * c ^ (1 / 6 : ℝ) * L := hΔ'_bd
      _ ≤ c1 / 4 * c ^ (2 / 3 : ℝ) * L := mul_le_mul_of_nonneg_right h2 hL_pos.le
      _ = (c1 * c ^ (2 / 3 : ℝ) * L) / 4 := by ring
      _ ≤ v / 4 := by linarith only [hv_ge]
  have hsq_c := hsq hv100 hΔv
  have harg_eq : arg_g1 = -v + Δ' := by simp only [Δ', v]; ring
  have hnv : airyAi (-v) = airyAi û := by simp only [v, neg_neg]
  rw [← harg_eq, hnv] at hsq_c
  -- Airy quotient
  have ha1 := airyZero_one
  have ha1_abs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith only [ha1.2])
  have hva : 97 ≤ v - |airyZero 1| := by rw [ha1_abs]; linarith only [hv100, ha1.1]
  have hva_half : v / 2 ≤ v - |airyZero 1| := by rw [ha1_abs]; linarith only [hv100, ha1.1]
  have hq_airy : winAiryQuot û = airyAi û ^ 2 / (v - |airyZero 1|) := by
    have hne : û ≠ airyZero 1 := by
      intro he; linarith only [hvdef, hv100, ha1.1, he]
    rw [winAiryQuot_eq_div hne, ha1_abs]
    congr 1; linarith only [hvdef]
  have hKdc : 0 ≤ Kd * c ^ (-(13 / 12 : ℝ)) := by positivity
  have habs : Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (8 * airyAi û ^ 2 / (v - |airyZero 1|) ^ 2)) ≤
      (1 / 3 : ℝ) * (ceK / ceCs) * winAiryQuot û := by
    rw [hq_airy]
    have hpos : 0 < v - |airyZero 1| := by linarith only [hva]
    have hr : Kd * c ^ (-(13 / 12 : ℝ)) * 8 / (v - |airyZero 1|) ≤ 1 / 3 := by
      rw [div_le_iff₀ hpos]
      nlinarith only [hE1, hva, hKdc]
    calc Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (8 * airyAi û ^ 2 / (v - |airyZero 1|) ^ 2))
        = ((ceK / ceCs) * (airyAi û ^ 2 / (v - |airyZero 1|))) *
            (Kd * c ^ (-(13 / 12 : ℝ)) * 8 / (v - |airyZero 1|)) := by field_simp
      _ ≤ ((ceK / ceCs) * (airyAi û ^ 2 / (v - |airyZero 1|))) * (1 / 3) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (1 / 3 : ℝ) * (ceK / ceCs) * (airyAi û ^ 2 / (v - |airyZero 1|)) := by ring
  -- quadratic `g₁` error
  have hS2 : C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2 ≤
      4 * C_sq * C_Δ ^ 2 * c1 ^ (-(3 / 2 : ℝ)) * (c ^ (-(2 / 3 : ℝ)) * L ^ (1 / 2 : ℝ)) := by
    have hv0 : 0 < v := by linarith only [hv100]
    have hden : v ^ 2 / 4 ≤ (v - |airyZero 1|) ^ 2 := by
      have : (v / 2) ^ 2 ≤ (v - |airyZero 1|) ^ 2 := pow_le_pow_left₀ (by positivity) hva_half 2
      nlinarith only [this]
    have hw : 0 < c1 * c ^ (2 / 3 : ℝ) * L := by positivity
    have hsq1 := sqrt_div_sq_le hw hv_ge
    have h16 : (c ^ (1 / 6 : ℝ)) ^ 2 = c ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    have hΔ2 : Δ' ^ 2 ≤ C_Δ ^ 2 * c ^ (1 / 3 : ℝ) * L ^ 2 := by
      calc Δ' ^ 2 = |Δ'| ^ 2 := (sq_abs _).symm
        _ ≤ (C_Δ * c ^ (1 / 6 : ℝ) * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hΔ'_bd 2
        _ = C_Δ ^ 2 * (c ^ (1 / 6 : ℝ)) ^ 2 * L ^ 2 := by ring
        _ = C_Δ ^ 2 * c ^ (1 / 3 : ℝ) * L ^ 2 := by rw [h16]
    have hw32 : (c1 * c ^ (2 / 3 : ℝ) * L) ^ (-(3 / 2 : ℝ)) =
        c1 ^ (-(3 / 2 : ℝ)) * (c ^ (-(1 : ℝ)) * L ^ (-(3 / 2 : ℝ))) := by
      rw [Real.mul_rpow (by positivity) hL_pos.le, Real.mul_rpow hc1pos.le (Real.rpow_nonneg hc0.le _),
        ← Real.rpow_mul hc0.le]
      norm_num; ring
    have hden_pos : 0 < (v - |airyZero 1|) ^ 2 := by positivity
    calc C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2
        ≤ C_sq * Real.sqrt v * Δ' ^ 2 / (v ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 4 * C_sq * (Real.sqrt v / v ^ 2) * Δ' ^ 2 := by field_simp
      _ ≤ 4 * C_sq * ((c1 * c ^ (2 / 3 : ℝ) * L) ^ (-(3 / 2 : ℝ))) * (C_Δ ^ 2 * c ^ (1 / 3 : ℝ) * L ^ 2) := by
          gcongr
      _ = 4 * C_sq * C_Δ ^ 2 * c1 ^ (-(3 / 2 : ℝ)) *
            (c ^ (-(1 : ℝ)) * c ^ (1 / 3 : ℝ) * (L ^ (-(3 / 2 : ℝ)) * L ^ 2)) := by rw [hw32]; ring
      _ = 4 * C_sq * C_Δ ^ 2 * c1 ^ (-(3 / 2 : ℝ)) * (c ^ (-(2 / 3 : ℝ)) * L ^ (1 / 2 : ℝ)) := by
          have e1 : c ^ (-(1 : ℝ)) * c ^ (1 / 3 : ℝ) = c ^ (-(2 / 3 : ℝ)) := by
            rw [← Real.rpow_add hc0]; norm_num
          have e2 : L ^ (-(3 / 2 : ℝ)) * L ^ 2 = L ^ (1 / 2 : ℝ) := by
            rw [show L ^ 2 = L ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_add hL_pos]; norm_num
          rw [e1, e2]
  have hEg_bd : Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2)) ≤
      Kg * c ^ (-(7 / 4 : ℝ)) * L ^ (1 / 2 : ℝ) := by
    have e : c ^ (-(13 / 12 : ℝ)) * c ^ (-(2 / 3 : ℝ)) = c ^ (-(7 / 4 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    calc Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2))
        ≤ Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) *
            (4 * C_sq * C_Δ ^ 2 * c1 ^ (-(3 / 2 : ℝ)) * (c ^ (-(2 / 3 : ℝ)) * L ^ (1 / 2 : ℝ)))) := by
          gcongr
      _ = Kg * (c ^ (-(13 / 12 : ℝ)) * c ^ (-(2 / 3 : ℝ))) * L ^ (1 / 2 : ℝ) := by simp only [Kg]; ring
      _ = Kg * c ^ (-(7 / 4 : ℝ)) * L ^ (1 / 2 : ℝ) := by rw [e]
  -- total `d * G` upper bound (valid for any `0 ≤ d ≤ Kd c^{-13/12}`)
  have hG_scaled : d * G ε c ξ ≤
      Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (8 * airyAi û ^ 2 / (v - |airyZero 1|) ^ 2)) +
      Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2)) +
      ((Kd * C_g1) * c ^ (-(25 / 12 : ℝ)) * L ^ (-(1 / 2 : ℝ)) +
        (Kd * C_g1) * c ^ (-(13 / 8 : ℝ)) * L ^ (0 : ℝ) +
        (Kd * C_g1) * c ^ (-(5 / 4 : ℝ)) * L ^ (3 / 4 : ℝ)) := by
    have hR : G ε c ξ ≤ (ceK / ceCs) * (8 * airyAi û ^ 2 / (v - |airyZero 1|) ^ 2 +
          C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2) +
        C_g1 * (c ^ (-1 : ℝ) * L ^ (-(1 / 2 : ℝ)) + c ^ (-(13 / 24 : ℝ)) +
          c ^ (-(1 / 6 : ℝ)) * L ^ (3 / 4 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hsq_c hce_pos.le
      linarith only [hG_up, h1]
    have hR_nn : 0 ≤ (ceK / ceCs) * (8 * airyAi û ^ 2 / (v - |airyZero 1|) ^ 2 +
          C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2) +
        C_g1 * (c ^ (-1 : ℝ) * L ^ (-(1 / 2 : ℝ)) + c ^ (-(13 / 24 : ℝ)) +
          c ^ (-(1 / 6 : ℝ)) * L ^ (3 / 4 : ℝ)) := by positivity
    have hd_le := (mul_le_mul_of_nonneg_left hR hd0).trans (mul_le_mul_of_nonneg_right hd_hi hR_nn)
    have e0 : c ^ (-(13 / 12 : ℝ)) * c ^ (-1 : ℝ) = c ^ (-(25 / 12 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have e1 : c ^ (-(13 / 12 : ℝ)) * c ^ (-(13 / 24 : ℝ)) = c ^ (-(13 / 8 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have e2 : c ^ (-(13 / 12 : ℝ)) * c ^ (-(1 / 6 : ℝ)) = c ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    refine hd_le.trans (le_of_eq ?_)
    rw [Real.rpow_zero, ← e0, ← e1, ← e2]
    ring
  -- one-sided physical bump `B_{-h}` lower bound
  have hbump : -((1 + C0 + C1 * K1) * c ^ (-(7 / 4 : ℝ)) * L ^ (0 : ℝ)) ≤
      normDensity (bumpDW c (physBump χ (fctNinvK kind h ε c) c (physDelta c) (physShift ε c) K1 K4
        (physOscDatum kind K4 (fctWarpT1K kind h) (fctWarpAlphaK kind h) ε c)
        (physF (physShift ε c) (physL1 (fctWarpT1K kind h) ε c))
        (fun L => tau0 L ^ 4 * uctIfl L))) c ξ := by
    rw [normDensity_bumpDW, Real.rpow_zero, mul_one]
    have hc274 : c ^ (-(2 : ℝ)) ≤ c ^ (-(7 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hc274_nn : 0 ≤ c ^ (-(7 / 4 : ℝ)) := by positivity
    by_cases hlow : L ≤ 3 / 4 * physDelta c
    · have hpre1 := (hpre ε c ξ hε hcpre hξ_pos hlow).1
      have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hpre1)).1
      have h2 : (1 + C0 + C1 * K1) * c ^ (-(7 / 4 : ℝ)) ≥ c ^ (-(7 / 4 : ℝ)) := by
        have : 0 ≤ (C0 + C1 * K1) * c ^ (-(7 / 4 : ℝ)) := by positivity
        nlinarith only [this]
      linarith only [hre, hc274, h2]
    · have hbm1 := (hbm' ε c ξ hε hcbm hξ_pos (not_le.mp hlow).le hL_hi).1
      have h2 : (1 + C0 + C1 * K1) * c ^ (-(7 / 4 : ℝ)) ≥ (C0 + C1 * K1) * c ^ (-(7 / 4 : ℝ)) := by
        nlinarith only [hc274_nn]
      linarith only [hbm1, h2]
  -- reflected bump `B_{ĥ}` upper bound
  have hbump_refl : normDensity (fun ζ => bumpDW c (B_hat c) (1 - ζ)) c ξ ≤
      E_bh * c ^ (-(7 / 4 : ℝ)) * L ^ (0 : ℝ) := by
    rw [normDensity_bumpDW_refl, Real.rpow_zero, mul_one]
    exact (Complex.re_le_norm _).trans (hbh hcbh hξ_pos)
  -- Young absorption for warp errors
  have hyoung_c := hyoung hK0 (show 0 ≤ c ^ (-(1 / 3 : ℝ)) by positivity) (show 0 ≤ L ^ (1 / 2 : ℝ) by positivity)
  have ht3 : (c ^ (-(1 / 3 : ℝ))) ^ 3 = c ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have ht2 : (c ^ (-(1 / 3 : ℝ))) ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have ht4 : (c ^ (-(1 / 3 : ℝ))) ^ 4 = c ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hr2 : (L ^ (1 / 2 : ℝ)) ^ 2 = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hr4 : (L ^ (1 / 2 : ℝ)) ^ 4 = L ^ 2 := by
    calc (L ^ (1 / 2 : ℝ)) ^ 4 = ((L ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
      _ = L ^ 2 := by rw [hr2]
  rw [ht3, ht2, ht4, hr2, hr4] at hyoung_c
  have hE3 : c ^ (-(2 : ℝ)) * L⁻¹ ≤ c ^ (-(4 / 3 : ℝ)) / Sw := by
    have hL1 : L⁻¹ ≤ (Sw * c ^ (-(2 / 3 : ℝ)))⁻¹ := inv_anti₀ (by positivity) hL_lo
    have e : c ^ (-(2 : ℝ)) = c ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    calc c ^ (-(2 : ℝ)) * L⁻¹ ≤ c ^ (-(2 : ℝ)) * (Sw * c ^ (-(2 / 3 : ℝ)))⁻¹ := by gcongr
      _ = c ^ (-(4 / 3 : ℝ)) / Sw := by rw [e]; field_simp [hc23pos.ne', hSw0.ne']
  have hE_le : Cmid * (c ^ (-(1 : ℝ)) * L ^ (1 / 2 : ℝ) + c ^ (-(2 / 3 : ℝ)) * L + c ^ (-(2 : ℝ)) * L⁻¹) ≤
      qfl * K0 / 2 * c ^ (-(4 / 3 : ℝ)) + cm * K4 * L ^ 2 := by
    have h1 : Cmid * (c ^ (-(2 : ℝ)) * L⁻¹) ≤ Cmid * (c ^ (-(4 / 3 : ℝ)) / Sw) :=
      mul_le_mul_of_nonneg_left hE3 hCmid0
    have e : Cmid * (c ^ (-(1 : ℝ)) * L ^ (1 / 2 : ℝ) + c ^ (-(2 / 3 : ℝ)) * L + c ^ (-(2 : ℝ)) * L⁻¹) =
        Cmid * c ^ (-(1 : ℝ)) * L ^ (1 / 2 : ℝ) + Cmid * c ^ (-(2 / 3 : ℝ)) * L +
          Cmid * (c ^ (-(2 : ℝ)) * L⁻¹) := by ring
    have e2 : Cmid * (c ^ (-(4 / 3 : ℝ)) / Sw) = Cmid / Sw * c ^ (-(4 / 3 : ℝ)) := by ring
    rw [e]
    linarith only [h1, e2, hyoung_c]
  -- final assembly
  have hwarp' : (1 / 3 : ℝ) * (ceK / ceCs) * winAiryQuot û - qfl * K0 / 2 * (uctAlphaFl * Φ) ≤
      normDensity (ctWwarpK kind (fctPhiHatK kind h) (fctDcompK kind K4 (fctWarpAlphaK kind h)) ε c) c ξ := by
    have h1 : T * (cm * K4 * L ^ 2 - Cmid * (c ^ (-(1 : ℝ)) * L ^ (1 / 2 : ℝ) + c ^ (-(2 / 3 : ℝ)) * L +
        c ^ (-(2 : ℝ)) * L⁻¹)) ≥ -(T * (qfl * K0 / 2 * c ^ (-(4 / 3 : ℝ)))) := by
      have := mul_le_mul_of_nonneg_left hE_le hT_pos.le
      nlinarith only [this]
    have h2 : T * (qfl * K0 / 2 * c ^ (-(4 / 3 : ℝ))) = qfl * K0 / 2 * (uctAlphaFl * Φ) := by
      rw [← hcT]; ring
    linarith only [hwarp, h1, h2]
  have hfloor : K0 * qfl * (uctAlphaFl * Φ) ≤ K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflMain Kfl c) c ξ := by
    have hK0pos : 0 ≤ K0 := by linarith only [hK0, hK0min1]
    have h1 : K0 * c ^ (-(4 / 3 : ℝ)) * (qfl * T) ≤ K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflMain Kfl c) c ξ :=
      mul_le_mul_of_nonneg_left hfl_T (by positivity)
    have h2 : K0 * c ^ (-(4 / 3 : ℝ)) * (qfl * T) = K0 * qfl * (uctAlphaFl * Φ) := by
      rw [← hcT]; ring
    linarith only [h1, h2]
  have hEg' := hEg (L := L) hL_pos hLub
  have hE4a' := hE4a (L := L) hL_pos hLub
  have hE4b' := hE4b (L := L) hL_pos hLub
  have hE4c' := hE4c (L := L) hL_pos hLub
  have hEb' := hEb (L := L) hL_pos hLub
  have hEflr' := hEflr_bd (L := L) hL_pos hLub
  have hEbh' := hEbh_bd (L := L) hL_pos hLub
  have hK0one : 1 ≤ K0 := hK0min1.trans hK0
  have hmargin : 8 * δ0 * Φ ≤ (K0 * qfl - qfl * K0 / 2) * (uctAlphaFl * Φ) := by
    have h1 : 8 * δ0 = qfl * uctAlphaFl / 2 := by simp only [δ0]; ring
    have h2 : 1 * (qfl * uctAlphaFl / 2) ≤ K0 * (qfl * uctAlphaFl / 2) :=
      mul_le_mul_of_nonneg_right hK0one (by positivity)
    have h3 : (K0 * qfl - qfl * K0 / 2) * (uctAlphaFl * Φ) = K0 * (qfl * uctAlphaFl / 2) * Φ := by ring
    rw [h3, h1]
    nlinarith only [h2, hΦ_pos]
  have hgoal_eq : δ0 * c ^ (-(7 / 3 : ℝ)) * L ^ (-(3 / 2 : ℝ)) = δ0 * Φ := by simp only [Φ]; ring
  rw [hgoal_eq]
  linarith only [hwarp', hfloor, hG_scaled, habs, hEg_bd, hbump, hfl_refl_bd, hbump_refl,
    hEg', hE4a', hE4b', hE4c', hEb', hEflr', hEbh', hmargin]

/-- **Cohn--Elkies `-h_c` middle-band strict positivity (density-sum level)** (`fct:ce-band`, middle band):
for `K₄ ≥ K₄^{(0)}` and `K_fl ≥ K_*`, there exist `S_w ≥ 900` and `K₀^{mid} ≥ 1` (independent of
`K₁, K₂, K_d, G, B_{ĥ}`) such that on the middle band `S_w c^{-2/3} ≤ log(π² Δ / c) ≤ 3 δ_L`
(`Δ > 0`), for every `d ∈ [0, K_d c^{-13/12}]` and large `c`, the six-term density sum of
`(fct:Wce-negh)` (with warped seed `ceWwarpNegh` and bump `cePhysBump` carrying `n_c = q_λ(1)/N_c^{CE}`)
is strictly positive. -/
theorem fct_ce_negh_mid_pos_sum {χ : ℝ → ℝ} (hχ : IsCutoff χ) :
    ∃ K4z Kst : ℝ, 1 ≤ K4z ∧ 1 ≤ Kst ∧
      ∀ {K4 : ℝ}, K4z ≤ K4 → ∀ (h : FctWarpSolveStmtK .ce K4) {Kfl : ℝ}, Kst ≤ Kfl →
      ∃ Sw K0_mid : ℝ, 900 ≤ Sw ∧ 1 ≤ K0_mid ∧
        ∀ {K0 K1 K2 Kd : ℝ}, K0_mid ≤ K0 → 0 ≤ K1 → 0 ≤ K2 → 0 < Kd →
        ∀ {G : ℝ → ℝ → ℝ → ℝ}, FctG1MidHyp .ce G →
        ∀ {B_hat : ℝ → ℝ → ℝ}, ReflBumpProfileHyp B_hat →
        ∃ c₀ : ℝ, 15000 ≤ c₀ ∧
          ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 < Δ →
            0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
            Sw * c ^ (-(2 / 3 : ℝ)) ≤ Real.log (π ^ 2 * Δ / c) →
            Real.log (π ^ 2 * Δ / c) ≤ 3 * physDelta c →
            0 < normDensity (ceWwarpNegh h c) c (Δ / c) -
              d * G (-1) c (Δ / c) +
              K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflMain Kfl c) c (Δ / c) -
              K2 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c) +
              normDensity (bumpDW c (cePhysBump χ h c K1)) c (Δ / c) -
              normDensity (fun ζ => bumpDW c (B_hat c) (1 - ζ)) c (Δ / c) := by
  obtain ⟨K4z, Kst, hK4z1, hKst1, hmain⟩ := fct_mid_pos_sumK .ce hχ
  refine ⟨K4z, Kst, hK4z1, hKst1, fun {K4} hK4z h {Kfl} hKfl => ?_⟩
  obtain ⟨Sw, c_margin, K0_mid, hSw900, hcm0, hK01, hK⟩ := hmain hK4z h hKfl
  refine ⟨Sw, K0_mid, hSw900, hK01, fun {K0 K1 K2 Kd} hK0 hK1 hK2 hKd {G} hG {B_hat} hBhat => ?_⟩
  obtain ⟨c₀, hc₀15, hbound⟩ := hK hK0 hK1 hK2 hKd hG hBhat
  refine ⟨c₀, hc₀15, fun {c Δ d} hc hΔ hd0 hd_hi hL_lo hL_hi => ?_⟩
  have hc0 : 0 < c := by linarith only [hc₀15, hc]
  have hξ_pos : 0 < Δ / c := div_pos hΔ hc0
  have hL_eq : Real.log (π ^ 2 * (Δ / c)) = Real.log (π ^ 2 * Δ / c) := by congr 1; ring
  have hlo' : Sw * c ^ (-(2 / 3 : ℝ)) ≤ Real.log (π ^ 2 * (Δ / c)) := by rw [hL_eq]; exact hL_lo
  have hhi' : Real.log (π ^ 2 * (Δ / c)) ≤ 3 * physDelta c := by rw [hL_eq]; exact hL_hi
  have hL_pos : 0 < Real.log (π ^ 2 * (Δ / c)) := lt_of_lt_of_le (by positivity) hlo'
  have hpos := hbound (show kindEps .ce (-1) from rfl) hc hξ_pos hd0 hd_hi hlo' hhi'
  rw [← normDensity_ceWwarpNegh h c (Δ / c)] at hpos
  have hmargin_pos : 0 < c_margin * c ^ (-(7 / 3 : ℝ)) * Real.log (π ^ 2 * (Δ / c)) ^ (-(3 / 2 : ℝ)) := by
    positivity
  exact lt_of_lt_of_le hmargin_pos hpos

/-- **Cohn--Elkies `-h_c` middle-band strict positivity (multiplier and physical-side level)** (`fct:ce-band`,
middle band, eq. `(fct:Wce-negh)`):
given `FctG1MidHyp .ce` for `normDensity (Wg1 c) c ξ`, `ReflBumpProfileHyp B_hat`, and admissibility
`StripAdmissFullData (1/2)` of the warped CE seed and `Wg1 c`, on the middle band
`S_w c^{-2/3} ≤ log(π² Δ / c) ≤ 3 δ_L` (`Δ > 0`) we have both
`0 < normDensity (ceWnegh ...) c (Δ / c)` and `0 < admissF c (ceWnegh ...) Δ`. -/
theorem fct_ce_negh_mid_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) :
    ∃ K4z Kst : ℝ, 1 ≤ K4z ∧ 1 ≤ Kst ∧
      ∀ {K4 : ℝ}, K4z ≤ K4 → ∀ (h : FctWarpSolveStmtK .ce K4) {Kfl : ℝ}, Kst ≤ Kfl →
      ∃ Sw K0_mid : ℝ, 900 ≤ Sw ∧ 1 ≤ K0_mid ∧
        ∀ {K0 K1 K2 Kd : ℝ}, K0_mid ≤ K0 → 0 ≤ K1 → 0 ≤ K2 → 0 < Kd →
        ∀ {Wg1 : ℝ → ℂ → ℂ},
          FctG1MidHyp .ce (fun _ c ξ => normDensity (Wg1 c) c ξ) →
        ∀ {B_hat : ℝ → ℝ → ℝ}, ReflBumpProfileHyp B_hat →
        ∃ c₀ : ℝ, 15000 ≤ c₀ ∧
          ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 < Δ →
            0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
            StripAdmissFullData (1 / 2)
              (ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c) →
            StripAdmissFullData (1 / 2) (Wg1 c) →
            Sw * c ^ (-(2 / 3 : ℝ)) ≤ Real.log (π ^ 2 * Δ / c) →
            Real.log (π ^ 2 * Δ / c) ≤ 3 * physDelta c →
            0 < normDensity (ceWnegh h Wg1 (cePhysBump χ h c K1) (B_hat c) c Kfl K0 K2 d) c (Δ / c) ∧
            0 < admissF c (ceWnegh h Wg1 (cePhysBump χ h c K1) (B_hat c) c Kfl K0 K2 d) Δ := by
  obtain ⟨K4z, Kst, hK4z1, hKst1, hsum⟩ := fct_ce_negh_mid_pos_sum hχ
  refine ⟨K4z, Kst, hK4z1, hKst1, fun {K4} hK4z h {Kfl} hKfl => ?_⟩
  have hK41 : 1 ≤ K4 := hK4z1.trans hK4z
  have hKfl1 : 1 ≤ Kfl := hKst1.trans hKfl
  have hKfl_pos : 0 < Kfl := by linarith only [hKfl1]
  obtain ⟨Sw, K0_mid, hSw900, hK01, hK⟩ := hsum hK4z h hKfl
  have hwz := fctWarpZeroK_of_solve .ce h
  have hnf := fctNinvK_half_two .ce (fctDescent_uncondK .ce hK41 h)
  obtain ⟨c_d, _, _, _, _, _, _, M_B0, M_BK, _, _, _, _, K_B,
    _, _, _, _, _, _, _, hMB0, hMBK, _, hdec⟩ :=
    physBump_decompK .ce hχ hK41 (fctNinvK .ce h) hwz hnf
  refine ⟨Sw, K0_mid, hSw900, hK01, fun {K0 K1 K2 Kd} hK0 hK1 hK2 hKd {Wg1} hG {B_hat} hBhat => ?_⟩
  obtain ⟨c_s, hc_s15, hpos_sum⟩ := hK hK0 hK1 hK2 hKd hG hBhat
  obtain ⟨M_hat, α_hat, β_hat, c_b, K_hat, hMhat0, hβhat, _, hprof_hat⟩ := hBhat
  refine ⟨max c_s (max c_d c_b), le_trans hc_s15 (le_max_left _ _),
    fun {c Δ d} hc hΔ hd0 hd_hi hw_adm hg_adm hL_lo hL_hi => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hcs', hcd', hcb'⟩ := hc
  have hc15 : 15000 ≤ c := hc_s15.trans hcs'
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hc2 : 2 ≤ c := by linarith only [hc15]
  have hc8 : 8 ≤ c := by linarith only [hc15]
  have hξ_pos : 0 < Δ / c := div_pos hΔ hc0
  have hdec_c := hdec K1 (-1) c hK1 rfl hcd'
  obtain ⟨_, _, _, hδ0, hδ1, hδ32, _, _, _, _, _⟩ := hdec_c.1
  have hprof_m := hdec_c.2.2.2.2.2.2.2.2
  have hM_m : 0 ≤ M_B0 + M_BK * K1 * c⁻¹ := by positivity
  have hbM_adm : StripAdmissFullData (1 / 2) (bumpDW c (cePhysBump χ h c K1)) :=
    bump_stripAdmissFull (b := 3 / 2) (by norm_num) le_rfl K_B hδ0 hδ1 hδ32 hM_m hc0 hprof_m
  have hbR_adm : StripAdmissFullData (1 / 2) (fun ζ => bumpDW c (B_hat c) (1 - ζ)) :=
    (bump_stripAdmissFull (b := 3 / 2) (by norm_num) hβhat K_hat hδ0 hδ1 hδ32 hMhat0 hc0
      (hprof_hat hcb')).reflect
  have hflM_adm := ctWflMain_stripAdmissFull hKfl_pos hc8
  have hflR_adm := ctWflRefl_stripAdmissFull hKfl_pos hc8
  have hsplit := normDensity_ceWnegh_split h Wg1 (cePhysBump χ h c K1) (B_hat c)
    (K0 := K0) (K2 := K2) (d := d) hc1 hξ_pos hw_adm hg_adm hflM_adm hflR_adm hbM_adm hbR_adm
  have hpos := hpos_sum hcs' hΔ hd0 hd_hi hL_lo hL_hi
  rw [normDensity_ceWwarpNegh h c (Δ / c)] at hpos
  have hdens_pos : 0 < normDensity (ceWnegh h Wg1 (cePhysBump χ h c K1) (B_hat c) c Kfl K0 K2 d) c (Δ / c) := by
    rw [hsplit]; exact hpos
  exact ⟨hdens_pos, ceWnegh_admissF_pos h Wg1 (cePhysBump χ h c K1) (B_hat c) hc2 hΔ hw_adm hg_adm hflM_adm hflR_adm
    hbM_adm hbR_adm hdens_pos⟩

end MainTheorems

/-- info: 'FormalResearch.SignUncertainty.fct_mid_pos_sumK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_mid_pos_sumK

/-- info: 'FormalResearch.SignUncertainty.fct_ce_negh_mid_pos_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_negh_mid_pos_sum

/-- info: 'FormalResearch.SignUncertainty.fct_ce_negh_mid_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_negh_mid_pos

end FormalResearch.SignUncertainty
