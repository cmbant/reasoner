/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWg1CEAdmiss
public import FormalResearch.SignUncertainty.FctWg1Edge
public import FormalResearch.SignUncertainty.FctHhatEdge
public import FormalResearch.SignUncertainty.FctHhatAmpRegA
public import FormalResearch.SignUncertainty.UctCeBandFar

/-!
# The reflected `g_1` density of the CE pair (`fct:hg1-ce-refl`, component (C) of `main_ce`): objects and edge identity

Source: `constant_terms_five.tex`, `(fct:Wce-g1)`, `(fct:hg1-ce-refl)`.

* `ceWg1Hat ε c ζ = W̃_ĥ^{g_1}(ζ) = -W̃_{-h}^{g_1}(1-ζ) = -ctWg1K .ce ε c (1-ζ)`.
* `ceG1HatAmp c τ = A_{g_1}(τ)`, the combined amplitude of the paper,
  `-c^{3/2} |C_Ai|⁻¹ (1-iτ)^{5/2} g̃_1(i c_s c^{1/3}(1-iτ)) e^{B_c(iτ)} cosh⁻²(πτ/2) √(τ/((6/π²)m'(τ)))`.
* `ceG1HatDens c L = c^{-2/3} · uctHnormCE c L A_{g_1}`, the normalised reflected density `h_norm^{ĥ,g_1}(L)`.
* `ceWg1Hat_imag_eq`: on the imaginary line `ceWg1Hat` is the regularised Fourier-side multiplier `whatMul` for the
  splitting function `w ↦ -(c^{5/6}/|C_Ai|) w^{5/2} g̃_1(c_s c^{1/3} w)` and compensator `1`, because `h(1-ζ) = h(ζ)`
  (`outerHbar_oneSub`).  `ceWg1Hat_edge` is the edge identity `(uct:KW-hhat-edge)` with the extra factor `c^{-2/3}`, and
  `ceG1HatDens_eq_mellin` identifies `ceG1HatDens` with `(c^{1/3}/2π) ∫ K₀ W̃_ĥ^{g_1}`.

Class: definitions and proved edge identity.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.Asymptotics

namespace FormalResearch.SignUncertainty

/-- `W̃_ĥ^{g_1}(ζ) := -W̃_{-h}^{g_1}(1-ζ)` of `(fct:Wce-g1)`. -/
noncomputable def ceWg1Hat (ε c : ℝ) (ζ : ℂ) : ℂ := -ctWg1K .ce ε c (1 - ζ)

/-- The combined amplitude `A_{g_1}(τ)` of `(fct:hg1-ce-refl)`: the amplitude `A` of `(uct:KW-hhat-edge)` with the splitting
function `-(c^{3/2}/|C_Ai|) w^{5/2} g̃_1(c_s c^{1/3} w)` in place of `Φ̂`. -/
noncomputable def ceG1HatAmp (c τ : ℝ) : ℂ :=
  ((-(c ^ (3 / 2 : ℝ) / |uctCAi|) : ℝ) : ℂ) *
    ((1 - (τ : ℂ) * Complex.I) ^ (5 / 2 : ℂ) * ctTg1 ((seedScale c : ℂ) * (1 - (τ : ℂ) * Complex.I))) *
    Complex.exp (binetDiff c (Complex.I * (τ : ℂ))) *
    (((Real.cosh (π * τ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ : ℝ) : ℂ)

/-- The normalised reflected `g_1` density `h_norm^{ĥ,g_1}(L) = c^{-2/3} h_norm(A_{g_1})(L)` (the extra factor `c^{-2/3}` of the
paper). -/
noncomputable def ceG1HatDens (c L : ℝ) : ℂ :=
  ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * uctHnormCE c L (ceG1HatAmp c)

/-- The splitting function `Φ_{g_1}(w) = -(c^{5/6}/|C_Ai|) w^{5/2} g̃_1(c_s c^{1/3} w)` for which `ceWg1Hat = whatMul c Φ_{g_1} 1`
on the imaginary line. -/
noncomputable def ceG1HatPhi (c : ℝ) (w : ℂ) : ℂ :=
  ((-(c ^ (5 / 6 : ℝ) / |uctCAi|) : ℝ) : ℂ) * (w ^ (5 / 2 : ℂ) * ctTg1 ((seedScale c : ℂ) * w))

lemma ceWg1Hat_imag_eq (ε : ℝ) {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    ceWg1Hat ε c ((τ : ℂ) * Complex.I) = whatMul c (ceG1HatPhi c) (fun _ => 1) ((τ : ℂ) * Complex.I) := by
  set w : ℂ := 1 - (τ : ℂ) * Complex.I with hw
  have hw0 : w ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hw] at this
  have hcl : ((τ : ℂ) * Complex.I) ∈ CtOuter.closedStrip := ⟨by simp, by simp⟩
  have hHb : outerHbar w = outerHbar ((τ : ℂ) * Complex.I) := outerHbar_oneSub hcl
  have h52 : w ^ (5 / 2 : ℂ) * w ^ (-(1 / 2 : ℂ)) = w ^ 2 := by
    rw [← Complex.cpow_add _ _ hw0]
    norm_num
  have hCAi : 0 < |uctCAi| := abs_pos.mpr uctCAi_ne
  have hcc : ((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) * ((-(c ^ (5 / 6 : ℝ) / |uctCAi|) : ℝ) : ℂ) = -1 := by
    rw [← Complex.ofReal_mul]
    have : |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (-(c ^ (5 / 6 : ℝ) / |uctCAi|)) = -1 := by
      rw [Real.rpow_neg hc.le]
      have : 0 < c ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hc _
      field_simp
    rw [this]; simp
  unfold ceWg1Hat whatMul ceG1HatPhi
  rw [ctWg1K_ce_eq, ceR, ← sq_mul_uctHCE_eq hw0, hHb]
  have hr : ((1 / c : ℝ) : ℂ) + 1 - w = ((1 / c : ℝ) : ℂ) + (τ : ℂ) * Complex.I := by rw [hw]; ring
  rw [hr]
  have hsub : 1 - ((τ : ℂ) * Complex.I) = w := hw.symm
  rw [hsub]
  rw [← h52]
  linear_combination (-(ctTg1 ((seedScale c : ℂ) * w) * uctHCE w * Complex.exp (-outerHbar ((τ : ℂ) * Complex.I)) *
    (((1 / c : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * (w ^ (5 / 2 : ℂ) * w ^ (-(1 / 2 : ℂ))))) * hcc

lemma hhatAmpG_ceG1HatPhi {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    hhatAmpG c (ceG1HatPhi c) (fun _ => 1) τ = ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * ceG1HatAmp c τ := by
  have hk : -(c ^ (5 / 6 : ℝ) / |uctCAi|) = c ^ (-(2 / 3 : ℝ)) * -(c ^ (3 / 2 : ℝ) / |uctCAi|) := by
    have : c ^ (5 / 6 : ℝ) = c ^ (-(2 / 3 : ℝ)) * c ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hc]; norm_num
    rw [this]; ring
  unfold hhatAmpG ceG1HatPhi ceG1HatAmp
  rw [hk]
  push_cast
  ring

/-- **The edge identity `(uct:KW-hhat-edge)` for the reflected `g_1` multiplier** (`fct:hg1-ce-refl`): with the extra factor `c^{-2/3}`
and the combined amplitude `A_{g_1}`. -/
theorem ceWg1Hat_edge (ε : ℝ) {c : ℝ} (hc : 0 < c) {ξ : ℝ} (hξ : 0 < ξ) (τ : ℝ) :
    mellinK0 c ((τ : ℂ) * Complex.I) ξ * ceWg1Hat ε c ((τ : ℂ) * Complex.I) =
      ((π ^ 2 / 4 * |uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((c * edgePhi (Real.log (π ^ 2 * ξ)) τ - outerTheta (-1) τ : ℝ) : ℂ)) *
        (((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * ceG1HatAmp c τ) * regSqrt (1 / c) τ := by
  rw [ceWg1Hat_imag_eq ε hc, whatMul_edge hc _ _ hξ τ, hhatAmpG_ceG1HatPhi hc]

lemma uctHnormCE_const_mul (c L : ℝ) (k : ℂ) (A : ℝ → ℂ) :
    uctHnormCE c L (fun τ => k * A τ) = k * uctHnormCE c L A := by
  unfold uctHnormCE
  rw [show ∀ B : ℂ, B * ∫ τ : ℝ, Complex.exp (Complex.I * ((c * edgePhi L τ - CtOuter.outerTheta (-1) τ : ℝ) : ℂ)) *
      (k * A τ) * regSqrt (1 / c) τ = k * (B * ∫ τ : ℝ, Complex.exp (Complex.I * ((c * edgePhi L τ - CtOuter.outerTheta (-1) τ : ℝ) : ℂ)) *
      A τ * regSqrt (1 / c) τ) from fun B => by
    rw [show (∫ τ : ℝ, Complex.exp (Complex.I * ((c * edgePhi L τ - CtOuter.outerTheta (-1) τ : ℝ) : ℂ)) *
      (k * A τ) * regSqrt (1 / c) τ) = k * ∫ τ : ℝ, Complex.exp (Complex.I * ((c * edgePhi L τ - CtOuter.outerTheta (-1) τ : ℝ) : ℂ)) *
      A τ * regSqrt (1 / c) τ by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun τ => by dsimp only; ring)]
    ring]

/-- `h_norm^{ĥ,g_1}` is `(c^{1/3}/2π) ∫ K₀(iτ, ξ) W̃_ĥ^{g_1}(iτ) dτ` at `ξ = e^L/π²`. -/
theorem ceG1HatDens_eq_mellin (ε : ℝ) {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    ((c ^ (1 / 3 : ℝ) / (2 * π) : ℝ) : ℂ) *
        ∫ τ : ℝ, mellinK0 c ((τ : ℂ) * Complex.I) ξ * ceWg1Hat ε c ((τ : ℂ) * Complex.I) =
      ceG1HatDens c (Real.log (π ^ 2 * ξ)) := by
  have h := uctHnormCE_eq_mellin (L := Real.log (π ^ 2 * ξ)) hc (W := ceWg1Hat ε c)
    (A := fun τ => ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * ceG1HatAmp c τ) (fun τ => ceWg1Hat_edge ε hc hξ τ)
  rw [h, uctHnormCE_const_mul]
  rfl

/-- The `C²` envelope of `A_{g_1}` with exponential decay, uniform in `c ≥ c₁`: the cusp-edge input of
`uct_ce_band_far` / `uct_ce_band_global_bound` (`|A_{g_1}^{(j)}(τ)| ≤ C e^{-|τ|}`, `j ≤ 2`, including at `0`). -/
theorem ceG1HatAmp_reg :
    ∃ c₁ K : ℝ, 64 ≤ c₁ ∧ 0 ≤ K ∧ ∀ {c : ℝ}, c₁ ≤ c →
      ContDiff ℝ 2 (ceG1HatAmp c) ∧
      (∀ τ : ℝ, ‖ceG1HatAmp c τ‖ ≤ K * Real.exp (-1 * |τ|)) ∧
      (∀ τ : ℝ, ‖deriv (ceG1HatAmp c) τ‖ ≤ K * Real.exp (-1 * |τ|)) ∧
      (∀ τ : ℝ, ‖iteratedDeriv 2 (ceG1HatAmp c) τ‖ ≤ K * Real.exp (-1 * |τ|)) := by
  obtain ⟨c₁, M, hc₁, hM, hG⟩ := ctTg1_right_bdd_abs
  obtain ⟨M4, hM4, hE4'⟩ := hhatSqrtProfile_env2
  have hE4 := sechSqEnv2.mul hE4'
  have hCAi : 0 < |uctCAi| := abs_pos.mpr uctCAi_ne
  set K : ℝ := 4 * (1 / |uctCAi|) * (4 * (4 * M * (4 * Real.exp 1)) * (4 * (8 * π ^ 2) * M4)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max c₁ 64, K, le_max_right _ _, hK0, fun {c} hc => ?_⟩
  have hcc₁ : c₁ ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := by linarith [le_max_right c₁ 64]
  have hc0 : 0 < c := by linarith
  obtain ⟨hGd, hGb⟩ := hG hcc₁
  have hEG : Env2 (fun τ : ℝ => (1 - (τ : ℂ) * Complex.I) ^ (5 / 2 : ℂ) *
      ctTg1 ((seedScale c : ℂ) * (1 - (τ : ℂ) * Complex.I))) (fun _ => M * c ^ (-(3 / 2 : ℝ))) := by
    refine ⟨hGd.of_le (by norm_num), fun τ => ⟨?_, ?_, ?_⟩⟩
    · simpa using hGb 0 (by norm_num) τ
    · simpa [iteratedDeriv_one] using hGb 1 (by norm_num) τ
    · simpa [iteratedDeriv_succ, iteratedDeriv_one] using hGb 2 (by norm_num) τ
  have hE1 := binetEnv2 hc1
  have hA := (((hEG.mul hE1).mul hE4).const_mul (((-(c ^ (3 / 2 : ℝ) / |uctCAi|) : ℝ) : ℂ)))
  have hfun : ceG1HatAmp c = fun τ : ℝ =>
      ((-(c ^ (3 / 2 : ℝ) / |uctCAi|) : ℝ) : ℂ) *
        ((((1 - (τ : ℂ) * Complex.I) ^ (5 / 2 : ℂ) *
          ctTg1 ((seedScale c : ℂ) * (1 - (τ : ℂ) * Complex.I))) *
          Complex.exp (binetDiff c (Complex.I * (τ : ℂ)))) *
          (((sechSq τ : ℝ) : ℂ) * ((hhatSqrtProfile τ : ℝ) : ℂ))) := by
    funext τ
    unfold ceG1HatAmp sechSq
    push_cast
    ring
  have hcp : c ^ (3 / 2 : ℝ) * c ^ (-(3 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hc0]; simp
  have hQ : ∀ τ : ℝ, 4 * ‖((-(c ^ (3 / 2 : ℝ) / |uctCAi|) : ℝ) : ℂ)‖ *
      (4 * (4 * (M * c ^ (-(3 / 2 : ℝ))) * (4 * Real.exp 1)) * (4 * (8 * π ^ 2 * Real.exp (-(π * |τ|))) * (M4 * (1 + |τ|)))) ≤
      K * Real.exp (-1 * |τ|) := by
    intro τ
    have hdec : (1 + |τ|) * Real.exp (-(π * |τ|)) ≤ Real.exp (-1 * |τ|) := by
      have h1 : 1 + |τ| ≤ Real.exp |τ| := by linarith [Real.add_one_le_exp |τ|]
      calc (1 + |τ|) * Real.exp (-(π * |τ|)) ≤ Real.exp |τ| * Real.exp (-(π * |τ|)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (|τ| - π * |τ|) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-1 * |τ|) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, abs_nonneg τ])
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have e : 4 * (c ^ (3 / 2 : ℝ) / |uctCAi|) *
      (4 * (4 * (M * c ^ (-(3 / 2 : ℝ))) * (4 * Real.exp 1)) * (4 * (8 * π ^ 2 * Real.exp (-(π * |τ|))) * (M4 * (1 + |τ|)))) =
        K * ((1 + |τ|) * Real.exp (-(π * |τ|))) * (c ^ (3 / 2 : ℝ) * c ^ (-(3 / 2 : ℝ))) := by
      rw [hK]; ring
    rw [e, hcp, mul_one]
    exact mul_le_mul_of_nonneg_left hdec hK0
  rw [hfun]
  refine ⟨hA.1, fun τ => (hA.2 τ).1.trans (hQ τ), fun τ => (hA.2 τ).2.1.trans (hQ τ), fun τ => ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hA.2 τ).2.2.trans (hQ τ)

/-- **`(fct:hg1-ce-refl)`: the reflected `g_1` correction of the CE pair.**  For `c` large,
`|h_norm^{ĥ,g_1}(L)| ≤ C c^{-7/6}` on the whole line and
`|h_norm^{ĥ,g_1}(L)| ≤ C (c^{-5/3} L^{-1/2} e^{-L} + c^{-8/3} L^{-2})` for `L ≥ ¼ log c`
(`h_norm^{ĥ,g_1} = ceG1HatDens`, the normalised density of `ceWg1Hat = W̃_ĥ^{g_1}` by `ceG1HatDens_eq_mellin`).
Proved from the edge identity `ceWg1Hat_edge`, the regularity `ceG1HatAmp_reg` and `uct:ce-band` (1)
(`uct_ce_band_global_bound`, `uct_ce_band_far`). -/
theorem ceG1Hat_refl_bound :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      (∀ L : ℝ, ‖ceG1HatDens c L‖ ≤ C * c ^ (-(7 / 6 : ℝ))) ∧
      (∀ L : ℝ, 1 / 4 * Real.log c ≤ L → ‖ceG1HatDens c L‖ ≤
        C * (c ^ (-(5 / 3 : ℝ)) * L ^ (-(1 / 2 : ℝ)) * Real.exp (-L) + c ^ (-(8 / 3 : ℝ)) * L ^ (-(2 : ℝ)))) := by
  obtain ⟨c₁, K, hc₁, hK, hreg⟩ := ceG1HatAmp_reg
  obtain ⟨Cf, hCf, hfar⟩ := uct_ce_band_far (η := 1) (C₀ := K) (C₁ := K) (C₂ := K) one_pos hK hK hK
  set Cg : ℝ := π ^ (3 / 2 : ℝ) * |uctCAi| * K / (4 * √1) with hCg
  have hα : 0 ≤ uctAlphaHhat := by unfold uctAlphaHhat; positivity
  have hCg0 : 0 ≤ Cg := by rw [hCg]; positivity
  refine ⟨max Cg (max (6 * K * uctAlphaHhat) Cf), c₁, by positivity, hc₁, fun {c} hc => ?_⟩
  have hc64 : 64 ≤ c := hc₁.trans hc
  have hc0 : 0 < c := by linarith
  obtain ⟨hcd, hb0, hb1, hb2⟩ := hreg hc
  have hdens : ∀ L, ‖ceG1HatDens c L‖ = c ^ (-(2 / 3 : ℝ)) * ‖uctHnormCE c L (ceG1HatAmp c)‖ := fun L => by
    unfold ceG1HatDens
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hc0 _)]
  have hpos23 : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  refine ⟨fun L => ?_, fun L hL => ?_⟩
  · have hg := (uct_ce_band_global_bound (η := 1) hK one_pos hcd.continuous hb0 hc0 L).2
    rw [hdens]
    calc c ^ (-(2 / 3 : ℝ)) * ‖uctHnormCE c L (ceG1HatAmp c)‖ ≤ c ^ (-(2 / 3 : ℝ)) * (Cg * c ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hg hpos23.le
      _ = Cg * c ^ (-(7 / 6 : ℝ)) := by
          rw [show Cg * c ^ (-(7 / 6 : ℝ)) = Cg * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 2 : ℝ))) by
            rw [← Real.rpow_add hc0]; norm_num]
          ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hfar' := hfar (c := c) (L := L) (A := ceG1HatAmp c) (by linarith) hL hcd hb0 hb1 hb2
    have hlog : 4 ≤ Real.log c := by
      have h64 : 4 ≤ Real.log 64 := by
        rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
        push_cast
        linarith [Real.log_two_gt_d9]
      exact h64.trans (Real.log_le_log (by norm_num) hc64)
    have hL1 : 1 ≤ L := by linarith
    have hθ : CtOuter.ctTheta1 (-1) / c ≤ 1 / 5 := by
      rw [div_le_iff₀ hc0]; linarith [ctTheta1_neg_le]
    set Lt : ℝ := L - CtOuter.ctTheta1 (-1) / c with hLt
    have hLt_ge : L / 2 ≤ Lt := by rw [hLt]; linarith
    have hLt0 : 0 < Lt := by linarith
    have hA0 : ‖ceG1HatAmp c 0‖ ≤ K := by simpa using hb0 0
    have hIfl : uctIflHhat Lt ≤ 6 * uctAlphaHhat * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)) := by
      unfold uctIflHhat
      have h1 : Lt ^ (-(1 / 2 : ℝ)) ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by
        have h2 : (L / 2) ^ (-(1 / 2 : ℝ)) ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by
          rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_eq_mul_inv, inv_inv]
          have h3 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
            calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ L) (-(1 / 2 : ℝ))]
        exact (Real.rpow_le_rpow_of_nonpos (by linarith) hLt_ge (by norm_num)).trans h2
      have h4 : Real.exp (-Lt) ≤ 3 * Real.exp (-L) := by
        rw [hLt, show -(L - CtOuter.ctTheta1 (-1) / c) = -L + CtOuter.ctTheta1 (-1) / c by ring, Real.exp_add]
        have h5 : Real.exp (CtOuter.ctTheta1 (-1) / c) ≤ 3 := by
          calc Real.exp (CtOuter.ctTheta1 (-1) / c) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
            _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (-L)]
      have hLm : 0 ≤ L ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
      calc uctAlphaHhat * Lt ^ (-(1 / 2 : ℝ)) * Real.exp (-Lt)
          ≤ uctAlphaHhat * (2 * L ^ (-(1 / 2 : ℝ))) * (3 * Real.exp (-L)) := by
            gcongr
        _ = _ := by ring
    have hIfl0 : 0 ≤ uctIflHhat Lt := by
      unfold uctIflHhat; have := Real.rpow_nonneg hLt0.le (-(1 / 2 : ℝ)); positivity
    have hmain : ‖uctHnormCE c L (ceG1HatAmp c)‖ ≤
        K * (c⁻¹ * (6 * uctAlphaHhat * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)))) +
          Cf * c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ)) := by
      have h1 : ‖uctHnormCE c L (ceG1HatAmp c)‖ ≤
          ‖uctHnormCE c L (ceG1HatAmp c) - ceG1HatAmp c 0 * ((c⁻¹ * uctIflHhat Lt : ℝ) : ℂ)‖ +
            ‖ceG1HatAmp c 0 * ((c⁻¹ * uctIflHhat Lt : ℝ) : ℂ)‖ := by
        have := norm_add_le (uctHnormCE c L (ceG1HatAmp c) - ceG1HatAmp c 0 * ((c⁻¹ * uctIflHhat Lt : ℝ) : ℂ))
          (ceG1HatAmp c 0 * ((c⁻¹ * uctIflHhat Lt : ℝ) : ℂ))
        rwa [sub_add_cancel] at this
      have h2 : ‖ceG1HatAmp c 0 * ((c⁻¹ * uctIflHhat Lt : ℝ) : ℂ)‖ ≤
          K * (c⁻¹ * (6 * uctAlphaHhat * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)))) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul hA0 (mul_le_mul_of_nonneg_left hIfl (by positivity)) (by positivity) hK
      linarith
    rw [hdens]
    have hpow2 : c ^ (-(2 / 3 : ℝ)) * c ^ (-(2 : ℝ)) = c ^ (-(8 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hpow1 : c ^ (-(2 / 3 : ℝ)) * c⁻¹ = c ^ (-(5 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    have hL0 : 0 ≤ L ^ (-(1 / 2 : ℝ)) * Real.exp (-L) := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ L) (-(1 / 2 : ℝ)); positivity
    have hL2 : 0 ≤ L ^ (-(2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    calc c ^ (-(2 / 3 : ℝ)) * ‖uctHnormCE c L (ceG1HatAmp c)‖
        ≤ c ^ (-(2 / 3 : ℝ)) * (K * (c⁻¹ * (6 * uctAlphaHhat * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)))) +
          Cf * c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ))) := mul_le_mul_of_nonneg_left hmain hpos23.le
      _ = (6 * K * uctAlphaHhat) * (c ^ (-(5 / 3 : ℝ)) * L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)) +
            Cf * (c ^ (-(8 / 3 : ℝ)) * L ^ (-(2 : ℝ))) := by
          rw [← hpow2, ← hpow1]; ring
      _ ≤ max Cg (max (6 * K * uctAlphaHhat) Cf) * (c ^ (-(5 / 3 : ℝ)) * L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)) +
            max Cg (max (6 * K * uctAlphaHhat) Cf) * (c ^ (-(8 / 3 : ℝ)) * L ^ (-(2 : ℝ))) := by
          have hA : 0 ≤ c ^ (-(5 / 3 : ℝ)) * L ^ (-(1 / 2 : ℝ)) * Real.exp (-L) := by
            have := Real.rpow_nonneg hc0.le (-(5 / 3 : ℝ)); positivity
          have hB : 0 ≤ c ^ (-(8 / 3 : ℝ)) * L ^ (-(2 : ℝ)) := by
            have := Real.rpow_nonneg hc0.le (-(8 / 3 : ℝ)); positivity
          gcongr
          · exact (le_max_left _ _).trans (le_max_right _ _)
          · exact (le_max_right _ _).trans (le_max_right _ _)
      _ = _ := by ring

/-- info: 'FormalResearch.SignUncertainty.ceG1Hat_refl_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceG1Hat_refl_bound

end FormalResearch.SignUncertainty
