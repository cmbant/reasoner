/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatMidChartGeom
public import FormalResearch.SignUncertainty.FctHhatMidChartOuter
public import FormalResearch.SignUncertainty.FctHhatMidReg
public import FormalResearch.SignUncertainty.FctHhatConj
public import FormalResearch.SignUncertainty.FctWarpInnerBridgeK

/-!
# Chart pullback of the `ĥ` phase integral on the middle band (`fct:ce-band`, step 1)

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, proof of `fct:ce-band`, paragraph
"Middle band (`π² S_w c^{-2/3} ≤ L ≤ ¾ δ_L`)", displays `(fct:hhat-ref-cfu)` and `(fct:Rcusp-id)`.

This module provides:

1. **Amplitude-generic CFU chart pullback** (`warpPhaseInt_chart_split`): splits
   `warpPhaseIntegralAmp kind K4 ε c L1 α L amp` into the inner chart integral over
   `u ∈ Ioo 0 (fctUc c)` (via `fctInner_split_integral` and `fctInnerT_phase_eqK`) plus
   `outerTailInt kind K4 ε c L1 α L amp`.
2. **Regularised-kernel factorization and `R_reg = R_sm + R_cusp` split** for `ĥ`:
   * `hhatSmoothAmp`: `M_c^{ĥ,D}(τ)` (`hhatMacAmp` without `e^{iπ/4} (1/c + iτ)^{-1/2}`).
   * `hhatMidRho = 2^{2/3} c^{-2/3} / V(0) = 1 / (c T'(0))` and `hhatMidEps0 = (c V(0))^{-1}`.
   * `hhatMidRreg`, `hhatMidRsm`, `hhatMidRcusp` with the exact identity `(fct:Rcusp-id)`
     (`hhatMidRcusp_id`) and the direct `O(c^{-15/8})` bound on the `R_cusp` contribution
     (`hhatMidCusp_bound`).
   * `hhatMidSmAmp` (`ℳ_ĥ^{sm}` in the Bleistein variable `u`) and `hhatMidSmAmpS` (`ℳ_ĥ^{sm}` in
     the CFU variable `s = 2^{-2/3} c^{-1/3} u`), with `hhatMidSmAmp 0 = 1` (`hhatMidSmAmp_zero`).
   * `hhatMidChartInt_eq_refF` (rewriting into `hhatRefF` of `FctHhatMidReg`) and
     `hhatMidChartInt_eq_s_var` (linear rescaling to the paper's CFU variable `s`).
   * `hhatMid_bleistein_split`: for arbitrary real Bleistein coefficients `(α₁, γ₁)` (or
     equivalently `(A, B) = (2^{-4/3} c^{-2/3} α₁, 2^{-2/3} c^{-1/3} γ₁)`), splits
     `hhatMidChartInt` into the exact Airy-energy closed form of `hhatReg_halfline_re`, minus the
     cutoff tail `(1 - χ) * model`, plus the divided-remainder integral with
     `ℳ_ĥ^{sm}(s) = 1 + α₁ s² + i γ₁ s + s (s² - ã) Q(s)`.
3. **Headline theorem `hhatMid_chart_pullback`**: for every `S_w > 0`, expresses
   `(hhatWarpC h c L).re` on `π² S_w c^{-2/3} ≤ L ≤ ¾ physDelta c` as
   `hhatMidPrefac * (hhatMidChartInt).re + err_cusp + err_out`, with
   `|err_cusp| ≤ C_cusp * c^{-15/8}` and `|err_out| ≤ C_out * c^{-5/2}` (in fact `O(c^{-29/8})`),
   ready for the Bleistein coefficient & remainder steps.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real ContDiff
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-! ### 1. Amplitude-generic CFU chart split -/

/-- **Amplitude-generic inner/outer CFU chart split** for `warpPhaseIntegralAmp`:
using `fctInner_split_integral`, `fctInnerT_deriv_and_imageK`, and `fctInnerT_phase_eqK`,
splits `warpPhaseIntegralAmp kind K4 ε c L1 α L amp` into the inner chart integral on
`u ∈ Ioo 0 (fctUc c)` plus `outerTailInt kind K4 ε c L1 α L amp`. -/
theorem warpPhaseInt_chart_split (kind : StripKernelChoice) {K4 ε c L1 α L : ℝ} {amp : ℝ → ℂ}
    (hvalid : concreteBoxValidK kind K4 ε c)
    (hp_dom : (L, α) ∈ concretePhaseDom (pbellMinK kind) ε c)
    (hKV : pbKVK kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001)
    (hVjets : FctVJets (pbKVK kind) c (concreteInnerVK kind K4 ε c L α))
    (hVeq : ∀ Y ∈ Icc (0 : ℝ) 3.5, concreteInnerVK kind K4 ε c L α Y =
      (concreteBoxSK kind K4 ε c).V ((concreteEll1 ε c L, (1 : ℝ), α), Y))
    (hint_full : IntegrableOn (fun τ : ℝ =>
      Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        amp τ) (Ioi 0))
    (hint_out : IntegrableOn (fun τ : ℝ =>
      ((outerChiOut c τ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        amp τ) (Ioi 0)) :
    let S := concreteBoxSK kind K4 ε c
    let V := concreteInnerVK kind K4 ε c L α
    let q := (concreteEll1 ε c L, (1 : ℝ), α)
    let û := winUhatK kind K4 ε c α L
    let T' : ℝ → ℝ := fun u => (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) *
      (V (fctInnerY c u) + 2 * fctInnerY c u * fderiv ℝ S.V (q, fctInnerY c u) (0, 1))
    warpPhaseIntegralAmp kind K4 ε c L1 α L amp =
      (∫ u in Ioo (0 : ℝ) (fctUc c),
        ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-(û * u + u ^ 3 / 12) - π / 4 : ℝ) : ℂ)) *
        amp (fctInnerT c V u) * ((T' u : ℝ) : ℂ)) +
      outerTailInt kind K4 ε c L1 α L amp := by
  intro S V q û T'
  have hc0 : 0 < c := hvalid.2.2.1
  obtain ⟨_, _, _, hSΩ, _, _, _, _, _, _⟩ := concreteBox_specK kind hvalid
  have hqΩ : q ∈ S.Ω := by rw [hSΩ]; exact concreteEll1_mem_OmT hc0 (pbellMin_posK kind).le hp_dom
  obtain ⟨hT_mono, hT_img, hT_end, hT_deriv⟩ :=
    fctInnerT_deriv_and_imageK kind hc0 hKV hVjets hqΩ hVeq
  set g : ℝ → ℂ := fun τ =>
    Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
      amp τ with hg
  have hint_in : IntegrableOn (fun τ : ℝ => ((1 - outerChiOut c τ : ℝ) : ℂ) * g τ) (Ioi 0) := by
    have heq : (fun τ : ℝ => ((1 - outerChiOut c τ : ℝ) : ℂ) * g τ) =
        fun τ => g τ - ((outerChiOut c τ : ℝ) : ℂ) * g τ := by
      ext τ; push_cast; ring
    rw [heq]
    have hint_out' : IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) * g τ) (Ioi 0) := by
      simpa [hg, mul_assoc] using hint_out
    exact hint_full.sub hint_out'
  have hsplit : warpPhaseIntegralAmp kind K4 ε c L1 α L amp =
      (∫ τ in Ioi (0 : ℝ), ((1 - outerChiOut c τ : ℝ) : ℂ) * g τ) +
        outerTailInt kind K4 ε c L1 α L amp := by
    unfold warpPhaseIntegralAmp outerTailInt
    have hout_eq : (∫ τ in Ioi (0 : ℝ), ((outerChiOut c τ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
          amp τ) =
        ∫ τ in Ioi (0 : ℝ), ((outerChiOut c τ : ℝ) : ℂ) * g τ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
      simp only [hg]; ring
    rw [hout_eq]
    have hint_out' : IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) * g τ) (Ioi 0) := by
      simpa [hg, mul_assoc] using hint_out
    rw [← MeasureTheory.integral_add hint_in hint_out']
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    simp only [hg]; push_cast; ring
  rw [hsplit, fctInner_split_integral hc0 hT_mono hT_img hT_end.1 hT_deriv]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hT_le2 : fctInnerT c V u ≤ 2 * c ^ (-(1 / 4 : ℝ)) :=
    (hT_mono (Ioo_subset_Icc_self hu) ⟨(fctUc_pos hc0).le, le_rfl⟩ hu.2).le.trans hT_end.2.le
  have hph := fctInnerT_phase_eqK kind hvalid hp_dom hKV hVjets hVeq (Ioo_subset_Icc_self hu) hT_le2
  dsimp only [g]
  rw [concretePhiTildeK_shift, hph]
  change ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((-(û * u + u ^ 3 / 12) - π / 4 : ℝ) : ℂ)) * amp (fctInnerT c V u)) *
      ((T' u : ℝ) : ℂ) = _
  ring

/-! ### 2. Smooth `τ`-amplitude `M_c^{ĥ,D}` and regularised-kernel CFU definitions -/

/-- The smooth `τ`-amplitude `M_c^{ĥ,D}(τ)` of the `ĥ` warped seed (`hhatMacAmp` without the
regularised branch factor `e^{iπ/4} (1/c + iτ)^{-1/2}`). -/
noncomputable def hhatSmoothAmp (K4 c L1 α τ : ℝ) : ℂ :=
  Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ)) +
      ((vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ)) *
    fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I) *
    (((Real.cosh (π * τ / 2) ^ 2)⁻¹ : ℝ) : ℂ) * ((hhatSqrtProfile τ : ℝ) : ℂ)

lemma hhatMacAmp_eq_smoothAmp (K4 c L1 α τ : ℝ) :
    hhatMacAmp K4 c L1 α τ =
      hhatSmoothAmp K4 c L1 α τ * (Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) * regSqrt (1 / c) τ) := rfl

lemma hhatSmoothAmp_eq_exp_mul_hhatAmp (K4 c L1 α τ : ℝ) :
    hhatSmoothAmp K4 c L1 α τ =
      Complex.exp (-(Complex.I * ((fctThetaD (vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ))) *
        hhatAmp K4 c L1 α τ := by
  have hD : fctDcompAtK .ce K4 c α ((τ : ℂ) * Complex.I) =
      Complex.exp (((vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ) +
        Complex.I * ((fctThetaD (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ)) := by
    unfold fctDcompAtK; rw [stripCompGExt_left]
  unfold hhatSmoothAmp hhatAmp
  rw [hD, Complex.exp_add, Complex.exp_add, Complex.ofReal_mul]
  have he : Complex.exp (-(Complex.I * ((fctThetaD (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((fctThetaD (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination -(Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) *
    Complex.exp ((vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ) *
    fctPhiHatAtK .ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I) *
    (((Real.cosh (π * τ / 2) ^ 2)⁻¹ : ℝ) : ℂ) * ((hhatSqrtProfile τ : ℝ) : ℂ)) * he

lemma hhatSmoothAmp_norm_eq (K4 c L1 α τ : ℝ) :
    ‖hhatSmoothAmp K4 c L1 α τ‖ = ‖hhatAmp K4 c L1 α τ‖ := by
  rw [hhatSmoothAmp_eq_exp_mul_hhatAmp, norm_mul]
  have h1 : ‖Complex.exp (-(Complex.I * ((fctThetaD (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [h1, one_mul]

/-- The regularisation parameter `ρ₀ = 2^{2/3} c^{-2/3} / V(0) = 1 / (c T'(0))` in the Bleistein
variable `u` (matching `FctHhatMidReg`). -/
noncomputable def hhatMidRho (K4 c L α : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) / concreteInnerVK .ce K4 (-1) c L α 0

/-- The regularisation parameter `ε₀ = (c V(0))^{-1} = (c T̃'(0))^{-1}` in the paper's CFU variable `s`. -/
noncomputable def hhatMidEps0 (K4 c L α : ℝ) : ℝ :=
  (c * concreteInnerVK .ce K4 (-1) c L α 0)⁻¹

/-- `R_reg(u) = ((ρ + i u) / (ρ + i u r(u)))^{1/2}` with `r(u) = V(Y(u)) / V(0)`. -/
noncomputable def hhatMidRreg (K4 c L α u : ℝ) : ℂ :=
  let V := concreteInnerVK .ce K4 (-1) c L α
  let ρ := hhatMidRho K4 c L α
  let r := V (fctInnerY c u) / V 0
  (((ρ : ℂ) + (u : ℂ) * Complex.I) ^ (1 / 2 : ℂ)) *
    (((ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))

/-- `R_sm(u) = (V(Y(u)) / V(0))^{-1/2}` (smooth, real, even, independent of `ρ`). -/
noncomputable def hhatMidRsm (K4 c L α u : ℝ) : ℝ :=
  let V := concreteInnerVK .ce K4 (-1) c L α
  (V (fctInnerY c u) / V 0) ^ (-(1 / 2 : ℝ))

/-- `R_cusp(u) = R_reg(u) - R_sm(u)` of `(fct:Rcusp-id)`. -/
noncomputable def hhatMidRcusp (K4 c L α u : ℝ) : ℂ :=
  hhatMidRreg K4 c L α u - ((hhatMidRsm K4 c L α u : ℝ) : ℂ)

/-- The normalised Jacobian `T'(u) / T'(0) = (V(Y) + 2 Y ∂_Y S.V(q, Y)) / V(0) = T̃'(s) / T̃'(0)`. -/
noncomputable def hhatMidTderivRatio (K4 c L α u : ℝ) : ℝ :=
  let S := concreteBoxSK .ce K4 (-1) c
  let V := concreteInnerVK .ce K4 (-1) c L α
  let Y := fctInnerY c u
  (V Y + 2 * Y * fderiv ℝ S.V ((concreteEll1 (-1) c L, (1 : ℝ), α), Y) (0, 1)) / V 0

/-- **The smooth multiplier `ℳ_ĥ^{sm}`** in the Bleistein variable `u`:
`e^{ρ u² / 4} R_sm(u) (T'(u) / T'(0)) M_c^{ĥ,D}(T(u))`. -/
noncomputable def hhatMidSmAmp (K4 c L1 α L u : ℝ) : ℂ :=
  let V := concreteInnerVK .ce K4 (-1) c L α
  let ρ := hhatMidRho K4 c L α
  ((Real.exp (ρ * u ^ 2 / 4) * hhatMidRsm K4 c L α u * hhatMidTderivRatio K4 c L α u : ℝ) : ℂ) *
    hhatSmoothAmp K4 c L1 α (fctInnerT c V u)

/-- **The smooth multiplier `ℳ_ĥ^{sm}(s; L)`** in the paper's CFU variable `s = 2^{-2/3} c^{-1/3} u`. -/
noncomputable def hhatMidSmAmpS (K4 c L1 α L s : ℝ) : ℂ :=
  hhatMidSmAmp K4 c L1 α L ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * s)

/-- The positive prefactor `(π / 4) |C_Ai| 2^{-1/3} c^{-2/3} √(V(0))` multiplying `Re hhatMidChartInt`
in `(hhatWarpC h c L).re`. -/
noncomputable def hhatMidPrefac (K4 c L α : ℝ) : ℝ :=
  (π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) *
    Real.sqrt (concreteInnerVK .ce K4 (-1) c L α 0)

/-- The inner regularised-kernel smooth chart integral (in the Bleistein variable `u ∈ (0, U_c)`):
`∫ u in Ioo 0 (fctUc c), χ(u) * hhatKer ρ u * e^{-i(û u + u³/12)} * hhatMidSmAmp u`. -/
noncomputable def hhatMidChartInt (K4 c L1 α L : ℝ) : ℂ :=
  let V := concreteInnerVK .ce K4 (-1) c L α
  let ρ := hhatMidRho K4 c L α
  let û := winUhatK .ce K4 (-1) c α L
  ∫ u in Ioo (0 : ℝ) (fctUc c),
    ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
    hhatKer ρ u *
    Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) *
    hhatMidSmAmp K4 c L1 α L u

/-- The inner `R_cusp` integral (bounded directly in absolute value by `O(c^{-15/8})` in `hhatWarpC`). -/
noncomputable def hhatMidCuspInt (K4 c L1 α L : ℝ) : ℂ :=
  let V := concreteInnerVK .ce K4 (-1) c L α
  let ρ := hhatMidRho K4 c L α
  let û := winUhatK .ce K4 (-1) c α L
  ∫ u in Ioo (0 : ℝ) (fctUc c),
    ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
    hhatKer ρ u *
    Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) *
    hhatMidRcusp K4 c L α u *
    (((Real.exp (ρ * u ^ 2 / 4) * hhatMidTderivRatio K4 c L α u : ℝ) : ℂ) *
      hhatSmoothAmp K4 c L1 α (fctInnerT c V u))

/-- The extended inner cutoff `χ_ext(u) = χ(u)` on `[0, U_c]` and `0` beyond `U_c`. -/
noncomputable def hhatMidChiExt (K4 c L α u : ℝ) : ℝ :=
  if u < fctUc c then fctInnerChi outerChiIn c (concreteInnerVK .ce K4 (-1) c L α) u else 0

/-! ### 3. Pointwise algebraic identities and `R_cusp` estimate -/

private lemma cpow_ofReal_mul {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((a : ℂ) * z) ^ s = ((a : ℂ) ^ s) * (z ^ s) := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero haC hz), Complex.cpow_def_of_ne_zero haC,
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul ha hz, add_mul, Complex.exp_add,
    Complex.ofReal_log ha.le]

private lemma cpow_half_re_im_nonneg {w : ℂ} (hre : 0 < w.re) (him : 0 ≤ w.im) :
    0 ≤ (w ^ (1 / 2 : ℂ)).re ∧ 0 ≤ (w ^ (1 / 2 : ℂ)).im := by
  have hw : w ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have harg0 : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr him
  have harg_hi : w.arg ≤ π / 2 := by
    have := Complex.abs_arg_le_pi_div_two_iff.mpr hre.le
    exact (le_abs_self _).trans this
  rw [Complex.cpow_def_of_ne_zero hw]
  have hlre : (Complex.log w * (1 / 2 : ℂ)).re = Real.log ‖w‖ / 2 := by
    simp [Complex.log_re]; ring
  have hlim : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    simp [Complex.log_im]; ring
  rw [Complex.exp_re, Complex.exp_im, hlre, hlim]
  refine ⟨mul_nonneg (Real.exp_pos _).le ?_, mul_nonneg (Real.exp_pos _).le ?_⟩
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩

private lemma cpow_negHalf_re_nonneg_im_nonpos {w : ℂ} (hre : 0 < w.re) (him : 0 ≤ w.im) :
    0 ≤ (w ^ (-(1 / 2 : ℂ))).re ∧ (w ^ (-(1 / 2 : ℂ))).im ≤ 0 := by
  have hw : w ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have harg0 : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr him
  have harg_hi : w.arg ≤ π / 2 := by
    have := Complex.abs_arg_le_pi_div_two_iff.mpr hre.le
    exact (le_abs_self _).trans this
  rw [Complex.cpow_def_of_ne_zero hw]
  have hlre : (Complex.log w * (-(1 / 2 : ℂ))).re = -(Real.log ‖w‖ / 2) := by
    simp [Complex.log_re]; ring
  have hlim : (Complex.log w * (-(1 / 2 : ℂ))).im = -(w.arg / 2) := by
    simp [Complex.log_im]; ring
  rw [Complex.exp_re, Complex.exp_im, hlre, hlim, Real.cos_neg, Real.sin_neg, mul_neg]
  refine ⟨mul_nonneg (Real.exp_pos _).le ?_, neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le ?_)⟩
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩

lemma hhatMidRreg_re_nonneg {K4 c L α u : ℝ} (hc0 : 0 < c)
    (hV0 : 0 < concreteInnerVK .ce K4 (-1) c L α 0)
    (hVY : 0 < concreteInnerVK .ce K4 (-1) c L α (fctInnerY c u)) (hu : 0 ≤ u) :
    0 ≤ (hhatMidRreg K4 c L α u).re := by
  unfold hhatMidRreg
  set ρ := hhatMidRho K4 c L α
  have hρ : 0 < ρ := by dsimp only [ρ]; unfold hhatMidRho; positivity
  set r := concreteInnerVK .ce K4 (-1) c L α (fctInnerY c u) / concreteInnerVK .ce K4 (-1) c L α 0
  have hr : 0 < r := div_pos hVY hV0
  have h1 := cpow_half_re_im_nonneg (w := (ρ : ℂ) + (u : ℂ) * Complex.I) (by simpa using hρ) (by simpa using hu)
  have h2 := cpow_negHalf_re_nonneg_im_nonpos (w := (ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I)
    (by simpa using hρ) (by simpa using mul_nonneg hu hr.le)
  rw [Complex.mul_re]
  nlinarith only [h1.1, h1.2, h2.1, h2.2]

/-- **Exact identity `(fct:Rcusp-id)`**:
`R_cusp(u) = ρ (r - 1) / ((ρ + i u r) r (R_reg + R_sm))` with `r = V(Y(u)) / V(0)`. -/
lemma hhatMidRcusp_id {K4 c L α u : ℝ} (hc0 : 0 < c)
    (hV0 : 0 < concreteInnerVK .ce K4 (-1) c L α 0)
    (hVY : 0 < concreteInnerVK .ce K4 (-1) c L α (fctInnerY c u)) (hu : 0 ≤ u) :
    let ρ := hhatMidRho K4 c L α
    let r := concreteInnerVK .ce K4 (-1) c L α (fctInnerY c u) / concreteInnerVK .ce K4 (-1) c L α 0
    hhatMidRcusp K4 c L α u =
      ((ρ : ℂ) * ((r - 1 : ℝ) : ℂ)) /
        (((ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I) * (r : ℂ) *
          (hhatMidRreg K4 c L α u + ((hhatMidRsm K4 c L α u : ℝ) : ℂ))) := by
  intro ρ r
  have hρ : 0 < ρ := by dsimp only [ρ]; unfold hhatMidRho; positivity
  have hr : 0 < r := div_pos hVY hV0
  have hw1 : (ρ : ℂ) + (u : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hρ.ne' this
  have hw2 : (ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hρ.ne' this
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hRsm_pos : 0 < hhatMidRsm K4 c L α u := by
    unfold hhatMidRsm; exact Real.rpow_pos_of_pos hr _
  have hsum_ne : hhatMidRreg K4 c L α u + ((hhatMidRsm K4 c L α u : ℝ) : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [hhatMidRreg_re_nonneg hc0 hV0 hVY hu, hRsm_pos]
  have hRreg_sq : hhatMidRreg K4 c L α u ^ 2 =
      ((ρ : ℂ) + (u : ℂ) * Complex.I) / ((ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I) := by
    unfold hhatMidRreg
    rw [mul_pow, pow_two, pow_two, ← Complex.cpow_add _ _ hw1, ← Complex.cpow_add _ _ hw2]
    norm_num
    rw [Complex.cpow_neg_one, div_eq_mul_inv]
  have hRsm_sq : ((hhatMidRsm K4 c L α u : ℝ) : ℂ) ^ 2 = (r : ℂ)⁻¹ := by
    unfold hhatMidRsm
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num [Real.rpow_neg_one]
  have hdiff_sq : hhatMidRcusp K4 c L α u * (hhatMidRreg K4 c L α u + ((hhatMidRsm K4 c L α u : ℝ) : ℂ)) =
      ((ρ : ℂ) * ((r - 1 : ℝ) : ℂ)) / (((ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I) * (r : ℂ)) := by
    calc hhatMidRcusp K4 c L α u * (hhatMidRreg K4 c L α u + ((hhatMidRsm K4 c L α u : ℝ) : ℂ))
        = hhatMidRreg K4 c L α u ^ 2 - ((hhatMidRsm K4 c L α u : ℝ) : ℂ) ^ 2 := by
          unfold hhatMidRcusp; ring
      _ = ((ρ : ℂ) + (u : ℂ) * Complex.I) / ((ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I) - 1 / (r : ℂ) := by
          rw [hRreg_sq, hRsm_sq, one_div]
      _ = ((ρ : ℂ) * ((r - 1 : ℝ) : ℂ)) / (((ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I) * (r : ℂ)) := by
          rw [div_sub_div _ _ hw2 hrC]
          congr 1; push_cast; ring
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hw2 hrC) hsum_ne)]
  have h1 := congrArg (fun z : ℂ => z * (((ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I) * (r : ℂ))) hdiff_sq
  rw [div_mul_cancel₀ _ (mul_ne_zero hw2 hrC)] at h1
  linear_combination h1

/-- Pointwise regularised-kernel factorization of the pulled-back `ĥ` integrand on `u ∈ (0, U_c)`. -/
lemma hhatMid_integrand_factor {K4 c L1 α L u : ℝ} (hc0 : 0 < c)
    (hV0 : 0 < concreteInnerVK .ce K4 (-1) c L α 0) :
    let S := concreteBoxSK .ce K4 (-1) c
    let V := concreteInnerVK .ce K4 (-1) c L α
    let q := (concreteEll1 (-1) c L, (1 : ℝ), α)
    let û := winUhatK .ce K4 (-1) c α L
    let ρ := hhatMidRho K4 c L α
    let T' : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) *
      (V (fctInnerY c u) + 2 * fctInnerY c u * fderiv ℝ S.V (q, fctInnerY c u) (0, 1))
    let T'0 : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * V 0
    Complex.exp (Complex.I * ((-(û * u + u ^ 3 / 12) - π / 4 : ℝ) : ℂ)) *
        hhatMacAmp K4 c L1 α (fctInnerT c V u) * ((T' : ℝ) : ℂ) =
      ((Real.sqrt T'0 : ℝ) : ℂ) * hhatKer ρ u *
        Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * hhatMidSmAmp K4 c L1 α L u +
      ((Real.sqrt T'0 : ℝ) : ℂ) * hhatKer ρ u *
        Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * hhatMidRcusp K4 c L α u *
        (((Real.exp (ρ * u ^ 2 / 4) * hhatMidTderivRatio K4 c L α u : ℝ) : ℂ) *
          hhatSmoothAmp K4 c L1 α (fctInnerT c V u)) := by
  intro S V q û ρ T' T'0
  have hT'0 : 0 < T'0 := by dsimp only [T'0]; positivity
  have hρ : 0 < ρ := by dsimp only [ρ]; unfold hhatMidRho; positivity
  set r : ℝ := V (fctInnerY c u) / V 0 with hr_def
  have h1c : (1 / c : ℝ) = T'0 * ρ := by
    dsimp only [T'0, ρ]; unfold hhatMidRho
    have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hc : c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) = c⁻¹ := by
      rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
    have hVne : V 0 ≠ 0 := hV0.ne'
    calc 1 / c = c⁻¹ := one_div c
      _ = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) *
            (c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) * (V 0 / V 0) := by
          rw [h2, hc, div_self hVne]; ring
      _ = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * V 0 *
            ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) / V 0) := by field_simp [hVne]
  have hVne : V 0 ≠ 0 := hV0.ne'
  have hTu : fctInnerT c V u = T'0 * (u * r) := by
    dsimp only [T'0, r]; unfold fctInnerT fctInnerY; field_simp [hVne]
  have hT'u : T' = T'0 * hhatMidTderivRatio K4 c L α u := by
    dsimp only [T', T'0, V, S, q]; unfold hhatMidTderivRatio; field_simp [hV0.ne']
  have hw2 : (ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hρ.ne' this
  have hw1 : (ρ : ℂ) + (u : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hρ.ne' this
  have hreg_eq : regSqrt (1 / c) (fctInnerT c V u) =
      ((T'0 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((ρ : ℂ) + (u : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * hhatMidRreg K4 c L α u) := by
    unfold regSqrt
    have harg_eq : ((1 / c : ℝ) : ℂ) + ((fctInnerT c V u : ℝ) : ℂ) * Complex.I =
        (T'0 : ℂ) * ((ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I) := by
      rw [h1c, hTu]; push_cast; ring
    rw [harg_eq, cpow_ofReal_mul hT'0 hw2]
    have hT0c : (T'0 : ℂ) ^ (-(1 / 2 : ℂ)) = ((T'0 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; norm_num, Complex.ofReal_cpow hT'0.le]
    rw [hT0c]
    congr 1
    unfold hhatMidRreg
    change ((ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) =
      ((ρ : ℂ) + (u : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) *
        (((ρ : ℂ) + (u : ℂ) * Complex.I) ^ (1 / 2 : ℂ) *
          ((ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))
    rw [← mul_assoc, ← Complex.cpow_add _ _ hw1]
    norm_num
  have hT0_sqrt : T'0 ^ (-(1 / 2 : ℝ)) * T'0 = Real.sqrt T'0 := by
    rw [Real.sqrt_eq_rpow]
    calc T'0 ^ (-(1 / 2 : ℝ)) * T'0 = T'0 ^ (-(1 / 2 : ℝ)) * T'0 ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = T'0 ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hT'0 _ _).symm
      _ = T'0 ^ (1 / 2 : ℝ) := by norm_num
  have hexp_pi4 : Complex.exp (Complex.I * ((-(û * u + u ^ 3 / 12) - π / 4 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hgauss : Complex.exp (((-(ρ * u ^ 2 / 4) : ℝ) : ℂ)) * Complex.exp (((ρ * u ^ 2 / 4 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; push_cast; simp
  have hR_split : hhatMidRreg K4 c L α u = ((hhatMidRsm K4 c L α u : ℝ) : ℂ) + hhatMidRcusp K4 c L α u := by
    unfold hhatMidRcusp; ring
  rw [hhatMacAmp_eq_smoothAmp, hreg_eq, hT'u]
  unfold hhatMidSmAmp hhatKer
  have hT0_c : ((T'0 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (T'0 : ℂ) = ((Real.sqrt T'0 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hT0_sqrt]
  rw [Complex.ofReal_mul]
  calc Complex.exp (Complex.I * ((-(û * u + u ^ 3 / 12) - π / 4 : ℝ) : ℂ)) *
        (hhatSmoothAmp K4 c L1 α (fctInnerT c V u) *
          (Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) *
            (((T'0 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (((ρ : ℂ) + (u : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * hhatMidRreg K4 c L α u)))) *
        ((T'0 : ℂ) * (hhatMidTderivRatio K4 c L α u : ℂ))
      = (Complex.exp (Complex.I * ((-(û * u + u ^ 3 / 12) - π / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ))) *
          (((T'0 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (T'0 : ℂ)) *
          ((ρ : ℂ) + (u : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) *
          (Complex.exp (((-(ρ * u ^ 2 / 4) : ℝ) : ℂ)) * Complex.exp (((ρ * u ^ 2 / 4 : ℝ) : ℂ))) *
          hhatMidRreg K4 c L α u *
          ((hhatMidTderivRatio K4 c L α u : ℂ) * hhatSmoothAmp K4 c L1 α (fctInnerT c V u)) := by
        rw [hgauss, mul_one]; ring
    _ = Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) *
          ((Real.sqrt T'0 : ℝ) : ℂ) *
          ((ρ : ℂ) + (u : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) *
          (Complex.exp (((-(ρ * u ^ 2 / 4) : ℝ) : ℂ)) * Complex.exp (((ρ * u ^ 2 / 4 : ℝ) : ℂ))) *
          (((hhatMidRsm K4 c L α u : ℝ) : ℂ) + hhatMidRcusp K4 c L α u) *
          ((hhatMidTderivRatio K4 c L α u : ℂ) * hhatSmoothAmp K4 c L1 α (fctInnerT c V u)) := by
        rw [hexp_pi4, hT0_c, hR_split]
    _ = _ := by
        simp only [Complex.ofReal_mul, Complex.ofReal_exp]; ring

/-- Value of `hhatMidSmAmp` at `u = 0`: `ℳ_ĥ^{sm}(0; L) = 1`. -/
lemma hhatMidSmAmp_zero {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {c L : ℝ}, c₀ ≤ c →
      0 < concreteInnerVK .ce K4 (-1) c L (fctWarpAlphaK .ce h (-1) c) 0 →
      hhatMidSmAmp K4 c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) L 0 = 1 := by
  obtain ⟨_, _, _, _, c1, _, _, _, _, hreg⟩ := fctHhatAmpReg_ce hK4 h
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨B, c2, hB⟩ := fctDcomp_vdataK_zero .ce hK4 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  refine ⟨max 15000 (max c1 c2), le_max_left _ _, fun {c L} hc hV0 => ?_⟩
  have hc1 : c1 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc2 : c2 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  obtain ⟨-, hA0, -, -, -⟩ := hreg c hc1
  obtain ⟨v, -, -, hveven, -, hDv, -⟩ := hB (-1) c hε hc2
  have hv_eq : v = vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) (c ^ (-(1 / 4 : ℝ))) := by
    funext t
    have h1 := hDv ((t : ℂ) * Complex.I)
    simp only [fctDcompK, fctDcompAtK, stripCompGExt_left] at h1
    have hre := congrArg (fun z => Real.log ‖z‖) h1
    simp only [Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero,
      Real.log_exp] at hre
    exact hre.symm
  have hth0 : fctThetaD (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) (c ^ (-(1 / 4 : ℝ)))) 0 = 0 := by
    rw [← hv_eq]
    have hodd := fctThetaD_odd hveven 0
    simp at hodd; linarith
  have hSm0 : hhatSmoothAmp K4 c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) 0 = 1 := by
    rw [hhatSmoothAmp_eq_exp_mul_hhatAmp, hth0]
    simpa [hhatAmpCE] using hA0
  unfold hhatMidSmAmp hhatMidRsm hhatMidTderivRatio fctInnerT fctInnerY
  simp only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, Real.exp_zero,
    div_self hV0.ne', Real.one_rpow, one_mul, Complex.ofReal_one, hSm0]

/-- Pointwise bound on `|(ρ + i u)^{-1/2} R_cusp(u)|` on `Ioo 0 (fctUc c)`:
`‖(ρ + i u)^{-1/2} R_cusp(u)‖ ≤ 4 * ρ * pbKVK .ce * c^{-2/3} * u^{1/2}` (paper line 1869). -/
lemma hhatMidRcusp_pointwise {K4 c L α u : ℝ} (hc1 : 1 ≤ c)
    (hKV : pbKVK .ce * c ^ (-(1 / 2 : ℝ)) ≤ 0.001)
    (hVjets : FctVJets (pbKVK .ce) c (concreteInnerVK .ce K4 (-1) c L α))
    (hu : u ∈ Ioo (0 : ℝ) (fctUc c)) :
    let ρ := hhatMidRho K4 c L α
    ‖((ρ : ℂ) + (u : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * hhatMidRcusp K4 c L α u‖ ≤
      4 * ρ * pbKVK .ce * c ^ (-(2 / 3 : ℝ)) * u ^ (1 / 2 : ℝ) := by
  intro ρ
  have hc0 : 0 < c := by linarith only [hc1]
  set V := concreteInnerVK .ce K4 (-1) c L α
  set Y := fctInnerY c u
  have hY35 : Y ∈ Icc (0 : ℝ) 3.5 := fctInnerY_mem_35 hc1 (Ioo_subset_Icc_self hu)
  have hY36 : Y ∈ Icc (0 : ℝ) 3.6 := ⟨hY35.1, by linarith only [hY35.2]⟩
  have h036 : (0 : ℝ) ∈ Icc (0 : ℝ) 3.6 := ⟨le_rfl, by norm_num⟩
  have hV_bd : ∀ y ∈ Icc (0 : ℝ) 3.6, 1.05 ≤ V y ∧ V y ≤ 1.08 := fun y hy => by
    have h0 := (hVjets.2 0 (by norm_num) y hy).trans hKV
    rw [iteratedDerivWithin_zero] at h0
    have hab := abs_le.mp h0
    have h106 : (1.06 : ℝ) ≤ (12 / π ^ 2) ^ (1 / 3 : ℝ) := warpTauStar_ge
    have h107 : (12 / π ^ 2) ^ (1 / 3 : ℝ) < 1.07 := by
      have h3 : ((12 / π ^ 2) ^ (1 / 3 : ℝ)) ^ 3 = 12 / π ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hpi : (9.85 : ℝ) < π ^ 2 := by have := Real.pi_gt_d2; nlinarith
      have h12 : (12 : ℝ) / π ^ 2 < 1.07 ^ 3 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      by_contra hle; push Not at hle
      have : (1.07 : ℝ) ^ 3 ≤ ((12 / π ^ 2) ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hle 3
      linarith [h3, h12]
    exact ⟨by linarith only [hab.1, h106], by linarith only [hab.2, h107]⟩
  have hV0_lo : 1.05 ≤ V 0 := (hV_bd 0 h036).1
  have hV0_pos : 0 < V 0 := by linarith only [hV0_lo]
  have hVY_lo : 1.05 ≤ V Y := (hV_bd Y hY36).1
  have hVY_pos : 0 < V Y := by linarith only [hVY_lo]
  have hρ : 0 < ρ := by dsimp only [ρ]; unfold hhatMidRho; positivity
  set r := V Y / V 0
  have hr_lo : (1 / 2 : ℝ) ≤ r := by
    dsimp only [r]; rw [div_le_div_iff₀ (by norm_num) hV0_pos]; linarith only [(hV_bd 0 h036).2, hVY_lo]
  have hr_pos : 0 < r := by linarith only [hr_lo]
  -- MVT on `[0, Y]` using `FctVJets` (`j = 1`)
  have hdu : UniqueDiffOn ℝ (Icc (0 : ℝ) 3.6) := uniqueDiffOn_Icc (by norm_num)
  have hV_diff : ∀ y ∈ Icc (0 : ℝ) Y, HasDerivWithinAt V (derivWithin V (Icc (0 : ℝ) 3.6) y) (Icc (0 : ℝ) Y) y := by
    intro y hy
    have hy36 : y ∈ Icc (0 : ℝ) 3.6 := ⟨hy.1, hy.2.trans hY36.2⟩
    have hd := (hVjets.1.differentiableOn (by norm_num) y hy36).hasDerivWithinAt
    exact hd.mono fun z hz => ⟨hz.1, hz.2.trans hY36.2⟩
  have hV'_le : ∀ y ∈ Icc (0 : ℝ) Y, ‖derivWithin V (Icc (0 : ℝ) 3.6) y‖ ≤ pbKVK .ce * c ^ (-(1 / 2 : ℝ)) := by
    intro y hy
    have hy36 : y ∈ Icc (0 : ℝ) 3.6 := ⟨hy.1, hy.2.trans hY36.2⟩
    have h1 : iteratedDerivWithin 1 V (Icc (0 : ℝ) 3.6) y =
        iteratedDerivWithin 1 (fun z => V z - (12 / π ^ 2) ^ (1 / 3 : ℝ)) (Icc (0 : ℝ) 3.6) y := by
      have e : V = fun z => (12 / π ^ 2) ^ (1 / 3 : ℝ) + (V z - (12 / π ^ 2) ^ (1 / 3 : ℝ)) := by ext z; ring
      conv_lhs => rw [e]
      rw [iteratedDerivWithin_const_add (by norm_num : 0 < 1)]
    rw [Real.norm_eq_abs, ← iteratedDerivWithin_one, h1]
    exact hVjets.2 1 (by norm_num) y hy36
  have hV_mv : |V Y - V 0| ≤ pbKVK .ce * c ^ (-(1 / 2 : ℝ)) * Y := by
    have hmv := (convex_Icc (0 : ℝ) Y).norm_image_sub_le_of_norm_hasDerivWithin_le hV_diff hV'_le
      (left_mem_Icc.mpr hY35.1) (right_mem_Icc.mpr hY35.1)
    simpa [Real.norm_eq_abs, abs_of_nonneg hY35.1] using hmv
  have hr_sub : |r - 1| ≤ pbKVK .ce * c ^ (-(2 / 3 : ℝ)) * u ^ 2 := by
    have hr1 : |r - 1| = |V Y - V 0| / V 0 := by
      dsimp only [r]; rw [show V Y / V 0 - 1 = (V Y - V 0) / V 0 by field_simp [hV0_pos.ne'],
        abs_div, abs_of_pos hV0_pos]
    have hc_pow : c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ)) = c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have h243 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) / 1.05 ≤ 1 := by
      have := fctB2_two_rpow_neg43_le
      rw [div_le_one (by norm_num)]; linarith only [this]
    rw [hr1]
    have hpb : 0 ≤ pbKVK .ce := pbKV_nonnegK .ce
    have hnum_nn : 0 ≤ pbKVK .ce * c ^ (-(1 / 2 : ℝ)) * Y :=
      mul_nonneg (mul_nonneg hpb (Real.rpow_nonneg hc0.le _)) hY35.1
    calc |V Y - V 0| / V 0 ≤ (pbKVK .ce * c ^ (-(1 / 2 : ℝ)) * Y) / 1.05 :=
          div_le_div₀ hnum_nn hV_mv (by norm_num) hV0_lo
      _ = ((2 : ℝ) ^ (-(4 / 3 : ℝ)) / 1.05) * (pbKVK .ce * c ^ (-(2 / 3 : ℝ)) * u ^ 2) := by
          dsimp only [Y]; unfold fctInnerY; rw [← hc_pow]; ring
      _ ≤ 1 * (pbKVK .ce * c ^ (-(2 / 3 : ℝ)) * u ^ 2) :=
          mul_le_mul_of_nonneg_right h243 (mul_nonneg (mul_nonneg hpb (by positivity)) (sq_nonneg _))
      _ = pbKVK .ce * c ^ (-(2 / 3 : ℝ)) * u ^ 2 := one_mul _
  -- Apply `hhatMidRcusp_id`
  rw [hhatMidRcusp_id hc0 hV0_pos hVY_pos hu.1.le, norm_mul, norm_div, norm_mul, norm_mul, norm_mul]
  set w1 : ℂ := (ρ : ℂ) + (u : ℂ) * Complex.I
  set w2 : ℂ := (ρ : ℂ) + ((u * r : ℝ) : ℂ) * Complex.I
  have hw1_ne : w1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [w1] at this; exact hρ.ne' this
  have hw1_pos : 0 < ‖w1‖ := norm_pos_iff.mpr hw1_ne
  have hcpow_norm : ‖w1 ^ (-(1 / 2 : ℂ))‖ = ‖w1‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_of_ne_zero hw1_ne]; simp
  have hw2_lb : (1 / 2 : ℝ) * ‖w1‖ ≤ ‖w2‖ := by
    have hw1_sq : ‖w1‖ ^ 2 = ρ ^ 2 + u ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [w1]; ring
    have hw2_sq : ‖w2‖ ^ 2 = ρ ^ 2 + (u * r) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [w2]; ring
    have hsq : ((1 / 2 : ℝ) * ‖w1‖) ^ 2 ≤ ‖w2‖ ^ 2 := by
      rw [mul_pow, hw1_sq, hw2_sq]
      have hr2 : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith only [hr_lo]
      have hterm : (1 / 4 : ℝ) * u ^ 2 ≤ (u * r) ^ 2 := by
        calc (1 / 4 : ℝ) * u ^ 2 = u ^ 2 * (1 / 4) := by ring
          _ ≤ u ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left hr2 (sq_nonneg u)
          _ = (u * r) ^ 2 := by ring
      nlinarith only [sq_nonneg ρ, hterm]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hRsm_pos : 0 < hhatMidRsm K4 c L α u := Real.rpow_pos_of_pos hr_pos _
  have hsum_lb : hhatMidRsm K4 c L α u ≤ ‖hhatMidRreg K4 c L α u + ((hhatMidRsm K4 c L α u : ℝ) : ℂ)‖ := by
    have hre_le : (hhatMidRreg K4 c L α u + ((hhatMidRsm K4 c L α u : ℝ) : ℂ)).re ≤
        ‖hhatMidRreg K4 c L α u + ((hhatMidRsm K4 c L α u : ℝ) : ℂ)‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hre_ge : hhatMidRsm K4 c L α u ≤ (hhatMidRreg K4 c L α u + ((hhatMidRsm K4 c L α u : ℝ) : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith [hhatMidRreg_re_nonneg hc0 hV0_pos hVY_pos hu.1.le]
    exact hre_ge.trans hre_le
  have hr_Rsm_lb : (1 / 2 : ℝ) ≤ r * hhatMidRsm K4 c L α u := by
    have hprod : r * hhatMidRsm K4 c L α u = r ^ (1 / 2 : ℝ) := by
      unfold hhatMidRsm
      calc r * r ^ (-(1 / 2 : ℝ)) = r ^ (1 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = r ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hr_pos _ _).symm
        _ = r ^ (1 / 2 : ℝ) := by norm_num
    rw [hprod, ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith only [hr_lo])
  have hden_lb : (1 / 4 : ℝ) * ‖w1‖ ≤ ‖w2‖ * ‖(r : ℂ)‖ * ‖hhatMidRreg K4 c L α u + ((hhatMidRsm K4 c L α u : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    calc (1 / 4 : ℝ) * ‖w1‖ = ((1 / 2 : ℝ) * ‖w1‖) * (1 / 2) := by ring
      _ ≤ ‖w2‖ * (r * hhatMidRsm K4 c L α u) := mul_le_mul hw2_lb hr_Rsm_lb (by norm_num) (norm_nonneg _)
      _ = ‖w2‖ * r * hhatMidRsm K4 c L α u := by ring
      _ ≤ ‖w2‖ * r * ‖hhatMidRreg K4 c L α u + ((hhatMidRsm K4 c L α u : ℝ) : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hsum_lb (mul_nonneg (norm_nonneg _) hr_pos.le)
  have hu_le_w1 : u ≤ ‖w1‖ := by
    calc u = |w1.im| := by simp [w1, abs_of_pos hu.1]
      _ ≤ ‖w1‖ := Complex.abs_im_le_norm w1
  have hw1_neg32 : ‖w1‖ ^ (-(1 / 2 : ℝ)) * ‖w1‖⁻¹ ≤ u ^ (-(3 / 2 : ℝ)) := by
    have he : ‖w1‖ ^ (-(1 / 2 : ℝ)) * ‖w1‖⁻¹ = ‖w1‖ ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hw1_pos]; norm_num
    rw [he]
    exact Real.rpow_le_rpow_of_nonpos hu.1 hu_le_w1 (by norm_num)
  have hu2_pow : u ^ 2 * u ^ (-(3 / 2 : ℝ)) = u ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hu.1]; norm_num
  rw [hcpow_norm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ]
  have hnum_le : ρ * |r - 1| ≤ ρ * (pbKVK .ce * c ^ (-(2 / 3 : ℝ)) * u ^ 2) :=
    mul_le_mul_of_nonneg_left hr_sub hρ.le
  have hpb : 0 ≤ pbKVK .ce := pbKV_nonnegK .ce
  have hdiv_le : ρ * |r - 1| / (‖w2‖ * ‖(r : ℂ)‖ * ‖hhatMidRreg K4 c L α u + ((hhatMidRsm K4 c L α u : ℝ) : ℂ)‖) ≤
      ρ * (pbKVK .ce * c ^ (-(2 / 3 : ℝ)) * u ^ 2) / ((1 / 4 : ℝ) * ‖w1‖) :=
    div_le_div₀ (by positivity) hnum_le (by positivity) hden_lb
  calc ‖w1‖ ^ (-(1 / 2 : ℝ)) * (ρ * |r - 1| /
          (‖w2‖ * ‖(r : ℂ)‖ * ‖hhatMidRreg K4 c L α u + ((hhatMidRsm K4 c L α u : ℝ) : ℂ)‖))
      ≤ ‖w1‖ ^ (-(1 / 2 : ℝ)) * (ρ * (pbKVK .ce * c ^ (-(2 / 3 : ℝ)) * u ^ 2) / ((1 / 4 : ℝ) * ‖w1‖)) :=
        mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_nonneg hw1_pos.le _)
    _ = 4 * ρ * pbKVK .ce * c ^ (-(2 / 3 : ℝ)) * (u ^ 2 * (‖w1‖ ^ (-(1 / 2 : ℝ)) * ‖w1‖⁻¹)) := by
        field_simp [hw1_pos.ne']
    _ ≤ 4 * ρ * pbKVK .ce * c ^ (-(2 / 3 : ℝ)) * (u ^ 2 * u ^ (-(3 / 2 : ℝ))) := by
        have hnn : 0 ≤ 4 * ρ * pbKVK .ce * c ^ (-(2 / 3 : ℝ)) := by
          have := pbKV_nonnegK .ce; positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw1_neg32 (sq_nonneg _)) hnn
    _ = 4 * ρ * pbKVK .ce * c ^ (-(2 / 3 : ℝ)) * u ^ (1 / 2 : ℝ) := by rw [hu2_pow]

/-- Continuity of `hhatMidSmAmp` on `Icc 0 (fctUc c)` (gives integrability of every inner piece). -/
lemma hhatMidSmAmp_continuousOn {K4 c L1 α L : ℝ} (hvalid : concreteBoxValidK .ce K4 (-1) c)
    (hp_dom : (L, α) ∈ concretePhaseDom (pbellMinK .ce) (-1) c)
    (hVjets : FctVJets (pbKVK .ce) c (concreteInnerVK .ce K4 (-1) c L α))
    (hV0_lo : 1.05 ≤ concreteInnerVK .ce K4 (-1) c L α 0)
    (hKV : pbKVK .ce * c ^ (-(1 / 2 : ℝ)) ≤ 0.001)
    (hc1 : 1 ≤ c)
    (hSm_cont : Continuous (hhatSmoothAmp K4 c L1 α)) :
    ContinuousOn (hhatMidSmAmp K4 c L1 α L) (Icc 0 (fctUc c)) := by
  have hc0 : 0 < c := by linarith only [hc1]
  set S := concreteBoxSK .ce K4 (-1) c
  set V := concreteInnerVK .ce K4 (-1) c L α
  set q := (concreteEll1 (-1) c L, (1 : ℝ), α)
  obtain ⟨_, _, _, hSΩ, _, _, _, _, _, _⟩ := concreteBox_specK .ce hvalid
  have hqΩ : q ∈ S.Ω := by rw [hSΩ]; exact concreteEll1_mem_OmT hc0 (pbellMin_posK .ce).le hp_dom
  have hO : IsOpen (S.Ω ×ˢ Yint) := S.hΩ.prod isOpen_Ioo
  have hSV_cd : ContDiffOn ℝ 16 S.V (S.Ω ×ˢ Yint) := (S.V_jc (by norm_num : (4 : ℝ) ≤ 4)).1
  have hY_cont : Continuous (fctInnerY c) := by unfold fctInnerY; fun_prop
  have hY_maps36 : MapsTo (fctInnerY c) (Icc 0 (fctUc c)) (Icc 0 3.6) := fun u hu => by
    have h35 := fctInnerY_mem_35 hc1 hu
    exact ⟨h35.1, by linarith only [h35.2]⟩
  have hY_mapsO : MapsTo (fun u => (q, fctInnerY c u)) (Icc 0 (fctUc c)) (S.Ω ×ˢ Yint) := fun u hu => by
    have h35 := fctInnerY_mem_35 hc1 hu
    exact ⟨hqΩ, by linarith only [h35.1], by linarith only [h35.2]⟩
  have hV_comp : ContinuousOn (fun u => V (fctInnerY c u)) (Icc 0 (fctUc c)) :=
    hVjets.1.continuousOn.comp hY_cont.continuousOn hY_maps36
  have hT_cont : ContinuousOn (fctInnerT c V) (Icc 0 (fctUc c)) :=
    ((continuous_const.mul continuous_id).continuousOn).mul hV_comp
  have hfderiv_cont : ContinuousOn (fun u => fderiv ℝ S.V (q, fctInnerY c u) (0, 1)) (Icc 0 (fctUc c)) := by
    have hfd : ContinuousOn (fderiv ℝ S.V) (S.Ω ×ˢ Yint) :=
      (hSV_cd.continuousOn_fderiv_of_isOpen hO (by norm_num))
    have hcomp : ContinuousOn (fun u => fderiv ℝ S.V (q, fctInnerY c u)) (Icc 0 (fctUc c)) :=
      hfd.comp (continuousOn_const.prodMk hY_cont.continuousOn) hY_mapsO
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ × ℝ × ℝ), (1 : ℝ))).continuous.comp_continuousOn hcomp
  have hV0_pos : 0 < V 0 := by linarith only [hV0_lo]
  have hVY_pos : ∀ u ∈ Icc 0 (fctUc c), 0 < V (fctInnerY c u) := fun u hu => by
    have h0 := (hVjets.2 0 (by norm_num) (fctInnerY c u) (hY_maps36 hu)).trans hKV
    rw [iteratedDerivWithin_zero] at h0
    have h106 : (1.06 : ℝ) ≤ (12 / π ^ 2) ^ (1 / 3 : ℝ) := warpTauStar_ge
    linarith only [(abs_le.mp h0).1, h106]
  have hRsm_cont : ContinuousOn (hhatMidRsm K4 c L α) (Icc 0 (fctUc c)) := by
    unfold hhatMidRsm
    exact (hV_comp.div_const (V 0)).rpow_const fun u hu => Or.inl (div_pos (hVY_pos u hu) hV0_pos).ne'
  have hTr_cont : ContinuousOn (hhatMidTderivRatio K4 c L α) (Icc 0 (fctUc c)) := by
    unfold hhatMidTderivRatio
    exact (hV_comp.add ((continuousOn_const.mul hY_cont.continuousOn).mul hfderiv_cont)).div_const (V 0)
  have hexp_cont : ContinuousOn (fun u => Real.exp (hhatMidRho K4 c L α * u ^ 2 / 4)) (Icc 0 (fctUc c)) :=
    (by fun_prop : Continuous fun u => Real.exp (hhatMidRho K4 c L α * u ^ 2 / 4)).continuousOn
  unfold hhatMidSmAmp
  exact (Complex.continuous_ofReal.comp_continuousOn ((hexp_cont.mul hRsm_cont).mul hTr_cont)).mul
    (hSm_cont.comp_continuousOn hT_cont)

/-- **Bound on the `R_cusp` contribution** in `(hhatWarpC h c L).re`:
`‖hhatMidPrefac * hhatMidCuspInt‖ ≤ C_cusp * c ^ (-(15 / 8 : ℝ))` (paper line 1869). -/
lemma hhatMidCusp_norm_le {K4 c L1 α L C0 : ℝ}
    (hvalid : concreteBoxValidK .ce K4 (-1) c)
    (hp_dom : (L, α) ∈ concretePhaseDom (pbellMinK .ce) (-1) c)
    (hc1 : 1 ≤ c)
    (hKV : pbKVK .ce * c ^ (-(1 / 2 : ℝ)) ≤ 0.001)
    (hVjets : FctVJets (pbKVK .ce) c (concreteInnerVK .ce K4 (-1) c L α))
    (hVeq : ∀ Y ∈ Icc (0 : ℝ) 3.5, concreteInnerVK .ce K4 (-1) c L α Y =
      (concreteBoxSK .ce K4 (-1) c).V ((concreteEll1 (-1) c L, (1 : ℝ), α), Y))
    (hV0_lo : 1.05 ≤ concreteInnerVK .ce K4 (-1) c L α 0)
    (hV0_hi : concreteInnerVK .ce K4 (-1) c L α 0 ≤ 1.08)
    (hC0 : 0 ≤ C0)
    (hSm_bd : ∀ τ : ℝ, ‖hhatSmoothAmp K4 c L1 α τ‖ ≤ C0) :
    let C_cusp := (π / 4 * |uctCAi|) * 2 * (16 * C0 * pbKVK .ce) * (2 / 3 * (2.96 : ℝ) ^ (3 / 2 : ℝ))
    |hhatMidPrefac K4 c L α * (hhatMidCuspInt K4 c L1 α L).re| ≤ C_cusp * c ^ (-(15 / 8 : ℝ)) := by
  intro C_cusp
  have hc0 : 0 < c := by linarith only [hc1]
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  set S := concreteBoxSK .ce K4 (-1) c
  set V := concreteInnerVK .ce K4 (-1) c L α
  set q := (concreteEll1 (-1) c L, (1 : ℝ), α)
  set ρ := hhatMidRho K4 c L α
  have hV0_pos : 0 < V 0 := by linarith only [hV0_lo]
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; unfold hhatMidRho; positivity
  obtain ⟨_, _, _, hSΩ, _, _, _, _, _, _⟩ := concreteBox_specK .ce hvalid
  have hqΩ : q ∈ S.Ω := by rw [hSΩ]; exact concreteEll1_mem_OmT hc0 (pbellMin_posK .ce).le hp_dom
  have hO : IsOpen (S.Ω ×ˢ Yint) := S.hΩ.prod isOpen_Ioo
  have hSV_cd : ContDiffOn ℝ 16 S.V (S.Ω ×ˢ Yint) := (S.V_jc (by norm_num : (4 : ℝ) ≤ 4)).1
  -- Bound `|T'ratio| ≤ 2` on `Ioo 0 (fctUc c)`
  have hTr_le : ∀ u ∈ Ioo (0 : ℝ) (fctUc c), |hhatMidTderivRatio K4 c L α u| ≤ 2 := fun u hu => by
    have hY35 := fctInnerY_mem_35 hc1 (Ioo_subset_Icc_self hu)
    have hY_pos : 0 < fctInnerY c u := by unfold fctInnerY; have := hu.1; positivity
    have hY_lt : fctInnerY c u < 3.5 := by
      have h43 := fctB2_two_rpow_neg43_le
      have hc_pow : c ^ (-(1 / 6 : ℝ)) * (c ^ ((1 : ℝ) / 12)) ^ 2 = 1 := by
        rw [← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; norm_num
      have hu2 : u ^ 2 < (2.96 * c ^ ((1 : ℝ) / 12)) ^ 2 := pow_lt_pow_left₀ hu.2 hu.1.le (by norm_num)
      unfold fctInnerY
      calc (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * u ^ 2
          ≤ 0.3969 * c ^ (-(1 / 6 : ℝ)) * u ^ 2 := by gcongr
        _ < 0.3969 * c ^ (-(1 / 6 : ℝ)) * (2.96 * c ^ ((1 : ℝ) / 12)) ^ 2 := by gcongr
        _ = (0.3969 * 2.96 ^ 2) * (c ^ (-(1 / 6 : ℝ)) * (c ^ ((1 : ℝ) / 12)) ^ 2) := by ring
        _ = 0.3969 * 2.96 ^ 2 := by rw [hc_pow, mul_one]
        _ ≤ 3.5 := by norm_num
    have hY36 : fctInnerY c u ∈ Icc (0 : ℝ) 3.6 := ⟨hY35.1, by linarith only [hY35.2]⟩
    have hY_int : fctInnerY c u ∈ Yint := ⟨by linarith only [hY_pos], by linarith only [hY_lt]⟩
    have hS_at : DifferentiableAt ℝ S.V (q, fctInnerY c u) :=
      (hSV_cd.contDiffAt (hO.mem_nhds ⟨hqΩ, hY_int⟩)).differentiableAt (by norm_num)
    have hd_S : HasDerivAt (fun y => S.V (q, y)) (fderiv ℝ S.V (q, fctInnerY c u) (0, 1)) (fctInnerY c u) :=
      hS_at.hasFDerivAt.comp_hasDerivAt (fctInnerY c u) ((hasDerivAt_const _ q).prodMk (hasDerivAt_id _))
    have hev : (fun y => S.V (q, y)) =ᶠ[𝓝 (fctInnerY c u)] V := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hY_pos, hY_lt⟩] with y hy
      exact (hVeq y (Ioo_subset_Icc_self hy)).symm
    have hdV : HasDerivAt V (fderiv ℝ S.V (q, fctInnerY c u) (0, 1)) (fctInnerY c u) :=
      hd_S.congr_of_eventuallyEq hev.symm
    have hVcd_pt : ContDiffAt ℝ 1 V (fctInnerY c u) :=
      ((hVjets.1.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds ⟨hY_pos, by linarith only [hY_lt]⟩)).of_le (by norm_num)
    have hdu : UniqueDiffOn ℝ (Icc (0 : ℝ) 3.6) := uniqueDiffOn_Icc (by norm_num)
    have hV'_bd : |fderiv ℝ S.V (q, fctInnerY c u) (0, 1)| ≤ 0.001 := by
      have e : V = fun z => (12 / π ^ 2) ^ (1 / 3 : ℝ) + (V z - (12 / π ^ 2) ^ (1 / 3 : ℝ)) := by ext z; ring
      have h1 : iteratedDerivWithin 1 V (Icc (0 : ℝ) 3.6) (fctInnerY c u) =
          iteratedDerivWithin 1 (fun z => V z - (12 / π ^ 2) ^ (1 / 3 : ℝ)) (Icc (0 : ℝ) 3.6) (fctInnerY c u) := by
        conv_lhs => rw [e]
        rw [iteratedDerivWithin_const_add (by norm_num : 0 < 1)]
      rw [← hdV.deriv, ← iteratedDeriv_one, ← iteratedDerivWithin_eq_iteratedDeriv hdu hVcd_pt hY36, h1]
      exact (hVjets.2 1 (by norm_num) (fctInnerY c u) hY36).trans hKV
    have hVY_bd : |V (fctInnerY c u)| ≤ 1.08 := by
      have h0 := (hVjets.2 0 (by norm_num) (fctInnerY c u) hY36).trans hKV
      rw [iteratedDerivWithin_zero] at h0
      have h107 : (12 / π ^ 2) ^ (1 / 3 : ℝ) < 1.07 := by
        have h3 : ((12 / π ^ 2) ^ (1 / 3 : ℝ)) ^ 3 = 12 / π ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hpi : (9.85 : ℝ) < π ^ 2 := by have := Real.pi_gt_d2; nlinarith
        have h12 : (12 : ℝ) / π ^ 2 < 1.07 ^ 3 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
        by_contra hle; push Not at hle
        have : (1.07 : ℝ) ^ 3 ≤ ((12 / π ^ 2) ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hle 3
        linarith [h3, h12]
      have h106 : (1.06 : ℝ) ≤ (12 / π ^ 2) ^ (1 / 3 : ℝ) := warpTauStar_ge
      have hab := abs_le.mp h0
      rw [abs_le]; constructor <;> linarith only [hab.1, hab.2, h106, h107]
    unfold hhatMidTderivRatio
    rw [abs_div, abs_of_pos hV0_pos, div_le_iff₀ hV0_pos]
    calc |V (fctInnerY c u) + 2 * fctInnerY c u * fderiv ℝ S.V (q, fctInnerY c u) (0, 1)|
        ≤ |V (fctInnerY c u)| + |2 * fctInnerY c u * fderiv ℝ S.V (q, fctInnerY c u) (0, 1)| := abs_add_le _ _
      _ ≤ 1.08 + 2 * 3.5 * 0.001 := by
          gcongr
          rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hY_pos]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hY_lt.le (by norm_num)) hV'_bd (abs_nonneg _) (by norm_num)
      _ ≤ 2 * 1.05 := by norm_num
      _ ≤ 2 * V 0 := by linarith only [hV0_lo]
  -- Pointwise integrand bound on `Ioo 0 (fctUc c)`
  set M_pt : ℝ := 8 * C0 * ρ * pbKVK .ce * c ^ (-(2 / 3 : ℝ))
  have hM_nn : 0 ≤ M_pt := by have := pbKV_nonnegK .ce; positivity
  have hpt : ∀ u ∈ Ioo (0 : ℝ) (fctUc c),
      ‖((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
        Complex.exp (-(Complex.I * ((winUhatK .ce K4 (-1) c α L * u + u ^ 3 / 12 : ℝ) : ℂ))) *
        hhatMidRcusp K4 c L α u *
        (((Real.exp (ρ * u ^ 2 / 4) * hhatMidTderivRatio K4 c L α u : ℝ) : ℂ) *
          hhatSmoothAmp K4 c L1 α (fctInnerT c V u))‖ ≤
        M_pt * u ^ (1 / 2 : ℝ) := fun u hu => by
    have hgauss : Complex.exp (((-(ρ * u ^ 2 / 4) : ℝ) : ℂ)) * Complex.exp (((ρ * u ^ 2 / 4 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; push_cast; simp
    have hrearr :
        ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
          Complex.exp (-(Complex.I * ((winUhatK .ce K4 (-1) c α L * u + u ^ 3 / 12 : ℝ) : ℂ))) *
          hhatMidRcusp K4 c L α u *
          (((Real.exp (ρ * u ^ 2 / 4) * hhatMidTderivRatio K4 c L α u : ℝ) : ℂ) *
            hhatSmoothAmp K4 c L1 α (fctInnerT c V u)) =
        ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * ((winUhatK .ce K4 (-1) c α L * u + u ^ 3 / 12 : ℝ) : ℂ))) *
          (((ρ : ℂ) + (u : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * hhatMidRcusp K4 c L α u) *
          ((hhatMidTderivRatio K4 c L α u : ℝ) : ℂ) *
          hhatSmoothAmp K4 c L1 α (fctInnerT c V u) := by
      unfold hhatKer
      simp only [Complex.ofReal_mul, Complex.ofReal_exp]
      linear_combination (((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((winUhatK .ce K4 (-1) c α L * u + u ^ 3 / 12 : ℝ) : ℂ))) *
        (((ρ : ℂ) + (u : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * hhatMidRcusp K4 c L α u) *
        ((hhatMidTderivRatio K4 c L α u : ℝ) : ℂ) *
        hhatSmoothAmp K4 c L1 α (fctInnerT c V u)) * hgauss
    rw [hrearr, norm_mul, norm_mul, norm_mul, norm_mul]
    have hchi1 : ‖((fctInnerChi outerChiIn c V u : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      unfold fctInnerChi
      have hm := outerChiIn_cutoff.mem (fctInnerT c V u / fctTau1 c)
      exact abs_le.mpr ⟨by linarith only [hm.1], hm.2⟩
    have hexp1 : ‖Complex.exp (-(Complex.I * ((winUhatK .ce K4 (-1) c α L * u + u ^ 3 / 12 : ℝ) : ℂ)))‖ = 1 := by
      have he : -(Complex.I * ((winUhatK .ce K4 (-1) c α L * u + u ^ 3 / 12 : ℝ) : ℂ)) =
          ((-(winUhatK .ce K4 (-1) c α L * u + u ^ 3 / 12) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [he]; exact Complex.norm_exp_ofReal_mul_I _
    have hrc := hhatMidRcusp_pointwise hc1 hKV hVjets hu
    have htr : ‖((hhatMidTderivRatio K4 c L α u : ℝ) : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hTr_le u hu
    have hsm := hSm_bd (fctInnerT c V u)
    have hpb : 0 ≤ pbKVK .ce := pbKV_nonnegK .ce
    have hu12 : 0 ≤ u ^ (1 / 2 : ℝ) := Real.rpow_nonneg hu.1.le _
    rw [hexp1, mul_one]
    calc ‖((fctInnerChi outerChiIn c V u : ℝ) : ℂ)‖ *
          ‖((ρ : ℂ) + (u : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * hhatMidRcusp K4 c L α u‖ *
          ‖((hhatMidTderivRatio K4 c L α u : ℝ) : ℂ)‖ *
          ‖hhatSmoothAmp K4 c L1 α (fctInnerT c V u)‖
        ≤ 1 * (4 * ρ * pbKVK .ce * c ^ (-(2 / 3 : ℝ)) * u ^ (1 / 2 : ℝ)) * 2 * C0 := by
          gcongr
      _ = M_pt * u ^ (1 / 2 : ℝ) := by dsimp only [M_pt]; ring
  have hint_dom : IntegrableOn (fun u : ℝ => M_pt * u ^ (1 / 2 : ℝ)) (Ioo 0 (fctUc c)) := by
    have hc_on : ContinuousOn (fun u : ℝ => M_pt * u ^ (1 / 2 : ℝ)) (Icc 0 (fctUc c)) :=
      continuousOn_const.mul (Continuous.continuousOn (by fun_prop))
    exact hc_on.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnorm_int : ‖hhatMidCuspInt K4 c L1 α L‖ ≤ ∫ u in Ioo (0 : ℝ) (fctUc c), M_pt * u ^ (1 / 2 : ℝ) := by
    unfold hhatMidCuspInt
    exact MeasureTheory.norm_integral_le_of_norm_le hint_dom
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
  have hint_val : ∫ u in Ioo (0 : ℝ) (fctUc c), M_pt * u ^ (1 / 2 : ℝ) =
      M_pt * (2 / 3 * (fctUc c) ^ (3 / 2 : ℝ)) := by
    rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hUc0.le,
      integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < 1 / 2)),
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
    ring
  have hUc32 : (fctUc c) ^ (3 / 2 : ℝ) = (2.96 : ℝ) ^ (3 / 2 : ℝ) * c ^ (1 / 8 : ℝ) := by
    unfold fctUc
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le]
    norm_num
  have hpre_nn : 0 ≤ hhatMidPrefac K4 c L α := by
    unfold hhatMidPrefac; positivity
  have hpre_le : hhatMidPrefac K4 c L α ≤ (π / 4 * |uctCAi|) * 2 * c ^ (-(2 / 3 : ℝ)) := by
    unfold hhatMidPrefac
    have h2 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hsq : Real.sqrt (V 0) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hV0_hi]⟩
    have hprod : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt (V 0) ≤ 2 := by
      calc (2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt (V 0) ≤ 1 * 2 :=
            mul_le_mul h2 hsq (Real.sqrt_nonneg _) zero_le_one
        _ = 2 := one_mul 2
    calc (π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * Real.sqrt (V 0)
        = (π / 4 * |uctCAi|) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt (V 0)) * c ^ (-(2 / 3 : ℝ)) := by ring
      _ ≤ (π / 4 * |uctCAi|) * 2 * c ^ (-(2 / 3 : ℝ)) := by gcongr
  have hρ_le : ρ ≤ 2 * c ^ (-(2 / 3 : ℝ)) := by
    dsimp only [ρ]; unfold hhatMidRho
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [div_le_iff₀ hV0_pos]
    calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) ≤ 2 * c ^ (-(2 / 3 : ℝ)) := by gcongr
      _ ≤ 2 * c ^ (-(2 / 3 : ℝ)) * 1.05 := by
          have : 0 ≤ 2 * c ^ (-(2 / 3 : ℝ)) := by positivity
          linarith
      _ ≤ 2 * c ^ (-(2 / 3 : ℝ)) * V 0 := by gcongr
  have hM_le : M_pt ≤ 16 * C0 * pbKVK .ce * c ^ (-(4 / 3 : ℝ)) := by
    have hc43 : c ^ (-(2 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) = c ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    dsimp only [M_pt]
    calc 8 * C0 * ρ * pbKVK .ce * c ^ (-(2 / 3 : ℝ))
        ≤ 8 * C0 * (2 * c ^ (-(2 / 3 : ℝ))) * pbKVK .ce * c ^ (-(2 / 3 : ℝ)) := by
          have := pbKV_nonnegK .ce; gcongr
      _ = 16 * C0 * pbKVK .ce * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) := by ring
      _ = 16 * C0 * pbKVK .ce * c ^ (-(4 / 3 : ℝ)) := by rw [hc43]
  have hc158 : c ^ (-(2 / 3 : ℝ)) * c ^ (-(4 / 3 : ℝ)) * c ^ (1 / 8 : ℝ) = c ^ (-(15 / 8 : ℝ)) := by
    rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
  have hre : |(hhatMidCuspInt K4 c L1 α L).re| ≤ ‖hhatMidCuspInt K4 c L1 α L‖ := Complex.abs_re_le_norm _
  rw [abs_mul, abs_of_nonneg hpre_nn]
  calc hhatMidPrefac K4 c L α * |(hhatMidCuspInt K4 c L1 α L).re|
      ≤ hhatMidPrefac K4 c L α * ‖hhatMidCuspInt K4 c L1 α L‖ := mul_le_mul_of_nonneg_left hre hpre_nn
    _ ≤ ((π / 4 * |uctCAi|) * 2 * c ^ (-(2 / 3 : ℝ))) * (M_pt * (2 / 3 * (fctUc c) ^ (3 / 2 : ℝ))) :=
        mul_le_mul hpre_le (hnorm_int.trans_eq hint_val) (norm_nonneg _) (by positivity)
    _ ≤ ((π / 4 * |uctCAi|) * 2 * c ^ (-(2 / 3 : ℝ))) *
          ((16 * C0 * pbKVK .ce * c ^ (-(4 / 3 : ℝ))) * (2 / 3 * ((2.96 : ℝ) ^ (3 / 2 : ℝ) * c ^ (1 / 8 : ℝ)))) := by
        rw [hUc32]
        have hnn : 0 ≤ 2 / 3 * ((2.96 : ℝ) ^ (3 / 2 : ℝ) * c ^ (1 / 8 : ℝ)) := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_le hnn) (by positivity)
    _ = C_cusp * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(4 / 3 : ℝ)) * c ^ (1 / 8 : ℝ)) := by dsimp only [C_cusp]; ring
    _ = C_cusp * c ^ (-(15 / 8 : ℝ)) := by rw [hc158]

/-! ### 4. Equivalence with `hhatRefF`, the CFU variable `s`, and the Bleistein split -/

/-- Exact rewrite of `hhatMidChartInt` into `hhatRefF` of `FctHhatMidReg` (`hhatRefF_phase`). -/
lemma hhatMidChartInt_eq_refF (K4 c L1 α L : ℝ) :
    let V := concreteInnerVK .ce K4 (-1) c L α
    let ρ := hhatMidRho K4 c L α
    let û := winUhatK .ce K4 (-1) c α L
    hhatMidChartInt K4 c L1 α L =
      Complex.exp (((-(ρ ^ 3 / 12) : ℝ) : ℂ)) *
        ∫ u in Ioo (0 : ℝ) (fctUc c),
          ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
          hhatRefF ρ u *
          Complex.exp (-(Complex.I * ((u * (û + ρ ^ 2 / 4) : ℝ) : ℂ))) *
          hhatMidSmAmp K4 c L1 α L u := by
  intro V ρ û
  unfold hhatMidChartInt
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  have hph := hhatRefF_phase ρ û u
  have hexp : Complex.exp (((-(ρ ^ 3 / 12) : ℝ) : ℂ)) * Complex.exp ((ρ ^ 3 / 12 : ℝ) : ℂ) = 1 := by
    rw [← Complex.exp_add]; push_cast; simp
  calc ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
        Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * hhatMidSmAmp K4 c L1 α L u
      = Complex.exp (((-(ρ ^ 3 / 12) : ℝ) : ℂ)) * ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
          (Complex.exp ((ρ ^ 3 / 12 : ℝ) : ℂ) * hhatKer ρ u *
            Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ)))) *
          hhatMidSmAmp K4 c L1 α L u := by
        linear_combination -(((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
          Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * hhatMidSmAmp K4 c L1 α L u) * hexp
    _ = Complex.exp (((-(ρ ^ 3 / 12) : ℝ) : ℂ)) * ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
          (hhatRefF ρ u * Complex.exp (-(Complex.I * ((u * (û + ρ ^ 2 / 4) : ℝ) : ℂ)))) *
          hhatMidSmAmp K4 c L1 α L u := by rw [← hph]
    _ = _ := by ring

/-- Exact linear change of variables `u = 2^{2/3} c^{1/3} s` expressing
`hhatMidPrefac * hhatMidChartInt` in the paper's CFU variable `s` (`(fct:hhat-ref-cfu)`). -/
lemma hhatMidChartInt_eq_s_var {K4 c L1 α L : ℝ} (hc0 : 0 < c)
    (hV0 : 0 < concreteInnerVK .ce K4 (-1) c L α 0) :
    let S := concreteBoxSK .ce K4 (-1) c
    let V := concreteInnerVK .ce K4 (-1) c L α
    let ε₀ := hhatMidEps0 K4 c L α
    let ã := fctAtil (concretePhiTildeK .ce K4 (-1) c) (concreteTau0 (-1) c S) (L, α)
    let smax := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * fctUc c
    ((hhatMidPrefac K4 c L α : ℝ) : ℂ) * hhatMidChartInt K4 c L1 α L =
      (((π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (V 0) : ℝ) : ℂ) *
        ∫ s in Ioo (0 : ℝ) smax,
          ((outerChiIn (s * V (c ^ (1 / 2 : ℝ) * s ^ 2) / c ^ (-(1 / 4 : ℝ))) : ℝ) : ℂ) *
          (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
          Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ)) *
          hhatMidSmAmpS K4 c L1 α L s := by
  intro S V ε₀ ã smax
  set κs : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) with hκs_def
  have hκs_pos : 0 < κs := by dsimp only [κs]; positivity
  have hε0_pos : 0 < ε₀ := by dsimp only [ε₀]; unfold hhatMidEps0; positivity
  have hκs_smax : κs * smax = fctUc c := by
    dsimp only [κs, smax]
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hc : c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * fctUc c)
        = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * (c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ))) * fctUc c := by ring
      _ = fctUc c := by rw [h2, hc, one_mul, one_mul]
  have himg : (fun s : ℝ => κs * s) '' Ioo (0 : ℝ) smax = Ioo (0 : ℝ) (fctUc c) := by
    ext u
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨mul_pos hκs_pos hs0, by rw [← hκs_smax]; exact mul_lt_mul_of_pos_left hs1 hκs_pos⟩
    · intro ⟨hu0, hu1⟩
      refine ⟨κs⁻¹ * u, ⟨mul_pos (inv_pos.mpr hκs_pos) hu0, ?_⟩, mul_inv_cancel_left₀ hκs_pos.ne' u⟩
      rw [← hκs_smax] at hu1
      calc κs⁻¹ * u < κs⁻¹ * (κs * smax) := mul_lt_mul_of_pos_left hu1 (inv_pos.mpr hκs_pos)
        _ = smax := inv_mul_cancel_left₀ hκs_pos.ne' smax
  unfold hhatMidChartInt
  have hhd : ∀ s ∈ Ioo (0 : ℝ) smax, HasDerivWithinAt (fun y : ℝ => κs * y) κs (Ioo 0 smax) s := fun s _ => by
    have := ((hasDerivAt_id s).const_mul κs).hasDerivWithinAt (s := Ioo 0 smax)
    simpa only [mul_one, id_eq] using this
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hhd
    (mul_right_injective₀ hκs_pos.ne').injOn]
  simp_rw [abs_of_pos hκs_pos, Complex.real_smul]
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
  set ρ := hhatMidRho K4 c L α
  have hρ_eq : ρ = κs * ε₀ := by
    dsimp only [ρ, κs, ε₀]; unfold hhatMidRho hhatMidEps0
    have hc : c ^ (-(2 / 3 : ℝ)) = c ^ (1 / 3 : ℝ) * c⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    rw [hc, mul_inv, div_eq_mul_inv]; ring
  have hY_eq : fctInnerY c (κs * s) = c ^ (1 / 2 : ℝ) * s ^ 2 := by
    dsimp only [κs]; unfold fctInnerY
    have h2 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
    have hc : c ^ (-(1 / 6 : ℝ)) * (c ^ (1 / 3 : ℝ)) ^ 2 = c ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; norm_num
    calc (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * s) ^ 2
        = ((2 : ℝ) ^ (-(4 / 3 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2) *
            (c ^ (-(1 / 6 : ℝ)) * (c ^ (1 / 3 : ℝ)) ^ 2) * s ^ 2 := by ring
      _ = c ^ (1 / 2 : ℝ) * s ^ 2 := by rw [h2, hc, one_mul]
  have hT_eq : fctInnerT c V (κs * s) = s * V (c ^ (1 / 2 : ℝ) * s ^ 2) := by
    rw [show fctInnerT c V (κs * s) = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * (κs * s)) * V (fctInnerY c (κs * s)) from rfl,
      hY_eq]
    have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hc : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    dsimp only [κs]
    calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * s) *
          V (c ^ (1 / 2 : ℝ) * s ^ 2)
        = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) * (c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)) *
            s * V (c ^ (1 / 2 : ℝ) * s ^ 2) := by ring
      _ = s * V (c ^ (1 / 2 : ℝ) * s ^ 2) := by rw [h2, hc, one_mul, one_mul]
  have hchi_eq : fctInnerChi outerChiIn c V (κs * s) = outerChiIn (s * V (c ^ (1 / 2 : ℝ) * s ^ 2) / c ^ (-(1 / 4 : ℝ))) := by
    unfold fctInnerChi fctTau1; rw [hT_eq]
  have hgauss_eq : -(ρ * (κs * s) ^ 2 / 4) = -(c * ε₀ * s ^ 2) := by
    rw [hρ_eq]
    have hκ3 : κs ^ 3 = 4 * c := by
      dsimp only [κs]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
      norm_num
    calc -(κs * ε₀ * (κs * s) ^ 2 / 4) = -(κs ^ 3 / 4 * ε₀ * s ^ 2) := by ring
      _ = -(c * ε₀ * s ^ 2) := by rw [hκ3]; ring
  have hphase_eq : -(winUhatK .ce K4 (-1) c α L * (κs * s) + (κs * s) ^ 3 / 12) = c * (ã * s - s ^ 3 / 3) := by
    have hκ3 : κs ^ 3 = 4 * c := by
      dsimp only [κs]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
      norm_num
    have hûκ : -(winUhatK .ce K4 (-1) c α L * κs) = c * ã := by
      unfold winUhatK fctKappa
      dsimp only [κs, ã]
      have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      have hc : c ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = c := by
        rw [← Real.rpow_add hc0]; norm_num
      calc -(-((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * ã * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ)))
          = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) * (c ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ)) * ã := by ring
        _ = c * ã := by rw [h2, hc, one_mul]
    calc -(winUhatK .ce K4 (-1) c α L * (κs * s) + (κs * s) ^ 3 / 12)
        = (-(winUhatK .ce K4 (-1) c α L * κs)) * s - (κs ^ 3 / 12) * s ^ 3 := by ring
      _ = c * ã * s - (4 * c / 12) * s ^ 3 := by rw [hûκ, hκ3]
      _ = c * (ã * s - s ^ 3 / 3) := by ring
  have hw_ne : (ε₀ : ℂ) + (s : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hε0_pos.ne' this
  have hker_eq : hhatKer ρ (κs * s) =
      ((κs ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) := by
    unfold hhatKer
    rw [hgauss_eq, hρ_eq]
    have harg : ((κs * ε₀ : ℝ) : ℂ) + ((κs * s : ℝ) : ℂ) * Complex.I =
        (κs : ℂ) * ((ε₀ : ℂ) + (s : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, cpow_ofReal_mul hκs_pos hw_ne]
    have hκc : (κs : ℂ) ^ (-(1 / 2 : ℂ)) = ((κs ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; norm_num, Complex.ofReal_cpow hκs_pos.le]
    rw [hκc]
  have hpre_eq : hhatMidPrefac K4 c L α * (κs * κs ^ (-(1 / 2 : ℝ))) =
      (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (V 0) := by
    have hκ12 : κs * κs ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 3 : ℝ) * c ^ (1 / 6 : ℝ) := by
      have h1 : κs * κs ^ (-(1 / 2 : ℝ)) = κs ^ (1 / 2 : ℝ) := by
        calc κs * κs ^ (-(1 / 2 : ℝ)) = κs ^ (1 : ℝ) * κs ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = κs ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hκs_pos _ _).symm
          _ = κs ^ (1 / 2 : ℝ) := by norm_num
      rw [h1]; dsimp only [κs]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul hc0.le]; norm_num
    have h2 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hc : c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 6 : ℝ) = c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    unfold hhatMidPrefac
    rw [hκ12]
    calc (π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * Real.sqrt (V 0) *
          ((2 : ℝ) ^ (1 / 3 : ℝ) * c ^ (1 / 6 : ℝ))
        = (π / 4 * |uctCAi|) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (1 / 3 : ℝ)) *
            (c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 6 : ℝ)) * Real.sqrt (V 0) := by ring
      _ = (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (V 0) := by rw [h2, hc, mul_one]
  have hexp_ph : Complex.exp (-(Complex.I * ((winUhatK .ce K4 (-1) c α L * (κs * s) + (κs * s) ^ 3 / 12 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ)) := by
    rw [← hphase_eq]; congr 1; push_cast; ring
  have hsmS : hhatMidSmAmp K4 c L1 α L (κs * s) = hhatMidSmAmpS K4 c L1 α L s := rfl
  rw [hchi_eq, hker_eq, hexp_ph, hsmS]
  have hpre_c : ((hhatMidPrefac K4 c L α : ℝ) : ℂ) * ((κs : ℝ) : ℂ) * ((κs ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (((π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (V 0) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc, hpre_eq]
  linear_combination ((((outerChiIn (s * V (c ^ (1 / 2 : ℝ) * s ^ 2) / c ^ (-(1 / 4 : ℝ))) : ℝ) : ℂ) *
    (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
    Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ)) *
    hhatMidSmAmpS K4 c L1 α L s)) * hpre_c

/-- **Bleistein model/remainder decomposition** of `(hhatMidChartInt K4 c L1 α L).re` for any
real coefficients `(α₁, γ₁)` (equivalently `A = 2^{-4/3} c^{-2/3} α₁`, `B = 2^{-2/3} c^{-1/3} γ₁`
in the Bleistein variable `u`):
* pointwise in the CFU variable `s`,
  `ℳ_ĥ^{sm}(s; L) = 1 + α₁ s² + i γ₁ s + s (s² - ã) Q(s)` (`s ≠ 0`, `s² ≠ ã`);
* `(hhatMidChartInt K4 c L1 α L).re` splits identically into the exact Airy-energy closed form of
  `hhatReg_halfline_re` (at `x = û + ρ² / 4`), minus the cutoff tail `(1 - χ_ext) * hhatBleinInt`,
  plus the divided-remainder integral on `Ioo 0 (fctUc c)`. -/
theorem hhatMid_bleistein_split {K4 c L1 α L : ℝ} (hc0 : 0 < c)
    (hV0 : 0 < concreteInnerVK .ce K4 (-1) c L α 0)
    (hchi_cont : ContinuousOn (fctInnerChi outerChiIn c (concreteInnerVK .ce K4 (-1) c L α)) (Icc 0 (fctUc c)))
    (hSm_cont : ContinuousOn (hhatMidSmAmp K4 c L1 α L) (Icc 0 (fctUc c)))
    (α₁ γ₁ : ℝ) :
    let S := concreteBoxSK .ce K4 (-1) c
    let V := concreteInnerVK .ce K4 (-1) c L α
    let ρ := hhatMidRho K4 c L α
    let û := winUhatK .ce K4 (-1) c α L
    let x := û + ρ ^ 2 / 4
    let A := (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * α₁
    let B := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * γ₁
    let ã := fctAtil (concretePhiTildeK .ce K4 (-1) c) (concreteTau0 (-1) c S) (L, α)
    let Qs : ℝ → ℂ := fun s =>
      (hhatMidSmAmpS K4 c L1 α L s - (1 + (α₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (γ₁ : ℂ) * (s : ℂ))) /
        ((s : ℂ) * ((s : ℂ) ^ 2 - (ã : ℂ)))
    (∀ s : ℝ, s ≠ 0 → s ^ 2 ≠ ã →
      hhatMidSmAmpS K4 c L1 α L s =
        1 + (α₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (γ₁ : ℂ) * (s : ℂ) +
          (s : ℂ) * ((s : ℂ) ^ 2 - (ã : ℂ)) * Qs s) ∧
    (∀ s : ℝ,
      let u := (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * s
      1 + (A : ℂ) * (u : ℂ) ^ 2 + Complex.I * (B : ℂ) * (u : ℂ) =
        1 + (α₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (γ₁ : ℂ) * (s : ℂ)) ∧
    (hhatMidChartInt K4 c L1 α L).re =
      Real.exp (-(ρ ^ 3 / 12)) *
        (1 / 2 * (4 * π ^ (3 / 2 : ℝ) * Real.exp (ρ * x) *
          ((1 - A * ρ ^ 2 - 2 * A * x - B * ρ) * airyAi x ^ 2 -
            (4 * A * ρ + 2 * B) * (airyAi x * airyAi' x) - 2 * A * airyAi' x ^ 2))) -
      Real.exp (-(ρ ^ 3 / 12)) *
        (∫ u in Ioi (0 : ℝ), ((1 - hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u).re +
      (∫ u in Ioo (0 : ℝ) (fctUc c),
        ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
          Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) *
          (hhatMidSmAmp K4 c L1 α L u - (1 + (A : ℂ) * (u : ℂ) ^ 2 + Complex.I * (B : ℂ) * (u : ℂ)))).re := by
  intro S V ρ û x A B ã Qs
  have hρ : 0 < ρ := by dsimp only [ρ]; unfold hhatMidRho; positivity
  refine ⟨fun s hs hsq => ?_, fun s => ?_, ?_⟩
  · dsimp only [Qs]
    have hden : (s : ℂ) * ((s : ℂ) ^ 2 - (ã : ℂ)) ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast hs) ?_
      intro h; apply hsq
      have := congrArg Complex.re h
      simpa [pow_two] using sub_eq_zero.mp this
    rw [mul_div_cancel₀ _ hden]; ring
  · dsimp only [A, B]
    have h2a : (2 : ℝ) ^ (-(4 / 3 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
    have hca : c ^ (-(2 / 3 : ℝ)) * (c ^ (1 / 3 : ℝ)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; norm_num
    have h2b : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hcb : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    have e1 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * α₁ * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * s) ^ 2 =
        α₁ * s ^ 2 := by
      calc _ = ((2 : ℝ) ^ (-(4 / 3 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2) *
            (c ^ (-(2 / 3 : ℝ)) * (c ^ (1 / 3 : ℝ)) ^ 2) * (α₁ * s ^ 2) := by ring
        _ = α₁ * s ^ 2 := by rw [h2a, hca, one_mul, one_mul]
    have e2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * γ₁ * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * s) =
        γ₁ * s := by
      calc _ = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) *
            (c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)) * (γ₁ * s) := by ring
        _ = γ₁ * s := by rw [h2b, hcb, one_mul, one_mul]
    have e1c := congrArg (fun r : ℝ => (r : ℂ)) e1
    have e2c := congrArg (fun r : ℝ => (r : ℂ)) e2
    push_cast at e1c e2c ⊢
    linear_combination e1c + Complex.I * e2c
  · -- Split `hhatMidChartInt = model_cut + rem` on `Ioo 0 (fctUc c)`
    set P : ℝ → ℂ := fun u => 1 + (A : ℂ) * (u : ℂ) ^ 2 + Complex.I * (B : ℂ) * (u : ℂ)
    have hker_cont : Continuous (hhatKer ρ) := by
      unfold hhatKer
      refine Continuous.mul ?_ (by fun_prop)
      refine Continuous.cpow (by fun_prop) continuous_const fun u => ?_
      left; simpa using hρ
    have hexp_cont : Continuous (fun u : ℝ => Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ)))) := by
      fun_prop
    have hP_cont : Continuous P := by dsimp only [P]; fun_prop
    have hchiC_cont : ContinuousOn (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ)) (Icc 0 (fctUc c)) :=
      Complex.continuous_ofReal.comp_continuousOn hchi_cont
    have hint_mod : IntegrableOn (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
        Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * P u) (Ioo 0 (fctUc c)) :=
      (((hchiC_cont.mul hker_cont.continuousOn).mul hexp_cont.continuousOn).mul
        hP_cont.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_rem : IntegrableOn (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
        Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * (hhatMidSmAmp K4 c L1 α L u - P u))
        (Ioo 0 (fctUc c)) :=
      (((hchiC_cont.mul hker_cont.continuousOn).mul hexp_cont.continuousOn).mul
        (hSm_cont.sub hP_cont.continuousOn)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hsplit_in : hhatMidChartInt K4 c L1 α L =
        (∫ u in Ioo (0 : ℝ) (fctUc c), ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
          Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * P u) +
        (∫ u in Ioo (0 : ℝ) (fctUc c), ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
          Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * (hhatMidSmAmp K4 c L1 α L u - P u)) := by
      unfold hhatMidChartInt
      rw [← MeasureTheory.integral_add hint_mod hint_rem]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ => by ring
    -- Rewrite the cutoff model integral using `hhatRefF_phase` and extend to `Ioi 0` via `hhatMidChiExt`
    have hmod_ref : (∫ u in Ioo (0 : ℝ) (fctUc c), ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
          Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * P u) =
        Complex.exp (((-(ρ ^ 3 / 12) : ℝ) : ℂ)) *
          ∫ u in Ioi (0 : ℝ), ((hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u := by
      have hzero : ∀ u ∈ Ioi (0 : ℝ) \ Ioo (0 : ℝ) (fctUc c),
          ((hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u = 0 := fun u hu => by
        have hnot : ¬ (u < fctUc c) := fun hlt => hu.2 ⟨hu.1, hlt⟩
        have : hhatMidChiExt K4 c L α u = 0 := ite_eq_right_iff.mpr fun h => absurd h hnot
        rw [this, Complex.ofReal_zero, zero_mul]
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self hzero,
        ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hchi_eq : hhatMidChiExt K4 c L α u = fctInnerChi outerChiIn c V u :=
        ite_eq_left_iff.mpr fun h => absurd hu.2 h
      rw [hchi_eq]
      have hph := hhatRefF_phase ρ û u
      have hexp : Complex.exp (((-(ρ ^ 3 / 12) : ℝ) : ℂ)) * Complex.exp ((ρ ^ 3 / 12 : ℝ) : ℂ) = 1 := by
        rw [← Complex.exp_add]; push_cast; simp
      unfold hhatBleinInt
      dsimp only [x, P]
      calc ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
            Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) *
            (1 + (A : ℂ) * (u : ℂ) ^ 2 + Complex.I * (B : ℂ) * (u : ℂ))
          = Complex.exp (((-(ρ ^ 3 / 12) : ℝ) : ℂ)) * ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
              (Complex.exp ((ρ ^ 3 / 12 : ℝ) : ℂ) * hhatKer ρ u *
                Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ)))) *
              (1 + (A : ℂ) * (u : ℂ) ^ 2 + Complex.I * (B : ℂ) * (u : ℂ)) := by
            linear_combination -(((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
              Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) *
              (1 + (A : ℂ) * (u : ℂ) ^ 2 + Complex.I * (B : ℂ) * (u : ℂ))) * hexp
        _ = Complex.exp (((-(ρ ^ 3 / 12) : ℝ) : ℂ)) * ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
              (hhatRefF ρ u * Complex.exp (-(Complex.I * ((u * (û + ρ ^ 2 / 4) : ℝ) : ℂ)))) *
              (1 + (A : ℂ) * (u : ℂ) ^ 2 + Complex.I * (B : ℂ) * (u : ℂ)) := by rw [← hph]
        _ = _ := by ring
    -- Split `∫_{Ioi 0} χ_ext * hhatBleinInt = ∫_{Ioi 0} hhatBleinInt - ∫_{Ioi 0} (1 - χ_ext) * hhatBleinInt`
    have hint_B : IntegrableOn (hhatBleinInt ρ x A B) (Ioi 0) :=
      (integrable_hhatBleinInt hρ x A B).integrableOn
    have hB_cont : Continuous (hhatBleinInt ρ x A B) := by
      unfold hhatBleinInt
      exact ((continuous_hhatRefF ρ hρ).mul (by fun_prop)).mul (by fun_prop)
    have hint_chiB : IntegrableOn (fun u => ((hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u) (Ioi 0) := by
      have hint_ind : IntegrableOn (Set.indicator (Ioo (0 : ℝ) (fctUc c))
          (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatBleinInt ρ x A B u)) (Ioi 0) := by
        have hioo : IntegrableOn (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatBleinInt ρ x A B u)
            (Ioo (0 : ℝ) (fctUc c)) :=
          (hchiC_cont.mul hB_cont.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        exact (hioo.integrable_indicator measurableSet_Ioo).integrableOn
      refine hint_ind.congr_fun (fun u hu => ?_) measurableSet_Ioi
      by_cases hlt : u < fctUc c
      · have hmem : u ∈ Ioo (0 : ℝ) (fctUc c) := ⟨hu, hlt⟩
        rw [Set.indicator_of_mem hmem]
        have : hhatMidChiExt K4 c L α u = fctInnerChi outerChiIn c V u :=
          ite_eq_left_iff.mpr fun h => absurd hlt h
        rw [this]
      · have hmem : u ∉ Ioo (0 : ℝ) (fctUc c) := fun h => hlt h.2
        rw [Set.indicator_of_notMem hmem]
        have : hhatMidChiExt K4 c L α u = 0 := ite_eq_right_iff.mpr fun h => absurd h hlt
        rw [this, Complex.ofReal_zero, zero_mul]
    have hint_tail : IntegrableOn (fun u => ((1 - hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u) (Ioi 0) := by
      have heq : (fun u => ((1 - hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u) =
          fun u => hhatBleinInt ρ x A B u - ((hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u := by
        ext u; push_cast; ring
      rw [heq]; exact hint_B.sub hint_chiB
    have hsplit_B : ∫ u in Ioi (0 : ℝ), ((hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u =
        (∫ u in Ioi (0 : ℝ), hhatBleinInt ρ x A B u) -
          ∫ u in Ioi (0 : ℝ), ((1 - hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u := by
      rw [← MeasureTheory.integral_sub hint_B hint_tail]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by push_cast; ring
    rw [hsplit_in, hmod_ref, hsplit_B, Complex.add_re, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
      Complex.sub_re, hhatReg_halfline_re hρ x A B]
    ring

/-! ### 5. Headline theorem: chart pullback of `Re h_norm^{ĥ,warp}(L)` on the middle band -/

/-- **Chart pullback of `h_norm^{ĥ,warp}(L)` on the middle band** (`fct:ce-band`, step 1):
for every `K₄ ≥ 1`, CE datum `h : FctWarpSolveStmtK .ce K4`, and **every `S_w > 0`** (no `900 ≤ S_w`
restriction), there exist `C_cusp, C_out ≥ 0` and `c₀ ≥ 15000` such that for all `c ≥ c₀` and
`π² S_w c^{-2/3} ≤ L ≤ ¾ physDelta c`:

1. `MidChartGeomK .ce h (-1) c L (π² S_w)` holds (phase domain, `V` jets, `V(0) ∈ [1.05, 1.08]`,
   two-sided `v̂ ≍ c^{2/3} L` and `√ã ≍ √L`, and `T(u) ≤ 1.84 τ₁` on `[0, 2.05 √v̂]`);
2. `ℳ_ĥ^{sm}(0; L) = 1` (`hhatMidSmAmp ... 0 = 1`) and `hhatMidSmAmp` is continuous on `[0, U_c]`;
3. `(hhatWarpC h c L).re` equals
   `hhatMidPrefac K4 c L α * (hhatMidChartInt K4 c L1 α L).re + err_cusp + err_out`,
   where:
   * `err_cusp` is the `R_cusp` contribution and obeys `|err_cusp| ≤ C_cusp * c^{-15/8}`
     (from `(fct:Rcusp-id)`);
   * `err_out` is the outer tail on `τ > 1.85 τ₁` and obeys `|err_out| ≤ C_out * c^{-5/2}`
     (in fact `O(c^{-29/8})` from `n = 12` integrations by parts via `hhatMacAmp_symbol_ce`);
4. `hhatMidChartInt` is identically equal both to the `hhatRefF` integral (`hhatMidChartInt_eq_refF`)
   and (after multiplying by `hhatMidPrefac`) to the paper's CFU `s`-variable integral
   (`hhatMidChartInt_eq_s_var`), and splits by `hhatMid_bleistein_split` into the exact Airy-energy
   form of `hhatReg_halfline_re` minus the cutoff tail plus the divided-remainder integral.

**What the later steps (`FctHhatMidCoeff`, `FctHhatMidRem`; `fctHhatMid_ce`) supply to complete `FctHhatMidStmt h`:**
* *Step 2 (Bleistein coefficients & Airy-energy lower bound):* choose
  `A = (Re(hhatMidSmAmp(u₀)) - 1) / u₀²`, `B = Im(hhatMidSmAmp(u₀)) / u₀` at `u₀ = 2 √v̂`
  (equivalently `α₁ = 2^{4/3} c^{2/3} A`, `γ₁ = 2^{2/3} c^{1/3} B`), prove the `ĥ` saddle identity
  and combine with `hhatIoscD_ratio_le` (`FctHhatMidDual`) to get `α₁ ã ≤ -L / 4` and
  `|γ₁ √ã| ≤ C c^{-1} √L`, then apply `hhatReg_rhs_lower` and `hhatAiry_energy_lower` (`FctHhatMidReg`)
  to lower-bound the leading `hhatReg_halfline_re` term by `c_* c^{-1} √L`.
* *Step 3 (Cutoff tail & divided remainder):* bound the cutoff tail
  `hhatMidPrefac * e^{-ρ³/12} * (∫_{Ioi 0} (1 - χ_ext) hhatBleinInt).re` by `O(c^{-5/2})` (regularised-kernel
  IBP) and the divided-remainder integral `hhatMidPrefac * (∫_{Ioo 0 U_c} χ hhatKer e^{-i(ûu+u³/12)} (M_sm - P)).re`
  by `O(c^{-13/8})` (valid for all `v̂ ≥ v_min(S_w) > 0`, including `v̂ < 100`, e.g. by one integration by parts
  in `s` via `(s² - ã) e^{ic(ãs - s³/3)} = (i/c) ∂_s e^{ic(ãs - s³/3)}` as in the paper, or by
  comparing `hhatKer` with the Abel weight via `hhatKer_sub_abel_le`). -/
theorem hhatMid_chart_pullback {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4)
    {S_w : ℝ} (hSw : 0 < S_w) :
    ∃ C_cusp C_out c₀ : ℝ, 0 ≤ C_cusp ∧ 0 ≤ C_out ∧ 15000 ≤ c₀ ∧
      ∀ {c L : ℝ}, c₀ ≤ c →
        π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 / 4 * physDelta c →
        let L1 := fctWarpL1K .ce h (-1) c
        let α := fctWarpAlphaK .ce h (-1) c
        let V := concreteInnerVK .ce K4 (-1) c L α
        MidChartGeomK .ce h (-1) c L (π ^ 2 * S_w) ∧
        hhatMidSmAmp K4 c L1 α L 0 = 1 ∧
        ContinuousOn (fctInnerChi outerChiIn c V) (Icc 0 (fctUc c)) ∧
        ContinuousOn (hhatMidSmAmp K4 c L1 α L) (Icc 0 (fctUc c)) ∧
        (hhatWarpC h c L).re =
          hhatMidPrefac K4 c L α * (hhatMidChartInt K4 c L1 α L).re +
          hhatMidPrefac K4 c L α * (hhatMidCuspInt K4 c L1 α L).re +
          (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) *
            (outerTailInt .ce K4 (-1) c L1 α L (hhatMacAmp K4 c L1 α)).re ∧
        |hhatMidPrefac K4 c L α * (hhatMidCuspInt K4 c L1 α L).re| ≤ C_cusp * c ^ (-(15 / 8 : ℝ)) ∧
        |(π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) *
            (outerTailInt .ce K4 (-1) c L1 α L (hhatMacAmp K4 c L1 α)).re| ≤ C_out * c ^ (-(5 / 2 : ℝ)) := by
  have hSw_pi : 0 < π ^ 2 * S_w := by have := Real.pi_pos; positivity
  obtain ⟨c_geom, hc_geom15, hgeom⟩ := mid_chart_geom_propsK .ce hK4 h hSw_pi
  obtain ⟨C_tail, c_tail, hCtail0, _, htail⟩ := hhatOuterTail_bound hK4 h
  obtain ⟨c_conj, _, hconj⟩ := hhatWarpC_eq_phaseInt hK4 h
  obtain ⟨c_sm0, _, hsm0⟩ := hhatMidSmAmp_zero hK4 h
  obtain ⟨η, C0, _, _, c_reg, hη, hC0, _, _, hreg⟩ := fctHhatAmpReg_ce hK4 h
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨KL, cL, _, hL1_bd⟩ := FctSym.physL1_leK .ce (fctWarpT1K .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).1⟩
  obtain ⟨c_int, _, hint_all⟩ := hhatPhaseInt_integrable hK4 h |KL|
  obtain ⟨_, c_vdata, hB⟩ := fctDcomp_vdataK_zero .ce hK4 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  let C_cusp : ℝ := (π / 4 * |uctCAi|) * 2 * (16 * C0 * pbKVK .ce) * (2 / 3 * (2.96 : ℝ) ^ (3 / 2 : ℝ))
  let C_out : ℝ := (π / 4 * |uctCAi|) * C_tail
  have hCcusp0 : 0 ≤ C_cusp := by have := pbKV_nonnegK .ce; positivity
  have hCout0 : 0 ≤ C_out := by positivity
  let c₀ : ℝ := max (max (max c_geom c_tail) (max c_conj c_sm0))
    (max (max c_reg c_int) (max (max cz cL) c_vdata))
  refine ⟨C_cusp, C_out, c₀, hCcusp0, hCout0,
    hc_geom15.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    fun {c L} hc hL_lo hL_hi => ?_⟩
  have hc_geom : c_geom ≤ c := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hc_tail : c_tail ≤ c := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hc_conj : c_conj ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hc
  have hc_sm0 : c_sm0 ≤ c := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hc
  have hc_reg : c_reg ≤ c := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hc
  have hc_int : c_int ≤ c := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hc
  have hc_z : cz ≤ c := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hc
  have hc_L : cL ≤ c := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hc
  have hc_vdata : c_vdata ≤ c := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  have hL_3δ : L ≤ 3 * physDelta c := by
    have hc15 : (15000 : ℝ) ≤ c := hc_geom15.trans hc_geom
    have hδ0 : 0 ≤ physDelta c := by unfold physDelta; exact hankelEdgeM_nonneg (by positivity)
    linarith only [hL_hi, hδ0]
  have hg := hgeom hε hc_geom hL_lo hL_3δ
  have hc0 := hg.hc0
  have hc1 : 1 ≤ c := by linarith only [hg.hc15000]
  set L1 := fctWarpL1K .ce h (-1) c
  set α := fctWarpAlphaK .ce h (-1) c
  set V := concreteInnerVK .ce K4 (-1) c L α
  have hV0_pos : 0 < V 0 := by linarith only [hg.hV0_lo]
  have hvalid : concreteBoxValidK .ce K4 (-1) c := ⟨hK4, hε, hc0, hg.hτD_lim, hg.hK4τ⟩
  -- Smoothness and uniform bound on `hhatSmoothAmp`
  obtain ⟨hA_cd, -, hA_bd, -, -⟩ := hreg c hc_reg
  obtain ⟨v, hv_cd, hv_cs, -, -, hDv, -⟩ := hB (-1) c hε hc_vdata
  have hv_eq : v = vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) := by
    funext t
    have h1 := hDv ((t : ℂ) * Complex.I)
    simp only [fctDcompK, fctDcompAtK, stripCompGExt_left] at h1
    have hre := congrArg (fun z => Real.log ‖z‖) h1
    simp only [Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero,
      Real.log_exp] at hre
    exact hre.symm
  have hSm_cont : Continuous (hhatSmoothAmp K4 c L1 α) := by
    have hth_cont : Continuous (fctThetaD (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))))) := by
      rw [← hv_eq]; exact (contDiff_fctThetaD hv_cd hv_cs).continuous
    have heq : hhatSmoothAmp K4 c L1 α = fun τ =>
        Complex.exp (-(Complex.I * ((fctThetaD (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ))) *
          hhatAmpCE h c τ := funext fun τ => hhatSmoothAmp_eq_exp_mul_hhatAmp K4 c L1 α τ
    rw [heq]
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hth_cont)).neg).mul
      hA_cd.continuous
  have hSm_bd : ∀ τ : ℝ, ‖hhatSmoothAmp K4 c L1 α τ‖ ≤ C0 := fun τ => by
    rw [hhatSmoothAmp_norm_eq]
    have h1 : ‖hhatAmpCE h c τ‖ ≤ C0 * Real.exp (-η * |τ|) := hA_bd τ
    have h2 : Real.exp (-η * |τ|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hη, abs_nonneg τ])
    calc ‖hhatAmp K4 c L1 α τ‖ ≤ C0 * Real.exp (-η * |τ|) := h1
      _ ≤ C0 * 1 := mul_le_mul_of_nonneg_left h2 hC0
      _ = C0 := mul_one _
  have hchi_cont : ContinuousOn (fctInnerChi outerChiIn c V) (Icc 0 (fctUc c)) := by
    have hY_cont : Continuous (fctInnerY c) := by unfold fctInnerY; fun_prop
    have hY_maps36 : MapsTo (fctInnerY c) (Icc 0 (fctUc c)) (Icc 0 3.6) := fun u hu => by
      have h35 := fctInnerY_mem_35 hc1 hu; exact ⟨h35.1, by linarith only [h35.2]⟩
    have hV_comp : ContinuousOn (fun u => V (fctInnerY c u)) (Icc 0 (fctUc c)) :=
      hg.hjets_V.1.continuousOn.comp hY_cont.continuousOn hY_maps36
    have hT_cont : ContinuousOn (fctInnerT c V) (Icc 0 (fctUc c)) :=
      ((continuous_const.mul continuous_id).continuousOn).mul hV_comp
    unfold fctInnerChi
    exact outerChiIn_cutoff.smooth.continuous.comp_continuousOn (hT_cont.div_const _)
  have hSmAmp_cont : ContinuousOn (hhatMidSmAmp K4 c L1 α L) (Icc 0 (fctUc c)) :=
    hhatMidSmAmp_continuousOn hvalid hg.hp_dom hg.hjets_V hg.hV0_lo hg.hKV_small hc1 hSm_cont
  -- Integrability of full integrand and outer tail
  have hL1_KL : |L1| ≤ |KL| * c ^ (-(2 / 3 : ℝ)) := by
    have hL1eq : FctSym.physL1 (fctWarpT1K .ce h) (-1) c = L1 := by
      unfold FctSym.physL1; exact physL1_fctWarpT1K .ce h hc0
    have h1 : |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) := by rw [← hL1eq]; exact hL1_bd (-1) c hε hc_L
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hc0.le _))
  have hα_τ2 : |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [show (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num]
    exact hg.hα
  have hint_full := hint_all hc_int ⟨rfl, rfl, rfl⟩ hL1_KL hα_τ2 (L := L)
  have hell255 : concreteEll1 (-1) c L < 2.55 := lt_trans hg.hell_L.2 (by norm_num)
  obtain ⟨hint_out, hout_bd⟩ := htail hc_tail hell255
  -- Apply amplitude-generic chart split and factor the inner integrand
  have hsplit := warpPhaseInt_chart_split .ce hvalid hg.hp_dom hg.hKV_small hg.hjets_V hg.heq_V hint_full hint_out
  set T'0 : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * V 0 with hT'0_def
  set ρ := hhatMidRho K4 c L α
  set û := winUhatK .ce K4 (-1) c α L
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; unfold hhatMidRho; positivity
  have hker_cont : Continuous (hhatKer ρ) := by
    unfold hhatKer
    refine Continuous.mul ?_ (by fun_prop)
    refine Continuous.cpow (by fun_prop) continuous_const fun u => ?_
    left; simpa using hρ_pos
  have hexp_cont : Continuous (fun u : ℝ => Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ)))) := by
    fun_prop
  have hint_sm : IntegrableOn (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
      Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * hhatMidSmAmp K4 c L1 α L u)
      (Ioo 0 (fctUc c)) :=
    (((Complex.continuous_ofReal.comp_continuousOn hchi_cont).mul hker_cont.continuousOn).mul
      hexp_cont.continuousOn).mul hSmAmp_cont |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hcusp_cont : ContinuousOn (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
      Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * hhatMidRcusp K4 c L α u *
      (((Real.exp (ρ * u ^ 2 / 4) * hhatMidTderivRatio K4 c L α u : ℝ) : ℂ) *
        hhatSmoothAmp K4 c L1 α (fctInnerT c V u))) (Icc 0 (fctUc c)) := by
    have hY_cont : Continuous (fctInnerY c) := by unfold fctInnerY; fun_prop
    have hY_maps36 : MapsTo (fctInnerY c) (Icc 0 (fctUc c)) (Icc 0 3.6) := fun u hu => by
      have h35 := fctInnerY_mem_35 hc1 hu; exact ⟨h35.1, by linarith only [h35.2]⟩
    have hV_comp : ContinuousOn (fun u => V (fctInnerY c u)) (Icc 0 (fctUc c)) :=
      hg.hjets_V.1.continuousOn.comp hY_cont.continuousOn hY_maps36
    have hVY_pos : ∀ u ∈ Icc 0 (fctUc c), 0 < V (fctInnerY c u) := fun u hu => by
      have h0 := (hg.hjets_V.2 0 (by norm_num) (fctInnerY c u) (hY_maps36 hu)).trans hg.hKV_small
      rw [iteratedDerivWithin_zero] at h0
      have h106 : (1.06 : ℝ) ≤ (12 / π ^ 2) ^ (1 / 3 : ℝ) := warpTauStar_ge
      linarith only [(abs_le.mp h0).1, h106]
    have hRreg_cont : ContinuousOn (hhatMidRreg K4 c L α) (Icc 0 (fctUc c)) := by
      unfold hhatMidRreg
      refine ContinuousOn.mul ?_ ?_
      · exact (Continuous.cpow (by fun_prop) continuous_const fun u => Or.inl (by simpa using hρ_pos)).continuousOn
      · refine ContinuousOn.cpow ?_ continuousOn_const fun u _ => Or.inl (by simpa using hρ_pos)
        exact continuousOn_const.add
          ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.mul (hV_comp.div_const (V 0)))).mul continuousOn_const)
    have hRsm_cont : ContinuousOn (hhatMidRsm K4 c L α) (Icc 0 (fctUc c)) := by
      unfold hhatMidRsm
      exact (hV_comp.div_const (V 0)).rpow_const fun u hu => Or.inl (div_pos (hVY_pos u hu) hV0_pos).ne'
    have hRcusp_cont : ContinuousOn (hhatMidRcusp K4 c L α) (Icc 0 (fctUc c)) :=
      hRreg_cont.sub (Complex.continuous_ofReal.comp_continuousOn hRsm_cont)
    -- Reuse `hSmAmp_cont` factors
    set S := concreteBoxSK .ce K4 (-1) c
    set q := (concreteEll1 (-1) c L, (1 : ℝ), α)
    obtain ⟨_, _, _, hSΩ, _, _, _, _, _, _⟩ := concreteBox_specK .ce hvalid
    have hqΩ : q ∈ S.Ω := by rw [hSΩ]; exact concreteEll1_mem_OmT hc0 (pbellMin_posK .ce).le hg.hp_dom
    have hO : IsOpen (S.Ω ×ˢ Yint) := S.hΩ.prod isOpen_Ioo
    have hSV_cd : ContDiffOn ℝ 16 S.V (S.Ω ×ˢ Yint) := (S.V_jc (by norm_num : (4 : ℝ) ≤ 4)).1
    have hY_mapsO : MapsTo (fun u => (q, fctInnerY c u)) (Icc 0 (fctUc c)) (S.Ω ×ˢ Yint) := fun u hu => by
      have h35 := fctInnerY_mem_35 hc1 hu; exact ⟨hqΩ, by linarith only [h35.1], by linarith only [h35.2]⟩
    have hfderiv_cont : ContinuousOn (fun u => fderiv ℝ S.V (q, fctInnerY c u) (0, 1)) (Icc 0 (fctUc c)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ × ℝ × ℝ), (1 : ℝ))).continuous.comp_continuousOn
        ((hSV_cd.continuousOn_fderiv_of_isOpen hO (by norm_num)).comp
          (continuousOn_const.prodMk hY_cont.continuousOn) hY_mapsO)
    have hTr_cont : ContinuousOn (hhatMidTderivRatio K4 c L α) (Icc 0 (fctUc c)) := by
      unfold hhatMidTderivRatio
      exact (hV_comp.add ((continuousOn_const.mul hY_cont.continuousOn).mul hfderiv_cont)).div_const (V 0)
    have hT_cont : ContinuousOn (fctInnerT c V) (Icc 0 (fctUc c)) :=
      ((continuous_const.mul continuous_id).continuousOn).mul hV_comp
    have hexpR_cont : ContinuousOn (fun u => Real.exp (ρ * u ^ 2 / 4)) (Icc 0 (fctUc c)) :=
      (by fun_prop : Continuous fun u => Real.exp (ρ * u ^ 2 / 4)).continuousOn
    exact ((((Complex.continuous_ofReal.comp_continuousOn hchi_cont).mul hker_cont.continuousOn).mul
      hexp_cont.continuousOn).mul hRcusp_cont).mul
      ((Complex.continuous_ofReal.comp_continuousOn (hexpR_cont.mul hTr_cont)).mul
        (hSm_cont.comp_continuousOn hT_cont))
  have hint_cusp : IntegrableOn (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
      Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * hhatMidRcusp K4 c L α u *
      (((Real.exp (ρ * u ^ 2 / 4) * hhatMidTderivRatio K4 c L α u : ℝ) : ℂ) *
        hhatSmoothAmp K4 c L1 α (fctInnerT c V u))) (Ioo 0 (fctUc c)) :=
    hcusp_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hphase_eq : hhatPhaseInt K4 c L1 α L =
      ((Real.sqrt T'0 : ℝ) : ℂ) * hhatMidChartInt K4 c L1 α L +
      ((Real.sqrt T'0 : ℝ) : ℂ) * hhatMidCuspInt K4 c L1 α L +
      outerTailInt .ce K4 (-1) c L1 α L (hhatMacAmp K4 c L1 α) := by
    change warpPhaseIntegralAmp .ce K4 (-1) c L1 α L (hhatMacAmp K4 c L1 α) = _
    rw [hsplit]
    congr 1
    unfold hhatMidChartInt hhatMidCuspInt
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (hint_sm.const_mul _) (hint_cusp.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
    set T'u : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) *
      (V (fctInnerY c u) + 2 * fctInnerY c u *
        fderiv ℝ (concreteBoxSK .ce K4 (-1) c).V ((concreteEll1 (-1) c L, (1 : ℝ), α), fctInnerY c u) (0, 1))
    have hfac := hhatMid_integrand_factor (K4 := K4) (c := c) (L1 := L1) (α := α) (L := L) (u := u) hc0 hV0_pos
    change ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-(û * u + u ^ 3 / 12) - π / 4 : ℝ) : ℂ)) *
        hhatMacAmp K4 c L1 α (fctInnerT c V u) * ((T'u : ℝ) : ℂ) = _
    calc ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((-(û * u + u ^ 3 / 12) - π / 4 : ℝ) : ℂ)) *
          hhatMacAmp K4 c L1 α (fctInnerT c V u) * ((T'u : ℝ) : ℂ)
        = ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((-(û * u + u ^ 3 / 12) - π / 4 : ℝ) : ℂ)) *
              hhatMacAmp K4 c L1 α (fctInnerT c V u) * ((T'u : ℝ) : ℂ)) := by ring
      _ = ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
            (((Real.sqrt T'0 : ℝ) : ℂ) * hhatKer ρ u *
                Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * hhatMidSmAmp K4 c L1 α L u +
              ((Real.sqrt T'0 : ℝ) : ℂ) * hhatKer ρ u *
                Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * hhatMidRcusp K4 c L α u *
                (((Real.exp (ρ * u ^ 2 / 4) * hhatMidTderivRatio K4 c L α u : ℝ) : ℂ) *
                  hhatSmoothAmp K4 c L1 α (fctInnerT c V u))) := by rw [hfac]
      _ = _ := by ring
  -- Combine with `hhatWarpC_eq_phaseInt`
  have hW_re : (hhatWarpC h c L).re =
      (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * (hhatPhaseInt K4 c L1 α L).re := by
    rw [hconj hc_conj, Complex.ofReal_re]
    field_simp [Real.pi_ne_zero]; ring
  have hpre_prod : (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt T'0 = hhatMidPrefac K4 c L α := by
    have hsqT0 : Real.sqrt T'0 = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * Real.sqrt (V 0) := by
      dsimp only [T'0]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        Real.sqrt_eq_rpow (c ^ _), ← Real.rpow_mul hc0.le]
      norm_num
    have hc23 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ)) = c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    unfold hhatMidPrefac
    rw [hsqT0]
    calc (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * Real.sqrt (V 0))
        = (π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ))) * Real.sqrt (V 0) := by ring
      _ = (π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * Real.sqrt (V 0) := by rw [hc23]
  have hre_decomp : (hhatWarpC h c L).re =
      hhatMidPrefac K4 c L α * (hhatMidChartInt K4 c L1 α L).re +
      hhatMidPrefac K4 c L α * (hhatMidCuspInt K4 c L1 α L).re +
      (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) *
        (outerTailInt .ce K4 (-1) c L1 α L (hhatMacAmp K4 c L1 α)).re := by
    rw [hW_re, hphase_eq, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    linear_combination ((hhatMidChartInt K4 c L1 α L).re + (hhatMidCuspInt K4 c L1 α L).re) * hpre_prod
  -- Outer tail bound `≤ C_out * c^{-5/2}` (from `c^{-29/8} ≤ c^{-5/2}`)
  have hout_final : |(π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) *
      (outerTailInt .ce K4 (-1) c L1 α L (hhatMacAmp K4 c L1 α)).re| ≤ C_out * c ^ (-(5 / 2 : ℝ)) := by
    have hpre_nn : 0 ≤ (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) := by positivity
    have hre_le : |(outerTailInt .ce K4 (-1) c L1 α L (hhatMacAmp K4 c L1 α)).re| ≤
        ‖outerTailInt .ce K4 (-1) c L1 α L (hhatMacAmp K4 c L1 α)‖ := Complex.abs_re_le_norm _
    have hc298 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(25 / 8 : ℝ)) ≤ c ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    rw [abs_mul, abs_of_nonneg hpre_nn]
    calc (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * |(outerTailInt .ce K4 (-1) c L1 α L (hhatMacAmp K4 c L1 α)).re|
        ≤ (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * (C_tail * c ^ (-(25 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hre_le.trans hout_bd) hpre_nn
      _ = C_out * (c ^ (-(1 / 2 : ℝ)) * c ^ (-(25 / 8 : ℝ))) := by dsimp only [C_out]; ring
      _ ≤ C_out * c ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hc298 hCout0
  have hcusp_final := hhatMidCusp_norm_le hvalid hg.hp_dom hc1 hg.hKV_small hg.hjets_V hg.heq_V
    hg.hV0_lo hg.hV0_hi hC0 hSm_bd
  exact ⟨hg, hsm0 hc_sm0 hV0_pos, hchi_cont, hSmAmp_cont, hre_decomp, hcusp_final, hout_final⟩

/-- info: 'FormalResearch.SignUncertainty.warpPhaseInt_chart_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms warpPhaseInt_chart_split

/-- info: 'FormalResearch.SignUncertainty.hhatMid_bleistein_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatMid_bleistein_split

/-- info: 'FormalResearch.SignUncertainty.hhatMid_chart_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatMid_chart_pullback

end FormalResearch.SignUncertainty


