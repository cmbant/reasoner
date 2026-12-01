/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatMidRemCore
public import FormalResearch.SignUncertainty.FctWarpWinJ1K

/-!
# Two-scale chart jets (`V`, `R_sm`, `T'/T'(0)`, `τ²`, `e^{w/V(0)}`) on the `ĥ` middle band

This module proves that the CFU chart coordinate `U_V(w) = S.V((ell, 1, α), w / τ₁²)`
(for `kind = .ce`, `w = s²`) decomposes as `V₀(w) + δV(w)` where:
* `V₀(w) = S.V((ell, 0, α), w / τ₁²) = S_rs.V(p_rs, w / r_*²)` (`V_scale_eq_ce`) has uniform `O(1)`
  `w`-derivatives of orders `0..4`;
* `δV(w) = S.V((ell, 1, α), w / τ₁²) - S.V((ell, 0, α), w / τ₁²)` satisfies
  `|∂_w^k δV(w)| ≤ C τ₁^{3 - 2k}` for `k = 0..4` on `w ∈ Icc 0 (3.5 * τ₁²)` via `win_dj_propsK .ce`
  and `ChartSetup.V_diff_jets`.

From `hhatMid_chartV_jets` we deduce `MidCompJet` bounds (`hhatMid_chart_factors_jet`) for all
chart-level multipliers appearing in `hhatMidSmAmpS(s)`: `U_V(w)`, `w * U_V'(w)`,
`(U_V(w) / U_V(0))^{-1/2}`, `(U_V(w) + 2 w U_V'(w)) / U_V(0)`, `z(w) = w * U_V(w)²`, and
`e^{w / U_V(0)}`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctSymA FormalResearch.SignUncertainty.CtCfu

namespace FormalResearch.SignUncertainty

/-! ### 1. Exact rescaling identity `S_rs.V (p_rs, lam * Y) = S.V (q0, Y)` -/

/-- Rescaling uniqueness of `ChartSetup.V` under `(ℓ, z) ↦ (λ ℓ, λ z)` for `λ = τ₁^2 / r_*^2`
(extracting the internal `hV_scale` identity of `FctInnerJ0Scale.Jfun_scale_eq`). -/
lemma chartV_scale_eq {r_star : ℝ} (hr_pos : 0 < r_star)
    {θt : ℝ → ℝ} {S_rs : ChartSetup (ℝ × ℝ)}
    (hSrs_Ω : S_rs.Ω = fctOmegaRs) (hSrs_ℓ : S_rs.ℓ = Prod.fst)
    (hSrs_r : S_rs.r = fctRrs r_star θt) (h15rs : 15 * S_rs.ε ≤ 1 / 2)
    {K4 τ₁ : ℝ} (hτ₁_pos : 0 < τ₁)
    {T : CfuTheta} {S : ChartSetup (ℝ × ℝ × ℝ)}
    (hTmt : T.mt = concreteMt) (hTθt : T.θt = θt)
    (hSℓ : S.ℓ = fun p => p.1) (hSr : S.r = T.r τ₁ K4)
    {ell1 α : ℝ} (hq0 : (ell1, 0, α) ∈ S.Ω)
    (hlam_pos : 0 < τ₁ ^ 2 / r_star ^ 2) (hlam_16 : τ₁ ^ 2 / r_star ^ 2 ≤ 1 / 6)
    (hprs : (τ₁ ^ 2 / r_star ^ 2 * ell1, τ₁ ^ 4 / r_star ^ 2) ∈ fctOmegaRs)
    (hR_small : ∀ z ∈ Ioo (-1 : ℝ) 6, |(τ₁ ^ 2 / r_star ^ 2)⁻¹ * S.R ((ell1, 0, α), z)| < 1 / 50) :
    ∀ Y ∈ Yint, (τ₁ ^ 2 / r_star ^ 2) * Y ∈ Yint →
      S.V ((ell1, 0, α), Y) =
        S_rs.V ((τ₁ ^ 2 / r_star ^ 2 * ell1, τ₁ ^ 4 / r_star ^ 2), (τ₁ ^ 2 / r_star ^ 2) * Y) := by
  let lam : ℝ := τ₁ ^ 2 / r_star ^ 2
  let q0 : ℝ × ℝ × ℝ := (ell1, 0, α)
  let p_rs : ℝ × ℝ := (lam * ell1, τ₁ ^ 4 / r_star ^ 2)
  have hp_rs : p_rs ∈ S_rs.Ω := hSrs_Ω ▸ hprs
  have hz_map : ∀ z ∈ Ioo (-1 : ℝ) 6, lam * z ∈ Ioo (-1 : ℝ) 6 := fun z hz =>
    ⟨by nlinarith only [hlam_pos, hlam_16, hz.1], by nlinarith only [hlam_pos, hlam_16, hz.2]⟩
  have hr_scale : ∀ z : ℝ, S_rs.r (p_rs, lam * z) = lam * S.r (q0, z) := fun z => by
    simp only [hSrs_r, hSr, fctRrs, CfuTheta.r, hTmt, hTθt, q0, p_rs, lam]
    field_simp [hr_pos.ne']
    ring
  have hrz_scale : ∀ z ∈ Ioo (-1 : ℝ) 6,
      fderiv ℝ S_rs.r (p_rs, lam * z) (0, 1) = fderiv ℝ S.r (q0, z) (0, 1) := by
    intro z hz
    have hO : IsOpen (S.Ω ×ˢ Ioo (-1 : ℝ) 6) := S.hΩ.prod isOpen_Ioo
    have hOrs : IsOpen (S_rs.Ω ×ˢ Ioo (-1 : ℝ) 6) := S_rs.hΩ.prod isOpen_Ioo
    have hqz : (q0, z) ∈ S.Ω ×ˢ Ioo (-1 : ℝ) 6 := ⟨hq0, hz⟩
    have hf1 := ((S.hr.1.contDiffAt (hO.mem_nhds hqz)).differentiableAt (by norm_num)).hasFDerivAt
    have hd1 : HasDerivAt (fun w => S.r (q0, w)) (fderiv ℝ S.r (q0, z) (0, 1)) z :=
      hf1.comp_hasDerivAt z (by simpa using (hasDerivAt_const z q0).prodMk (hasDerivAt_id z))
    have hprsz : (p_rs, lam * z) ∈ S_rs.Ω ×ˢ Ioo (-1 : ℝ) 6 := ⟨hp_rs, hz_map z hz⟩
    have hf2 := ((S_rs.hr.1.contDiffAt (hOrs.mem_nhds hprsz)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun w => (p_rs, lam * w)) ((0 : ℝ × ℝ), lam) z :=
      (hasDerivAt_const z p_rs).prodMk (((hasDerivAt_id z).const_mul lam).congr_deriv (mul_one _))
    have hd2 : HasDerivAt (fun w => S_rs.r (p_rs, lam * w))
        (lam * fderiv ℝ S_rs.r (p_rs, lam * z) (0, 1)) z := by
      have hc := hf2.comp_hasDerivAt z h2
      have hsm : ((0 : ℝ × ℝ), lam) = lam • ((0 : ℝ × ℝ), (1 : ℝ)) := by simp
      rw [hsm, map_smul, smul_eq_mul] at hc
      exact hc
    have hval := hd2.unique ((hd1.const_mul lam).congr_of_eventuallyEq (Eventually.of_forall fun w => hr_scale w))
    exact mul_left_cancel₀ hlam_pos.ne' hval
  have hB_scale : S_rs.B p_rs = lam * S.B q0 := by
    obtain ⟨hB0_mem, hB0_eq⟩ := S.out.2.1 q0 hq0
    obtain ⟨hBrs_mem, hBrs_eq⟩ := S_rs.out.2.1 p_rs hp_rs
    let f : ℝ → ℝ := fun b => π ^ 2 / 12 * b - p_rs.1 - rhoF S_rs.r (p_rs, b)
    have hf_rs : f (S_rs.B p_rs) = 0 := by dsimp only [f]; rw [← hSrs_ℓ]; exact hBrs_eq
    have hf_0 : f (lam * S.B q0) = 0 := by
      dsimp only [f, rhoF]
      rw [hr_scale (S.B q0), hrz_scale (S.B q0) hB0_mem]
      rw [hSℓ] at hB0_eq
      dsimp only [p_rs, q0] at hB0_eq ⊢
      have heq : π ^ 2 / 12 * (lam * S.B q0) - lam * ell1 -
            (lam * S.r (q0, S.B q0) + 2 * (lam * S.B q0 * fderiv ℝ S.r (q0, S.B q0) (0, 1))) =
          lam * (π ^ 2 / 12 * S.B q0 - ell1 - rhoF S.r (q0, S.B q0)) := by
        dsimp only [rhoF, q0]; ring
      rw [heq, hB0_eq, mul_zero]
    have hOrs : IsOpen (S_rs.Ω ×ˢ Ioo (-1 : ℝ) 6) := S_rs.hΩ.prod isOpen_Ioo
    have hp_emb : ContDiffOn ℝ 18 (fun w : ℝ => (p_rs, w)) (Ioo (-1 : ℝ) 6) := by fun_prop
    have h17 := (S_rs.hr.succ_fderiv hOrs).clm_apply_const hOrs.uniqueDiffOn ((0 : ℝ × ℝ), (1 : ℝ))
    have hrho_cd : ContDiffOn ℝ 1 (fun w => rhoF S_rs.r (p_rs, w)) (Ioo (-1 : ℝ) 6) := by
      have hr_w := S_rs.hr.1.comp hp_emb fun w hw => ⟨hp_rs, hw⟩
      have hfd_w := h17.1.comp (hp_emb.of_le (by norm_num : (17 : WithTop ℕ∞) ≤ 18)) fun w hw => ⟨hp_rs, hw⟩
      refine ((hr_w.of_le (by norm_num)).add (contDiffOn_const.mul (contDiffOn_id.mul (hfd_w.of_le (by norm_num))))).congr
        fun _ _ => rfl
    have hf_mono : StrictMonoOn f (Ioo (-1 : ℝ) 6) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 6)
      · exact ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).sub hrho_cd.continuousOn
      · intro w hw
        rw [interior_Ioo] at hw
        have hq : (p_rs, w) ∈ S_rs.Ω ×ˢ Ioo (-1 : ℝ) 6 := ⟨hp_rs, hw⟩
        have hdr : HasDerivAt (fun t => S_rs.r (p_rs, t)) (fderiv ℝ S_rs.r (p_rs, w) (0, 1)) w :=
          (((S_rs.hr.1.contDiffAt (hOrs.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt
            w (by simpa using (hasDerivAt_const w p_rs).prodMk (hasDerivAt_id w))
        have hd2 : HasDerivAt (fun t => fderiv ℝ S_rs.r (p_rs, t) (0, 1))
            (fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, w) (0, 1)) w :=
          (((h17.1.contDiffAt (hOrs.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt
            w (by simpa using (hasDerivAt_const w p_rs).prodMk (hasDerivAt_id w))
        have htot : HasDerivAt f
            (π ^ 2 / 12 - (fderiv ℝ S_rs.r (p_rs, w) (0, 1) +
              2 * (1 * fderiv ℝ S_rs.r (p_rs, w) (0, 1) +
                w * fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, w) (0, 1)))) w := by
          have hd0 := (((hasDerivAt_id w).const_mul (π ^ 2 / 12)).sub_const p_rs.1).sub
            (hdr.add (((hasDerivAt_id w).mul hd2).const_mul 2))
          refine (hd0.congr_deriv (by dsimp; ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
          dsimp only [f, rhoF]; rfl
        rw [htot.deriv]
        have hb1 : |fderiv ℝ S_rs.r (p_rs, w) (0, 1)| ≤ S_rs.ε := by
          have hbd := S_rs.hr.2 1 (by norm_num) (p_rs, w) hq
          rw [norm_iteratedFDerivWithin_one _ (hOrs.uniqueDiffOn _ hq), fderivWithin_of_isOpen hOrs hq] at hbd
          calc |fderiv ℝ S_rs.r (p_rs, w) (0, 1)| = ‖fderiv ℝ S_rs.r (p_rs, w) (0, 1)‖ := Real.norm_eq_abs _
            _ ≤ ‖fderiv ℝ S_rs.r (p_rs, w)‖ * ‖((0 : ℝ × ℝ), (1 : ℝ))‖ := (fderiv ℝ _ _).le_opNorm _
            _ ≤ S_rs.ε * 1 := mul_le_mul hbd (by simp [Prod.norm_def]) (norm_nonneg _) S_rs.hε
            _ = S_rs.ε := mul_one _
        have hb2 : |fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, w) (0, 1)| ≤ S_rs.ε := by
          have hbd := h17.2 1 (by norm_num) (p_rs, w) hq
          rw [norm_iteratedFDerivWithin_one _ (hOrs.uniqueDiffOn _ hq), fderivWithin_of_isOpen hOrs hq] at hbd
          have hn1 : ‖((0 : ℝ × ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [hn1, one_mul] at hbd
          calc |fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, w) (0, 1)|
              = ‖fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, w) (0, 1)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, w)‖ * ‖((0 : ℝ × ℝ), (1 : ℝ))‖ :=
                (fderiv ℝ _ _).le_opNorm _
            _ ≤ S_rs.ε * 1 := mul_le_mul hbd (le_of_eq hn1) (norm_nonneg _) S_rs.hε
            _ = S_rs.ε := mul_one _
        have hw6 : |w| ≤ 6 := by rw [abs_le]; constructor <;> linarith only [hw.1, hw.2]
        have hrho_le : |fderiv ℝ S_rs.r (p_rs, w) (0, 1) + 2 * (1 * fderiv ℝ S_rs.r (p_rs, w) (0, 1) +
              w * fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, w) (0, 1))| ≤ 1 / 2 := by
          calc |fderiv ℝ S_rs.r (p_rs, w) (0, 1) + 2 * (1 * fderiv ℝ S_rs.r (p_rs, w) (0, 1) +
                  w * fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, w) (0, 1))|
              = |3 * fderiv ℝ S_rs.r (p_rs, w) (0, 1) +
                  2 * w * fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, w) (0, 1)| := by congr 1; ring
            _ ≤ |3 * fderiv ℝ S_rs.r (p_rs, w) (0, 1)| +
                  |2 * w * fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, w) (0, 1)| := abs_add_le _ _
            _ = 3 * |fderiv ℝ S_rs.r (p_rs, w) (0, 1)| + 2 * |w| *
                  |fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, w) (0, 1)| := by
                rw [abs_mul, abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num, show |(2 : ℝ)| = 2 by norm_num]
            _ ≤ 3 * S_rs.ε + 2 * 6 * S_rs.ε := by gcongr
            _ = 15 * S_rs.ε := by ring
            _ ≤ 1 / 2 := h15rs
        have hpi2 : (9.8 : ℝ) < π ^ 2 := by nlinarith only [Real.pi_gt_d2]
        linarith only [(abs_le.mp hrho_le).2, hpi2]
    exact hf_mono.injOn hBrs_mem (hz_map (S.B q0) hB0_mem) (hf_rs.trans hf_0.symm)
  have hd_scale : S_rs.d p_rs = S.d q0 := by
    obtain ⟨hd0_pos, hd0_cube⟩ := S.out.2.2.2.1 q0 hq0
    obtain ⟨hdrs_pos, hdrs_cube⟩ := S_rs.out.2.2.2.1 p_rs hp_rs
    have hB0_mem := (S.out.2.1 q0 hq0).1
    rw [hB_scale, hrz_scale (S.B q0) hB0_mem] at hdrs_cube
    exact pow_left_inj₀ hdrs_pos.le hd0_pos.le (by norm_num : 3 ≠ 0) |>.mp (hdrs_cube.trans hd0_cube.symm)
  have hrzz_scale : ∀ z ∈ Ioo (-1 : ℝ) 6,
      fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, lam * z) (0, 1) =
        lam⁻¹ * fderiv ℝ (fun x => fderiv ℝ S.r x (0, 1)) (q0, z) (0, 1) := by
    intro z hz
    have hO : IsOpen (S.Ω ×ˢ Ioo (-1 : ℝ) 6) := S.hΩ.prod isOpen_Ioo
    have hOrs : IsOpen (S_rs.Ω ×ˢ Ioo (-1 : ℝ) 6) := S_rs.hΩ.prod isOpen_Ioo
    have h17 := (S.hr.succ_fderiv hO).clm_apply_const hO.uniqueDiffOn ((0 : ℝ × ℝ × ℝ), (1 : ℝ))
    have h17rs := (S_rs.hr.succ_fderiv hOrs).clm_apply_const hOrs.uniqueDiffOn ((0 : ℝ × ℝ), (1 : ℝ))
    have hqz : (q0, z) ∈ S.Ω ×ˢ Ioo (-1 : ℝ) 6 := ⟨hq0, hz⟩
    have hd1 : HasDerivAt (fun w => fderiv ℝ S.r (q0, w) (0, 1))
        (fderiv ℝ (fun x => fderiv ℝ S.r x (0, 1)) (q0, z) (0, 1)) z :=
      (((h17.1.contDiffAt (hO.mem_nhds hqz)).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt
        z ((hasDerivAt_const z q0).prodMk (hasDerivAt_id z))
    have hd2 : HasDerivAt (fun w => fderiv ℝ S_rs.r (p_rs, lam * w) (0, 1))
        (lam * fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, lam * z) (0, 1)) z := by
      have hprsz : (p_rs, lam * z) ∈ S_rs.Ω ×ˢ Ioo (-1 : ℝ) 6 := ⟨hp_rs, hz_map z hz⟩
      have hf2 := ((h17rs.1.contDiffAt (hOrs.mem_nhds hprsz)).differentiableAt (by norm_num)).hasFDerivAt
      have h2 : HasDerivAt (fun w => (p_rs, lam * w)) ((0 : ℝ × ℝ), lam) z :=
        (hasDerivAt_const z p_rs).prodMk (((hasDerivAt_id z).const_mul lam).congr_deriv (mul_one _))
      have hc := hf2.comp_hasDerivAt z h2
      have hsm : ((0 : ℝ × ℝ), lam) = lam • ((0 : ℝ × ℝ), (1 : ℝ)) := by simp
      rw [hsm, map_smul, smul_eq_mul] at hc
      exact hc
    have hev : (fun w => fderiv ℝ S_rs.r (p_rs, lam * w) (0, 1)) =ᶠ[𝓝 z]
        fun w => fderiv ℝ S.r (q0, w) (0, 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw using hrz_scale w hw
    have hval := hd2.unique (hd1.congr_of_eventuallyEq hev)
    exact ((inv_mul_eq_iff_eq_mul₀ hlam_pos.ne').mpr hval.symm).symm
  have hhad_scale : ∀ z ∈ Ioo (-1 : ℝ) 6,
      hadH S_rs.r S_rs.B (p_rs, lam * z) = lam⁻¹ * hadH S.r S.B (q0, z) := by
    intro z hz
    have hB0_mem := (S.out.2.1 q0 hq0).1
    have hconv : Convex ℝ (Ioo (-1 : ℝ) 6) := convex_Ioo (-1) 6
    have heq : ∀ σ ∈ Icc (0 : ℝ) 1,
        (1 - σ) * fderiv ℝ (fun x => fderiv ℝ S_rs.r x (0, 1)) (p_rs, S_rs.B p_rs + σ * (lam * z - S_rs.B p_rs)) (0, 1) =
          lam⁻¹ * ((1 - σ) * fderiv ℝ (fun x => fderiv ℝ S.r x (0, 1)) (q0, S.B q0 + σ * (z - S.B q0)) (0, 1)) := by
      intro σ hσ
      have hmid : S.B q0 + σ * (z - S.B q0) ∈ Ioo (-1 : ℝ) 6 := hconv.add_smul_sub_mem hB0_mem hz hσ
      rw [hB_scale, show lam * S.B q0 + σ * (lam * z - lam * S.B q0) = lam * (S.B q0 + σ * (z - S.B q0)) by ring,
        hrzz_scale _ hmid]
      ring
    unfold hadH
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc heq, MeasureTheory.integral_const_mul]
  have hR_scale : ∀ z ∈ Ioo (-1 : ℝ) 6, S_rs.R (p_rs, lam * z) = lam⁻¹ * S.R (q0, z) := by
    intro z hz
    have hzd := hz_map z hz
    have hBrs_mem := (S_rs.out.2.1 p_rs hp_rs).1
    have h1 := S_rs.out.2.2.2.2.2.1 (p_rs, lam * z) ⟨hp_rs, hzd⟩
    have h0 := S.out.2.2.2.2.2.1 (q0, z) ⟨hq0, hz⟩
    let H0 := hadH S_rs.r S_rs.B (p_rs, lam * z)
    let d0 := S_rs.d p_rs
    let z0 := lam * z
    let B0 := S_rs.B p_rs
    let G : ℝ → ℝ := fun t => H0 + t * (d0 ^ 2 + d0 * z0 * t + 1 / 3 * z0 * (z0 - B0) * t ^ 2)
    have hG1 : G (S_rs.R (p_rs, lam * z)) = 0 := h1.2
    have hG2 : G (lam⁻¹ * S.R (q0, z)) = 0 := by
      dsimp only [G, H0, d0, z0, B0]
      rw [hhad_scale z hz, hd_scale, hB_scale]
      have halg : lam⁻¹ * hadH S.r S.B (q0, z) + lam⁻¹ * S.R (q0, z) *
          (S.d q0 ^ 2 + S.d q0 * (lam * z) * (lam⁻¹ * S.R (q0, z)) +
            1 / 3 * (lam * z) * (lam * z - lam * S.B q0) * (lam⁻¹ * S.R (q0, z)) ^ 2) =
          lam⁻¹ * (hadH S.r S.B (q0, z) + S.R (q0, z) *
            (S.d q0 ^ 2 + S.d q0 * z * S.R (q0, z) + 1 / 3 * z * (z - S.B q0) * S.R (q0, z) ^ 2)) := by
        dsimp only [lam]; field_simp [hτ₁_pos.ne', hr_pos.ne']
      rw [halg, h0.2, mul_zero]
    have hG_mono : StrictMonoOn G (Ioo (-(1 / 50 : ℝ)) (1 / 50)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      · exact Continuous.continuousOn (by fun_prop)
      · intro t ht
        rw [interior_Ioo] at ht
        have hd_dev : |d0 - dStar| ≤ 1 / 100 := S_rs.d_dev hp_rs
        have hz_6 : |z0| < 6 := by rw [abs_lt]; constructor <;> linarith only [hzd.1, hzd.2]
        have hzB : |z0 - B0| < 7 := by rw [abs_lt]; constructor <;> linarith only [hzd.1, hzd.2, hBrs_mem.1, hBrs_mem.2]
        have ht_50 : |t| < 1 / 50 := abs_lt.mpr ht
        have hpos := Rcoef_pos hd_dev hz_6 hzB ht_50
        have hder : HasDerivAt G (d0 ^ 2 + 2 * d0 * z0 * t + z0 * (z0 - B0) * t ^ 2) t := by
          have : G = fun s => H0 + d0 ^ 2 * s + d0 * z0 * s ^ 2 + 1 / 3 * z0 * (z0 - B0) * s ^ 3 := by
            ext s; dsimp only [G]; ring
          rw [this]
          have hd1 := ((hasDerivAt_const t H0).add ((hasDerivAt_id t).const_mul (d0 ^ 2))).add
            ((hasDerivAt_pow 2 t).const_mul (d0 * z0))
          have hd2 := hd1.add ((hasDerivAt_pow 3 t).const_mul (1 / 3 * z0 * (z0 - B0)))
          exact hd2.congr_deriv (by ring)
        rw [hder.deriv]; linarith only [hpos]
    exact hG_mono.injOn (abs_lt.mp h1.1) (abs_lt.mp (hR_small z hz)) (hG1.trans hG2.symm)
  have hD_scale : ∀ z ∈ Ioo (-1 : ℝ) 6, S_rs.D (p_rs, lam * z) = S.D (q0, z) := by
    intro z hz
    simp only [ChartSetup.D, Dfun, hB_scale, hd_scale, hR_scale z hz]
    dsimp only [lam]; field_simp [hτ₁_pos.ne', hr_pos.ne']
  have hZ_scale : ∀ Y ∈ Yint, lam * Y ∈ Yint → S_rs.Z (p_rs, lam * Y) = lam * S.Z (q0, Y) := by
    intro Y hY hYlam
    have hZ0_mem : S.Z (q0, Y) ∈ Ioo (-1 : ℝ) 6 := S.Z_mem ⟨hq0, hY⟩
    have hZrs_mem : S_rs.Z (p_rs, lam * Y) ∈ Ioo (-1 : ℝ) 6 := S_rs.Z_mem ⟨hp_rs, hYlam⟩
    let g : ℝ → ℝ := fun z => z * S_rs.D (p_rs, z) ^ 2
    have hg_rs : g (S_rs.Z (p_rs, lam * Y)) = lam * Y := S_rs.Z_D ⟨hp_rs, hYlam⟩
    have hg_0 : g (lam * S.Z (q0, Y)) = lam * Y := by
      dsimp only [g]
      rw [hD_scale (S.Z (q0, Y)) hZ0_mem, mul_assoc, S.Z_D ⟨hq0, hY⟩]
    have hg_mono : StrictMonoOn g (Ioo (-1 : ℝ) 6) := by
      have hOrs : IsOpen (S_rs.Ω ×ˢ Ioo (-1 : ℝ) 6) := S_rs.hΩ.prod isOpen_Ioo
      have hp_emb : ContDiffOn ℝ 1 (fun z : ℝ => (p_rs, z)) (Ioo (-1 : ℝ) 6) := by fun_prop
      have hD_cd : ContDiffOn ℝ 1 (fun z => S_rs.D (p_rs, z)) (Ioo (-1 : ℝ) 6) :=
        (((S_rs.out.2.2.2.2.2.2.1.1.add (contDiffOn_const (c := dStar))).of_le (by norm_num)).congr
          fun x _ => by simp).comp hp_emb fun z hz => ⟨hp_rs, hz⟩
      apply strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 6)
      · exact ContinuousOn.mul continuousOn_id (hD_cd.continuousOn.pow 2)
      · intro z hz
        rw [interior_Ioo] at hz
        have hq : (p_rs, z) ∈ S_rs.Ω ×ˢ Ioo (-1 : ℝ) 6 := ⟨hp_rs, hz⟩
        have hDf := ((S_rs.out.2.2.2.2.2.2.1.1.add (contDiffOn_const (c := dStar))).contDiffAt
          (hOrs.mem_nhds hq)).differentiableAt (by norm_num) |>.hasFDerivAt
        have hDz : HasDerivAt (fun w => S_rs.D (p_rs, w)) (fderiv ℝ S_rs.D (p_rs, z) (0, 1)) z := by
          have hc := hDf.comp_hasDerivAt z (by simpa using (hasDerivAt_const z p_rs).prodMk (hasDerivAt_id z))
          have hdf_eq : fderiv ℝ (fun q => Dfun S_rs.B S_rs.d S_rs.R q - dStar + dStar) (p_rs, z) =
              fderiv ℝ S_rs.D (p_rs, z) := by congr 1; ext q; simp [ChartSetup.D]
          rw [hdf_eq] at hc
          exact hc.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [ChartSetup.D])
        have hprod : HasDerivAt g (1 * S_rs.D (p_rs, z) ^ 2 +
            z * (2 * S_rs.D (p_rs, z) * fderiv ℝ S_rs.D (p_rs, z) (0, 1))) z := by
          have hp0 := (hasDerivAt_id z).mul (hDz.pow 2)
          exact (hp0.congr_deriv (by simp)).congr_of_eventuallyEq
            (Eventually.of_forall fun w => by dsimp only [g]; simp)
        rw [hprod.deriv]
        have hyz := S_rs.Yz_pos hq
        linarith only [hyz]
    exact hg_mono.injOn hZrs_mem (hz_map (S.Z (q0, Y)) hZ0_mem) (hg_rs.trans hg_0.symm)
  intro Y hY hYlam
  have hqY : (q0, Y) ∈ S.Ω ×ˢ Yint := ⟨hq0, hY⟩
  have hZ0_mem := S.Z_mem hqY
  change S.V (q0, Y) = S_rs.V (p_rs, lam * Y)
  simp only [ChartSetup.V, hZ_scale Y hY hYlam, hD_scale (S.Z (q0, Y)) hZ0_mem]

/-! ### 2. Scaling helper for `iteratedDeriv` of `w ↦ φ (w / a)` -/

private lemma iteratedDeriv_comp_div_on {φ : ℝ → ℝ} {U V : Set ℝ} {a : ℝ} (n : ℕ)
    (hU : IsOpen U) (hV : IsOpen V) (_ha : 0 < a)
    (hφ : ContDiffOn ℝ n φ V) (hmaps : MapsTo (fun w => w / a) U V) :
    ∀ k ≤ n, ∀ w ∈ U, iteratedDeriv k (fun x => φ (x / a)) w = a⁻¹ ^ k * iteratedDeriv k φ (w / a) := by
  intro k hk
  induction k with
  | zero => intro w _; simp
  | succ k ih =>
    intro w hw
    have hev : iteratedDeriv k (fun x => φ (x / a)) =ᶠ[𝓝 w]
        fun x => a⁻¹ ^ k * iteratedDeriv k φ (x / a) := by
      filter_upwards [hU.mem_nhds hw] with x hx using ih (by omega) x hx
    have hφk : ContDiffOn ℝ (n - k : ℕ) (iteratedDeriv k φ) V := by
      clear ih hev
      induction k with
      | zero => simpa using hφ
      | succ m ihm =>
        have hprev := ihm (by omega)
        have hstep : ContDiffOn ℝ (n - (m + 1) : ℕ) (deriv (iteratedDeriv m φ)) V :=
          hprev.deriv_of_isOpen hV (by norm_cast; omega)
        have heq : deriv (iteratedDeriv m φ) = iteratedDeriv (m + 1) φ := by
          ext x; rw [iteratedDeriv_succ]
        rwa [heq] at hstep
    have hd_φ : HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ (w / a)) (w / a) := by
      rw [iteratedDeriv_succ]
      exact (((hφk.contDiffAt (hV.mem_nhds (hmaps hw))).of_le (by norm_cast; omega : ((1 : ℕ) : WithTop ℕ∞) ≤ ((n - k : ℕ) : WithTop ℕ∞))).differentiableAt (by norm_num)).hasDerivAt
    have hd_div : HasDerivAt (fun x : ℝ => x / a) a⁻¹ w := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id w).mul_const a⁻¹
    have hd_tot : HasDerivAt (fun x : ℝ => a⁻¹ ^ k * iteratedDeriv k φ (x / a))
        (a⁻¹ ^ k * (iteratedDeriv (k + 1) φ (w / a) * a⁻¹)) w :=
      (HasDerivAt.comp (h₂ := iteratedDeriv k φ) (h := fun x : ℝ => x / a) w hd_φ hd_div).const_mul (a⁻¹ ^ k)
    rw [iteratedDeriv_succ, hev.deriv_eq, hd_tot.deriv, pow_succ]; ring

/-- Slice jet bound: if `JC n (Ω ×ˢ V) F B` (`Ω, V` open), then for fixed `p ∈ Ω`,
`iteratedDeriv k (fun y => F (p, y)) y` is bounded by `B` for `k ≤ n`. -/
private lemma jc_slice_snd_iteratedDeriv_le {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {Ω : Set P} {V : Set ℝ} {F : P × ℝ → ℝ} {B : ℝ}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hF : JC n (Ω ×ˢ V) F B)
    {p : P} (hp : p ∈ Ω) :
    ContDiffOn ℝ n (fun y : ℝ => F (p, y)) V ∧
    ∀ k ≤ n, ∀ y ∈ V, |iteratedDeriv k (fun s : ℝ => F (p, s)) y| ≤ B := by
  have hO : IsOpen (Ω ×ˢ V) := hΩ.prod hV
  have hcd : ContDiffOn ℝ n (fun y : ℝ => F (p, y)) V :=
    hF.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨hp, hy⟩
  refine ⟨hcd, ?_⟩
  -- Induct on `k`: express `iteratedDeriv k (fun s => F (p, s)) y` via `iteratedFDeriv` applied to `((0, 1), ..., (0, 1))`
  have hiter : ∀ k ≤ n, ∀ y ∈ V,
      iteratedDeriv k (fun s : ℝ => F (p, s)) y =
        iteratedFDeriv ℝ k F (p, y) (fun _ => ((0 : P), (1 : ℝ))) := by
    intro k hk
    induction k with
    | zero => intro y _; simp [iteratedFDeriv_zero_apply]
    | succ k ih =>
      intro y hy
      have hev : iteratedDeriv k (fun s : ℝ => F (p, s)) =ᶠ[𝓝 y]
          fun s => iteratedFDeriv ℝ k F (p, s) (fun _ => ((0 : P), (1 : ℝ))) := by
        filter_upwards [hV.mem_nhds hy] with s hs using ih (by omega) s hs
      have hFk : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k F) (p, y) := by
        have hcat := hF.1.contDiffAt (hO.mem_nhds (show (p, y) ∈ Ω ×ˢ V from ⟨hp, hy⟩))
        exact (hcat.iteratedFDeriv_right (m := (1 : ℕ)) (by norm_cast; omega))
      have hEval : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k F (p, s) (fun _ => ((0 : P), (1 : ℝ))))
          (fderiv ℝ (iteratedFDeriv ℝ k F) (p, y) ((0 : P), (1 : ℝ)) (fun _ => ((0 : P), (1 : ℝ)))) y := by
        have h1 : HasFDerivAt (iteratedFDeriv ℝ k F) (fderiv ℝ (iteratedFDeriv ℝ k F) (p, y)) (p, y) :=
          (hFk.differentiableAt (by norm_num)).hasFDerivAt
        have h2 : HasDerivAt (fun s : ℝ => (p, s)) ((0 : P), (1 : ℝ)) y :=
          (hasDerivAt_const y p).prodMk (hasDerivAt_id y)
        have h3 := h1.comp_hasDerivAt y h2
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => P × ℝ) ℝ (fun _ => ((0 : P), (1 : ℝ)))).hasFDerivAt.comp_hasDerivAt y h3
      rw [iteratedDeriv_succ, hev.deriv_eq, hEval.deriv, iteratedFDeriv_succ_apply_left]
      rfl
  intro k hk y hy
  rw [hiter k hk y hy, ← Real.norm_eq_abs]
  have hb := hF.2 k hk (p, y) ⟨hp, hy⟩
  rw [iteratedFDerivWithin_of_isOpen k hO ⟨hp, hy⟩] at hb
  calc ‖iteratedFDeriv ℝ k F (p, y) (fun _ => ((0 : P), (1 : ℝ)))‖
      ≤ ‖iteratedFDeriv ℝ k F (p, y)‖ * ∏ _ : Fin k, ‖((0 : P), (1 : ℝ))‖ :=
        (iteratedFDeriv ℝ k F (p, y)).le_opNorm _
    _ = ‖iteratedFDeriv ℝ k F (p, y)‖ := by simp [Prod.norm_def]
    _ ≤ B := hb

/-! ### 3. Two-scale `C^4` jet bounds for `U_V(w) = S.V((ell, 1, α), w / τ₁²)` -/

/-- Rescaled `V₀` `C^4` jet bound via `r_rs_chart_exist` and `chartV_scale_eq`. -/
private lemma chartV0_jets_ce {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ C_V0 c_V0 : ℝ, 0 ≤ C_V0 ∧ 160000 ≤ c_V0 ∧ ∀ {c α ell : ℝ},
      c_V0 ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLimK .ce → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) → 0 ≤ ell → ell ≤ 13 / 5 →
      ∀ k ≤ 4, ∀ w ∈ Ioo (-(0.1 * (c ^ (-(1 / 4 : ℝ))) ^ 2)) (3.6 * (c ^ (-(1 / 4 : ℝ))) ^ 2),
        |iteratedDeriv k (fun x : ℝ => (concreteBoxSK .ce K4 (-1) c).V ((ell, (0 : ℝ), α), x / (c ^ (-(1 / 4 : ℝ))) ^ 2)) w| ≤ C_V0 := by
  obtain ⟨r_star, _, _, hr_pos, _, _, _, _, hr_cR, _, hSrs_all⟩ :=
    r_rs_chart_exist (pbM_nonnegK .ce) (by norm_num : (0 : ℝ) ≤ 2) (pbC0_nonnegK .ce)
  have hr2_pos : 0 < r_star ^ 2 := sq_pos_of_pos hr_pos
  obtain ⟨B_Vrs, hBVrs_eq, hBVrs_nn⟩ : ∃ B_Vrs : ℝ, B_Vrs = Φb 4 ∧ 0 ≤ B_Vrs :=
    ⟨Φb 4, rfl, Φb_nonneg 4⟩
  let r_inv4 : ℝ := max 1 ((r_star ^ 2)⁻¹ ^ 4)
  have hrinv_nn : 0 ≤ r_inv4 := le_trans zero_le_one (le_max_left _ _)
  have hrinv_k : ∀ k : ℕ, k ≤ 4 → (r_star ^ 2)⁻¹ ^ k ≤ r_inv4 := fun k hk => by
    rcases le_or_gt ((r_star ^ 2)⁻¹) 1 with hle | hgt
    · exact (pow_le_one₀ (by positivity) hle).trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ hgt.le hk).trans (le_max_right _ _)
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (160000 : ℝ) ≤ c ∧ (161 / r_star ^ 2) ^ 2 ≤ c ∧ 2 / r_star ^ 2 ≤ c ∧
      (13 / 5 / r_star ^ 2) * c ^ (-(1 / 2 : ℝ)) < 1 / 20 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and (eventually_ge_atTop _) ?_))
    have h0 : Tendsto (fun c : ℝ => (13 / 5 / r_star ^ 2) * c ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (13 / 5 / r_star ^ 2)
    exact h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.mp hc_ev
  refine ⟨r_inv4 * B_Vrs, max 160000 c_ev, mul_nonneg hrinv_nn hBVrs_nn, le_max_left _ _,
    fun {c α ell} hc hτ_lim hK4t hα hell0 hell_ub => ?_⟩
  obtain ⟨hc160, hc_r1, hc_r2, hprs_small⟩ := hc_ev c ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc160]
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  have hvalid : concreteBoxValidK .ce K4 (-1) c := ⟨hK4, hε, hc0, hτ_lim, hK4t⟩
  set T := concreteBoxTK .ce K4 (-1) c
  set S := concreteBoxSK .ce K4 (-1) c
  obtain ⟨hTM, hTmt, _, hSΩ, hSℓ, hSr, hSε, _, _, _⟩ := concreteBox_specK .ce hvalid
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ))
  have hτ₁_pos : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁_sq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hτ₁_4 : τ₁ ^ 4 = c⁻¹ := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num [Real.rpow_neg_one]
  set q0 : ℝ × ℝ × ℝ := (ell, (0 : ℝ), α)
  set U_w : Set ℝ := Ioo (-(0.1 * τ₁ ^ 2)) (3.6 * τ₁ ^ 2)
  have hα_om : |α| < 2 * τ₁ ^ 2 := by rw [hτ₁_sq]; linarith only [hα, Real.rpow_pos_of_pos hc0 (-(1 / 2 : ℝ))]
  have hq0_mem : q0 ∈ S.Ω := by
    rw [hSΩ]; exact ⟨⟨by linarith only [hell0], by linarith only [hell_ub]⟩,
      ⟨by norm_num, by norm_num⟩, by simpa [abs_lt] using hα_om⟩
  have hmaps_Y : MapsTo (fun w : ℝ => w / τ₁ ^ 2) U_w Yint := fun w hw => by
    constructor
    · rw [lt_div_iff₀ (sq_pos_of_pos hτ₁_pos)]; linarith only [hw.1, sq_pos_of_pos hτ₁_pos]
    · rw [div_lt_iff₀ (sq_pos_of_pos hτ₁_pos)]; linarith only [hw.2, sq_pos_of_pos hτ₁_pos]
  have hc_neg_half : c ^ (-(1 / 2 : ℝ)) ≤ r_star ^ 2 / 161 := by
    have hc_half : 161 / r_star ^ 2 ≤ c ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hc_r1
    rw [Real.rpow_neg hc0.le, inv_le_comm₀ (Real.rpow_pos_of_pos hc0 _) (by positivity)]
    simpa [inv_div] using hc_half
  have hsub30 : Ioo (-(1 / 30 : ℝ)) (1 / 30) ⊆ Ioo (-1 : ℝ) 6 := fun x hx =>
    ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have jc_30 : ∀ {g : ℝ → ℝ}, JC 18 (Ioo (-1 : ℝ) 6) g (pbMK .ce) →
      JC 18 (Ioo (-(1 / 30 : ℝ)) (1 / 30)) g (pbMK .ce) := fun {g} hg =>
    ⟨hg.1.mono hsub30, fun i hi x hx => by
      rw [iteratedFDerivWithin_of_isOpen (n := i) isOpen_Ioo hx,
        ← iteratedFDerivWithin_of_isOpen (n := i) isOpen_Ioo (hsub30 hx)]
      exact hg.2 i hi x (hsub30 hx)⟩
  obtain ⟨S_rs, hSrs_Ω, hSrs_ℓ, hSrs_r, h15rs, _, _, _⟩ :=
    hSrs_all (jc_30 (by rw [← hTM, ← hTmt]; exact T.jc_mt)) (jc_30 (by rw [← hTM]; exact T.jc_θt))
  let lam : ℝ := τ₁ ^ 2 / r_star ^ 2
  have hlam_pos : 0 < lam := div_pos (sq_pos_of_pos hτ₁_pos) hr2_pos
  have hlam_16 : lam ≤ 1 / 6 := by
    have h1 : τ₁ ^ 2 ≤ r_star ^ 2 / 161 := hτ₁_sq ▸ hc_neg_half
    dsimp only [lam]; rw [div_le_iff₀ hr2_pos]; linarith
  let p_rs : ℝ × ℝ := (lam * ell, τ₁ ^ 4 / r_star ^ 2)
  have hprs_mem : p_rs ∈ fctOmegaRs := by
    have hc4_lt : τ₁ ^ 4 / r_star ^ 2 < 1 := by
      rw [hτ₁_4, div_lt_one hr2_pos]
      have h1 : c⁻¹ ≤ r_star ^ 2 / 2 := by
        rw [inv_le_comm₀ hc0 (by positivity), ← inv_div]
        simpa [inv_div] using hc_r2
      linarith only [h1, hr2_pos]
    have hlam_ell_lt : lam * ell < 1 / 20 := by
      have hdiv : lam ≤ c ^ (-(1 / 2 : ℝ)) / r_star ^ 2 := by dsimp only [lam]; rw [hτ₁_sq]
      calc lam * ell ≤ (c ^ (-(1 / 2 : ℝ)) / r_star ^ 2) * (13 / 5) :=
            mul_le_mul hdiv hell_ub hell0 (by positivity)
        _ = (13 / 5 / r_star ^ 2) * c ^ (-(1 / 2 : ℝ)) := by ring
        _ < 1 / 20 := hprs_small
    exact ⟨⟨by linarith [mul_nonneg hlam_pos.le hell0], hlam_ell_lt⟩,
      ⟨by linarith [div_pos (pow_pos hτ₁_pos 4) hr2_pos], hc4_lt⟩⟩
  have hR_small : ∀ z ∈ Ioo (-1 : ℝ) 6, |lam⁻¹ * S.R (q0, z)| < 1 / 50 := by
    intro z hz
    have hReq := S.out.2.2.2.2.2.1 (q0, z) ⟨hq0_mem, hz⟩
    have hBmem := (S.out.2.1 q0 hq0_mem).1
    have hd_abs := abs_le.mp (S.d_dev hq0_mem)
    have hd_lo : (92 / 100 : ℝ) ≤ S.d q0 := by linarith only [hd_abs.1, dStar_bounds.1]
    have hd_hi : S.d q0 ≤ 95 / 100 := by linarith only [hd_abs.2, dStar_bounds.2]
    have hz6 : |z| ≤ 6 := by rw [abs_le]; constructor <;> linarith only [hz.1, hz.2]
    have hzB7 : |z - S.B q0| ≤ 7 := by rw [abs_le]; constructor <;> linarith only [hz.1, hz.2, hBmem.1, hBmem.2]
    have hR50 : |S.R (q0, z)| ≤ 1 / 50 := hReq.1.le
    let coef := S.d q0 ^ 2 + S.d q0 * z * S.R (q0, z) + 1 / 3 * z * (z - S.B q0) * S.R (q0, z) ^ 2
    have h1 : |S.d q0 * z * S.R (q0, z)| ≤ (95 / 100) * 6 * (1 / 50) := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hd_lo])]
      exact mul_le_mul (mul_le_mul hd_hi hz6 (abs_nonneg z) (by positivity)) hR50 (abs_nonneg _) (by positivity)
    have h2 : |1 / 3 * z * (z - S.B q0) * S.R (q0, z) ^ 2| ≤ (1 / 3 : ℝ) * 6 * 7 * (1 / 50) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      have hh : (1 / 3 : ℝ) * |z| * |z - S.B q0| ≤ (1 / 3 : ℝ) * 6 * 7 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hz6 (by norm_num)) hzB7 (abs_nonneg _) (by positivity)
      exact mul_le_mul hh (pow_le_pow_left₀ (abs_nonneg _) hR50 2) (sq_nonneg _) (by positivity)
    have hcoef_ge : (1 / 2 : ℝ) ≤ coef := by
      have hdsq : (92 / 100 : ℝ) ^ 2 ≤ S.d q0 ^ 2 := by nlinarith only [hd_lo]
      dsimp only [coef]; linarith only [hdsq, (abs_le.mp h1).1, (abs_le.mp h2).1]
    have hhad_bd : |hadH S.r S.B (q0, z)| ≤ S.ε := by
      unfold hadH
      have hO : IsOpen (S.Ω ×ˢ Ioo (-1 : ℝ) 6) := S.hΩ.prod isOpen_Ioo
      have h17 := (S.hr.succ_fderiv hO).clm_apply_const hO.uniqueDiffOn ((0 : ℝ × ℝ × ℝ), (1 : ℝ))
      have h_int_bd : ∀ σ ∈ Icc (0 : ℝ) 1,
          ‖(1 - σ) * fderiv ℝ (fun x => fderiv ℝ S.r x (0, 1)) (q0, S.B q0 + σ * (z - S.B q0)) (0, 1)‖ ≤ S.ε := by
        intro σ hσ
        have hqσ : (q0, S.B q0 + σ * (z - S.B q0)) ∈ S.Ω ×ˢ Ioo (-1 : ℝ) 6 :=
          ⟨hq0_mem, by simpa [smul_eq_mul] using (convex_Ioo (-1 : ℝ) 6).add_smul_sub_mem hBmem hz hσ⟩
        have hbd := h17.2 1 (by norm_num) _ hqσ
        rw [norm_iteratedFDerivWithin_one _ (hO.uniqueDiffOn _ hqσ), fderivWithin_of_isOpen hO hqσ] at hbd
        have hbd' : ‖fderiv ℝ (fun x => fderiv ℝ S.r x (0, 1)) (q0, S.B q0 + σ * (z - S.B q0))‖ ≤ S.ε := by
          simpa [Prod.norm_def] using hbd
        have hfd : ‖fderiv ℝ (fun x => fderiv ℝ S.r x (0, 1)) (q0, S.B q0 + σ * (z - S.B q0)) ((0 : ℝ × ℝ × ℝ), (1 : ℝ))‖ ≤ S.ε :=
          ((fderiv ℝ _ _).le_opNorm _).trans (by rw [show ‖((0 : ℝ × ℝ × ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]; exact hbd')
        have h1σ : ‖(1 - σ : ℝ)‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith only [hσ.2])]; linarith only [hσ.1]
        rw [norm_mul]; exact (mul_le_mul h1σ hfd (norm_nonneg _) zero_le_one).trans_eq (one_mul S.ε)
      have hint_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
        (show volume (Icc (0 : ℝ) 1) < ⊤ by simp) h_int_bd
      simpa [Real.norm_eq_abs, Real.volume_Icc] using hint_le
    have hR_le : |S.R (q0, z)| ≤ 2 * S.ε := by
      have heq : S.R (q0, z) * coef = -hadH S.r S.B (q0, z) := by
        dsimp only [coef]; exact eq_neg_of_add_eq_zero_right hReq.2
      have hab : |S.R (q0, z)| * |coef| = |hadH S.r S.B (q0, z)| := by rw [← abs_mul, heq, abs_neg]
      rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hcoef_ge)] at hab
      calc |S.R (q0, z)| = 2 * (1 / 2 * |S.R (q0, z)|) := by ring
        _ ≤ 2 * (|S.R (q0, z)| * coef) := by
            have := mul_le_mul_of_nonneg_right hcoef_ge (abs_nonneg (S.R (q0, z))); linarith only [this]
        _ = 2 * |hadH S.r S.B (q0, z)| := by rw [hab]
        _ ≤ 2 * S.ε := by gcongr
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
    calc lam⁻¹ * |S.R (q0, z)| ≤ lam⁻¹ * (2 * S.ε) := by gcongr
      _ = 2 * pbC0K .ce * r_star ^ 2 := by dsimp only [lam]; rw [hSε, inv_div]; field_simp [pow_ne_zero 2 hτ₁_pos.ne']
      _ < 1 / 50 := hr_cR
  have hV_scale := chartV_scale_eq hr_pos hSrs_Ω hSrs_ℓ hSrs_r h15rs hτ₁_pos hTmt rfl hSℓ hSr
    hq0_mem hlam_pos hlam_16 hprs_mem hR_small
  have hV0_eq : EqOn (fun w : ℝ => S.V (q0, w / τ₁ ^ 2)) (fun w : ℝ => S_rs.V (p_rs, w / r_star ^ 2)) U_w := by
    intro w hw
    have hY := hmaps_Y hw
    have hYlam : lam * (w / τ₁ ^ 2) ∈ Yint := by
      have hlo : -(0.1 : ℝ) < w / τ₁ ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hτ₁_pos)).mpr (by linarith only [hw.1])
      have hhi : w / τ₁ ^ 2 < 3.6 := (div_lt_iff₀ (sq_pos_of_pos hτ₁_pos)).mpr hw.2
      exact ⟨by nlinarith only [hlo, hlam_pos, hlam_16], by nlinarith only [hhi, hlam_pos, hlam_16]⟩
    have hsc := hV_scale (w / τ₁ ^ 2) hY hYlam
    have heq : (τ₁ ^ 2 / r_star ^ 2) * (w / τ₁ ^ 2) = w / r_star ^ 2 := by field_simp [pow_ne_zero 2 hτ₁_pos.ne']
    simpa only [heq, p_rs, q0, lam] using hsc
  have hSrsV_jc : JC 16 (S_rs.Ω ×ˢ Yint) S_rs.V B_Vrs := by
    rw [hBVrs_eq]; simpa [JCΦ] using S_rs.V_jc (β := 4) (by norm_num : (4 : ℝ) ≤ 4)
  have hSrsV_sl := jc_slice_snd_iteratedDeriv_le S_rs.hΩ isOpen_Ioo hSrsV_jc (hSrs_Ω ▸ hprs_mem)
  have hmaps_rs : MapsTo (fun w : ℝ => w / r_star ^ 2) U_w Yint := fun w hw => by
    have hY := hmaps_Y hw
    have heq : lam * (w / τ₁ ^ 2) = w / r_star ^ 2 := by dsimp only [lam]; field_simp [pow_ne_zero 2 hτ₁_pos.ne']
    show w / r_star ^ 2 ∈ Yint
    rw [← heq]
    exact ⟨by nlinarith only [hY.1, hlam_pos, hlam_16], by nlinarith only [hY.2, hlam_pos, hlam_16]⟩
  intro k hk w hw
  have hev : (fun x : ℝ => S.V (q0, x / τ₁ ^ 2)) =ᶠ[𝓝 w] fun x : ℝ => S_rs.V (p_rs, x / r_star ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hw] with x hx using hV0_eq hx
  rw [hev.iteratedDeriv_eq k,
    iteratedDeriv_comp_div_on 4 isOpen_Ioo isOpen_Ioo hr2_pos (hSrsV_sl.1.of_le (by norm_num)) hmaps_rs k hk w hw,
    abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hr2_pos)]
  exact mul_le_mul (hrinv_k k hk) (hSrsV_sl.2 k (by omega) _ (hmaps_rs hw)) (abs_nonneg _) hrinv_nn

/-- `δV` jet bound `|∂_Y^k (V(q) - V(q0))| ≤ C_dV τ₁³` via `win_dj_propsK .ce` and `ChartSetup.V_diff_jets`. -/
private lemma chartDV_jets_ce {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ C_dV c_dV : ℝ, 0 ≤ C_dV ∧ 160000 ≤ c_dV ∧ ∀ {c α ell : ℝ},
      c_dV ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLimK .ce → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) → 0 ≤ ell → ell ≤ 13 / 5 →
      ∀ k ≤ 4, ∀ Y ∈ Icc (0 : ℝ) 3.5,
        |iteratedDeriv k (fun s : ℝ => (concreteBoxSK .ce K4 (-1) c).V ((ell, (1 : ℝ), α), s)) Y -
          iteratedDeriv k (fun s : ℝ => (concreteBoxSK .ce K4 (-1) c).V ((ell, (0 : ℝ), α), s)) Y| ≤
          C_dV * (c ^ (-(1 / 4 : ℝ))) ^ 3 := by
  obtain ⟨δH', C_H, hδH'_pos, _, _, hH_jc, _⟩ := fctH_spec
  let β : ℝ := winDJBetaK .ce C_H
  have hβ4 : 4 ≤ β := le_max_left _ _
  have hΦ8_nn : 0 ≤ (Nat.factorial 15 : ℝ) * Φb^[8] (Φb^[3] β) :=
    mul_nonneg (Nat.cast_nonneg _) (Φb_iter_nonneg (Φb_iter_nonneg (by linarith only [hβ4] : (0 : ℝ) ≤ β) 3) 8)
  -- Hide `Φb^[8]` behind an opaque constant immediately so `whnf` never expands it
  obtain ⟨Φ8, hΦ8_eq, hΦ8_0⟩ : ∃ Φ8 : ℝ, Φ8 = (Nat.factorial 15 : ℝ) * Φb^[8] (Φb^[3] β) ∧ 0 ≤ Φ8 :=
    ⟨_, rfl, hΦ8_nn⟩
  let C_dV : ℝ := 5 * 2 ^ 4 * 1000000 * Φ8 * (10 : ℝ) ^ 4
  have hCdV_nn : 0 ≤ C_dV := mul_nonneg (mul_nonneg (by norm_num) hΦ8_0) (by norm_num)
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (160000 : ℝ) ≤ c ∧ (30 * pbC0K .ce + 1) ^ 2 ≤ c ∧
      (c ^ (-(1 / 4 : ℝ))) ^ 2 < δH' / 6 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _) ?_)
    have h0 : Tendsto (fun c : ℝ => (c ^ (-(1 / 4 : ℝ))) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).pow 2
    exact h0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δH' / 6))
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.mp hc_ev
  refine ⟨C_dV, max 160000 c_ev, hCdV_nn, le_max_left _ _,
    fun {c α ell} hc hτ_lim hK4t hα hell0 hell_ub => ?_⟩
  obtain ⟨hc160, hc_C0, hτ1_δH'⟩ := hc_ev c ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc160]
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  set T := concreteBoxTK .ce K4 (-1) c
  set S := concreteBoxSK .ce K4 (-1) c
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ))
  have hτ₁_pos : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hSw_lt : (ell * c ^ ((1 : ℝ) / 6)) * c ^ (-(1 / 6 : ℝ)) < 27 / 10 := by
    have : (ell * c ^ ((1 : ℝ) / 6)) * c ^ (-(1 / 6 : ℝ)) = ell := by
      rw [mul_assoc, ← Real.rpow_add hc0]; norm_num
    rw [this]; linarith only [hell_ub]
  have hell_le : ell ≤ (ell * c ^ ((1 : ℝ) / 6)) * c ^ (-(1 / 6 : ℝ)) := by
    have : (ell * c ^ ((1 : ℝ) / 6)) * c ^ (-(1 / 6 : ℝ)) = ell := by
      rw [mul_assoc, ← Real.rpow_add hc0]; norm_num
    rw [this]
  have D := win_dj_propsK .ce (Sw_ell := ell * c ^ ((1 : ℝ) / 6)) hK4 hε hc160 hc_C0 hSw_lt
    hτ_lim hK4t hH_jc hτ1_δH' hα
  have hAmax_le10 : max 8 (2 * (ell * c ^ ((1 : ℝ) / 6))) * c ^ (-(1 / 6 : ℝ)) ≤ 10 := by
    have hc16_le1 : c ^ (-(1 / 6 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hc160]) (by norm_num)
    have h2ell : 2 * (ell * c ^ ((1 : ℝ) / 6)) * c ^ (-(1 / 6 : ℝ)) = 2 * ell := by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add hc0]; norm_num
    rw [max_mul_of_nonneg _ _ (Real.rpow_nonneg hc0.le _)]
    exact max_le (by linarith only [hc16_le1]) (by linarith only [h2ell, hell_ub])
  intro k hk Y hY
  have hYint : Y ∈ Yint := ⟨by linarith only [hY.1], by linarith only [hY.2]⟩
  have hq_eq : (ell, (0 : ℝ), α) + ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = (ell, (1 : ℝ), α) := by ext <;> simp
  have hvj := S.V_diff_jets (β := β) hβ4 ((0 : ℝ), (1 : ℝ), (0 : ℝ))
    (fun q => T.Th τ₁ K4 q.1.2.2 q.2) (τ₁ ^ 3) D.hψ D.hθ_jc
    (D.hseg_pt hell0 hell_le)
    (fun t ht => (D.hSA_of hell0 hell_le t ht).1)
    (fun t ht => (D.hSA_of hell0 hell_le t ht).2)
    hYint hY.1 (n := k) (by omega)
  rw [hq_eq, abs_of_pos (pow_pos hτ₁_pos 3), ← hΦ8_eq] at hvj
  have hmax_le10 : max Y (max 8 (2 * (ell * c ^ ((1 : ℝ) / 6))) * c ^ (-(1 / 6 : ℝ))) ≤ 10 :=
    max_le (by linarith only [hY.2]) hAmax_le10
  have hpow_le : max Y (max 8 (2 * (ell * c ^ ((1 : ℝ) / 6))) * c ^ (-(1 / 6 : ℝ))) ^ (4 - k) ≤ (10 : ℝ) ^ 4 := by
    have hm0 : 0 ≤ max Y (max 8 (2 * (ell * c ^ ((1 : ℝ) / 6))) * c ^ (-(1 / 6 : ℝ))) := le_trans hY.1 (le_max_left _ _)
    calc max Y (max 8 (2 * (ell * c ^ ((1 : ℝ) / 6))) * c ^ (-(1 / 6 : ℝ))) ^ (4 - k)
        ≤ (10 : ℝ) ^ (4 - k) := pow_le_pow_left₀ hm0 hmax_le10 (4 - k)
      _ ≤ (10 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hk1 : ((k : ℝ) + 1) ≤ 5 := by exact_mod_cast (by omega : k + 1 ≤ 5)
  have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hk
  have hprod_le : (((k : ℝ) + 1) * 2 ^ k * 1000000 * Φ8 *
      max Y (max 8 (2 * (ell * c ^ ((1 : ℝ) / 6))) * c ^ (-(1 / 6 : ℝ))) ^ (4 - k)) ≤ C_dV := by
    have h1 : ((k : ℝ) + 1) * (2 : ℝ) ^ k ≤ 5 * (2 : ℝ) ^ 4 :=
      mul_le_mul hk1 h2k (by positivity) (by norm_num)
    have h2 : ((k : ℝ) + 1) * (2 : ℝ) ^ k * 1000000 * Φ8 ≤ 5 * (2 : ℝ) ^ 4 * 1000000 * Φ8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by norm_num)) hΦ8_0
    exact mul_le_mul h2 hpow_le (pow_nonneg (le_trans hY.1 (le_max_left _ _)) _)
      (mul_nonneg (by norm_num) hΦ8_0)
  calc |iteratedDeriv k (fun s => S.V ((ell, (1 : ℝ), α), s)) Y -
          iteratedDeriv k (fun s => S.V ((ell, (0 : ℝ), α), s)) Y|
      ≤ τ₁ ^ 3 * (((k : ℝ) + 1) * 2 ^ k * 1000000 * Φ8 *
          max Y (max 8 (2 * (ell * c ^ ((1 : ℝ) / 6))) * c ^ (-(1 / 6 : ℝ))) ^ (4 - k)) := hvj
    _ ≤ τ₁ ^ 3 * C_dV := mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hτ₁_pos.le 3)
    _ = C_dV * τ₁ ^ 3 := mul_comm _ _

/-- **Two-scale `C^4` jet bounds for `U_V(w) = S.V((ell, 1, α), w / τ₁²)`** (`kind = .ce`):
valid uniformly on the entire middle band (`0 ≤ ell ≤ 13/5`, `|α| ≤ c^{-1/2}`, `c ≥ c_V`),
with **no** dependence on `S_w`. -/
theorem hhatMid_chartV_jets {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ C_V c_V : ℝ, 0 ≤ C_V ∧ 160000 ≤ c_V ∧ ∀ {c α ell : ℝ},
      c_V ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLimK .ce → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) → 0 ≤ ell → ell ≤ 13 / 5 →
      let S := concreteBoxSK .ce K4 (-1) c
      let τ₁ := c ^ (-(1 / 4 : ℝ))
      let q := (ell, (1 : ℝ), α)
      let U_V : ℝ → ℝ := fun w => S.V (q, w / τ₁ ^ 2)
      let U_w : Set ℝ := Ioo (-(0.1 * τ₁ ^ 2)) (3.6 * τ₁ ^ 2)
      let K_w : Set ℝ := Icc (0 : ℝ) (3.5 * τ₁ ^ 2)
      ContDiffOn ℝ 4 U_V U_w ∧
      (∀ w ∈ U_w, 9 / 10 ≤ U_V w ∧ U_V w ≤ 6 / 5) ∧
      (∀ w ∈ K_w,
        |U_V w| ≤ C_V ∧
        |deriv U_V w| ≤ C_V ∧
        |iteratedDeriv 2 U_V w| ≤ C_V / τ₁ ∧
        |iteratedDeriv 3 U_V w| ≤ C_V / τ₁ ^ 3 ∧
        |iteratedDeriv 4 U_V w| ≤ C_V / τ₁ ^ 5) := by
  obtain ⟨C_V0, c_V0, hCV0_nn, hcV0_160, hV0_all⟩ := chartV0_jets_ce hK4
  obtain ⟨C_dV, c_dV, hCdV_nn, _, hdV_all⟩ := chartDV_jets_ce hK4
  refine ⟨C_V0 + C_dV, max c_V0 c_dV, add_nonneg hCV0_nn hCdV_nn,
    hcV0_160.trans (le_max_left _ _), fun {c α ell} hc hτ_lim hK4t hα hell0 hell_ub => ?_⟩
  have hcV0 : c_V0 ≤ c := (le_max_left _ _).trans hc
  have hcdV : c_dV ≤ c := (le_max_right _ _).trans hc
  have hc160 : (160000 : ℝ) ≤ c := hcV0_160.trans hcV0
  have hc0 : 0 < c := by linarith only [hc160]
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  have hvalid : concreteBoxValidK .ce K4 (-1) c := ⟨hK4, hε, hc0, hτ_lim, hK4t⟩
  set S := concreteBoxSK .ce K4 (-1) c
  obtain ⟨_, _, _, hSΩ, _, _, _, _, _, _⟩ := concreteBox_specK .ce hvalid
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ))
  have hτ₁_pos : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁_le1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hc160]) (by norm_num)
  have hτ₁_sq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  set q : ℝ × ℝ × ℝ := (ell, (1 : ℝ), α)
  set q0 : ℝ × ℝ × ℝ := (ell, (0 : ℝ), α)
  set U_w : Set ℝ := Ioo (-(0.1 * τ₁ ^ 2)) (3.6 * τ₁ ^ 2)
  set K_w : Set ℝ := Icc (0 : ℝ) (3.5 * τ₁ ^ 2)
  have hα_om : |α| < 2 * τ₁ ^ 2 := by rw [hτ₁_sq]; linarith only [hα, Real.rpow_pos_of_pos hc0 (-(1 / 2 : ℝ))]
  have hq_mem : q ∈ S.Ω := by
    rw [hSΩ]; exact ⟨⟨by linarith only [hell0], by linarith only [hell_ub]⟩,
      ⟨by norm_num, by norm_num⟩, by simpa [abs_lt] using hα_om⟩
  have hq0_mem : q0 ∈ S.Ω := by
    rw [hSΩ]; exact ⟨⟨by linarith only [hell0], by linarith only [hell_ub]⟩,
      ⟨by norm_num, by norm_num⟩, by simpa [abs_lt] using hα_om⟩
  have hmaps_Y : MapsTo (fun w : ℝ => w / τ₁ ^ 2) U_w Yint := fun w hw => by
    constructor
    · rw [lt_div_iff₀ (sq_pos_of_pos hτ₁_pos)]; linarith only [hw.1, sq_pos_of_pos hτ₁_pos]
    · rw [div_lt_iff₀ (sq_pos_of_pos hτ₁_pos)]; linarith only [hw.2, sq_pos_of_pos hτ₁_pos]
  have hKU : K_w ⊆ U_w := fun w hw =>
    ⟨by linarith only [hw.1, sq_pos_of_pos hτ₁_pos], by linarith only [hw.2, sq_pos_of_pos hτ₁_pos]⟩
  have hSV_jc : JC 16 (S.Ω ×ˢ Yint) S.V (Φb 4) := by simpa [JCΦ] using S.V_jc (β := 4) (by norm_num : (4 : ℝ) ≤ 4)
  have hSV_q_cd : ContDiffOn ℝ 4 (fun y : ℝ => S.V (q, y)) Yint :=
    ((jc_slice_snd_iteratedDeriv_le S.hΩ isOpen_Ioo hSV_jc hq_mem).1).of_le (by norm_num)
  have hSV_q0_cd : ContDiffOn ℝ 4 (fun y : ℝ => S.V (q0, y)) Yint :=
    ((jc_slice_snd_iteratedDeriv_le S.hΩ isOpen_Ioo hSV_jc hq0_mem).1).of_le (by norm_num)
  have hUV_cd : ContDiffOn ℝ 4 (fun w : ℝ => S.V (q, w / τ₁ ^ 2)) U_w :=
    hSV_q_cd.comp (contDiffOn_id.div_const _) hmaps_Y
  have hUV_bds : ∀ w ∈ U_w, 9 / 10 ≤ S.V (q, w / τ₁ ^ 2) ∧ S.V (q, w / τ₁ ^ 2) ≤ 6 / 5 :=
    fun w hw => S.V_bounds ⟨hq_mem, hmaps_Y hw⟩
  have hV0_bd := hV0_all hcV0 hτ_lim hK4t hα hell0 hell_ub
  have hdV_Y := hdV_all hcdV hτ_lim hK4t hα hell0 hell_ub
  have hUV_k : ∀ k ≤ 4, ∀ w ∈ K_w,
      |iteratedDeriv k (fun x : ℝ => S.V (q, x / τ₁ ^ 2)) w| ≤
        C_V0 + C_dV * τ₁ ^ 3 / (τ₁ ^ 2) ^ k := by
    intro k hk w hw
    have hwU : w ∈ U_w := hKU hw
    have hY_Icc : w / τ₁ ^ 2 ∈ Icc (0 : ℝ) 3.5 :=
      ⟨div_nonneg hw.1 (sq_nonneg τ₁), (div_le_iff₀ (sq_pos_of_pos hτ₁_pos)).mpr hw.2⟩
    have h1 := iteratedDeriv_comp_div_on 4 isOpen_Ioo isOpen_Ioo (sq_pos_of_pos hτ₁_pos) hSV_q_cd hmaps_Y k hk w hwU
    have h0 := iteratedDeriv_comp_div_on 4 isOpen_Ioo isOpen_Ioo (sq_pos_of_pos hτ₁_pos) hSV_q0_cd hmaps_Y k hk w hwU
    have hdiff : iteratedDeriv k (fun x : ℝ => S.V (q, x / τ₁ ^ 2)) w =
        iteratedDeriv k (fun x : ℝ => S.V (q0, x / τ₁ ^ 2)) w +
          (τ₁ ^ 2)⁻¹ ^ k * (iteratedDeriv k (fun s => S.V (q, s)) (w / τ₁ ^ 2) -
            iteratedDeriv k (fun s => S.V (q0, s)) (w / τ₁ ^ 2)) := by
      rw [h1, h0]; ring
    rw [hdiff]
    have hb1 := hV0_bd k hk w hwU
    have hb2 : |(τ₁ ^ 2)⁻¹ ^ k * (iteratedDeriv k (fun s => S.V (q, s)) (w / τ₁ ^ 2) -
          iteratedDeriv k (fun s => S.V (q0, s)) (w / τ₁ ^ 2))| ≤ C_dV * τ₁ ^ 3 / (τ₁ ^ 2) ^ k := by
      rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hτ₁_pos)), inv_pow, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (hdV_Y k hk _ hY_Icc) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
  refine ⟨hUV_cd, hUV_bds, fun w hw => ?_⟩
  have h1_inv : (1 : ℝ) ≤ 1 / τ₁ := by rw [le_div_iff₀ hτ₁_pos]; linarith
  have h1_inv3 : (1 : ℝ) ≤ 1 / τ₁ ^ 3 := by
    have : τ₁ ^ 3 ≤ 1 := pow_le_one₀ hτ₁_pos.le hτ₁_le1
    rw [le_div_iff₀ (by positivity)]; linarith
  have h1_inv5 : (1 : ℝ) ≤ 1 / τ₁ ^ 5 := by
    have : τ₁ ^ 5 ≤ 1 := pow_le_one₀ hτ₁_pos.le hτ₁_le1
    rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h0 := hUV_k 0 (by norm_num) w hw
    simp only [iteratedDeriv_zero, pow_zero, div_one] at h0
    have hτ3 : τ₁ ^ 3 ≤ 1 := pow_le_one₀ hτ₁_pos.le hτ₁_le1
    have h1 : C_dV * τ₁ ^ 3 ≤ C_dV := by nlinarith only [hCdV_nn, hτ3]
    linarith only [h0, h1]
  · have h1 := hUV_k 1 (by norm_num) w hw
    rw [iteratedDeriv_one, pow_one, show C_dV * τ₁ ^ 3 / τ₁ ^ 2 = C_dV * τ₁ by field_simp [hτ₁_pos.ne']] at h1
    have h2 : C_dV * τ₁ ≤ C_dV := by nlinarith only [hCdV_nn, hτ₁_le1]
    linarith only [h1, h2]
  · have h2 := hUV_k 2 (by norm_num) w hw
    rw [show C_dV * τ₁ ^ 3 / (τ₁ ^ 2) ^ 2 = C_dV / τ₁ by field_simp [hτ₁_pos.ne']] at h2
    have hle : C_V0 ≤ C_V0 / τ₁ := by
      calc C_V0 = C_V0 * 1 := (mul_one _).symm
        _ ≤ C_V0 * (1 / τ₁) := mul_le_mul_of_nonneg_left h1_inv hCV0_nn
        _ = C_V0 / τ₁ := by ring
    rw [add_div]; linarith only [h2, hle]
  · have h3 := hUV_k 3 (by norm_num) w hw
    rw [show C_dV * τ₁ ^ 3 / (τ₁ ^ 2) ^ 3 = C_dV / τ₁ ^ 3 by field_simp [hτ₁_pos.ne']] at h3
    have hle : C_V0 ≤ C_V0 / τ₁ ^ 3 := by
      calc C_V0 = C_V0 * 1 := (mul_one _).symm
        _ ≤ C_V0 * (1 / τ₁ ^ 3) := mul_le_mul_of_nonneg_left h1_inv3 hCV0_nn
        _ = C_V0 / τ₁ ^ 3 := by ring
    rw [add_div]; linarith only [h3, hle]
  · have h4 := hUV_k 4 (by norm_num) w hw
    rw [show C_dV * τ₁ ^ 3 / (τ₁ ^ 2) ^ 4 = C_dV / τ₁ ^ 5 by field_simp [hτ₁_pos.ne']] at h4
    have hle : C_V0 ≤ C_V0 / τ₁ ^ 5 := by
      calc C_V0 = C_V0 * 1 := (mul_one _).symm
        _ ≤ C_V0 * (1 / τ₁ ^ 5) := mul_le_mul_of_nonneg_left h1_inv5 hCV0_nn
        _ = C_V0 / τ₁ ^ 5 := by ring
    rw [add_div]; linarith only [h4, hle]

/-! ### 4. `MidCompJet` bounds for all chart-level multipliers -/

/-- Uniform `C^3` bound for `t ↦ t ^ (-(1 / 2 : ℝ))` on `Ioo (1 / 2) 2`. -/
private lemma rpow_negHalf_midCompJet {τ₁ : ℝ} (hτ0 : 0 < τ₁) (hτ1 : τ₁ ≤ 1) :
    MidCompJet 100 τ₁ (Ioo (1 / 2 : ℝ) 2) (Ioo (1 / 2 : ℝ) 2) (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) := by
  have hcd : ContDiffOn ℝ 3 (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioo (1 / 2 : ℝ) 2) :=
    (contDiffOn_id.rpow_const_of_ne fun t ht => by simp only [id_eq]; linarith [ht.1]).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hd1 : ∀ t ∈ Ioo (1 / 2 : ℝ) 2,
      deriv (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) t = -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := fun t ht => by
    have ht0 : 0 < t := by linarith [ht.1]
    have h := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := -(1 / 2 : ℝ))).deriv
    rw [h]; norm_num
  have hd2 : ∀ t ∈ Ioo (1 / 2 : ℝ) 2,
      iteratedDeriv 2 (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) t = (3 / 4 : ℝ) * t ^ (-(5 / 2 : ℝ)) := fun t ht => by
    have ht0 : 0 < t := by linarith [ht.1]
    have hev : deriv (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 t] fun x => -(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using hd1 x hx
    have h := ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := -(3 / 2 : ℝ))).const_mul (-(1 / 2 : ℝ))).deriv
    have h2 : iteratedDeriv 2 (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) t =
        deriv (deriv (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))) t := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2, hev.deriv_eq, h]; norm_num; ring
  have hd3 : ∀ t ∈ Ioo (1 / 2 : ℝ) 2,
      iteratedDeriv 3 (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) t = -(15 / 8 : ℝ) * t ^ (-(7 / 2 : ℝ)) := fun t ht => by
    have ht0 : 0 < t := by linarith [ht.1]
    have hev : iteratedDeriv 2 (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 t] fun x => (3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using hd2 x hx
    have h := ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := -(5 / 2 : ℝ))).const_mul (3 / 4 : ℝ)).deriv
    have h3 : iteratedDeriv 3 (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) t =
        deriv (iteratedDeriv 2 (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))) t := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
    rw [h3, hev.deriv_eq, h]; norm_num; ring
  have hrp_le : ∀ {p : ℝ} {t : ℝ}, 0 ≤ p → t ∈ Ioo (1 / 2 : ℝ) 2 → t ^ (-p) ≤ 2 ^ p := fun {p t} hp ht => by
    have ht0 : 0 < t := by linarith [ht.1]
    calc t ^ (-p) ≤ (1 / 2 : ℝ) ^ (-p) := Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1.le (by linarith)
      _ = 2 ^ p := by rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  refine MidCompJet.of_C3_unif hτ0 hτ1 (by norm_num) hcd fun k hk t ht => ?_
  have ht0 : 0 < t := by linarith [ht.1]
  interval_cases k
  · rw [iteratedDeriv_zero, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have h1 := hrp_le (p := 1 / 2) (by norm_num) ht
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
    linarith
  · rw [iteratedDeriv_one, hd1 t ht, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have h1 := hrp_le (p := 3 / 2) (by norm_num) ht
    have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    linarith
  · rw [hd2 t ht, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have h1 := hrp_le (p := 5 / 2) (by norm_num) ht
    have h2 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 8 := by
      calc (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 8 := by norm_num
    linarith
  · rw [hd3 t ht, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8),
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have h1 := hrp_le (p := 7 / 2) (by norm_num) ht
    have h2 : (2 : ℝ) ^ (7 / 2 : ℝ) ≤ 16 := by
      calc (2 : ℝ) ^ (7 / 2 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 16 := by norm_num
    linarith

/-- Uniform `MidCompJet` bounds for all chart-level multipliers (`U_V`, `R_sm`, `T'/T'(0)`,
`z(w) = w U_V(w)²`, and `e^{w/U_V(0)}`) on `U_w = Ioo (-0.1 τ₁²) (3.6 τ₁²)`, `K_w = Icc 0 (3.5 τ₁²)`. -/
theorem hhatMid_chart_factors_jet {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ C_ch c_ch : ℝ, 0 ≤ C_ch ∧ 160000 ≤ c_ch ∧ ∀ {c α ell : ℝ},
      c_ch ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLimK .ce → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) → 0 ≤ ell → ell ≤ 13 / 5 →
      let S := concreteBoxSK .ce K4 (-1) c
      let τ₁ := c ^ (-(1 / 4 : ℝ))
      let q := (ell, (1 : ℝ), α)
      let U_V : ℝ → ℝ := fun w => S.V (q, w / τ₁ ^ 2)
      let U_w : Set ℝ := Ioo (-(0.1 * τ₁ ^ 2)) (3.6 * τ₁ ^ 2)
      let K_w : Set ℝ := Icc (0 : ℝ) (3.5 * τ₁ ^ 2)
      MidCompJet C_ch τ₁ U_w K_w U_V ∧
      MidCompJet C_ch τ₁ U_w K_w (fun w => (U_V w / U_V 0) ^ (-(1 / 2 : ℝ))) ∧
      MidCompJet C_ch τ₁ U_w K_w (fun w => (U_V w + 2 * w * deriv U_V w) / U_V 0) ∧
      MidCompJet C_ch τ₁ U_w K_w (fun w => w * U_V w ^ 2) ∧
      MidCompJet C_ch τ₁ U_w K_w (fun w => Real.exp (w / U_V 0)) ∧
      (MapsTo (fun w => w * U_V w ^ 2) U_w (Ioo (-(0.2 * τ₁ ^ 2)) (5.5 * τ₁ ^ 2))) ∧
      (MapsTo (fun w => w * U_V w ^ 2) K_w (Icc (0 : ℝ) (5.4 * τ₁ ^ 2))) := by
  obtain ⟨C_V, c_V, hCV0, hcV160, hV⟩ := hhatMid_chartV_jets hK4
  let C_V1 : ℝ := max C_V 1
  let C_Rsm : ℝ := 5 * 100 * (max ((10 / 9 : ℝ) * C_V) 1) ^ 3
  let C_Td : ℝ := (10 / 9 : ℝ) * (C_V + 2 * (15 * C_V))
  let C_z : ℝ := 8 * 1 * (8 * C_V * C_V)
  let C_exp : ℝ := 20
  let C_ch : ℝ := max C_V (max C_Rsm (max C_Td (max C_z C_exp)))
  refine ⟨C_ch, c_V, by positivity, hcV160, fun {c α ell} hc hτ_lim hK4t hα hell0 hell_ub => ?_⟩
  have hc0 : 0 < c := by linarith only [hcV160, hc]
  set S := concreteBoxSK .ce K4 (-1) c
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ))
  have hτ0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ20 : τ₁ ≤ 1 / 20 := by
    have h1 : (160000 : ℝ) ≤ c := hcV160.trans hc
    have h2 := Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    have h3 : (160000 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 20 := by
      rw [show (160000 : ℝ) = (20 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    exact h2.trans_eq h3
  have hτ1 : τ₁ ≤ 1 := by linarith only [hτ20]
  set q : ℝ × ℝ × ℝ := (ell, (1 : ℝ), α)
  set U_V : ℝ → ℝ := fun w => S.V (q, w / τ₁ ^ 2)
  set U_w : Set ℝ := Ioo (-(0.1 * τ₁ ^ 2)) (3.6 * τ₁ ^ 2)
  set K_w : Set ℝ := Icc (0 : ℝ) (3.5 * τ₁ ^ 2)
  have hKU : K_w ⊆ U_w := fun w hw =>
    ⟨by linarith only [hw.1, sq_pos_of_pos hτ0], by linarith only [hw.2, sq_pos_of_pos hτ0]⟩
  have h0U : (0 : ℝ) ∈ U_w := ⟨by linarith only [sq_pos_of_pos hτ0], by linarith only [sq_pos_of_pos hτ0]⟩
  obtain ⟨hUV_cd4, hUV_bds, hUV_jets⟩ := hV hc hτ_lim hK4t hα hell0 hell_ub
  -- 1. `U_V ∈ MidCompJet C_V`
  have hUV_jet : MidCompJet C_V τ₁ U_w K_w U_V :=
    ⟨hUV_cd4.of_le (by norm_num),
      fun w hw => (hUV_jets w hw).1,
      fun w hw => (hUV_jets w hw).2.1,
      fun w hw => (hUV_jets w hw).2.2.1,
      fun w hw => (hUV_jets w hw).2.2.2.1⟩
  -- 2. `w ↦ w * deriv U_V w ∈ MidCompJet (15 * C_V)`
  have hUV'_cd3 : ContDiffOn ℝ 3 (deriv U_V) U_w :=
    hUV_cd4.deriv_of_isOpen isOpen_Ioo (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)
  have hwUV'_jet : MidCompJet (15 * C_V) τ₁ U_w K_w (fun w => w * deriv U_V w) := by
    have hcd : ContDiffOn ℝ 3 (fun w => w * deriv U_V w) U_w := contDiffOn_id.mul hUV'_cd3
    have hiter : ∀ k : ℕ, k ≤ 3 → ∀ w ∈ U_w,
        iteratedDeriv k (fun x : ℝ => x * deriv U_V x) w =
          w * iteratedDeriv (k + 1) U_V w + (k : ℝ) * iteratedDeriv k U_V w := by
      intro k hk w hw
      have h1 : ContDiffAt ℝ k (fun x : ℝ => x) w := contDiffAt_id
      have h2 : ContDiffAt ℝ k (deriv U_V) w := (hUV'_cd3.contDiffAt (isOpen_Ioo.mem_nhds hw)).of_le (by exact_mod_cast hk)
      change iteratedDeriv k ((fun x : ℝ => x) * deriv U_V) w = _
      rw [iteratedDeriv_mul h1 h2]
      have hd_id : ∀ j : ℕ, 2 ≤ j → iteratedDeriv j (fun x : ℝ => x) w = 0 := fun j hj => by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
        have h20 : iteratedDeriv 2 (fun x : ℝ => x) = 0 := by
          ext x; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
            show deriv (fun t : ℝ => t) = fun _ => 1 from by ext t; exact (hasDerivAt_id' t).deriv]
          exact deriv_const x 1
        have hm0 : ∀ n : ℕ, iteratedDeriv (2 + n) (fun x : ℝ => x) = 0 := fun n => by
          induction n with
          | zero => simpa using h20
          | succ n ihn =>
            ext x; rw [show 2 + (n + 1) = (2 + n) + 1 by omega, iteratedDeriv_succ, ihn]; exact deriv_const x 0
        exact congrFun (hm0 m) w
      have hd_UV : ∀ m : ℕ, iteratedDeriv m (deriv U_V) w = iteratedDeriv (m + 1) U_V w := fun m => by
        rw [iteratedDeriv_succ']
      rcases k with _ | k
      · simp [hd_UV]
      · have hsub : Finset.range 2 ⊆ Finset.range (k + 1 + 1) := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub (fun j _ hnot => by
          have hj2 : 2 ≤ j := by simp only [Finset.mem_range] at hnot; omega
          rw [hd_id j hj2, mul_zero, zero_mul])]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
          Nat.choose_one_right, Nat.cast_one, one_mul, iteratedDeriv_zero, iteratedDeriv_one,
          Nat.sub_zero, show deriv (fun x : ℝ => x) w = 1 from (hasDerivAt_id' w).deriv,
          show k + 1 - 1 = k by omega, hd_UV]
        ring
    refine ⟨hcd, ?_, ?_, ?_, ?_⟩
    · intro w hw
      have hj := hUV_jets w hw
      rw [abs_mul, abs_of_nonneg hw.1]
      have hw_le : w ≤ 1 := hw.2.trans (by nlinarith only [hτ20, hτ0])
      calc w * |deriv U_V w| ≤ 1 * C_V := mul_le_mul hw_le hj.2.1 (abs_nonneg _) zero_le_one
        _ ≤ 15 * C_V := by linarith only [hCV0]
    · intro w hw
      have hj := hUV_jets w hw
      have h1 := hiter 1 (by norm_num) w (hKU hw)
      rw [iteratedDeriv_one] at h1; rw [h1, Nat.cast_one, one_mul, iteratedDeriv_one]
      have ht1 : |w * iteratedDeriv 2 U_V w| ≤ 3.5 * C_V * τ₁ := by
        rw [abs_mul, abs_of_nonneg hw.1]
        calc w * |iteratedDeriv 2 U_V w| ≤ (3.5 * τ₁ ^ 2) * (C_V / τ₁) :=
              mul_le_mul hw.2 hj.2.2.1 (abs_nonneg _) (by positivity)
          _ = 3.5 * C_V * τ₁ := by field_simp [hτ0.ne']
      calc |w * iteratedDeriv 2 U_V w + deriv U_V w| ≤ 3.5 * C_V * τ₁ + C_V :=
            (abs_add_le _ _).trans (add_le_add ht1 hj.2.1)
        _ ≤ 15 * C_V := by nlinarith only [hCV0, hτ1]
    · intro w hw
      have hj := hUV_jets w hw
      rw [hiter 2 (by norm_num) w (hKU hw)]
      have ht1 : |w * iteratedDeriv 3 U_V w| ≤ 3.5 * C_V / τ₁ := by
        rw [abs_mul, abs_of_nonneg hw.1]
        calc w * |iteratedDeriv 3 U_V w| ≤ (3.5 * τ₁ ^ 2) * (C_V / τ₁ ^ 3) :=
              mul_le_mul hw.2 hj.2.2.2.1 (abs_nonneg _) (by positivity)
          _ = 3.5 * C_V / τ₁ := by field_simp [hτ0.ne']
      have ht2 : |(2 : ℝ) * iteratedDeriv 2 U_V w| ≤ 2 * C_V / τ₁ := by
        rw [abs_mul, abs_of_pos zero_lt_two, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hj.2.2.1 (by norm_num)
      calc |w * iteratedDeriv 3 U_V w + ((2 : ℕ) : ℝ) * iteratedDeriv 2 U_V w|
          ≤ 3.5 * C_V / τ₁ + 2 * C_V / τ₁ := (abs_add_le _ _).trans (add_le_add ht1 (by simpa using ht2))
        _ = (5.5 * C_V) / τ₁ := by ring
        _ ≤ 15 * C_V / τ₁ := div_le_div_of_nonneg_right (by linarith only [hCV0]) hτ0.le
    · intro w hw
      have hj := hUV_jets w hw
      rw [hiter 3 (by norm_num) w (hKU hw)]
      have ht1 : |w * iteratedDeriv 4 U_V w| ≤ 3.5 * C_V / τ₁ ^ 3 := by
        rw [abs_mul, abs_of_nonneg hw.1]
        calc w * |iteratedDeriv 4 U_V w| ≤ (3.5 * τ₁ ^ 2) * (C_V / τ₁ ^ 5) :=
              mul_le_mul hw.2 hj.2.2.2.2 (abs_nonneg _) (by positivity)
          _ = 3.5 * C_V / τ₁ ^ 3 := by field_simp [hτ0.ne']
      have ht2 : |(3 : ℝ) * iteratedDeriv 3 U_V w| ≤ 3 * C_V / τ₁ ^ 3 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hj.2.2.2.1 (by norm_num)
      calc |w * iteratedDeriv 4 U_V w + ((3 : ℕ) : ℝ) * iteratedDeriv 3 U_V w|
          ≤ 3.5 * C_V / τ₁ ^ 3 + 3 * C_V / τ₁ ^ 3 := (abs_add_le _ _).trans (add_le_add ht1 (by simpa using ht2))
        _ = (6.5 * C_V) / τ₁ ^ 3 := by ring
        _ ≤ 15 * C_V / τ₁ ^ 3 := div_le_div_of_nonneg_right (by linarith only [hCV0]) (by positivity)
  -- 3. `R_sm`: `(U_V w / U_V 0)^{-1/2}`
  have hUV0_lo : 9 / 10 ≤ U_V 0 := (hUV_bds 0 h0U).1
  have hUV0_hi : U_V 0 ≤ 6 / 5 := (hUV_bds 0 h0U).2
  have hUV0_pos : 0 < U_V 0 := by linarith only [hUV0_lo]
  have hinv_V0 : |(U_V 0)⁻¹| ≤ 10 / 9 := by
    rw [abs_of_pos (inv_pos.mpr hUV0_pos), inv_le_comm₀ hUV0_pos (by norm_num)]
    linarith only [hUV0_lo]
  have hratio_jet : MidCompJet ((10 / 9 : ℝ) * C_V) τ₁ U_w K_w (fun w => U_V w / U_V 0) := by
    have h := (hUV_jet.smul (a := (U_V 0)⁻¹)).mono_C hτ0 (mul_le_mul_of_nonneg_right hinv_V0 hCV0)
    have heq : (fun w => (U_V 0)⁻¹ * U_V w) = (fun w => U_V w / U_V 0) := by ext w; ring
    rwa [heq] at h
  have hratio_maps : MapsTo (fun w => U_V w / U_V 0) U_w (Ioo (1 / 2 : ℝ) 2) := fun w hw => by
    have hb := hUV_bds w hw
    constructor
    · rw [lt_div_iff₀ hUV0_pos]; linarith only [hb.1, hUV0_hi]
    · rw [div_lt_iff₀ hUV0_pos]; linarith only [hb.2, hUV0_lo]
  have hRsm_jet : MidCompJet C_Rsm τ₁ U_w K_w (fun w => (U_V w / U_V 0) ^ (-(1 / 2 : ℝ))) :=
    (rpow_negHalf_midCompJet hτ0 hτ1).comp isOpen_Ioo isOpen_Ioo hKU hτ0 hτ1 (by norm_num)
      hratio_jet hratio_maps (fun w hw => hratio_maps (hKU hw))
  -- 4. `T'/T'(0)`: `(U_V w + 2 * w * deriv U_V w) / U_V 0`
  have hTd_jet : MidCompJet C_Td τ₁ U_w K_w (fun w => (U_V w + 2 * w * deriv U_V w) / U_V 0) := by
    have h2w : MidCompJet (2 * (15 * C_V)) τ₁ U_w K_w (fun w => 2 * (w * deriv U_V w)) := by
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hwUV'_jet.smul (a := 2)
    have hsum := hUV_jet.add isOpen_Ioo hKU h2w
    have hsc := (hsum.smul (a := (U_V 0)⁻¹)).mono_C hτ0 (mul_le_mul_of_nonneg_right hinv_V0 (by positivity))
    have heq : (fun w => (U_V 0)⁻¹ * (U_V w + 2 * (w * deriv U_V w))) =
        fun w => (U_V w + 2 * w * deriv U_V w) / U_V 0 := by ext w; ring
    rwa [heq] at hsc
  -- 5. `z(w) = w * U_V(w)²`
  have hid_jet : MidCompJet 1 τ₁ U_w K_w (fun w => w) :=
    MidCompJet.id_of_sub hτ0 hτ1 fun w hw => by
      rw [abs_of_nonneg hw.1]; exact hw.2.trans (by nlinarith only [hτ20, hτ0])
  have hUV2_jet : MidCompJet (8 * C_V * C_V) τ₁ U_w K_w (fun w => U_V w ^ 2) := by
    have h := hUV_jet.mul isOpen_Ioo hKU hτ0 hτ1 hCV0 hCV0 hUV_jet
    have heq : (fun w => U_V w * U_V w) = fun w => U_V w ^ 2 := by ext w; ring
    rwa [heq] at h
  have hz_jet : MidCompJet C_z τ₁ U_w K_w (fun w => w * U_V w ^ 2) :=
    hid_jet.mul isOpen_Ioo hKU hτ0 hτ1 zero_le_one (by positivity) hUV2_jet
  have hz_mapsU : MapsTo (fun w => w * U_V w ^ 2) U_w (Ioo (-(0.2 * τ₁ ^ 2)) (5.5 * τ₁ ^ 2)) := fun w hw => by
    have hb := hUV_bds w hw
    have hV2_hi : U_V w ^ 2 ≤ 36 / 25 := by nlinarith only [hb.1, hb.2]
    have hV2_lo : 0 < U_V w ^ 2 := by nlinarith only [hb.1]
    constructor
    · rcases le_or_gt 0 w with hw0 | hw0
      · have : 0 ≤ w * U_V w ^ 2 := mul_nonneg hw0 hV2_lo.le
        linarith only [this, sq_pos_of_pos hτ0]
      · have h1 : -(0.1 * τ₁ ^ 2) * (36 / 25) < w * U_V w ^ 2 := by nlinarith only [hw.1, hV2_hi, hw0]
        linarith only [h1, sq_pos_of_pos hτ0]
    · rcases le_or_gt 0 w with hw0 | hw0
      · have h1 : w * U_V w ^ 2 ≤ w * (36 / 25) := mul_le_mul_of_nonneg_left hV2_hi hw0
        linarith only [h1, hw.2, sq_pos_of_pos hτ0]
      · have : w * U_V w ^ 2 < 0 := mul_neg_of_neg_of_pos hw0 hV2_lo
        linarith only [this, sq_pos_of_pos hτ0]
  have hz_mapsK : MapsTo (fun w => w * U_V w ^ 2) K_w (Icc (0 : ℝ) (5.4 * τ₁ ^ 2)) := fun w hw => by
    have hb := hUV_bds w (hKU hw)
    have hV2_hi : U_V w ^ 2 ≤ 36 / 25 := by nlinarith only [hb.1, hb.2]
    exact ⟨mul_nonneg hw.1 (sq_nonneg _), by nlinarith only [hw.1, hw.2, hV2_hi, sq_pos_of_pos hτ0]⟩
  -- 6. `w ↦ exp (w / U_V 0)`
  have hexp_jet : MidCompJet C_exp τ₁ U_w K_w (fun w => Real.exp (w / U_V 0)) := by
    have hcd : ContDiffOn ℝ 3 (fun w : ℝ => Real.exp (w / U_V 0)) U_w :=
      (Real.contDiff_exp.comp (contDiff_id.div_const (U_V 0))).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
    have hiter : ∀ k : ℕ, ∀ w : ℝ,
        iteratedDeriv k (fun x : ℝ => Real.exp (x / U_V 0)) w = (U_V 0)⁻¹ ^ k * Real.exp (w / U_V 0) := by
      intro k
      induction k with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        rw [iteratedDeriv_succ, show iteratedDeriv k (fun x : ℝ => Real.exp (x / U_V 0)) =
          fun x => (U_V 0)⁻¹ ^ k * Real.exp (x / U_V 0) from funext ih]
        have hd : HasDerivAt (fun x : ℝ => (U_V 0)⁻¹ ^ k * Real.exp (x / U_V 0))
            ((U_V 0)⁻¹ ^ k * (Real.exp (w / U_V 0) * (U_V 0)⁻¹)) w := by
          have h1 : HasDerivAt (fun x : ℝ => x / U_V 0) (U_V 0)⁻¹ w := by
            simpa [div_eq_mul_inv] using (hasDerivAt_id w).mul_const (U_V 0)⁻¹
          exact (h1.exp).const_mul ((U_V 0)⁻¹ ^ k)
        rw [hd.deriv, pow_succ]; ring
    refine MidCompJet.of_C3_unif hτ0 hτ1 (by norm_num) hcd fun k hk w hw => ?_
    rw [hiter k w, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hUV0_pos), abs_of_pos (Real.exp_pos _)]
    have hinv_le : (U_V 0)⁻¹ ^ k ≤ (10 / 9 : ℝ) ^ 3 := by
      have h1 : (U_V 0)⁻¹ ≤ 10 / 9 := by simpa [abs_of_pos (inv_pos.mpr hUV0_pos)] using hinv_V0
      calc (U_V 0)⁻¹ ^ k ≤ (10 / 9 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ ≤ (10 / 9 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hk
    have hexp_le : Real.exp (w / U_V 0) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      rw [div_le_one hUV0_pos]
      have hw1 : w ≤ 3.5 * (1 / 20) ^ 2 := hw.2.trans (by nlinarith only [hτ20, hτ0])
      linarith only [hw1, hUV0_lo]
    have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    calc (U_V 0)⁻¹ ^ k * Real.exp (w / U_V 0) ≤ (10 / 9 : ℝ) ^ 3 * 3 :=
          mul_le_mul hinv_le (hexp_le.trans he1) (Real.exp_pos _).le (by positivity)
      _ ≤ 20 := by norm_num
  -- Combine all into uniform constant `C_ch`
  refine ⟨hUV_jet.mono_C hτ0 (le_max_left _ _),
    hRsm_jet.mono_C hτ0 ((le_max_left _ _).trans (le_max_right _ _)),
    hTd_jet.mono_C hτ0 ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    hz_jet.mono_C hτ0 ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    hexp_jet.mono_C hτ0 ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    hz_mapsU, hz_mapsK⟩

/-- info: 'FormalResearch.SignUncertainty.hhatMid_chartV_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatMid_chartV_jets

/-- info: 'FormalResearch.SignUncertainty.hhatMid_chart_factors_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatMid_chart_factors_jet

end FormalResearch.SignUncertainty
