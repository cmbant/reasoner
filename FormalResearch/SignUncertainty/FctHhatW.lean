/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpAdmiss
public import FormalResearch.SignUncertainty.FctKernelCEBand
public import FormalResearch.SignUncertainty.FctCompDPart2a
public import FormalResearch.SignUncertainty.StripAdmissLift

/-!
# The multiplier `W̃_ĥ^{warp}` of the Fourier-side seed: regularised form and `StripM1` (`fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`")

`whatMul c Φ Dd ζ = |C_Ai| c^{-5/6} Φ(1-ζ) Dd(ζ) · H_CE(1-ζ) e^{-h(ζ)} (1-ζ)^{-1/2} (1/c+ζ)^{-1/2}`, the regularised form of
`W̃_ĥ^{warp}(ζ) = -W̃_{-h}^{warp}(1-ζ) = |C_Ai| c^{-5/6} Φ̂_c(1-ζ) D(1-ζ) (H_CE/G_-)(1-ζ) q_λ(ζ)` (`(fct:Wce-warp)`): by `ζ^{1/2} q_λ(ζ) = (λ+ζ)^{-1/2}`... the
`ζ^{-1/2}` of `H_CE/G_-` cancels against `q_λ(ζ)` (`whatMul_eq`), so the removable singularity at `ζ = 0` is filled.  `HatSplitData Φ`: the properties of
`Φ̂_c` used (holomorphy on `Re > 0`, continuity on `S̄`, real symmetry, `O(ζ³)` at `0`, `log log` growth).

* `whatMul_strip`: `StripM1 (whatMul c Φ Dd)` (hence `StripW1 (3/2)`), given `HatSplitData Φ`, `CompData Dd`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `(b/d)^{1/2} = b^{1/2}/d^{1/2}` for `Re b ≥ 0`, `Re d > 0`. -/
lemma cpow_half_div_re {b d : ℂ} (hb : 0 ≤ b.re) (hd : 0 < d.re) :
    (b / d) ^ (1 / 2 : ℂ) = b ^ (1 / 2 : ℂ) / d ^ (1 / 2 : ℂ) := by
  have hdarg : d.arg ≠ π := arg_ne_pi_of_re_nonneg hd.le
  have h1 : |b.arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hb
  have h2 : |d.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hd)
  have hcond : b.arg + (d⁻¹).arg ∈ Set.Ioc (-π) π := by
    rw [Complex.arg_inv, ite_eq_right hdarg]
    have a1 := abs_le.mp h1
    have a2 := abs_lt.mp h2
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, Real.pi_pos]
  rw [div_eq_mul_inv, Complex.mul_cpow hcond, Complex.inv_cpow _ _ hdarg, ← div_eq_mul_inv]

/-- Data of `Φ̂_c` used for the Fourier-side multiplier. -/
structure HatSplitData (Φ : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ Φ {ζ : ℂ | 0 < ζ.re}
  cont : ContinuousOn Φ closedStrip
  conj : ∀ ζ ∈ closedStrip, Φ (starRingEnd ℂ ζ) = starRingEnd ℂ (Φ ζ)
  cubic : ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ ∈ closedStrip, ‖ζ‖ ≤ 1 → ‖Φ ζ‖ ≤ M * ‖ζ‖ ^ 3
  loglog : ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ ∈ closedStrip, ‖Φ ζ‖ ≤ M * Real.log (Real.log (4 + |ζ.im|))

/-- `W̃_ĥ^{warp}` in regularised form. -/
noncomputable def whatMul (c : ℝ) (Φ Dd : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  ((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) * Φ (1 - ζ) * Dd ζ *
    (uctHCE (1 - ζ) * Complex.exp (-outerHbar ζ) * (1 - ζ) ^ (-(1 / 2 : ℂ)) * (((1 / c : ℝ) : ℂ) + ζ) ^ (-(1 / 2 : ℂ)))

/-- `q_λ(w) = √(w/(λ+w))`, `λ = 1/c` (as in `FctCEPairWarp.qLam`). -/
noncomputable def qLamC (c : ℝ) (w : ℂ) : ℂ := (w / ((1 / c : ℝ) + w)) ^ (1 / 2 : ℂ)

lemma whatMul_eq {c : ℝ} (hc : 0 < c) (Φ Dd : ℂ → ℂ) {ζ : ℂ} (hζ : ζ ∈ closedStrip) (h0 : ζ ≠ 0) (h1 : ζ ≠ 1) :
    whatMul c Φ Dd ζ = ((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) * Φ (1 - ζ) * Dd ζ *
      (ctHGk .ce (-1) (1 - ζ) * qLamC c ζ) := by
  have hsub : (1 - ζ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hlam : (0 : ℝ) < 1 / c := by positivity
  have hdre : 0 < (((1 / c : ℝ) : ℂ) + ζ).re := by simp; have := inv_pos.mpr hc; linarith [hζ.1]
  have hd0 : (((1 / c : ℝ) : ℂ) + ζ) ≠ 0 := fun h => by rw [h] at hdre; simp at hdre
  unfold whatMul ctHGk ctZK qLamC
  rw [outerHbar_oneSub hζ, sub_sub_cancel, cpow_half_div_re hζ.1 hdre]
  have e1 : (1 - ζ) ^ (5 / 2 : ℂ) = (1 - ζ) ^ 2 * (1 - ζ) ^ (1 / 2 : ℂ) := by
    rw [show (5 / 2 : ℂ) = 2 + 1 / 2 by norm_num, Complex.cpow_add _ _ hsub]
    congr 1
    exact_mod_cast Complex.cpow_natCast (1 - ζ) 2
  have e2 : ζ ^ (5 / 2 : ℂ) = ζ ^ 2 * ζ ^ (1 / 2 : ℂ) := by
    rw [show (5 / 2 : ℂ) = 2 + 1 / 2 by norm_num, Complex.cpow_add _ _ h0]
    congr 1
    exact_mod_cast Complex.cpow_natCast ζ 2
  have n1 : (1 - ζ) ^ (-(1 / 2 : ℂ)) = ((1 - ζ) ^ (1 / 2 : ℂ))⁻¹ := Complex.cpow_neg _ _
  have n2 : (((1 / c : ℝ) : ℂ) + ζ) ^ (-(1 / 2 : ℂ)) = ((((1 / c : ℝ) : ℂ) + ζ) ^ (1 / 2 : ℂ))⁻¹ := Complex.cpow_neg _ _
  have p1 : (1 - ζ) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hsub)
  have p2 : ζ ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h0)
  have p3 : (((1 / c : ℝ) : ℂ) + ζ) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hd0)
  rw [e1, e2, n1, n2]
  have q1 : (1 - ζ) ^ 2 ≠ 0 := pow_ne_zero 2 hsub
  have q2 : ζ ^ 2 ≠ 0 := pow_ne_zero 2 h0
  field_simp
  ring

section Strip

variable {c : ℝ} {Φ Dd : ℂ → ℂ}

lemma whatMul_hol (hc : 0 < c) (hΦ : HatSplitData Φ) (hD : CompData Dd) : DifferentiableOn ℂ (whatMul c Φ Dd) strip := by
  have hs1 : ∀ ζ ∈ strip, 1 - ζ ∈ strip := fun ζ hζ => ⟨by simp; linarith [hζ.2], by simp; linarith [hζ.1]⟩
  have hA : DifferentiableOn ℂ (fun ζ => Φ (1 - ζ)) strip :=
    hΦ.hol.comp (differentiableOn_const _ |>.sub differentiableOn_id) (fun ζ hζ => (hs1 ζ hζ).1)
  have hC : DifferentiableOn ℂ (fun ζ => uctHCE (1 - ζ)) strip := by
    unfold uctHCE
    refine (differentiableOn_const _).div ?_ fun ζ hζ => ?_
    · exact (differentiableOn_const _).mul ((((differentiableOn_const _).sub differentiableOn_id).const_mul _ |>.div_const 2 |> fun h => Complex.differentiable_sin.comp_differentiableOn h).pow 2)
    · have h1 : (1 - ζ) ∈ closedStrip := ⟨(hs1 ζ hζ).1.le, (hs1 ζ hζ).2.le⟩
      have h2 : (1 - ζ) ≠ 0 := fun h => by have := (hs1 ζ hζ).1; rw [h] at this; simp at this
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (ce_sin_half_ne_zero_strip h1 h2))
  have hE : DifferentiableOn ℂ (fun ζ => Complex.exp (-outerHbar ζ)) strip :=
    (differentiableOn_outerH.congr fun z hz => outerHbar_of_mem_strip hz).neg.cexp
  have hF : DifferentiableOn ℂ (fun ζ : ℂ => (1 - ζ) ^ (-(1 / 2 : ℂ))) strip :=
    DifferentiableOn.cpow (differentiableOn_const _ |>.sub differentiableOn_id) (differentiableOn_const _)
      (fun ζ hζ => Or.inl (hs1 ζ hζ).1)
  have hG : DifferentiableOn ℂ (fun ζ : ℂ => (((1 / c : ℝ) : ℂ) + ζ) ^ (-(1 / 2 : ℂ))) strip :=
    DifferentiableOn.cpow (differentiableOn_const _ |>.add differentiableOn_id) (differentiableOn_const _)
      (fun ζ hζ => Or.inl (by simp; have := inv_pos.mpr hc; linarith [hζ.1]))
  unfold whatMul
  exact ((((differentiableOn_const _).mul hA).mul hD.hol).mul (((hC.mul hE).mul hF).mul hG))

lemma whatMul_conj (hc : 0 < c) (hΦ : HatSplitData Φ) (hD : CompData Dd) {ζ : ℂ} (hζ : ζ ∈ closedStrip) :
    whatMul c Φ Dd (starRingEnd ℂ ζ) = starRingEnd ℂ (whatMul c Φ Dd ζ) := by
  have h1 : (1 - ζ) ∈ closedStrip := ⟨by simp [hζ.2], by simp [hζ.1]⟩
  have hl : 0 < 1 / c := by positivity
  have hdre : 0 ≤ (((1 / c : ℝ) : ℂ) + ζ).re := by simp; have := inv_pos.mpr hc; linarith [hζ.1]
  have c1 : (1 - starRingEnd ℂ ζ) ^ (-(1 / 2 : ℂ)) = starRingEnd ℂ ((1 - ζ) ^ (-(1 / 2 : ℂ))) := by
    have := Complex.conj_cpow (1 - ζ) (-(1 / 2 : ℂ)) (arg_ne_pi_of_re_nonneg h1.1)
    have e : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_neg, Complex.conj_ofReal]
    rw [e] at this; simpa using this
  have c2 : (((1 / c : ℝ) : ℂ) + starRingEnd ℂ ζ) ^ (-(1 / 2 : ℂ)) =
      starRingEnd ℂ ((((1 / c : ℝ) : ℂ) + ζ) ^ (-(1 / 2 : ℂ))) := by
    have := Complex.conj_cpow (((1 / c : ℝ) : ℂ) + ζ) (-(1 / 2 : ℂ)) (arg_ne_pi_of_re_nonneg hdre)
    have e : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_neg, Complex.conj_ofReal]
    rw [e] at this
    simpa using this
  have e1 : (1 : ℂ) - starRingEnd ℂ ζ = starRingEnd ℂ (1 - ζ) := by simp
  unfold whatMul
  rw [e1, hΦ.conj _ h1, hD.conj ζ hζ, uctHCE_conj, ← e1, outerHbar_conj hζ, ← map_neg, Complex.exp_conj, c1, c2]
  simp only [map_mul, Complex.conj_ofReal]

lemma norm_uctHCE_le {w : ℂ} (hw : w ∈ closedStrip) (hw1 : ‖w‖ ≤ 1) (hw0 : w ≠ 0) :
    ‖uctHCE w‖ ≤ π ^ 2 / ‖w‖ ^ 2 := by
  have hs := (norm_sin_pi_div_two_ge hw).1
  have hm : min 1 ‖w‖ = ‖w‖ := min_eq_right hw1
  rw [hm] at hs
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  unfold uctHCE
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    show ‖(4 : ℂ)‖ = 4 by simp]
  have hsin : 0 < ‖Complex.sin (π * w / 2)‖ := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : ‖w‖ ^ 2 ≤ 4 * ‖Complex.sin (π * w / 2)‖ ^ 2 := by nlinarith [hs]
  nlinarith [mul_nonneg (sq_nonneg π) (sub_nonneg.2 h4)]

lemma norm_cpow_neg_half {w : ℂ} (hw : w ≠ 0) : ‖w ^ (-(1 / 2 : ℂ))‖ = ‖w‖ ^ (-(1 / 2 : ℝ)) := by
  rw [Complex.norm_cpow_of_ne_zero hw]; simp

lemma isClosed_closedStrip' : IsClosed closedStrip :=
  (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le Complex.continuous_re continuous_const)

lemma whatMul_cont_ne_one (hc : 0 < c) (hΦ : HatSplitData Φ) (hD : CompData Dd) :
    ContinuousOn (whatMul c Φ Dd) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 1} := by
  have hsub : {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 1} ⊆ closedStrip := fun ζ hζ => hζ.1
  have hm1 : ∀ ζ ∈ {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 1}, 1 - ζ ∈ closedStrip := fun ζ hζ =>
    ⟨by simp [hζ.1.2], by simp [hζ.1.1]⟩
  have hne : ∀ ζ ∈ {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 1}, 1 - ζ ≠ 0 := fun ζ hζ h => hζ.2 (by linear_combination -h)
  have hA : ContinuousOn (fun ζ => Φ (1 - ζ)) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 1} :=
    hΦ.cont.comp (continuousOn_const.sub continuousOn_id) hm1
  have hC : ContinuousOn (fun ζ => uctHCE (1 - ζ)) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 1} := by
    unfold uctHCE
    refine continuousOn_const.div ?_ fun ζ hζ => ?_
    · exact continuousOn_const.mul ((Complex.continuous_sin.comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div_const 2)).pow 2)
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (ce_sin_half_ne_zero_strip (hm1 ζ hζ) (hne ζ hζ)))
  have hE : ContinuousOn (fun ζ => Complex.exp (-outerHbar ζ)) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 1} :=
    (continuousOn_outerHbar.mono hsub).neg.cexp
  have hF : ContinuousOn (fun ζ : ℂ => (1 - ζ) ^ (-(1 / 2 : ℂ))) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 1} :=
    (DifferentiableOn.cpow (differentiableOn_const _ |>.sub differentiableOn_id) (differentiableOn_const _)
      (fun ζ hζ => mem_slit_of_closedStrip (hm1 ζ hζ) (hne ζ hζ))).continuousOn
  have hG : ContinuousOn (fun ζ : ℂ => (((1 / c : ℝ) : ℂ) + ζ) ^ (-(1 / 2 : ℂ))) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 1} :=
    (DifferentiableOn.cpow (differentiableOn_const _ |>.add differentiableOn_id) (differentiableOn_const _)
      (fun ζ hζ => Or.inl (by simp; have := inv_pos.mpr hc; linarith [hζ.1.1]))).continuousOn
  unfold whatMul
  exact ((((continuousOn_const.mul hA).mul (hD.cont.mono hsub)).mul (((hC.mul hE).mul hF).mul hG)))

lemma whatMul_cont_one (hc : 0 < c) (hΦ : HatSplitData Φ) (hD : CompData Dd) :
    ContinuousWithinAt (whatMul c Φ Dd) closedStrip 1 := by
  obtain ⟨M, hM0, hcub⟩ := hΦ.cubic
  obtain ⟨B, hB⟩ := hD.bd
  have hl : 0 < 1 / c := by positivity
  have hK : IsCompact (closedStrip ∩ Metric.closedBall (1 : ℂ) 1) :=
    (isCompact_closedBall (1 : ℂ) 1).inter_left isClosed_closedStrip'
  obtain ⟨E, hE⟩ := hK.exists_bound_of_continuousOn
    (((continuousOn_outerHbar.neg.cexp).mono (fun ζ (hζ : ζ ∈ closedStrip ∩ Metric.closedBall (1 : ℂ) 1) => hζ.1)))
  have hΦ0 : Φ 0 = 0 := by
    have := hcub 0 ⟨le_rfl, by norm_num⟩ (by simp)
    simpa using this
  have hW1 : whatMul c Φ Dd 1 = 0 := by unfold whatMul; simp [hΦ0]
  set Cc : ℝ := |uctCAi| * c ^ (-(5 / 6 : ℝ)) with hCc
  set K : ℝ := |Cc| * M * |B| * π ^ 2 * |E| * (1 / c) ^ (-(1 / 2 : ℝ)) with hKdef
  have hK0 : 0 ≤ K := by positivity
  -- pointwise bound
  have hbd : ∀ ζ ∈ closedStrip, ‖1 - ζ‖ ≤ 1 → ‖whatMul c Φ Dd ζ‖ ≤ K * ‖1 - ζ‖ ^ (1 / 2 : ℝ) := by
    intro ζ hζ hw1
    have hw : (1 - ζ) ∈ closedStrip := ⟨by simp [hζ.2], by simp [hζ.1]⟩
    by_cases hz1 : ζ = 1
    · subst hz1; simp [hW1]
    have hw0 : 1 - ζ ≠ 0 := fun h => hz1 (by linear_combination -h)
    have hwpos : 0 < ‖1 - ζ‖ := norm_pos_iff.mpr hw0
    set t : ℝ := ‖1 - ζ‖ with ht
    have b1 : ‖Φ (1 - ζ)‖ ≤ M * t ^ 3 := hcub _ hw hw1
    have b2 : ‖Dd ζ‖ ≤ |B| := (hB ζ hζ).trans (le_abs_self _)
    have b3 : ‖uctHCE (1 - ζ)‖ ≤ π ^ 2 / t ^ 2 := norm_uctHCE_le hw hw1 hw0
    have hζb : ζ ∈ closedStrip ∩ Metric.closedBall (1 : ℂ) 1 := ⟨hζ, by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hw1⟩
    have b4 : ‖Complex.exp (-outerHbar ζ)‖ ≤ |E| := (hE ζ hζb).trans (le_abs_self _)
    have b5 : ‖(1 - ζ) ^ (-(1 / 2 : ℂ))‖ ≤ t ^ (-(1 / 2 : ℝ)) := (norm_cpow_neg_half hw0).le
    have hdre : 0 < (((1 / c : ℝ) : ℂ) + ζ).re := by simp; have := inv_pos.mpr hc; linarith [hζ.1]
    have hd0 : (((1 / c : ℝ) : ℂ) + ζ) ≠ 0 := fun h => by rw [h] at hdre; simp at hdre
    have b6 : ‖(((1 / c : ℝ) : ℂ) + ζ) ^ (-(1 / 2 : ℂ))‖ ≤ (1 / c) ^ (-(1 / 2 : ℝ)) := by
      rw [norm_cpow_neg_half hd0]
      have : 1 / c ≤ ‖(((1 / c : ℝ) : ℂ) + ζ)‖ := by
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        rw [Complex.add_re, Complex.ofReal_re, abs_of_nonneg (by linarith [hζ.1])]; linarith [hζ.1]
      exact Real.rpow_le_rpow_of_nonpos hl this (by norm_num)
    unfold whatMul
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpow : t ^ 3 * (π ^ 2 / t ^ 2) * t ^ (-(1 / 2 : ℝ)) = π ^ 2 * t ^ (1 / 2 : ℝ) := by
      have : t ^ 3 * (π ^ 2 / t ^ 2) = π ^ 2 * t := by field_simp
      rw [this, mul_assoc, ← Real.rpow_one_add' hwpos.le (by norm_num : (1 : ℝ) + -(1 / 2) ≠ 0)]
      norm_num
    calc |Cc| * ‖Φ (1 - ζ)‖ * ‖Dd ζ‖ * (‖uctHCE (1 - ζ)‖ * ‖Complex.exp (-outerHbar ζ)‖ * ‖(1 - ζ) ^ (-(1 / 2 : ℂ))‖ *
          ‖(((1 / c : ℝ) : ℂ) + ζ) ^ (-(1 / 2 : ℂ))‖)
        ≤ |Cc| * (M * t ^ 3) * |B| * ((π ^ 2 / t ^ 2) * |E| * t ^ (-(1 / 2 : ℝ)) * (1 / c) ^ (-(1 / 2 : ℝ))) := by
          gcongr
      _ = K * t ^ (1 / 2 : ℝ) := by
          have : |Cc| * (M * t ^ 3) * |B| * ((π ^ 2 / t ^ 2) * |E| * t ^ (-(1 / 2 : ℝ)) * (1 / c) ^ (-(1 / 2 : ℝ))) =
              |Cc| * M * |B| * |E| * (1 / c) ^ (-(1 / 2 : ℝ)) * (t ^ 3 * (π ^ 2 / t ^ 2) * t ^ (-(1 / 2 : ℝ))) := by ring
          rw [this, hpow, hKdef]; ring
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min 1 ((ε / (K + 1)) ^ 2), lt_min one_pos (by positivity), fun ζ hζ hd => ?_⟩
  rw [dist_eq_norm, hW1, sub_zero]
  have hd' : ‖1 - ζ‖ < min 1 ((ε / (K + 1)) ^ 2) := by rw [norm_sub_rev, ← dist_eq_norm]; exact hd
  have h1 : ‖1 - ζ‖ ≤ 1 := (hd'.trans_le (min_le_left _ _)).le
  refine (hbd ζ hζ h1).trans_lt ?_
  have h2 : ‖1 - ζ‖ < (ε / (K + 1)) ^ 2 := hd'.trans_le (min_le_right _ _)
  have h3 : ‖1 - ζ‖ ^ (1 / 2 : ℝ) < ε / (K + 1) := by
    have := Real.rpow_lt_rpow (norm_nonneg _) h2 (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this |> fun h => by simpa using h
  calc K * ‖1 - ζ‖ ^ (1 / 2 : ℝ) ≤ (K + 1) * ‖1 - ζ‖ ^ (1 / 2 : ℝ) := by
        gcongr; linarith
    _ < (K + 1) * (ε / (K + 1)) := by gcongr
    _ = ε := by field_simp

lemma whatMul_cont (hc : 0 < c) (hΦ : HatSplitData Φ) (hD : CompData Dd) : ContinuousOn (whatMul c Φ Dd) closedStrip := by
  intro ζ hζ
  by_cases h1 : ζ = 1
  · subst h1; exact whatMul_cont_one hc hΦ hD
  · have hnh : {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 1} ∈ 𝓝[closedStrip] ζ := by
      have hn : {w : ℂ | w ≠ 1} ∈ 𝓝 ζ := isOpen_ne.mem_nhds h1
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hn)
    exact ((whatMul_cont_ne_one hc hΦ hD).continuousWithinAt ⟨hζ, h1⟩).mono_of_mem_nhdsWithin hnh

lemma norm_qLamC_le (hc : 0 < c) {ζ : ℂ} (hζ0 : 0 ≤ ζ.re) (hne : ζ ≠ 0) : ‖qLamC c ζ‖ ≤ 1 := by
  have hl : 0 < 1 / c := by positivity
  have hdre : 0 < (((1 / c : ℝ) : ℂ) + ζ).re := by simp; have := inv_pos.mpr hc; have := hζ0; linarith
  have hd0 : (((1 / c : ℝ) : ℂ) + ζ) ≠ 0 := fun h => by rw [h] at hdre; simp at hdre
  have hq0 : ζ / (((1 / c : ℝ) : ℂ) + ζ) ≠ 0 := div_ne_zero hne hd0
  unfold qLamC
  rw [Complex.norm_cpow_of_ne_zero hq0]
  simp only [Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im, zero_div, mul_zero, Real.exp_zero, div_one]
  have hle : ‖ζ / (((1 / c : ℝ) : ℂ) + ζ)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hd0)]
    have hsq : Complex.normSq ζ ≤ Complex.normSq (((1 / c : ℝ) : ℂ) + ζ) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
      nlinarith
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg ζ, norm_nonneg (((1 / c : ℝ) : ℂ) + ζ)]
  exact Real.rpow_le_one (norm_nonneg _) hle (by norm_num)

lemma whatMul_bound (hc : 0 < c) (hΦ : HatSplitData Φ) (hD : CompData Dd) :
    ∃ C : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → ‖whatMul c Φ Dd ζ‖ ≤ C * (1 + |ζ.im|) ^ (-(2 : ℝ)) := by
  have hcont := whatMul_cont hc hΦ hD
  obtain ⟨M, hM, hll⟩ := hΦ.loglog
  obtain ⟨BD, hBD⟩ := hD.bd
  obtain ⟨K, hK0, hK⟩ := KernelBandFacts.far (kind := .ce) (-1 : ℝ)
  obtain ⟨M10, hM100, hM10⟩ := poly_exp_le_n 10
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc (-(1 / 2 : ℝ)) (1 / 2)) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C0, hC0⟩ := hcomp.exists_bound_of_continuousOn (hcont.mono (fun ζ hζ => ⟨hζ.1.1, hζ.1.2⟩))
  have hC0' : ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → |ζ.im| ≤ 1 / 2 → ‖whatMul c Φ Dd ζ‖ ≤ C0 := fun ζ h0 h1 h2 =>
    hC0 ζ ⟨⟨h0, h1⟩, abs_le.mp h2⟩
  have hC00 : 0 ≤ C0 := le_trans (norm_nonneg _) (hC0' 0 (by simp) (by simp) (by simp))
  set Cc : ℝ := |uctCAi| * c ^ (-(5 / 6 : ℝ)) with hCc
  set Kf : ℝ := |Cc| * (4 * M) * |BD| * K with hKf
  have hKf0 : 0 ≤ Kf := by positivity
  refine ⟨max (C0 * (9 / 4)) (Kf * M10), fun ζ h0 h1 => ?_⟩
  set x : ℝ := |ζ.im| with hx
  have hx0 : 0 ≤ x := abs_nonneg _
  have hp : 0 < (1 + x) ^ 2 := by positivity
  rw [rpow_neg_two_eq (by linarith)]
  rw [← div_eq_mul_one_div, le_div_iff₀ hp]
  rcases lt_or_ge x (1 / 2) with hlt | hge
  · have := hC0' ζ h0 h1 hlt.le
    have h2 : (1 + x) ^ 2 ≤ 9 / 4 := by nlinarith
    calc ‖whatMul c Φ Dd ζ‖ * (1 + x) ^ 2 ≤ C0 * (9 / 4) := mul_le_mul this h2 hp.le hC00
      _ ≤ _ := le_max_left _ _
  · have hcl : ζ ∈ closedStrip := ⟨h0, h1⟩
    have h1cl : (1 - ζ) ∈ closedStrip := ⟨by simp [h1], by simp [h0]⟩
    have hζ0 : ζ ≠ 0 := fun h => by
      have : ζ.im = 0 := by rw [h]; simp
      rw [hx, this] at hge; simp at hge; linarith
    have hζ1 : ζ ≠ 1 := fun h => by
      have : ζ.im = 0 := by rw [h]; simp
      rw [hx, this] at hge; simp at hge; linarith
    have hA := splitting_norm_le hM hll h1cl
    have him : |(1 - ζ).im| = x := by simp [hx]
    rw [him] at hA
    have hC : ‖Dd ζ‖ ≤ |BD| := (hBD ζ hcl).trans (le_abs_self _)
    have hH := hK (1 - ζ) h1cl (by rw [him]; exact hge)
    rw [him] at hH
    have hq := norm_qLamC_le hc h0 hζ0
    have h3 := hM10 x hx0
    rw [whatMul_eq hc Φ Dd hcl hζ0 hζ1]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hprod : ‖Φ (1 - ζ)‖ * ‖Dd ζ‖ * (‖ctHGk .ce (-1) (1 - ζ)‖ * ‖qLamC c ζ‖) ≤
        (4 * M * (1 + x)) * |BD| * (K * ((1 + x) ^ 6 * Real.exp (-(π * x))) * 1) := by
      gcongr
    calc |Cc| * ‖Φ (1 - ζ)‖ * ‖Dd ζ‖ * (‖ctHGk .ce (-1) (1 - ζ)‖ * ‖qLamC c ζ‖) * (1 + x) ^ 2
        = |Cc| * (‖Φ (1 - ζ)‖ * ‖Dd ζ‖ * (‖ctHGk .ce (-1) (1 - ζ)‖ * ‖qLamC c ζ‖)) * (1 + x) ^ 2 := by ring
      _ ≤ |Cc| * ((4 * M * (1 + x)) * |BD| * (K * ((1 + x) ^ 6 * Real.exp (-(π * x))) * 1)) * (1 + x) ^ 2 := by
          gcongr
      _ = Kf * ((1 + x) ^ 9 * Real.exp (-(π * x))) := by rw [hKf]; ring
      _ ≤ Kf * ((1 + x) ^ 10 * Real.exp (-(π * x))) := by
          have hx1 : (1 + x) ^ 9 ≤ (1 + x) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx1 (Real.exp_pos _).le) hKf0
      _ ≤ Kf * M10 := mul_le_mul_of_nonneg_left h3 hKf0
      _ ≤ _ := le_max_right _ _

/-- **`StripM1` of the regularised Fourier-side multiplier** `whatMul c Φ D` (`StripW1 (3/2)` by `StripM1.toStripW1`). Proved. -/
theorem whatMul_stripM1 (hc : 0 < c) (hΦ : HatSplitData Φ) (hD : CompData Dd) : StripM1 (whatMul c Φ Dd) where
  hol := whatMul_hol hc hΦ hD
  cont := whatMul_cont hc hΦ hD
  real := fun _ζ h0 h1 => whatMul_conj hc hΦ hD ⟨h0, h1⟩
  bound := whatMul_bound hc hΦ hD

end Strip

/-- info: 'FormalResearch.SignUncertainty.whatMul_stripM1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms whatMul_stripM1

/-- info: 'FormalResearch.SignUncertainty.whatMul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms whatMul_eq

end FormalResearch.SignUncertainty
