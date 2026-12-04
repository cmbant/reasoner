module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Cpt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidComb

/-!
# FIVE-U package E8, part 42: the smooth part of `phiF` is tip-gauge regular uniformly in `δ ∈ [0, 1/4]` (step C5.2d)

`phiF δ x = y³ · gS(x, δ)` with `y² = v = v_x(x)` and
`gS(x, δ) = √(x/ξ_*) ((1 - e^{-4πx})/(1 - e^{-4πξ_*}))² / (2 u_δ(v) (1 - v)² √(1 + 6v + v²))`, `u_δ(v) = ((1+v)/(1+(1-δ)²v))^{1/4}`.
`gS` is jointly smooth and positive near `[ξ_*, ξ_* + r] × [0, 1/4]` (`gS_contDiffAt`, `gS_pos`), hence `RegX` by `regX_of_C2`.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign OuterStrip

/-- `v(x) = (cosh πx - √2)/(cosh πx + √2)`. -/
noncomputable def vv (x : ℝ) : ℝ := (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2)

lemma vv_contDiff : ContDiff ℝ ⊤ vv := by
  unfold vv
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  refine ContDiff.div ?_ ?_ (fun x => by have := Real.cosh_pos (π * x); positivity)
  · exact ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).sub contDiff_const
  · exact ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).add contDiff_const

lemma vv_nonneg {x : ℝ} (hx : xiStar ≤ x) : 0 ≤ vv x := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  unfold vv
  have : √2 ≤ Real.cosh (π * x) := by
    rw [← cosh_pi_xiStar, Real.cosh_le_cosh]
    have hpi := Real.pi_pos
    rw [abs_of_pos (mul_pos hpi xiStar_pos), abs_of_pos (mul_pos hpi (xiStar_pos.trans_le hx))]
    exact mul_le_mul_of_nonneg_left hx hpi.le
  have h2 := Real.cosh_pos (π * x)
  exact div_nonneg (by linarith) (by linarith)

lemma vv_lt_one (x : ℝ) : vv x < 1 := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  unfold vv
  have h2 := Real.cosh_pos (π * x)
  rw [div_lt_one (by linarith)]
  linarith

/-- The smooth part of `phiFOf D`, as a function of `p = (x, δ)`. -/
noncomputable def gSOf (D : OuterStrip.UpperDatum) (p : ℝ × ℝ) : ℝ :=
  (p.1 / xiStar) ^ ((D.prob.w : ℝ) - 1 / 2) *
      (D.prob.nullPoly (Real.exp (-(4 * π * p.1))) /
        D.prob.nullPoly (Real.exp (-(4 * π * xiStar)))) /
    (2 * ((1 + vv p.1) / (1 + (1 - p.2) ^ 2 * vv p.1)) ^ (1 / 4 : ℝ) * (1 - vv p.1) ^ 2 *
      (1 + 6 * vv p.1 + vv p.1 ^ 2) ^ (1 / 2 : ℝ))

lemma gSOf_pos (D : OuterStrip.UpperDatum) {x δ : ℝ} (hx : xiStar ≤ x) : 0 < gSOf D (x, δ) := by
  have hv0 := vv_nonneg hx
  have hv1 := vv_lt_one x
  have hxi := xiStar_pos
  have hx0 : 0 < x := hxi.trans_le hx
  have he : Real.exp (-(4 * π * x)) < 1 := by
    have h := Real.exp_lt_exp.2 (show -(4 * π * x) < 0 by have := Real.pi_pos; nlinarith)
    rwa [Real.exp_zero] at h
  have he' : Real.exp (-(4 * π * xiStar)) < 1 := by
    have h := Real.exp_lt_exp.2 (show -(4 * π * xiStar) < 0 by have := Real.pi_pos; nlinarith)
    rwa [Real.exp_zero] at h
  have hQ : 0 < D.prob.nullPoly (Real.exp (-(4 * π * x))) :=
    D.prob.nullPoly_pos (Real.exp_pos _).le he
  have hQ' : 0 < D.prob.nullPoly (Real.exp (-(4 * π * xiStar))) :=
    D.prob.nullPoly_pos (Real.exp_pos _).le he'
  unfold gSOf
  simp only
  have h1 : 0 < 1 - vv x := by linarith
  have hA : 0 < 1 + (1 - δ) ^ 2 * vv x := by positivity
  positivity

lemma gSOf_contDiffAt (D : OuterStrip.UpperDatum) {x δ : ℝ} (hx : xiStar ≤ x) :
    ContDiffAt ℝ 2 (gSOf D) (x, δ) := by
  have hv0 := vv_nonneg hx
  have hv1 := vv_lt_one x
  have hxi := xiStar_pos
  have hx0 : 0 < x := hxi.trans_le hx
  have h1 : 0 < 1 - vv x := by linarith
  have hA : 0 < 1 + (1 - δ) ^ 2 * vv x := by positivity
  have hV : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => vv p.1) (x, δ) :=
    (vv_contDiff.of_le le_top).contDiffAt.comp (x, δ) contDiffAt_fst
  have hX : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => p.1) (x, δ) := contDiffAt_fst
  have hD : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => p.2) (x, δ) := contDiffAt_snd
  have hQ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => D.prob.nullPoly (Real.exp (-(4 * π * p.1)))) (x, δ) := by
    unfold Crossing.FixedWeightProblem.nullPoly
    have hfin : ∀ s : Finset (Fin D.prob.m),
        ContDiffAt ℝ 2 (fun p : ℝ × ℝ => ∏ l ∈ s, (1 - (Real.exp (-(4 * π * p.1))) ^ (D.prob.μ l))) (x, δ) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
      | cons a s ha ih =>
        have hf : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => 1 - (Real.exp (-(4 * π * p.1))) ^ (D.prob.μ a)) (x, δ) :=
          contDiffAt_const.sub ((Real.contDiff_exp.contDiffAt.comp _ (contDiffAt_const.mul hX).neg).rpow_const_of_ne
            (Real.exp_pos _).ne')
        simpa only [Finset.prod_cons] using hf.mul ih
    exact hfin Finset.univ
  unfold gSOf
  refine ContDiffAt.div ?_ ?_ (by positivity)
  · refine ContDiffAt.mul ?_ (hQ.div_const _)
    exact (hX.div_const _).rpow_const_of_ne (by positivity)
  · refine ContDiffAt.mul (ContDiffAt.mul (ContDiffAt.mul contDiffAt_const ?_) ?_) ?_
    · refine ContDiffAt.rpow_const_of_ne (ContDiffAt.div (contDiffAt_const.add hV)
        (contDiffAt_const.add (((contDiffAt_const.sub hD).pow 2).mul hV)) (by positivity)) (by positivity)
    · exact (contDiffAt_const.sub hV).pow 2
    · exact ContDiffAt.rpow_const_of_ne ((contDiffAt_const.add (contDiffAt_const.mul hV)).add (hV.pow 2))
        (by positivity)

/-- `phiFOf D = y³ gSOf D`. -/
lemma phiFOf_eq_gSOf (D : OuterStrip.UpperDatum) {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : xiStar < x) :
    phiFOf D δ x = yOfX x ^ 3 * gSOf D (x, δ) := by
  obtain ⟨hy0, hy1⟩ := FiveTerm.UpperE1.yOfX_mem hx
  have hy2 : yOfX x ^ 2 = vv x := FiveTerm.UpperE1.yOfX_sq_eq hx.le
  have hm0 : 0 < ‖mEps δ (Complex.I * ((yOfX x : ℝ) : ℂ))‖ := by
    have := one_le_norm_mEps_slit hy0 hy1 hδ0 hδ1
    linarith
  have hm4 := norm_mEps_slit_pow4 hy0 hy1 hδ0 hδ1
  rw [hy2] at hm4
  have hm : ‖mEps δ (Complex.I * ((yOfX x : ℝ) : ℂ))‖ = ((1 + vv x) / (1 + (1 - δ) ^ 2 * vv x)) ^ (1 / 4 : ℝ) := by
    rw [← hm4, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    norm_num
  rw [phiFOf_closed D hδ0 hδ1 hx, hm]
  have h4 : yOfX x ^ 4 = (yOfX x ^ 2) ^ 2 := by ring
  rw [h4, hy2]
  unfold gSOf
  simp only [Real.sqrt_eq_rpow]
  ring

/-- **Regularity of the smooth part of `phiFOf D`**, uniformly in `δ ∈ [0, 1/4]`. -/
theorem gSOf_regX (D : OuterStrip.UpperDatum) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0 : ℝ) (1 / 4),
    RegX xiStar r (fun x => gSOf D (x, δ)) (fun x => fderiv ℝ (gSOf D) (x, δ) (1, 0))
      (fun x => fderiv ℝ (fderiv ℝ (gSOf D)) (x, δ) (1, 0) (1, 0)) C :=
  regX_of_C2 hr isCompact_Icc ⟨0, by norm_num, by norm_num⟩
    (fun p hp => gSOf_contDiffAt D (x := p.1) (δ := p.2) hp.1.1)
    (fun p hp => gSOf_pos D (x := p.1) (δ := p.2) hp.1.1)

/-- The smooth part of `phiF`, as a function of `p = (x, δ)`. -/
noncomputable def gS (p : ℝ × ℝ) : ℝ :=
  (p.1 / xiStar) ^ (1 / 2 : ℝ) *
      ((1 - Real.exp (-(4 * π * p.1))) / (1 - Real.exp (-(4 * π * xiStar)))) ^ 2 /
    (2 * ((1 + vv p.1) / (1 + (1 - p.2) ^ 2 * vv p.1)) ^ (1 / 4 : ℝ) * (1 - vv p.1) ^ 2 *
      (1 + 6 * vv p.1 + vv p.1 ^ 2) ^ (1 / 2 : ℝ))

lemma gS_pos {x δ : ℝ} (hx : xiStar ≤ x) : 0 < gS (x, δ) := by
  have hv0 := vv_nonneg hx
  have hv1 := vv_lt_one x
  have hxi := xiStar_pos
  have hx0 : 0 < x := hxi.trans_le hx
  have he : Real.exp (-(4 * π * x)) < 1 := by
    have h := Real.exp_lt_exp.2 (show -(4 * π * x) < 0 by have := Real.pi_pos; nlinarith)
    rwa [Real.exp_zero] at h
  have he' : Real.exp (-(4 * π * xiStar)) < 1 := by
    have h := Real.exp_lt_exp.2 (show -(4 * π * xiStar) < 0 by have := Real.pi_pos; nlinarith)
    rwa [Real.exp_zero] at h
  unfold gS
  simp only
  have h1 : 0 < 1 - vv x := by linarith
  have hA : 0 < 1 + (1 - δ) ^ 2 * vv x := by positivity
  positivity

lemma gS_contDiffAt {x δ : ℝ} (hx : xiStar ≤ x) : ContDiffAt ℝ 2 gS (x, δ) := by
  have hv0 := vv_nonneg hx
  have hv1 := vv_lt_one x
  have hxi := xiStar_pos
  have hx0 : 0 < x := hxi.trans_le hx
  have h1 : 0 < 1 - vv x := by linarith
  have hA : 0 < 1 + (1 - δ) ^ 2 * vv x := by positivity
  have hV : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => vv p.1) (x, δ) :=
    (vv_contDiff.of_le le_top).contDiffAt.comp (x, δ) contDiffAt_fst
  have hX : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => p.1) (x, δ) := contDiffAt_fst
  have hD : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => p.2) (x, δ) := contDiffAt_snd
  unfold gS
  refine ContDiffAt.div ?_ ?_ (by positivity)
  · refine ContDiffAt.mul ?_ ?_
    · exact (hX.div_const _).rpow_const_of_ne (by positivity)
    · refine ContDiffAt.pow (ContDiffAt.div_const ?_ _) 2
      refine ContDiffAt.sub contDiffAt_const (Real.contDiff_exp.contDiffAt.comp _ ?_)
      exact (contDiffAt_const.mul hX).neg
  · refine ContDiffAt.mul (ContDiffAt.mul (ContDiffAt.mul contDiffAt_const ?_) ?_) ?_
    · refine ContDiffAt.rpow_const_of_ne (ContDiffAt.div (contDiffAt_const.add hV)
        (contDiffAt_const.add (((contDiffAt_const.sub hD).pow 2).mul hV)) (by positivity)) (by positivity)
    · exact (contDiffAt_const.sub hV).pow 2
    · exact ContDiffAt.rpow_const_of_ne ((contDiffAt_const.add (contDiffAt_const.mul hV)).add (hV.pow 2))
        (by positivity)

/-- `phiF = y³ gS`. -/
lemma phiF_eq_gS {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : xiStar < x) :
    phiF δ x = yOfX x ^ 3 * gS (x, δ) := by
  obtain ⟨hy0, hy1⟩ := FiveTerm.UpperE1.yOfX_mem hx
  have hy2 : yOfX x ^ 2 = vv x := FiveTerm.UpperE1.yOfX_sq_eq hx.le
  have hm0 : 0 < ‖mEps δ (Complex.I * ((yOfX x : ℝ) : ℂ))‖ := by
    have := one_le_norm_mEps_slit hy0 hy1 hδ0 hδ1
    linarith
  have hm4 := norm_mEps_slit_pow4 hy0 hy1 hδ0 hδ1
  rw [hy2] at hm4
  have hm : ‖mEps δ (Complex.I * ((yOfX x : ℝ) : ℂ))‖ = ((1 + vv x) / (1 + (1 - δ) ^ 2 * vv x)) ^ (1 / 4 : ℝ) := by
    rw [← hm4, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    norm_num
  rw [phiF_closed hδ0 hδ1 hx, hm]
  have h4 : yOfX x ^ 4 = (yOfX x ^ 2) ^ 2 := by ring
  rw [h4, hy2]
  unfold gS
  simp only [Real.sqrt_eq_rpow]
  ring

/-- **Regularity of the smooth part of `phiF`**, uniformly in `δ ∈ [0, 1/4]`. -/
theorem gS_regX {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0 : ℝ) (1 / 4),
    RegX xiStar r (fun x => gS (x, δ)) (fun x => fderiv ℝ gS (x, δ) (1, 0))
      (fun x => fderiv ℝ (fderiv ℝ gS) (x, δ) (1, 0) (1, 0)) C :=
  regX_of_C2 hr isCompact_Icc ⟨0, by norm_num, by norm_num⟩
    (fun p hp => gS_contDiffAt (x := p.1) (δ := p.2) hp.1.1)
    (fun p hp => gS_pos (x := p.1) (δ := p.2) hp.1.1)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.gS_regX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gS_regX

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.phiF_eq_gS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phiF_eq_gS

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
