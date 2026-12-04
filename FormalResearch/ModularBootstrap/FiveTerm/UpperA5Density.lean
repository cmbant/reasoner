module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Slit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Weight
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Phi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Lower
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# C14: the leading Cardy density in the slit coordinate
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5Density

open UpperDesign UpperE3 UpperA5Slit OuterStrip
open FormalResearch.ModularBootstrap.Upper.Comb

/-- The inverse slit Jacobian, expressed in the slit coordinate. -/
noncomputable def slitJacobian (y : ℝ) : ℝ :=
  π * (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4) / (4 * √2 * y)

theorem hasDerivAt_yOfX_a5 {x : ℝ} (hx : xiStar < x) :
    HasDerivAt yOfX (slitJacobian (yOfX x)) x := by
  have hpi := Real.pi_pos
  have hs : (0 : ℝ) < √2 := by positivity
  have hsh : 0 < Real.sinh (π * x) :=
    Real.sinh_pos_iff.mpr (mul_pos hpi (xiStar_pos.trans hx))
  let C := Real.cosh (π * x)
  let y := yOfX x
  have hCp : 0 < C + √2 := add_pos (Real.cosh_pos _) hs
  obtain ⟨hy, hy₁⟩ := UpperE1.yOfX_mem hx
  have hysq : y ^ 2 = (C - √2) / (C + √2) := UpperE1.yOfX_sq_eq hx.le
  have hgap : 0 < 1 - y ^ 2 := by nlinarith only [hy, hy₁, mul_lt_mul_of_pos_left hy₁ hy]
  have hq : 0 < (C - √2) / (C + √2) := hysq ▸ pow_pos hy 2
  have hdC := ((hasDerivAt_id x).const_mul π).cosh
  have hdq := (hdC.sub_const (√2)).div (hdC.add_const (√2)) hCp.ne'
  have hd := hdq.sqrt hq.ne'
  have heq : HasDerivAt yOfX _ x := hd
  refine heq.congr_deriv ?_
  change _ = slitJacobian y
  have hC : (1 - y ^ 2) * (C + √2) = 2 * √2 := by
    rw [hysq]
    field_simp
    ring
  have hu : (1 + 6 * y ^ 2 + y ^ 4) / (1 - y ^ 2) ^ 2 = Real.sinh (π * x) ^ 2 :=
    UpperE8.uSlit_yOfX hx
  have hrad : √(1 + 6 * y ^ 2 + y ^ 4) = Real.sinh (π * x) * (1 - y ^ 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have hmul := (div_eq_iff (pow_ne_zero 2 hgap.ne')).mp hu
    linear_combination hmul
  have hydef : √((C - √2) / (C + √2)) = y := rfl
  simp only [id_eq, mul_one]
  change ((Real.sinh (π * x) * π * (C + √2) -
    (C - √2) * (Real.sinh (π * x) * π)) / (C + √2) ^ 2) / (2 * √((C - √2) / (C + √2))) = _
  rw [hydef, slitJacobian, hrad, show Real.sinh (π * x) * π * (C + √2) -
    (C - √2) * (Real.sinh (π * x) * π) = 2 * √2 * Real.sinh (π * x) * π by ring]
  field_simp [hCp.ne', hy.ne', hs.ne']
  rw [← mul_pow, mul_comm (C + √2) (1 - y ^ 2), hC]
  ring

/-- General-weight Cardy-to-slit normalisation constant identity (`cts:upper-vac`, `ctu:moduli`,
`ctu:upper-transfer`). -/
theorem cardy_slit_constantOf (D : UpperDatum) :
    (8 * √2 / π) *
      ((2 * xiStar) ^ (D.prob.w - 1) * √xiStar * D.prob.nullPoly (Real.exp (-(4 * π * xiStar))) /
        (√3 * π)) / FcConstOf D = alphaC / cStar := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have hxi : xiStar ≠ 0 := xiStar_pos.ne'
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hs3 : (0 : ℝ) < √3 := by positivity
  have hQ : 0 < D.prob.nullPoly (Real.exp (-(4 * π * xiStar))) :=
    D.prob.nullPoly_pos (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by
      have := Real.pi_pos; have := xiStar_pos; nlinarith))
  have hk := kTip_pos
  have hκ := kappaComb_pos
  have hbeta : betaTip = kappaComb * kTip ^ (2 / 3 : ℝ) := by
    unfold betaTip KTip kappaComb
    rw [← Real.mul_rpow (by positivity) hk.le]
    congr 1
    ring
  have hkpow : kTip ^ (2 / 3 : ℝ) * kTip ^ (1 / 3 : ℝ) = kTip := by
    rw [← Real.rpow_add hk]
    norm_num
  have hpow : (2 * √2 / π) ^ (3 / 2 : ℝ) = ((√slitY) ^ 3)⁻¹ := by
    have hy : 0 < slitY := by unfold slitY; positivity
    rw [show 2 * √2 / π = slitY⁻¹ by unfold slitY; field_simp]
    rw [Real.inv_rpow hy.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  have hkey : alphaC / cStar * ((2 * √2 / π) ^ (3 / 2 : ℝ) * kTip ^ (1 / 3 : ℝ) *
      (4 * π * √kappaComb)) = 8 * √2 / π := by
    unfold alphaC cStar
    have h1 : xiStar / (2 * √2 * π) / (2 * xiStar / (3 * betaTip)) =
        3 * betaTip / (4 * √2 * π) := by
      field_simp [betaTip_pos.ne']
      norm_num
    rw [h1, hbeta, hpow]
    calc
      _ = (3 / √2) * (kappaComb * √kappaComb) *
          (kTip ^ (2 / 3 : ℝ) * kTip ^ (1 / 3 : ℝ)) / (√slitY) ^ 3 := by
        field_simp [hpi, hs2.ne']
      _ = _ := by
        rw [kappaComb_mul_sqrt, hkpow, kTip_eq_slit]
        have hY : 0 < slitY := by unfold slitY; positivity
        field_simp [show √slitY ≠ 0 from (Real.sqrt_pos.mpr hY).ne']
        have h₂ : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [h₂]
        ring
  rw [← hkey]
  have hnorm : FcConstOf D = ((2 * √2 / π) ^ (3 / 2 : ℝ) * kTip ^ (1 / 3 : ℝ) *
      (4 * π * √kappaComb)) *
      ((2 * xiStar) ^ (D.prob.w - 1) * √xiStar * D.prob.nullPoly (Real.exp (-(4 * π * xiStar))) /
        (√3 * π)) := by
    unfold FcConstOf
    ring
  rw [hnorm]
  have hkC : (2 * √2 / π) ^ (3 / 2 : ℝ) * kTip ^ (1 / 3 : ℝ) *
      (4 * π * √kappaComb) ≠ 0 := by positivity
  have h2x : (2 * xiStar) ^ (D.prob.w - 1) ≠ 0 := by have := xiStar_pos; positivity
  have hn : (2 * xiStar) ^ (D.prob.w - 1) * √xiStar *
      D.prob.nullPoly (Real.exp (-(4 * π * xiStar))) / (√3 * π) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero h2x (Real.sqrt_pos.mpr xiStar_pos).ne') hQ.ne')
      (mul_ne_zero hs3.ne' hpi)
  have hQ' : D.prob.nullPoly (Real.exp (-(π * 4 * xiStar))) ≠ 0 := by
    rw [show π * 4 * xiStar = 4 * π * xiStar by ring]; exact hQ.ne'
  field_simp [cStar_pos.ne', (Real.sqrt_pos.mpr xiStar_pos).ne', hQ.ne', hQ', h2x]

theorem cardy_slit_constant :
    (8 * √2 / π) * (√xiStar * Qfun xiStar / (√3 * π)) / FcConst = alphaC / cStar := by
  have h := cardy_slit_constantOf virasoroUpperDatum
  rw [FcConstOf_virasoro] at h
  simpa [virasoroUpperDatum, Crossing.virasoroProblem_nullPoly, Qfun] using h

/-- General-weight band density identity before inserting the slit modulus or the mean height
(`cts:upper-vac`, `ctu:moduli`, `ctu:upper-transfer`). -/
theorem bandAmplitude_cardyOf (D : UpperDatum) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    2 / yOfX x ^ 3 * ((2 * x) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x)))) /
        √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcOf D c =
      c ^ (-(1 / 3) : ℝ) / cStar * alphaC *
        (D.Wslit (yOfX x) / yOfX x ^ 2 * slitJacobian (yOfX x)) := by
  have hp := Real.pi_pos
  have hx₀ := xiStar_pos.trans hx
  have hxi := xiStar_pos
  obtain ⟨hy₀, hy₁⟩ := UpperE1.yOfX_mem hx
  set y := yOfX x with hy
  have hgap : 0 < 1 - y ^ 2 := by nlinarith only [hy₀, hy₁, mul_lt_mul_of_pos_left hy₁ hy₀]
  have hrad : 0 < √(1 + 6 * y ^ 2 + y ^ 4) := by positivity
  have hQξ : 0 < D.prob.nullPoly (Real.exp (-(4 * π * xiStar))) :=
    D.prob.nullPoly_pos (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hs3 : (0 : ℝ) < √3 := by positivity
  have hcv : √(2 * π * (c * Lfun x)) = (2 * π * √c * √x) / √3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by unfold Lfun; positivity) (by positivity)]
    unfold Lfun
    have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcs : (√c) ^ 2 = c := Real.sq_sqrt hc.le
    have hxs : (√x) ^ 2 = x := Real.sq_sqrt hx₀.le
    field_simp
    rw [h3, hcs, hxs]
    ring
  have hcp : √c / c ^ (5 / 6 : ℝ) = c ^ (-(1 / 3) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hc]
    norm_num
  have hpow : (x / xiStar) ^ ((D.prob.w : ℝ) - 1 / 2) =
      (2 * x) ^ (D.prob.w - 1) / (2 * xiStar) ^ (D.prob.w - 1) * (√x / √xiStar) := by
    have hexp : (D.prob.w : ℝ) - 1 / 2 = ((D.prob.w - 1 : ℕ) : ℝ) + 1 / 2 := by
      have hw : (D.prob.w - 1 : ℕ) + 1 = D.prob.w := Nat.sub_add_cancel D.prob.hw
      have hwc : ((D.prob.w - 1 : ℕ) : ℝ) + 1 = (D.prob.w : ℝ) := by exact_mod_cast hw
      linarith
    rw [hexp, Real.rpow_add (div_pos hx₀ hxi), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      Real.sqrt_div hx₀.le, div_pow, mul_pow, mul_pow]
    have h2 : (2 : ℝ) ^ (D.prob.w - 1) ≠ 0 := by positivity
    field_simp [h2]
  rw [hcv, FcOf_eq D hc, show c ^ (-(1 / 3) : ℝ) / cStar * alphaC =
    c ^ (-(1 / 3) : ℝ) * (alphaC / cStar) by ring, ← cardy_slit_constantOf D,
    D.hWslit_eq y ⟨hy₀, hy₁⟩, hy, UpperE8.xOf_yOfX hx, ← hy, hpow, ← hcp]
  unfold slitJacobian
  have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs : (√c) ^ 2 = c := Real.sq_sqrt hc.le
  have hxs : (√x) ^ 2 = x := Real.sq_sqrt hx₀.le
  have hFc := FcConstOf_pos D
  have h2x : (2 * xiStar) ^ (D.prob.w - 1) ≠ 0 := by positivity
  field_simp [hFc.ne', hgap.ne', hrad.ne', hQξ.ne', hy₀.ne', h2x]
  ring_nf
  simp only [h3, hcs, hxs]
  ring

/-- The band density identity before inserting the slit modulus or the mean height. -/
theorem bandAmplitude_cardy {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    2 / yOfX x ^ 3 * Qfun x / √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcVir c =
      c ^ (-(1 / 3) : ℝ) / cStar * alphaC *
        (Wslit (yOfX x) / yOfX x ^ 2 * slitJacobian (yOfX x)) := by
  have h := bandAmplitude_cardyOf virasoroUpperDatum hc hx
  rw [FcOf_virasoro] at h
  simpa [virasoroUpperDatum, virasoroOuterTipDatum, virasoroOuterStripDatum,
    Crossing.virasoroProblem_nullPoly, Qfun] using h

/-- Uniform decay of the slit coordinate's distance from its endpoint. -/
theorem yOfX_sub_one_bound {x : ℝ} (hx : xiStar < x) :
    1 - yOfX x ^ 2 ≤ 4 * √2 * Real.exp (-(π * x)) := by
  have hCp : 0 < Real.cosh (π * x) + √2 := by positivity
  rw [UpperE1.yOfX_sq_eq hx.le, show
    1 - (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) =
      2 * √2 / (Real.cosh (π * x) + √2) by field_simp; ring]
  have hC : Real.exp (π * x) / 2 ≤ Real.cosh (π * x) + √2 := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_pos (-(π * x)), Real.sqrt_nonneg 2]
  calc 2 * √2 / (Real.cosh (π * x) + √2) ≤ 2 * √2 / (Real.exp (π * x) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hC
    _ = _ := by rw [Real.exp_neg]; ring

theorem tendsto_yOfX_one : Tendsto yOfX atTop (𝓝 1) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun x : ℝ => 4 * √2 * Real.exp (-(π * x))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop Real.pi_pos))
    simpa only [Function.comp_apply, id_eq, mul_zero] using h.const_mul (4 * √2)
  apply squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) _ hlim
  filter_upwards [eventually_gt_atTop xiStar] with x hx
  obtain ⟨hy₀, hy₁⟩ := UpperE1.yOfX_mem hx
  rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hy₁)]
  have h := mul_le_mul_of_nonneg_left hy₁.le hy₀.le
  exact (by linarith only [h] : -(yOfX x - 1) ≤ 1 - yOfX x ^ 2).trans (yOfX_sub_one_bound hx)

/-- A smooth slit amplitude vanishing at `1` and its (x)-derivative have
exponential bounds on any band at positive distance from the tip. -/
theorem band_profile_decay {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) (h₁ : f 1 = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, xiStar + r ≤ x →
      |f (yOfX x)| ≤ B * Real.exp (-(π * x)) ∧
      |deriv (fun z => f (yOfX z)) x| ≤ B * Real.exp (-(π * x)) := by
  obtain ⟨y₀, hy₀, hy⟩ := UpperE8.yOfX_lower hr
  have hsub : Icc y₀ 1 ⊆ Ioi (0 : ℝ) := fun y h => hy₀.trans_le h.1
  have hy₁ : y₀ ≤ 1 := (hy (xiStar + r) le_rfl).trans
    (UpperE1.yOfX_mem (lt_add_of_pos_right xiStar hr)).2.le
  have hd := hf.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd.mono hsub)
  have hM₀ : 0 ≤ M := (norm_nonneg (deriv f 1)).trans (hM 1 ⟨hy₁, le_rfl⟩)
  let j : ℝ → ℝ := fun y => π * √(1 + 6 * y ^ 2 + y ^ 4) / (4 * √2 * y)
  have hj : ContinuousOn j (Icc y₀ 1) := by
    refine (continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop))).continuousOn.div
      (by fun_prop) ?_
    intro y hy'
    have hy'₀ := hy₀.trans_le hy'.1
    positivity
  obtain ⟨J, hJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hj
  have hJ₀ : 0 ≤ J := (norm_nonneg (j 1)).trans (hJ 1 ⟨hy₁, le_rfl⟩)
  refine ⟨max M (M * J) * (4 * √2), by positivity, fun x hx => ?_⟩
  have hxt : xiStar < x := (lt_add_of_pos_right xiStar hr).trans_le hx
  obtain ⟨hyx₀, hyx₁⟩ := UpperE1.yOfX_mem hxt
  have hyx : yOfX x ∈ Icc y₀ 1 := ⟨hy x hx, hyx₁.le⟩
  have hdiff : ∀ y ∈ Icc y₀ 1, DifferentiableAt ℝ f y := fun y hy' =>
    (hf.differentiableOn (by norm_num) y (hsub hy')).differentiableAt (Ioi_mem_nhds (hsub hy'))
  have hgap := yOfX_sub_one_bound hxt
  have hgap₀ : 0 ≤ 1 - yOfX x ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hyx₁.le hyx₀.le, hyx₁]
  constructor
  · have h := (convex_Icc y₀ 1).norm_image_sub_le_of_norm_deriv_le hdiff hM ⟨hy₁, le_rfl⟩ hyx
    rw [h₁, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hyx₁.le)] at h
    calc |f (yOfX x)| ≤ M * -(yOfX x - 1) := h
      _ ≤ M * (1 - yOfX x ^ 2) := by
        exact mul_le_mul_of_nonneg_left (by
          nlinarith only [mul_le_mul_of_nonneg_left hyx₁.le hyx₀.le]) hM₀
      _ ≤ _ := by
        calc M * (1 - yOfX x ^ 2) ≤ M * (4 * √2 * Real.exp (-(π * x))) :=
              mul_le_mul_of_nonneg_left hgap hM₀
          _ ≤ _ := by
            rw [mul_assoc (max M (M * J))]
            exact mul_le_mul_of_nonneg_right (le_max_left M (M * J))
              (show 0 ≤ (4 : ℝ) * √2 * Real.exp (-(π * x)) by positivity)
  · have h := (hdiff _ hyx).hasDerivAt.comp x (hasDerivAt_yOfX_a5 hxt)
    have hjac : slitJacobian (yOfX x) = (1 - yOfX x ^ 2) * j (yOfX x) := by
      unfold slitJacobian j
      ring
    rw [Function.comp_def] at h
    rw [h.deriv, hjac, abs_mul, abs_mul, abs_of_nonneg hgap₀]
    have hm := hM _ hyx
    have hj' := hJ _ hyx
    rw [Real.norm_eq_abs] at hm hj'
    calc |deriv f (yOfX x)| * ((1 - yOfX x ^ 2) * |j (yOfX x)|) ≤ M * ((1 - yOfX x ^ 2) * J) :=
          mul_le_mul hm (mul_le_mul_of_nonneg_left hj' hgap₀) (by positivity) hM₀
      _ = (M * J) * (1 - yOfX x ^ 2) := by ring
      _ ≤ _ := by
        calc (M * J) * (1 - yOfX x ^ 2) ≤ (M * J) * (4 * √2 * Real.exp (-(π * x))) :=
              mul_le_mul_of_nonneg_left hgap (mul_nonneg hM₀ hJ₀)
          _ ≤ _ := by
            rw [mul_assoc (max M (M * J))]
            exact mul_le_mul_of_nonneg_right (le_max_right M (M * J))
              (show 0 ≤ (4 : ℝ) * √2 * Real.exp (-(π * x)) by positivity)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Density.hasDerivAt_yOfX_a5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_yOfX_a5

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Density.cardy_slit_constantOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cardy_slit_constantOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Density.bandAmplitude_cardyOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bandAmplitude_cardyOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Density.bandAmplitude_cardy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bandAmplitude_cardy

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Density.band_profile_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_profile_decay

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5Density
