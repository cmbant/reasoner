module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartContour
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartRectangleGeometry
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartCutSep
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartContCut

/-!
# Quantitative regularity of the contour representative

The expression on the upper three sides in `ctu:tip-kernel` (1) has no
singular dependence on the evaluation parameter. This file bounds it,
the left corner contribution, and the oriented finite-cut correction
in a common parameter interval.
-/

@[expose] public section

open Set Metric
open _root_.Complex
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- The nonsingular expression for the finite continuum and lobe comparison
in `ctu:tip-kernel` (1). Here `r` is the unshifted exact cut and `A` is the
shifted model cut. -/
noncomputable def chartContourRepresentative (R r c A : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℝ :=
  chartLogArc (-R / 4) r (R / 4) (chartSlope (c * kTip) f) f t +
    π * (chartPhase (c * kTip) ((-R / 4 : ℝ) : ℂ) (f ((-R / 4 : ℝ) : ℂ))).im +
    tauChartCutCorrection c (f (r : ℂ)).re A t

private theorem chartPhase_charge_bound {c k C m M : ℝ} {z v dv : ℂ}
    (hc : 0 < c) (hk : 0 < k) (hm : 0 < m) (hz : 0 ≤ z.im) (hv : 0 ≤ v.im)
    (hlo : m ≤ √‖z‖) (hzhi : √‖z‖ ≤ M) (hvhi : √‖v‖ ≤ M)
    (he : ‖v - z‖ ≤ C / c) (hd : ‖dv - 1‖ ≤ C / c) :
    ‖chartPhase (c * k) z v‖ ≤ (k * C ^ 2 * (3 * M) / m ^ 2) / c ∧
      ‖chartPhaseSlope (c * k) z v dv‖ ≤
        (3 * k / 2 * (C ^ 2 / m ^ 3 + 2 * C ^ 2 / m)) / c := by
  obtain ⟨hp, hd⟩ := chartPhase_bounds (K := c * k) hm hz hv hlo hzhi hvhi he hd
  rw [abs_of_pos (mul_pos hc hk)] at hp hd
  constructor
  · refine hp.trans_eq ?_
    field_simp [hc.ne', hm.ne']
  · refine hd.trans_eq ?_
    field_simp [hc.ne', hm.ne']

/-- The finite contour expression of `ctu:tip-kernel` (1) has a `C¹`
bound of order `1/c` on the separated parameter interval. The cut relation
is the matching of the exact and model counts. The constants here depend
on the fixed geometric separation `m`. -/
theorem chartContourRepresentative_reg {R C m : ℝ} (hR : 0 < R) (hC : 0 < C)
    (hm : 0 < m) (hmR : m ≤ R / 64) :
    ∃ D c₀ : ℝ, 0 ≤ D ∧ 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∀ r : ℝ, r ∈ Icc (8 * m) (R / 8) →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 R) →
        (∀ z ∈ ball 0 R, ‖f z - z‖ ≤ C / c ∧ ‖deriv f z - 1‖ ≤ C / c) →
        (∀ z ∈ ball 0 R, 0 ≤ z.im → 0 ≤ (f z).im) →
        ∀ A : ℝ, 0 ≤ A →
          (chartPhase (c * kTip) (r : ℂ) (f (r : ℂ))).re =
            2 * tauChartModelCount c A - 2 * tauChartModelCount c (f (r : ℂ)).re →
          let U := Ioo (-R / 4 + 4 * m) (r - 4 * m)
          (∀ t ∈ U, t < min (f (r : ℂ)).re A) ∧
            ContDiffOn ℝ 1 (chartContourRepresentative R r c A f) U ∧
            ∀ t ∈ U, |chartContourRepresentative R r c A f t| +
              |deriv (chartContourRepresentative R r c A f) t| ≤ D / c := by
  let M := √(R + 1)
  let μ := √m
  let Dp := kTip * C ^ 2 * (3 * M) / μ ^ 2
  let Dd := 3 * kTip / 2 * (C ^ 2 / μ ^ 3 + 2 * C ^ 2 / μ)
  let W := 2 * R + 1
  let L := max |Real.log m| |Real.log W| + 1 / m
  let D := Dd * R * (L + π) + π * Dp + L * Dp
  have hk := kTip_pos
  have hμ : 0 < μ := Real.sqrt_pos.mpr hm
  have hDp : 0 ≤ Dp := by dsimp [Dp]; positivity
  have hDd : 0 ≤ Dd := by dsimp [Dd]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨c₁, hc₁, hcutBound⟩ := model_cut_separated (k := kTip) (B := m) (m := m) hk hm hm hDp
  refine ⟨D, max c₁ (max C (C / m)), hD, hc₁.trans (le_max_left _ _), ?_⟩
  intro c hc r hr f hf hbd hif A hA hMass
  have hc₁' := (le_max_left c₁ (max C (C / m))).trans hc
  have hc0 := zero_lt_one.trans_le (hc₁.trans hc₁')
  have hE1 : C / c ≤ 1 := (div_le_iff₀ hc0).2 (by
    simpa only [one_mul] using (le_max_left C (C / m)).trans ((le_max_right c₁ _).trans hc))
  have hEm : C / c ≤ m := (div_le_iff₀ hc0).2 (by
    have h := (div_le_iff₀ hm).1 ((le_max_right C (C / m)).trans ((le_max_right c₁ _).trans hc))
    linarith only [h])
  let a := -R / 4
  let H := R / 4
  let U := Ioo (a + 4 * m) (r - 4 * m)
  let B := (f (r : ℂ)).re
  have hr0 : 0 < r := by linarith only [hm, hr.1]
  have hab : a ≤ r := by dsimp [a]; linarith only [hR, hr0]
  have hH : 0 < H := by dsimp [H]; positivity
  have hU : IsOpen U := isOpen_Ioo
  obtain ⟨hrect, hnorm, _⟩ := chartLogRectangle_geometry hm hmR hr
  have hsides := chartLogArcSides_subset_rectangle (a := a) (b := r) (H := H) hab hH.le
  have hball := hsides.trans hrect
  have hbound : ∀ z ∈ chartLogArcSides a r H,
      ‖chartPhase (c * kTip) z (f z)‖ ≤ Dp / c ∧
        ‖chartSlope (c * kTip) f z‖ ≤ Dd / c := by
    intro z hz
    have hzB := hball hz
    have hzIm : 0 ≤ z.im := (hsides hz).2.1
    have ht := mem_ball_zero_iff.mp hzB
    have hzf : ‖f z‖ ≤ R + 1 := by
      have h := norm_add_le (f z - z) z
      rw [sub_add_cancel] at h
      linarith only [h, (hbd z hzB).1, ht, hE1]
    exact chartPhase_charge_bound hc0 hk hμ hzIm (hif z hzB hzIm)
      (Real.sqrt_le_sqrt (hnorm z hz)) (Real.sqrt_le_sqrt (by linarith only [ht]))
      (Real.sqrt_le_sqrt hzf) (hbd z hzB).1 (hbd z hzB).2
  have hrside : (r : ℂ) ∈ chartLogArcSides a r H := Or.inr
    ⟨Or.inr (Complex.ofReal_re r), by simpa only [Complex.ofReal_im] using (left_mem_Icc.mpr hH.le)⟩
  have haside : (a : ℂ) ∈ chartLogArcSides a r H := Or.inr
    ⟨Or.inl (Complex.ofReal_re a), by simpa only [Complex.ofReal_im] using (left_mem_Icc.mpr hH.le)⟩
  have hBr : |B - r| ≤ m := by
    have hh := (Complex.abs_re_le_norm (f (r : ℂ) - (r : ℂ))).trans
      ((hbd _ (hball hrside)).1.trans hEm)
    simpa only [B, Complex.sub_re, Complex.ofReal_re] using hh
  have hB : m ≤ B := by linarith only [(abs_le.mp hBr).1, hm, hr.1]
  have hCount : |2 * tauChartModelCount c A - 2 * tauChartModelCount c B| ≤ Dp / c := by
    rw [← hMass]
    exact (Complex.abs_re_le_norm _).trans (hbound _ hrside).1
  have hCount' : |2 * (c * kTip) * (A ^ (3 / 2 : ℝ) - B ^ (3 / 2 : ℝ))| ≤ Dp / c := by
    refine le_trans (le_of_eq ?_) hCount
    rw [tauChartModelCount, tauChartModelCount, max_eq_left hA, max_eq_left (hm.le.trans hB)]
    congr 1
    ring
  have hAB : B - m / 2 ≤ A := by
    simpa only [min_self] using hcutBound c hc₁' A B hA hB hCount'
  have hAm : m ≤ A := by linarith only [hAB, hm, hr.1, (abs_le.mp hBr).1]
  have hBA : A - m / 2 ≤ B := by
    have he : |2 * (c * kTip) * (B ^ (3 / 2 : ℝ) - A ^ (3 / 2 : ℝ))| =
        |2 * (c * kTip) * (A ^ (3 / 2 : ℝ) - B ^ (3 / 2 : ℝ))| := by
      rw [← abs_neg (2 * (c * kTip) * (A ^ (3 / 2 : ℝ) - B ^ (3 / 2 : ℝ)))]
      congr 1
      ring
    simpa only [min_self] using hcutBound c hc₁' B A (hm.le.trans hB) hAm (he ▸ hCount')
  have hsepCut : ∀ t ∈ U, m ≤ min B A - t ∧ max B A - t ≤ W := by
    intro t ht
    change a + 4 * m < t ∧ t < r - 4 * m at ht
    have hmin : t + m ≤ min B A := le_min
      (by linarith only [ht.2, (abs_le.mp hBr).1, hm])
      (by linarith only [ht.2, (abs_le.mp hBr).1, hAB, hm])
    have hmax : max B A ≤ t + W := max_le
      (by dsimp [a, W] at ht ⊢; linarith only [ht.1, (abs_le.mp hBr).2, hm, hr.2, hR])
      (by dsimp [a, W] at ht ⊢; linarith only [ht.1, (abs_le.mp hBr).2, hBA, hm, hr.2, hR])
    exact ⟨(le_sub_iff_add_le).2 (by linarith only [hmin]), sub_le_iff_le_add.2 (by linarith only [hmax])⟩
  have hcut : ∀ t ∈ U, t < min B A := fun t ht => by linarith only [(hsepCut t ht).1, hm]
  have hDcut (t : ℝ) (ht : t ∈ U) := hasDerivAt_tauChartCutCorrection c B A (hcut t ht)
  have hCcut : ContDiffOn ℝ 1 (tauChartCutCorrection c B A) U := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun t ht => (hDcut t ht).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ?_⟩
    exact ((continuousOn_tauChartCutCorrectionD c B A).mono (fun t ht => hcut t ht)).congr
      (fun t ht => (hDcut t ht).deriv)
  have hCutSmall (t : ℝ) (ht : t ∈ U) : |tauChartCutCorrection c B A t| +
      |deriv (tauChartCutCorrection c B A) t| ≤ L * Dp / c := by
    rw [(hDcut t ht).deriv]
    exact tauChartCutCorrection_bound_of_count hc0 hm (hsepCut t ht).1 (hsepCut t ht).2 hCount
  have hSf := continuousOn_chartPhaseSlope (K := c * kTip) (hf.continuousOn.mono hball)
    ((hf.deriv isOpen_ball).continuousOn.mono hball)
    (fun z hz => (hsides hz).2.1)
    (fun z hz => hif z (hball hz) (hsides hz).2.1)
    (fun z hz => norm_pos_iff.mp (hm.trans_le (hnorm z hz)))
  obtain ⟨_, hsep⟩ := chartLogRectangle_separation hm hmR hr
    (fun z hz => (hbd z (hrect hz)).1.trans hEm)
  obtain ⟨hArcC, hArcB⟩ := chartLogArc_reg hab hH hm hU hSf (hf.continuousOn.mono hball)
    (fun z hz => hif z (hball hz) (hsides hz).2.1) (fun z hz => (hbound z hz).2) hsep
  let arc := chartLogArc a r H (chartSlope (c * kTip) f) f
  let corner := π * (chartPhase (c * kTip) (a : ℂ) (f (a : ℂ))).im
  have hCorn : |corner| ≤ π * Dp / c := by
    change |π * (chartPhase (c * kTip) (a : ℂ) (f (a : ℂ))).im| ≤ _
    rw [abs_mul, abs_of_pos Real.pi_pos, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hbound _ haside).1) Real.pi_pos.le
  refine ⟨hcut, (hArcC.add contDiffOn_const).add hCcut, ?_⟩
  intro t ht
  have hadd : HasDerivAt (chartContourRepresentative R r c A f)
        (deriv arc t + deriv (tauChartCutCorrection c B A) t) t := by
    have haD := ((hArcC.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds ht)).hasDerivAt
    exact (haD.add_const corner).add ((hDcut t ht).congr_deriv (hDcut t ht).deriv.symm)
  have hlen : |r - a| + 2 * H ≤ R := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    dsimp [a, H]
    linarith only [hr.2, hR]
  have haB : |arc t| + |deriv arc t| ≤ Dd * R * (L + π) / c := by
    refine (hArcB t ht).trans ?_
    have hK : (max |Real.log m| |Real.log W| + π + 1 / m) = L + π := by dsimp [L]; ring
    rw [hK]
    calc
      _ ≤ (Dd / c) * R * (L + π) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlen (div_nonneg hDd hc0.le)) (by positivity)
      _ = _ := by ring
  rw [hadd.deriv]
  change |arc t + corner + tauChartCutCorrection c B A t| +
    |deriv arc t + deriv (tauChartCutCorrection c B A) t| ≤ D / c
  have hv : |arc t + corner + tauChartCutCorrection c B A t| ≤
      |arc t + corner| + |tauChartCutCorrection c B A t| :=
    abs_add_le (arc t + corner) (tauChartCutCorrection c B A t)
  have hv' := abs_add_le (arc t) corner
  have hd := abs_add_le (deriv arc t) (deriv (tauChartCutCorrection c B A) t)
  dsimp [D]
  rw [add_div, add_div]
  linarith only [hv, hv', hd, haB, hCorn, hCutSmall t ht]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartContourRepresentative_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartContourRepresentative_reg

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
