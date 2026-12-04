module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Bdry

/-!
# General-datum `ΔΦ_δ` strip holomorphy, interior bound, and real-axis boundary values (`ctu:strip`, `cts:smooth-env` (2))

Generalises the `DeltaPhi` lemmas from `OuterS3Strip`, `OuterS3Bdry`, `OuterS3Ee`, and
`OuterS3StripBounds` to any `D : OuterStripDatum` (with arbitrary positive decay rate
`D.decayRateX`):

* `hasDerivAt_DeltaPhiOf_imStrip` and `differentiableOn_DeltaPhiOf_imStrip`: holomorphy on
  `imStrip = {0 < Im b < 1}`;
* `DeltaPhiOf_neg_conj`: `D.DeltaPhi δ (-conj b) = conj (D.DeltaPhi δ b)` on `imStrip`;
* `abs_re_DeltaPhiOf_interior_le`: uniform bound `|(D.DeltaPhi δ b).re| ≤ C` on
  `0 < b.im ≤ 7/16`, `δ ∈ (0, 1/4)`;
* `integrableOn_dphiOf_phiY_real` and `tendsto_DeltaPhiOf_real`: boundary limit on `ℝ`;
* `im_DeltaPhiOf_real_ge`, `im_DeltaPhiOf_real_abs_lt`, `im_DeltaPhiOf_real_lt_neg`: exact
  imaginary-part jump across `ℝ`.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-! ### 1. Holomorphy and symmetry of `D.DeltaPhi δ` on `imStrip` -/

lemma hasDerivAt_DeltaPhiOf_stripEps (D : OuterStripDatum) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {b : ℂ} (hb : b ∈ stripEps ε) :
    HasDerivAt (D.DeltaPhi δ)
      ((1 / (π : ℂ)) * ∫ y in Ioi xiStar, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiYDeriv y b) b := by
  have hg := integrableOn_dphiOf_deriv D hδ0 hδ1
  set K0 := 2 * (-Real.log (Real.sin (π * ε / 2))) + π
  set K1 := 2 * π / Real.sin (π * ε)
  have hgc : AEStronglyMeasurable (fun y => ((deriv (D.dphi δ) y : ℝ) : ℂ))
      (volume.restrict (Ioi xiStar)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hnorm : ∀ (Q : ℝ → ℂ) (K : ℝ), (∀ y, ‖Q y‖ ≤ K) →
      ∀ y, ‖((deriv (D.dphi δ) y : ℝ) : ℂ) * Q y‖ ≤ ‖deriv (D.dphi δ) y‖ * K := by
    intro Q K hQ y
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hQ y) (norm_nonneg _)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun y => ‖deriv (D.dphi δ) y‖ * K1)
    (F := fun z y => ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y z)
    (F' := fun z y => ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiYDeriv y z)
    (μ := volume.restrict (Ioi xiStar)) (s := stripEps ε)
    ((isOpen_stripEps ε).mem_nhds hb) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact hd.const_mul (1 / (π : ℂ))
  · have hev : ∀ᶠ z in 𝓝 b, z ∈ stripEps ε := (isOpen_stripEps ε).mem_nhds hb
    exact hev.mono fun z hz => hgc.mul (continuous_phiY_y (stripEps_subset_imStrip hε0 hz)).aestronglyMeasurable
  · exact Integrable.mono' (hg.norm.mul_const K0)
      (hgc.mul (continuous_phiY_y (stripEps_subset_imStrip hε0 hb)).aestronglyMeasurable)
      (ae_of_all _ (hnorm (fun y => phiY y b) K0 (fun y => norm_phiY_le_of_stripEps hε0 hε1 hb)))
  · exact hgc.mul (continuous_phiYDeriv_y (stripEps_subset_imStrip hε0 hb)).aestronglyMeasurable
  · exact ae_of_all _ fun y z hz => hnorm (fun y => phiYDeriv y z) K1
      (fun y => norm_phiYDeriv_le_of_stripEps hε0 hε1 hz) y
  · exact hg.norm.mul_const K1
  · exact ae_of_all _ fun y z hz => (hasDerivAt_phiY (stripEps_subset_imStrip hε0 hz)).const_mul _

theorem hasDerivAt_DeltaPhiOf_imStrip (D : OuterStripDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {b : ℂ} (hb : b ∈ imStrip) :
    HasDerivAt (D.DeltaPhi δ)
      ((1 / (π : ℂ)) * ∫ y in Ioi xiStar, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiYDeriv y b) b := by
  set ε := min (b.im / 2) ((1 - b.im) / 2)
  have hε0 : 0 < ε := lt_min (by linarith [hb.1]) (by linarith [hb.2])
  have hε1 : ε < 1 / 2 := by
    have h1 : ε ≤ b.im / 2 := min_le_left _ _
    have h2 : ε ≤ (1 - b.im) / 2 := min_le_right _ _
    linarith
  have hbε : b ∈ stripEps ε := ⟨by linarith [min_le_left (b.im / 2) ((1 - b.im) / 2), hb.1],
    by linarith [min_le_right (b.im / 2) ((1 - b.im) / 2), hb.2]⟩
  exact hasDerivAt_DeltaPhiOf_stripEps D hδ0 hδ1 hε0 hε1 hbε

theorem differentiableOn_DeltaPhiOf_imStrip (D : OuterStripDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    DifferentiableOn ℂ (D.DeltaPhi δ) imStrip := fun _ hb =>
  (hasDerivAt_DeltaPhiOf_imStrip D hδ0 hδ1 hb).differentiableAt.differentiableWithinAt

private lemma sinh_conj' (z : ℂ) : Complex.sinh (starRingEnd ℂ z) = starRingEnd ℂ (Complex.sinh z) := by
  apply Complex.ext
  · simp [re_sinh']
  · simp [im_sinh']

private lemma phiYDeriv_neg_conj' (y : ℝ) (b : ℂ) :
    phiYDeriv y (-starRingEnd ℂ b) = -starRingEnd ℂ (phiYDeriv y b) := by
  unfold phiYDeriv
  have h1 : Complex.sinh ((π : ℂ) * (-starRingEnd ℂ b - (y : ℂ))) =
      -starRingEnd ℂ (Complex.sinh ((π : ℂ) * (b + (y : ℂ)))) := by
    have he : (π : ℂ) * (-starRingEnd ℂ b - (y : ℂ)) = -(starRingEnd ℂ ((π : ℂ) * (b + (y : ℂ)))) := by
      rw [map_mul, Complex.conj_ofReal, map_add, Complex.conj_ofReal]; ring
    rw [he, Complex.sinh_neg, sinh_conj']
  have h2 : Complex.sinh ((π : ℂ) * (-starRingEnd ℂ b + (y : ℂ))) =
      -starRingEnd ℂ (Complex.sinh ((π : ℂ) * (b - (y : ℂ)))) := by
    have he : (π : ℂ) * (-starRingEnd ℂ b + (y : ℂ)) = -(starRingEnd ℂ ((π : ℂ) * (b - (y : ℂ)))) := by
      rw [map_mul, Complex.conj_ofReal, map_sub, Complex.conj_ofReal]; ring
    rw [he, Complex.sinh_neg, sinh_conj']
  rw [h1, h2, map_mul, Complex.conj_ofReal, map_add, map_div₀, map_div₀, map_one, one_div, one_div]
  ring

private lemma phiY_neg_conj' (y : ℝ) {b : ℂ} (hb0 : 0 < b.im) (hb1 : b.im < 1) :
    phiY y (-starRingEnd ℂ b) = starRingEnd ℂ (phiY y b) := by
  unfold phiY
  have heq : ∀ t : ℝ, phiYDeriv y (Complex.I / 2 + (t : ℂ) * (-starRingEnd ℂ b - Complex.I / 2)) *
      (-starRingEnd ℂ b - Complex.I / 2) =
      starRingEnd ℂ (phiYDeriv y (Complex.I / 2 + (t : ℂ) * (b - Complex.I / 2)) * (b - Complex.I / 2)) := by
    intro t
    have hz1 : Complex.I / 2 + (t : ℂ) * (-starRingEnd ℂ b - Complex.I / 2) =
        -starRingEnd ℂ (Complex.I / 2 + (t : ℂ) * (b - Complex.I / 2)) := by
      rw [map_add, map_mul, Complex.conj_ofReal, map_sub, map_div₀, Complex.conj_I, map_ofNat]
      ring
    have hz2 : -starRingEnd ℂ b - Complex.I / 2 = -starRingEnd ℂ (b - Complex.I / 2) := by
      rw [map_sub, map_div₀, Complex.conj_I, map_ofNat]; ring
    rw [hz1, hz2, phiYDeriv_neg_conj', map_mul, neg_mul_neg]
  simp_rw [heq]
  have hcont : ContinuousOn (fun t : ℝ =>
      phiYDeriv y (Complex.I / 2 + (t : ℂ) * (b - Complex.I / 2)) * (b - Complex.I / 2)) (Icc 0 1) := by
    have hline : Continuous (fun t : ℝ => Complex.I / 2 + (t : ℂ) * (b - Complex.I / 2)) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hphi_cont : ContinuousOn (phiYDeriv y) {z : ℂ | 0 < z.im ∧ z.im < 1} := by
      intro z hz
      have hpi := Real.pi_pos
      have hzm1 : ((π : ℂ) * (z - (y : ℂ))).im = π * z.im := by simp
      have hzm2 : ((π : ℂ) * (z + (y : ℂ))).im = π * z.im := by simp
      have hsn1 : Complex.sinh ((π : ℂ) * (z - (y : ℂ))) ≠ 0 :=
        sinh_ne_zero_of (by rw [hzm1]; exact mul_pos hpi hz.1) (by rw [hzm1]; nlinarith [hz.2])
      have hsn2 : Complex.sinh ((π : ℂ) * (z + (y : ℂ))) ≠ 0 :=
        sinh_ne_zero_of (by rw [hzm2]; exact mul_pos hpi hz.1) (by rw [hzm2]; nlinarith [hz.2])
      have hc : ContinuousAt (phiYDeriv y) z := by
        unfold phiYDeriv
        exact ContinuousAt.mul continuousAt_const ((continuousAt_const.div (Complex.continuous_sinh.continuousAt.comp
          (ContinuousAt.mul continuousAt_const (continuousAt_id.sub continuousAt_const))) hsn1).add
          (continuousAt_const.div (Complex.continuous_sinh.continuousAt.comp
            (ContinuousAt.mul continuousAt_const (continuousAt_id.add continuousAt_const))) hsn2))
      exact hc.continuousWithinAt
    refine (hphi_cont.comp hline.continuousOn fun t ht => ?_).mul continuousOn_const
    simp only [mem_ofPred_eq, Complex.add_im, Complex.div_ofNat_im, Complex.I_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.sub_re, zero_mul, add_zero]
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hint_t : IntervalIntegrable
      (fun t : ℝ => phiYDeriv y (Complex.I / 2 + (t : ℂ) * (b - Complex.I / 2)) * (b - Complex.I / 2))
      volume 0 1 :=
    (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using
    (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_t)

lemma DeltaPhiOf_neg_conj (D : OuterStripDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {b : ℂ} (hb0 : 0 < b.im) (hb1 : b.im < 1) :
    D.DeltaPhi δ (-starRingEnd ℂ b) = starRingEnd ℂ (D.DeltaPhi δ b) := by
  unfold OuterStripDatum.DeltaPhi
  rw [map_mul, show starRingEnd ℂ (1 / (π : ℂ)) = (1 / (π : ℂ)) by simp]
  congr 1
  set ε := min (b.im / 2) ((1 - b.im) / 2)
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε < 1 / 2 := by
    have h1 : ε ≤ b.im / 2 := min_le_left _ _
    have h2 : ε ≤ (1 - b.im) / 2 := min_le_right _ _
    linarith
  have hbε : b ∈ stripEps ε := ⟨by linarith [min_le_left (b.im / 2) ((1 - b.im) / 2)],
    by linarith [min_le_right (b.im / 2) ((1 - b.im) / 2)]⟩
  have hg := integrableOn_dphiOf_deriv D hδ0 hδ1
  have hint : IntegrableOn (fun y => ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b) (Ioi xiStar) :=
    integrable_param hg (continuous_phiY_y ⟨hb0, hb1⟩) (fun y => norm_phiY_le_of_stripEps hε0 hε1 hbε)
  have hconj_int := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hconj_int
  rw [← hconj_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  rw [phiY_neg_conj' y hb0 hb1, map_mul, Complex.conj_ofReal]

/-! ### 2. Uniform interior bound on `|(D.DeltaPhi δ b).re|` for `0 < Im b ≤ 7/16` -/

private lemma le_sinh_of_nonneg' {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  have hmono : MonotoneOn (fun y : ℝ => Real.sinh y - y) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun y _ => ((Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)).differentiableAt.differentiableWithinAt)
      (fun y _ => by
        have hd : HasDerivAt (fun z : ℝ => Real.sinh z - z) (Real.cosh y - 1) y :=
          (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
        rw [hd.deriv]; linarith [Real.one_le_cosh y])
  have h0 := hmono (by simp) ht ht
  simp only [Real.sinh_zero, sub_zero] at h0
  linarith

private lemma norm_tanh_ge_abs_tanh' {u v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ π / 4) :
    |Real.tanh u| ≤ ‖Complex.tanh ((u : ℂ) + (v : ℂ) * Complex.I)‖ ∧
    ‖Complex.tanh ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 1 := by
  have hsq := norm_tanh_sq ((u : ℂ) + (v : ℂ) * Complex.I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add] at hsq
  have hsin_le : Real.sin v ≤ Real.cos v := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  have hsin_nonneg : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi hv0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_sq_le : Real.sin v ^ 2 ≤ Real.cos v ^ 2 := by nlinarith
  have hden_pos : 0 < Real.sinh u ^ 2 + Real.cos v ^ 2 := by positivity
  have hcos_le1 : Real.cos v ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hcosh_eq : Real.cosh u ^ 2 = Real.sinh u ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq u]
  constructor
  · apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _)
    rw [hsq, sq_abs, Real.tanh_eq_sinh_div_cosh, div_pow, hcosh_eq, div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith [sq_nonneg (Real.sinh u), sq_nonneg (Real.sin v)]
  · apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num)
    rw [hsq, one_pow, div_le_one hden_pos]
    linarith

private lemma log_inv_le_rpow_quarter' {t : ℝ} (ht : 0 < t) : Real.log (1 / t) ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by
  have h1 : Real.log (t ^ (-(1 / 4 : ℝ))) ≤ t ^ (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (Real.log (t ^ (-(1 / 4 : ℝ)))), Real.exp_log (Real.rpow_pos_of_pos ht (-(1 / 4 : ℝ)))]
  have h2 : Real.log (1 / t) = 4 * Real.log (t ^ (-(1 / 4 : ℝ))) := by
    rw [Real.log_rpow ht, one_div, Real.log_inv]; ring
  linarith

private lemma abs_tanh_ge_min'' (s : ℝ) : (Real.cosh 1)⁻¹ * min |s| 1 ≤ |Real.tanh s| := by
  have h_pos : ∀ x : ℝ, 0 ≤ x → (Real.cosh 1)⁻¹ * min x 1 ≤ Real.tanh x := by
    intro x hx
    have hch1 : 0 < Real.cosh 1 := Real.cosh_pos 1
    by_cases hx1 : x ≤ 1
    · rw [min_eq_left hx1, Real.tanh_eq_sinh_div_cosh, inv_mul_eq_div]
      have hch_le : Real.cosh x ≤ Real.cosh 1 :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hx, abs_of_pos one_pos]; exact hx1)
      exact div_le_div₀ (hx.trans (le_sinh_of_nonneg' hx)) (le_sinh_of_nonneg' hx) (Real.cosh_pos x) hch_le
    · push Not at hx1
      rw [min_eq_right hx1.le]
      have h1 : Real.tanh 1 ≤ Real.tanh x := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
          div_le_div_iff₀ (Real.cosh_pos 1) (Real.cosh_pos x)]
        have hsub : 0 ≤ Real.sinh (x - 1) := Real.sinh_nonneg_iff.mpr (by linarith)
        rw [Real.sinh_sub] at hsub
        linarith
      have h2 : (Real.cosh 1)⁻¹ ≤ Real.tanh 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, inv_eq_one_div]
        exact div_le_div_of_nonneg_right (le_sinh_of_nonneg' zero_le_one) hch1.le
      rw [mul_one]; exact h2.trans h1
  rcases abs_cases s with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hnn : 0 ≤ Real.tanh s := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr h2) (Real.cosh_pos _).le
    rw [h1, abs_of_nonneg hnn]; exact h_pos s h2
  · have hnp : Real.tanh s ≤ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr h2.le) (Real.cosh_pos _).le
    rw [h1, abs_of_nonpos hnp, show -Real.tanh s = Real.tanh (-s) by
      simp only [Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg, neg_div]]
    exact h_pos (-s) (by linarith)

private lemma integrableOn_abs_rpow_Icc' :
    IntegrableOn (fun t : ℝ => |t| ^ (-(3 / 4 : ℝ))) (Icc (-1 : ℝ) 1) := by
  have h01 : IntervalIntegrable (fun t : ℝ => t ^ (-(3 / 4 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h_pos_ioc : IntegrableOn (fun t : ℝ => |t| ^ (-(3 / 4 : ℝ))) (Ioc 0 1) :=
    h01.1.congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioc
  have h_pos_icc : IntegrableOn (fun t : ℝ => |t| ^ (-(3 / 4 : ℝ))) (Icc 0 1) := by
    rwa [integrableOn_Icc_iff_integrableOn_Ioc]
  have h_neg_icc : IntegrableOn (fun t : ℝ => |t| ^ (-(3 / 4 : ℝ))) (Icc (-1 : ℝ) 0) := by
    have hcomp : IntegrableOn (fun t : ℝ => |-t| ^ (-(3 / 4 : ℝ))) ((fun t : ℝ => -t) ⁻¹' Icc 0 1) :=
      h_pos_icc.comp_neg
    have hpre : (fun t : ℝ => -t) ⁻¹' Icc (0 : ℝ) 1 = Icc (-1 : ℝ) 0 := by
      ext t; simp only [mem_Icc, mem_preimage]; constructor <;> intro h <;> constructor <;> linarith
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun t _ => by dsimp only; rw [abs_neg]) measurableSet_Icc
  have hunion : Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 0 ∪ Icc 0 1 := by
    ext t; simp only [mem_Icc, mem_union]; constructor <;> intro h
    · rcases le_or_gt t 0 with h0 | h0
      · exact Or.inl ⟨h.1, h0⟩
      · exact Or.inr ⟨h0.le, h.2⟩
    · rcases h with h | h <;> constructor <;> linarith
  rw [hunion]
  exact h_neg_icc.union h_pos_icc

private lemma integrable_min_rpow_exp_rate {α : ℝ} (hα : 0 < α) (u : ℝ) :
    IntegrableOn (fun y => (min |u - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(α * y))) (Ioi xiStar) := by
  have hxi := xiStar_pos
  have hexp_int : IntegrableOn (fun y => Real.exp (-(α * y))) (Ioi xiStar) := by
    have h := integrableOn_exp_mul_Ioi (show -α < 0 by linarith) xiStar
    exact h.congr_fun (fun y _ => by ring_nf) measurableSet_Ioi
  set A : Set ℝ := Icc (u - 1) (u + 1)
  have h_meas : AEStronglyMeasurable (fun y => (min |u - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(α * y)))
      (volume.restrict (Ioi xiStar)) := by
    refine Measurable.aestronglyMeasurable ?_; fun_prop
  have h1 : IntegrableOn (fun y => (min |u - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(α * y))) (Ioi xiStar ∩ A) := by
    have h_int_A : IntegrableOn (fun y => |u - y| ^ (-(3 / 4 : ℝ))) A := by
      have hmp := measurePreserving_add_right volume (-u)
      have h_comp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.addRight (-u)).measurableEmbedding).mpr
        integrableOn_abs_rpow_Icc'
      have h_pre : (fun y : ℝ => y + -u) ⁻¹' Icc (-1 : ℝ) 1 = A := by
        ext y; simp [A, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
      rw [h_pre] at h_comp
      exact h_comp.congr_fun (fun y _ => by simp only [Function.comp_apply]; rw [abs_sub_comm]; ring_nf) measurableSet_Icc
    refine (h_int_A.mono_set Set.inter_subset_right).mono' (h_meas.mono_set Set.inter_subset_left) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.inter measurableSet_Icc)] with y hy
    have hmin_eq : min |u - y| 1 = |u - y| := min_eq_left (abs_le.mpr ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩)
    rw [Real.norm_of_nonneg (by positivity), hmin_eq]
    have hy0 : xiStar < y := hy.1
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.exp_le_one_iff.mpr (by nlinarith))
  have h2 : IntegrableOn (fun y => (min |u - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(α * y))) (Ioi xiStar \ A) := by
    refine (hexp_int.mono_set Set.sdiff_subset).mono' (h_meas.mono_set Set.sdiff_subset) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.diff measurableSet_Icc)] with y hy
    have hy_nA : ¬ (u - 1 ≤ y ∧ y ≤ u + 1) := hy.2
    have h1_le : 1 ≤ |u - y| := by
      rcases lt_or_ge y (u - 1) with hlt | hge
      · rw [abs_of_pos (by linarith)]; linarith
      · have hgt : u + 1 < y := by by_contra h; exact hy_nA ⟨hge, not_lt.mp h⟩
        rw [abs_of_neg (by linarith)]; linarith
    rw [Real.norm_of_nonneg (by positivity), min_eq_right h1_le, Real.one_rpow, one_mul]
  rw [← Set.inter_union_sdiff (Ioi xiStar) A]
  exact h1.union h2

private lemma setIntegral_min_rpow_exp_rate_le {α : ℝ} (hα : 0 < α) (u : ℝ) :
    ∫ y in Ioi xiStar, (min |u - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(α * y)) ≤
      (∫ t in Icc (-1 : ℝ) 1, |t| ^ (-(3 / 4 : ℝ))) + ∫ y in Ioi xiStar, Real.exp (-(α * y)) := by
  set A : Set ℝ := Icc (u - 1) (u + 1)
  have h_int := integrable_min_rpow_exp_rate hα u
  have h_int1 : IntegrableOn (fun y => (min |u - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(α * y))) (Ioi xiStar ∩ A) :=
    h_int.mono_set Set.inter_subset_left
  have h_int2 : IntegrableOn (fun y => (min |u - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(α * y))) (Ioi xiStar \ A) :=
    h_int.mono_set Set.sdiff_subset
  conv_lhs => rw [← Set.inter_union_sdiff (Ioi xiStar) A]
  rw [setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
    (measurableSet_Ioi.diff measurableSet_Icc) h_int1 h_int2]
  have h1_le : ∫ y in Ioi xiStar ∩ A, (min |u - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(α * y)) ≤
      ∫ t in Icc (-1 : ℝ) 1, |t| ^ (-(3 / 4 : ℝ)) := by
    have h_int_A : IntegrableOn (fun y => |u - y| ^ (-(3 / 4 : ℝ))) A := by
      have hmp := measurePreserving_add_right volume (-u)
      have h_comp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.addRight (-u)).measurableEmbedding).mpr
        integrableOn_abs_rpow_Icc'
      have h_pre : (fun y : ℝ => y + -u) ⁻¹' Icc (-1 : ℝ) 1 = A := by
        ext y; simp [A, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
      rw [h_pre] at h_comp
      exact h_comp.congr_fun (fun y _ => by simp only [Function.comp_apply]; rw [abs_sub_comm]; ring_nf) measurableSet_Icc
    have h_mono1 : ∫ y in Ioi xiStar ∩ A, (min |u - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(α * y)) ≤
        ∫ y in Ioi xiStar ∩ A, |u - y| ^ (-(3 / 4 : ℝ)) := by
      apply setIntegral_mono_on h_int1 (h_int_A.mono_set Set.inter_subset_right) (measurableSet_Ioi.inter measurableSet_Icc)
      intro y hy
      have hmin : min |u - y| 1 = |u - y| := min_eq_left (abs_le.mpr ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩)
      rw [hmin]
      have hy0 : xiStar < y := hy.1
      exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.exp_le_one_iff.mpr (by nlinarith [xiStar_pos]))
    have h_mono2 : ∫ y in Ioi xiStar ∩ A, |u - y| ^ (-(3 / 4 : ℝ)) ≤ ∫ y in A, |u - y| ^ (-(3 / 4 : ℝ)) :=
      setIntegral_mono_set h_int_A (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (Filter.Eventually.of_forall fun _ h => Set.inter_subset_right h)
    have h_eq : ∫ y in A, |u - y| ^ (-(3 / 4 : ℝ)) = ∫ t in Icc (-1 : ℝ) 1, |t| ^ (-(3 / 4 : ℝ)) := by
      have h_shift : ∫ y in A, |u - y| ^ (-(3 / 4 : ℝ)) = ∫ y in A, |y + -u| ^ (-(3 / 4 : ℝ)) :=
        setIntegral_congr_fun measurableSet_Icc fun y _ => by rw [abs_sub_comm]; ring_nf
      rw [h_shift]
      have h_pre : A = (fun y : ℝ => y + -u) ⁻¹' Icc (-1 : ℝ) 1 := by
        ext y; simp [A, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
      rw [h_pre]
      exact (measurePreserving_add_right volume (-u)).setIntegral_preimage_emb
        (MeasurableEquiv.addRight (-u)).measurableEmbedding (fun t : ℝ => |t| ^ (-(3 / 4 : ℝ))) (Icc (-1 : ℝ) 1)
    exact (h_mono1.trans h_mono2).trans_eq h_eq
  have h2_le : ∫ y in Ioi xiStar \ A, (min |u - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(α * y)) ≤
      ∫ y in Ioi xiStar, Real.exp (-(α * y)) := by
    have hexp_int : IntegrableOn (fun y => Real.exp (-(α * y))) (Ioi xiStar) :=
      (integrableOn_exp_mul_Ioi (show -α < 0 by linarith) xiStar).congr_fun (fun y _ => by ring_nf) measurableSet_Ioi
    have h_mono1 : ∫ y in Ioi xiStar \ A, (min |u - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(α * y)) ≤
        ∫ y in Ioi xiStar \ A, Real.exp (-(α * y)) := by
      apply setIntegral_mono_on h_int2 (hexp_int.mono_set Set.sdiff_subset) (measurableSet_Ioi.diff measurableSet_Icc)
      intro y hy
      have hy_nA : ¬ (u - 1 ≤ y ∧ y ≤ u + 1) := hy.2
      have h1_le : 1 ≤ |u - y| := by
        rcases lt_or_ge y (u - 1) with hlt | hge
        · rw [abs_of_pos (by linarith)]; linarith
        · have hgt : u + 1 < y := by by_contra h; exact hy_nA ⟨hge, not_lt.mp h⟩
          rw [abs_of_neg (by linarith)]; linarith
      rw [min_eq_right h1_le, Real.one_rpow, one_mul]
    exact h_mono1.trans (setIntegral_mono_set hexp_int (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ h => Set.sdiff_subset h))
  exact add_le_add h1_le h2_le

/-- Uniform interior bound `|(D.DeltaPhi δ b).re| ≤ C` on `0 < Im b ≤ 7/16`, `δ ∈ (0, 1/4)`,
for any `D : OuterStripDatum` (generalises `OuterS3StripBounds.abs_re_DeltaPhi_interior_le`). -/
theorem abs_re_DeltaPhiOf_interior_le (D : OuterStripDatum) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ b : ℂ, 0 < b.im → b.im ≤ 7 / 16 →
      |(D.DeltaPhi δ b).re| ≤ C := by
  obtain ⟨C0, hC0_pos, hS4a⟩ := outerS4aOf D
  have hpi := Real.pi_pos
  have hα := D.hDecayRateX_pos
  set c_t : ℝ := (Real.cosh 1)⁻¹
  have hct_pos : 0 < c_t := inv_pos.mpr (Real.cosh_pos 1)
  set K_t : ℝ := 4 * c_t ^ (-(1 / 4 : ℝ))
  have hKt_pos : 0 < K_t := by positivity
  have h_tanh_log : ∀ s : ℝ, s ≠ 0 → -Real.log |Real.tanh s| ≤ K_t * (min |s| 1) ^ (-(1 / 4 : ℝ)) := by
    intro s hs
    have h1 : 0 < |Real.tanh s| := by
      rw [abs_pos, Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_ne_zero.mpr hs) (Real.cosh_pos _).ne'
    have h2 : c_t * min |s| 1 ≤ |Real.tanh s| := abs_tanh_ge_min'' s
    have h3 : 0 < min |s| 1 := lt_min (abs_pos.mpr hs) one_pos
    rw [show -Real.log |Real.tanh s| = Real.log (1 / |Real.tanh s|) by rw [one_div, Real.log_inv]]
    calc Real.log (1 / |Real.tanh s|)
        ≤ Real.log (1 / (c_t * min |s| 1)) := Real.log_le_log (by positivity) (one_div_le_one_div_of_le (by positivity) h2)
      _ ≤ 4 * (c_t * min |s| 1) ^ (-(1 / 4 : ℝ)) := log_inv_le_rpow_quarter' (by positivity)
      _ = K_t * (min |s| 1) ^ (-(1 / 4 : ℝ)) := by rw [Real.mul_rpow hct_pos.le h3.le]; ring
  set M_int : ℝ := (∫ t in Icc (-1 : ℝ) 1, |t| ^ (-(3 / 4 : ℝ))) +
      ∫ y in Ioi xiStar, Real.exp (-(D.decayRateX * y))
  have hM_int_pos : 0 < M_int := by
    have hexp_int : IntegrableOn (fun y => Real.exp (-(D.decayRateX * y))) (Ioi xiStar) :=
      (integrableOn_exp_mul_Ioi (show -D.decayRateX < 0 by linarith) xiStar).congr_fun
        (fun y _ => by ring_nf) measurableSet_Ioi
    have hexp_pos : 0 < ∫ y in Ioi xiStar, Real.exp (-(D.decayRateX * y)) :=
      (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) hexp_int).mpr (by
        have hsupp : Function.support (fun y => Real.exp (-(D.decayRateX * y))) = Set.univ := by
          ext y; simp [(Real.exp_pos _).ne']
        rw [hsupp]; simp)
    have hI_nonneg : 0 ≤ ∫ t in Icc (-1 : ℝ) 1, |t| ^ (-(3 / 4 : ℝ)) :=
      setIntegral_nonneg measurableSet_Icc (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    linarith
  refine ⟨(1 / π) * (C0 * K_t * (4 * M_int)), by positivity, fun δ hδ0 hδ4 b hbim0 hbim1 => ?_⟩
  have hb_strip : b ∈ imStrip := ⟨hbim0, by linarith⟩
  have h_phiY_bd : ∀ y : ℝ, xiStar < y → y ≠ b.re → y ≠ -b.re →
      |(phiY y b).re| ≤ K_t * ((min |b.re - y| 1) ^ (-(1 / 4 : ℝ)) + (min |b.re + y| 1) ^ (-(1 / 4 : ℝ))) := by
    intro y _ hne1 hne2
    have hb_eq : b = (b.re : ℂ) + (b.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [phiY_eq hb_strip, Complex.log_re, norm_neg]
    unfold Tcx; rw [norm_mul]
    set s1 : ℝ := π * (b.re - y) / 2
    set s2 : ℝ := π * (b.re + y) / 2
    set v : ℝ := π * b.im / 2
    have hv0 : 0 ≤ v := by positivity
    have hv1 : v ≤ π / 4 := by dsimp only [v]; nlinarith [hbim1, hpi]
    have hs1_ne : s1 ≠ 0 := by
      dsimp only [s1]; intro h; apply hne1
      have := mul_eq_zero.mp (div_eq_zero_iff.mp h |>.resolve_right (by norm_num))
      linarith [this.resolve_left hpi.ne']
    have hs2_ne : s2 ≠ 0 := by
      dsimp only [s2]; intro h; apply hne2
      have := mul_eq_zero.mp (div_eq_zero_iff.mp h |>.resolve_right (by norm_num))
      linarith [this.resolve_left hpi.ne']
    have hw1 : (π : ℂ) * (b - (y : ℂ)) / 2 = (s1 : ℂ) + (v : ℂ) * Complex.I := by
      rw [hb_eq]; apply Complex.ext <;> simp [s1, v]
    have hw2 : (π : ℂ) * (b + (y : ℂ)) / 2 = (s2 : ℂ) + (v : ℂ) * Complex.I := by
      rw [hb_eq]; apply Complex.ext <;> simp [s2, v]
    rw [hw1, hw2]
    obtain ⟨h1_lo, h1_hi⟩ := norm_tanh_ge_abs_tanh' (u := s1) hv0 hv1
    obtain ⟨h2_lo, h2_hi⟩ := norm_tanh_ge_abs_tanh' (u := s2) hv0 hv1
    have h1_pos : 0 < |Real.tanh s1| := by
      rw [abs_pos, Real.tanh_eq_sinh_div_cosh]; exact div_ne_zero (Real.sinh_ne_zero.mpr hs1_ne) (Real.cosh_pos _).ne'
    have h2_pos : 0 < |Real.tanh s2| := by
      rw [abs_pos, Real.tanh_eq_sinh_div_cosh]; exact div_ne_zero (Real.sinh_ne_zero.mpr hs2_ne) (Real.cosh_pos _).ne'
    have hprod_pos : 0 < ‖Complex.tanh ((s1 : ℂ) + (v : ℂ) * Complex.I)‖ *
        ‖Complex.tanh ((s2 : ℂ) + (v : ℂ) * Complex.I)‖ :=
      mul_pos (lt_of_lt_of_le h1_pos h1_lo) (lt_of_lt_of_le h2_pos h2_lo)
    have hprod_le1 : ‖Complex.tanh ((s1 : ℂ) + (v : ℂ) * Complex.I)‖ *
        ‖Complex.tanh ((s2 : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 1 := by
      nlinarith [norm_nonneg (Complex.tanh ((s1 : ℂ) + (v : ℂ) * Complex.I)),
        norm_nonneg (Complex.tanh ((s2 : ℂ) + (v : ℂ) * Complex.I))]
    rw [abs_of_nonpos (Real.log_nonpos hprod_pos.le hprod_le1),
      Real.log_mul (lt_of_lt_of_le h1_pos h1_lo).ne' (lt_of_lt_of_le h2_pos h2_lo).ne']
    have hl1 : -Real.log ‖Complex.tanh ((s1 : ℂ) + (v : ℂ) * Complex.I)‖ ≤ K_t * (min |b.re - y| 1) ^ (-(1 / 4 : ℝ)) := by
      have hmin : min |b.re - y| 1 ≤ min |s1| 1 := by
        refine le_min (min_le_of_left_le ?_) (min_le_right _ _)
        dsimp only [s1]; rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.two_le_pi, abs_nonneg (b.re - y)]
      have hrp := Real.rpow_le_rpow_of_nonpos (lt_min (abs_pos.mpr (sub_ne_zero.mpr hne1.symm)) one_pos) hmin (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      exact (neg_le_neg (Real.log_le_log h1_pos h1_lo)).trans
        ((h_tanh_log s1 hs1_ne).trans (mul_le_mul_of_nonneg_left hrp hKt_pos.le))
    have hl2 : -Real.log ‖Complex.tanh ((s2 : ℂ) + (v : ℂ) * Complex.I)‖ ≤ K_t * (min |b.re + y| 1) ^ (-(1 / 4 : ℝ)) := by
      have hmin : min |b.re + y| 1 ≤ min |s2| 1 := by
        refine le_min (min_le_of_left_le ?_) (min_le_right _ _)
        dsimp only [s2]; rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.two_le_pi, abs_nonneg (b.re + y)]
      have hrp := Real.rpow_le_rpow_of_nonpos (lt_min (abs_pos.mpr (by intro h; apply hne2; linarith)) one_pos) hmin (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      exact (neg_le_neg (Real.log_le_log h2_pos h2_lo)).trans
        ((h_tanh_log s2 hs2_ne).trans (mul_le_mul_of_nonneg_left hrp hKt_pos.le))
    linarith
  have h_cube : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → a ^ 2 * c ≤ a ^ 3 + c ^ 3 := fun a c ha hc => by
    rcases le_total a c with h | h
    · calc a ^ 2 * c ≤ c ^ 2 * c := by gcongr
        _ = c ^ 3 := by ring
        _ ≤ a ^ 3 + c ^ 3 := le_add_of_nonneg_left (pow_nonneg ha 3)
    · calc a ^ 2 * c ≤ a ^ 2 * a := by gcongr
        _ = a ^ 3 := by ring
        _ ≤ a ^ 3 + c ^ 3 := le_add_of_nonneg_right (pow_nonneg hc 3)
  set maj : ℝ → ℝ := fun y =>
    C0 * K_t * (2 * (min |xiStar - y| 1) ^ (-(3 / 4 : ℝ)) +
      (min |b.re - y| 1) ^ (-(3 / 4 : ℝ)) + (min |-b.re - y| 1) ^ (-(3 / 4 : ℝ))) *
      Real.exp (-(D.decayRateX * y))
  have h1 := integrable_min_rpow_exp_rate hα xiStar
  have h2 := integrable_min_rpow_exp_rate hα b.re
  have h3 := integrable_min_rpow_exp_rate hα (-b.re)
  have hmaj_int : IntegrableOn maj (Ioi xiStar) :=
    IntegrableOn.congr_fun ((((h1.const_mul 2).add h2).add h3).const_mul (C0 * K_t))
      (fun y _ => by dsimp only [maj, Pi.add_apply]; ring) measurableSet_Ioi
  have h_pt_bd : ∀ᵐ y ∂(volume.restrict (Ioi xiStar)),
      |deriv (D.dphi δ) y * (phiY y b).re| ≤ maj y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (ae_iff.mpr (by simp) : ∀ᵐ y ∂(volume.restrict (Ioi xiStar)), y ≠ b.re),
      (ae_iff.mpr (by simp) : ∀ᵐ y ∂(volume.restrict (Ioi xiStar)), y ≠ -b.re)] with y hy hne1 hne2
    have hd := (hS4a δ hδ0 hδ4 y hy).1
    have hp := h_phiY_bd y hy hne1 hne2
    rw [abs_mul]
    have hmin_xi : min (y - xiStar) 1 = min |xiStar - y| 1 := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy)]
    have hmin_neg : |b.re + y| = |-b.re - y| := by
      rw [show b.re + y = -(-b.re - y) by ring, abs_neg]
    set X := (min |xiStar - y| 1) ^ (-(1 / 4 : ℝ))
    set Y1 := (min |b.re - y| 1) ^ (-(1 / 4 : ℝ))
    set Y2 := (min |-b.re - y| 1) ^ (-(1 / 4 : ℝ))
    have hX2 : X ^ 2 = (min (y - xiStar) 1) ^ (-(1 / 2 : ℝ)) := by
      rw [hmin_xi, ← Real.rpow_natCast X 2]; dsimp only [X]; rw [← Real.rpow_mul (by positivity)]; norm_num
    have hX3 : X ^ 3 = (min |xiStar - y| 1) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast X 3]; dsimp only [X]; rw [← Real.rpow_mul (by positivity)]; norm_num
    have hY1_3 : Y1 ^ 3 = (min |b.re - y| 1) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast Y1 3]; dsimp only [Y1]; rw [← Real.rpow_mul (by positivity)]; norm_num
    have hY2_3 : Y2 ^ 3 = (min |-b.re - y| 1) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast Y2 3]; dsimp only [Y2]; rw [← Real.rpow_mul (by positivity)]; norm_num
    calc |deriv (D.dphi δ) y| * |(phiY y b).re|
        ≤ (C0 * (min (y - xiStar) 1) ^ (-(1 : ℝ) / 2) * Real.exp (-(D.decayRateX * y))) * (K_t * (Y1 + Y2)) :=
          mul_le_mul hd (by dsimp only [Y1, Y2]; rw [← hmin_neg]; exact hp) (abs_nonneg _)
            (by have : 0 ≤ y - xiStar := sub_nonneg.mpr hy.le; positivity)
      _ = C0 * K_t * (X ^ 2 * Y1 + X ^ 2 * Y2) * Real.exp (-(D.decayRateX * y)) := by rw [hX2]; ring_nf
      _ ≤ C0 * K_t * (2 * X ^ 3 + Y1 ^ 3 + Y2 ^ 3) * Real.exp (-(D.decayRateX * y)) := by
          have hsum_le : X ^ 2 * Y1 + X ^ 2 * Y2 ≤ 2 * X ^ 3 + Y1 ^ 3 + Y2 ^ 3 := by
            linarith [h_cube X Y1 (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _),
              h_cube X Y2 (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)]
          gcongr
      _ = maj y := by rw [hX3, hY1_3, hY2_3]
  have hg := integrableOn_dphiOf_deriv D hδ0 hδ4
  have hcont_phi := continuous_phiY_y hb_strip
  have h_re_int : IntegrableOn (fun y => deriv (D.dphi δ) y * (phiY y b).re) (Ioi xiStar) :=
    hmaj_int.mono' (hg.aestronglyMeasurable.mul (Complex.continuous_re.comp hcont_phi).aestronglyMeasurable) h_pt_bd
  have h_cx_int : IntegrableOn (fun y => ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b) (Ioi xiStar) := by
    set ε : ℝ := min b.im (1 - b.im) / 2
    have hε0 : 0 < ε := div_pos (lt_min hbim0 (by linarith)) (by norm_num)
    have hε1 : ε < 1 / 2 := by
      have := min_le_left b.im (1 - b.im); have := min_le_right b.im (1 - b.im); dsimp only [ε]; linarith
    have hbε : b ∈ stripEps ε := ⟨by dsimp only [ε]; linarith [min_le_left b.im (1 - b.im)],
      by dsimp only [ε]; linarith [min_le_right b.im (1 - b.im)]⟩
    exact integrable_param hg hcont_phi (fun y => norm_phiY_le_of_stripEps hε0 hε1 hbε)
  have h_re_eq : (D.DeltaPhi δ b).re = (1 / π) * ∫ y in Ioi xiStar, deriv (D.dphi δ) y * (phiY y b).re := by
    unfold OuterStripDatum.DeltaPhi
    rw [show (1 / (π : ℂ)) = ((1 / π : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    congr 1; simpa using (Complex.reCLM.integral_comp_comm h_cx_int).symm
  rw [h_re_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
  have h_int_abs : |∫ y in Ioi xiStar, deriv (D.dphi δ) y * (phiY y b).re| ≤ ∫ y in Ioi xiStar, maj y := by
    calc |∫ y in Ioi xiStar, deriv (D.dphi δ) y * (phiY y b).re|
        = ‖∫ y in Ioi xiStar, deriv (D.dphi δ) y * (phiY y b).re‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in Ioi xiStar, ‖deriv (D.dphi δ) y * (phiY y b).re‖ := norm_integral_le_integral_norm _
      _ = ∫ y in Ioi xiStar, |deriv (D.dphi δ) y * (phiY y b).re| :=
          setIntegral_congr_fun measurableSet_Ioi fun _ _ => Real.norm_eq_abs _
      _ ≤ ∫ y in Ioi xiStar, maj y := integral_mono_ae h_re_int.norm hmaj_int h_pt_bd
  have h_maj_bd : ∫ y in Ioi xiStar, maj y ≤ C0 * K_t * (4 * M_int) := by
    have hmaj_eq : ∫ y in Ioi xiStar, maj y = C0 * K_t *
        (2 * (∫ y in Ioi xiStar, (min |xiStar - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(D.decayRateX * y))) +
          (∫ y in Ioi xiStar, (min |b.re - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(D.decayRateX * y))) +
          (∫ y in Ioi xiStar, (min |-b.re - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(D.decayRateX * y)))) := by
      have hsum : ∫ y in Ioi xiStar,
          (2 * ((min |xiStar - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(D.decayRateX * y))) +
            (min |b.re - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(D.decayRateX * y)) +
            (min |-b.re - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(D.decayRateX * y))) =
          2 * (∫ y in Ioi xiStar, (min |xiStar - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(D.decayRateX * y))) +
            (∫ y in Ioi xiStar, (min |b.re - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(D.decayRateX * y))) +
            (∫ y in Ioi xiStar, (min |-b.re - y| 1) ^ (-(3 / 4 : ℝ)) * Real.exp (-(D.decayRateX * y))) := by
        erw [integral_add ((h1.const_mul 2).add h2) h3, integral_add (h1.const_mul 2) h2, integral_const_mul]
      rw [← hsum, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by dsimp only [maj]; ring
    rw [hmaj_eq]
    have hb1 := setIntegral_min_rpow_exp_rate_le hα xiStar
    have hb2 := setIntegral_min_rpow_exp_rate_le hα b.re
    have hb3 := setIntegral_min_rpow_exp_rate_le hα (-b.re)
    calc C0 * K_t * (2 * _ + _ + _) ≤ C0 * K_t * (2 * M_int + M_int + M_int) := by gcongr
      _ = C0 * K_t * (4 * M_int) := by ring
  exact mul_le_mul_of_nonneg_left (h_int_abs.trans h_maj_bd) (by positivity)

/-! ### 3. Boundary limit `D.DeltaPhi δ b → D.DeltaPhi δ x` on `ℝ` and imaginary-part jump -/

private lemma neg_log_tanh_le' {u : ℝ} (hu : 0 < u) :
    -Real.log (Real.tanh u) ≤ Real.log 5 + 4 * u ^ (-(1 : ℝ) / 4) := by
  have h1 : 0 < |Real.tanh u| := by
    rw [abs_pos, Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_ne_zero.mpr hu.ne') (Real.cosh_pos _).ne'
  have ht_pos : 0 < Real.tanh u := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos _)
  have hch1 : Real.cosh 1 < 5 := by
    rw [Real.cosh_eq]
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hmin := abs_tanh_ge_min'' u
  rw [abs_of_pos ht_pos, abs_of_pos hu] at hmin
  have h5 : (1 / 5 : ℝ) * min u 1 ≤ Real.tanh u := by
    have : (1 / 5 : ℝ) ≤ (Real.cosh 1)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (Real.cosh_pos 1)]; exact hch1.le
    exact (mul_le_mul_of_nonneg_right this (le_min hu.le zero_le_one)).trans hmin
  have hlog : -Real.log (Real.tanh u) ≤ Real.log 5 + Real.log (1 / min u 1) := by
    have hl := Real.log_le_log (by positivity : 0 < (1 / 5 : ℝ) * min u 1) h5
    rw [Real.log_mul (by norm_num) (lt_min hu one_pos).ne', one_div, Real.log_inv] at hl
    rw [one_div, Real.log_inv]
    linarith
  rcases le_total u 1 with hu1 | hu1
  · rw [min_eq_left hu1] at hlog
    have hq := log_inv_le_rpow_quarter' hu
    rw [show -(1 : ℝ) / 4 = -(1 / 4 : ℝ) by ring]
    linarith
  · rw [min_eq_right hu1, div_one, Real.log_one, add_zero] at hlog
    linarith [show 0 ≤ 4 * u ^ (-(1 : ℝ) / 4) by positivity]

private lemma norm_phiY_le_upperHalf' {y : ℝ} {b : ℂ} (hb0 : 0 < b.im) (hb1 : b.im ≤ 1 / 2)
    (h1 : b.re ≠ y) (h2 : b.re ≠ -y) :
    ‖phiY y b‖ ≤ π + 2 * Real.log 5 +
      4 * (π * |b.re - y| / 2) ^ (-(1 : ℝ) / 4) + 4 * (π * |b.re + y| / 2) ^ (-(1 : ℝ) / 4) := by
  have hbs : b ∈ imStrip := ⟨hb0, by linarith⟩
  rw [phiY_eq hbs]
  have hpi := Real.pi_pos
  have hb_eq : b = (b.re : ℂ) + (b.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  set s1 : ℝ := π * (b.re - y) / 2
  set s2 : ℝ := π * (b.re + y) / 2
  set v : ℝ := π * b.im / 2
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ π / 4 := by dsimp only [v]; nlinarith
  have hw1 : (π : ℂ) * (b - (y : ℂ)) / 2 = (s1 : ℂ) + (v : ℂ) * Complex.I := by
    rw [hb_eq]; apply Complex.ext <;> simp [s1, v]
  have hw2 : (π : ℂ) * (b + (y : ℂ)) / 2 = (s2 : ℂ) + (v : ℂ) * Complex.I := by
    rw [hb_eq]; apply Complex.ext <;> simp [s2, v]
  obtain ⟨l1, u1⟩ := norm_tanh_ge_abs_tanh' (u := s1) hv0 hv1
  obtain ⟨l2, u2⟩ := norm_tanh_ge_abs_tanh' (u := s2) hv0 hv1
  have ha1 : 0 < |s1| := abs_pos.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr h1)) (by norm_num))
  have ha2 : 0 < |s2| := abs_pos.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero (by intro h; apply h2; linarith)) (by norm_num))
  have ht1_eq : |Real.tanh s1| = Real.tanh |s1| := by
    rcases le_total 0 s1 with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr h) (Real.cosh_pos _).le)]
    · rw [abs_of_nonpos h, Real.tanh_neg, abs_of_nonpos (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr h) (Real.cosh_pos _).le)]
  have ht2_eq : |Real.tanh s2| = Real.tanh |s2| := by
    rcases le_total 0 s2 with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr h) (Real.cosh_pos _).le)]
    · rw [abs_of_nonpos h, Real.tanh_neg, abs_of_nonpos (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr h) (Real.cosh_pos _).le)]
  have ht1 : 0 < Real.tanh |s1| := by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr ha1) (Real.cosh_pos _)
  have ht2 : 0 < Real.tanh |s2| := by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr ha2) (Real.cosh_pos _)
  have hT_le : ‖-(Tcx y b)‖ ≤ 1 := by
    rw [norm_neg]; unfold Tcx; rw [hw1, hw2, norm_mul]
    exact (mul_le_mul u1 u2 (norm_nonneg _) zero_le_one).trans (by norm_num)
  have hT_ge : Real.tanh |s1| * Real.tanh |s2| ≤ ‖-(Tcx y b)‖ := by
    rw [norm_neg]; unfold Tcx; rw [hw1, hw2, norm_mul, ← ht1_eq, ← ht2_eq]
    exact mul_le_mul l1 l2 (abs_nonneg _) (norm_nonneg _)
  have hT_pos : 0 < ‖-(Tcx y b)‖ := lt_of_lt_of_le (mul_pos ht1 ht2) hT_ge
  have hlog : |Real.log ‖-(Tcx y b)‖| ≤ -Real.log (Real.tanh |s1|) + (-Real.log (Real.tanh |s2|)) := by
    rw [abs_of_nonpos (Real.log_nonpos hT_pos.le hT_le)]
    have := Real.log_le_log (mul_pos ht1 ht2) hT_ge
    rw [Real.log_mul ht1.ne' ht2.ne'] at this; linarith
  have e1 : |s1| = π * |b.re - y| / 2 := by
    dsimp only [s1]; rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have e2 : |s2| = π * |b.re + y| / 2 := by
    dsimp only [s2]; rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1' := neg_log_tanh_le' ha1; rw [e1] at h1'
  have h2' := neg_log_tanh_le' ha2; rw [e2] at h2'
  have harg := Complex.abs_arg_le_pi (-(Tcx y b))
  calc ‖Complex.log (-(Tcx y b))‖
      = ‖((Real.log ‖-(Tcx y b)‖ : ℝ) : ℂ) + ((Complex.arg (-(Tcx y b)) : ℝ) : ℂ) * Complex.I‖ := rfl
    _ ≤ ‖((Real.log ‖-(Tcx y b)‖ : ℝ) : ℂ)‖ + ‖((Complex.arg (-(Tcx y b)) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖-(Tcx y b)‖| + |Complex.arg (-(Tcx y b))| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ _ := by rw [e1, e2] at hlog; linarith

private lemma norm_phiY_real_le' {x y : ℝ} (h1 : x ≠ y) (h2 : x ≠ -y) :
    ‖phiY y (x : ℂ)‖ ≤ π + 2 * Real.log 5 +
      4 * (π * |x - y| / 2) ^ (-(1 : ℝ) / 4) + 4 * (π * |x + y| / 2) ^ (-(1 : ℝ) / 4) := by
  have hlim : Tendsto (fun t : ℝ => ‖phiY y ((x : ℂ) + (t : ℂ) * Complex.I)‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖phiY y (x : ℂ)‖) := by
    refine (tendsto_phiY_real h1 h2).norm.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht; simp [upperHalf, mem_Ioi.mp ht]
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  simpa using norm_phiY_le_upperHalf' (y := y) (b := (x : ℂ) + (t : ℂ) * Complex.I)
    (by simp; exact ht.1) (by simp; linarith [ht.2]) (by simpa using h1) (by simpa using h2)

private lemma young_three_halves' {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * B ≤ A ^ ((3 : ℝ) / 2) + B ^ (3 : ℝ) := by
  rcases eq_or_lt_of_le hA with rfl | hA'
  · simp; positivity
  rcases eq_or_lt_of_le hB with rfl | hB'
  · simp; positivity
  rcases le_total (B ^ (2 : ℝ)) A with h | h
  · have hB1 : B ≤ A ^ ((1 : ℝ) / 2) := by
      have := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_mul hB, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at this
    have hAB : A * B ≤ A * A ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hB1 hA
    have hpow : A * A ^ ((1 : ℝ) / 2) = A ^ ((3 : ℝ) / 2) := by
      nth_rw 1 [← Real.rpow_one A]; rw [← Real.rpow_add hA']; norm_num
    linarith [Real.rpow_nonneg hB (3 : ℝ)]
  · have hAB : A * B ≤ B ^ (2 : ℝ) * B := mul_le_mul_of_nonneg_right h hB
    have hpow : B ^ (2 : ℝ) * B = B ^ (3 : ℝ) := by
      conv_rhs => rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add hB', Real.rpow_one]
    rw [hpow] at hAB
    linarith [Real.rpow_nonneg hA ((3 : ℝ) / 2)]

private lemma integrableOn_rpow_neg_three_quarter' (c a b : ℝ) (hab : a ≤ b) :
    IntegrableOn (fun y : ℝ => |y - c| ^ (-(3 : ℝ) / 4)) (Ioc a b) := by
  rcases le_total c a with hca | hca
  · have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := a - c) (b := b - c) (r := -(3 : ℝ) / 4)
      (by norm_num)).comp_sub_right c
    simp only [sub_add_cancel] at h0
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp h0).congr_fun
      (fun y hy => by simp [abs_of_nonneg (by linarith [hy.1] : 0 ≤ y - c)]) measurableSet_Ioc
  · rcases le_total b c with hbc | hbc
    · have h0 := ((intervalIntegral.intervalIntegrable_rpow' (a := c - b) (b := c - a) (r := -(3 : ℝ) / 4)
        (by norm_num)).comp_sub_left c).symm
      simp only [sub_sub_cancel] at h0
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp h0).congr_fun
        (fun y hy => by rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.2] : 0 ≤ c - y)]) measurableSet_Ioc
    · have hleft : IntegrableOn (fun y : ℝ => |y - c| ^ (-(3 : ℝ) / 4)) (Ioc a c) := by
        have h0 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c - a) (r := -(3 : ℝ) / 4)
          (by norm_num)).comp_sub_left c).symm
        simp only [sub_zero, sub_sub_cancel] at h0
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hca).mp h0).congr_fun
          (fun y hy => by rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.2] : 0 ≤ c - y)]) measurableSet_Ioc
      have hright : IntegrableOn (fun y : ℝ => |y - c| ^ (-(3 : ℝ) / 4)) (Ioc c b) := by
        have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - c) (r := -(3 : ℝ) / 4)
          (by norm_num)).comp_sub_right c
        simp only [zero_add, sub_add_cancel] at h0
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbc).mp h0).congr_fun
          (fun y hy => by rw [abs_of_nonneg (by linarith [hy.1] : 0 ≤ y - c)]) measurableSet_Ioc
      rw [← Ioc_union_Ioc_eq_Ioc hca hbc]
      exact hleft.union hright

private lemma integral_rpow_neg_three_quarter_ball' (c r : ℝ) (hr : 0 < r) :
    ∫ y in Ioc (c - r) (c + r), |y - c| ^ (-(3 : ℝ) / 4) = 8 * r ^ ((1 : ℝ) / 4) := by
  rw [← intervalIntegral.integral_of_le (by linarith : c - r ≤ c + r)]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := c - r) (b := c) (c := c + r)
    (f := fun y : ℝ => |y - c| ^ (-(3 : ℝ) / 4))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (integrableOn_rpow_neg_three_quarter' c (c - r) c (by linarith)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (integrableOn_rpow_neg_three_quarter' c c (c + r) (by linarith)))
  rw [← hsplit]
  have h1 : ∫ y in (c - r)..c, |y - c| ^ (-(3 : ℝ) / 4) = 4 * r ^ ((1 : ℝ) / 4) := by
    have heq : EqOn (fun y : ℝ => |y - c| ^ (-(3 : ℝ) / 4)) (fun y : ℝ => (c - y) ^ (-(3 : ℝ) / 4)) (uIcc (c - r) c) :=
      fun y hy => by dsimp only; rw [uIcc_of_le (by linarith)] at hy; rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.2])]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_comp_sub_left (fun t => t ^ (-(3 : ℝ) / 4)) c]
    simp only [sub_self, sub_sub_cancel]
    rw [integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero]; ring_nf
  have h2 : ∫ y in c..(c + r), |y - c| ^ (-(3 : ℝ) / 4) = 4 * r ^ ((1 : ℝ) / 4) := by
    have heq : EqOn (fun y : ℝ => |y - c| ^ (-(3 : ℝ) / 4)) (fun y : ℝ => (y - c) ^ (-(3 : ℝ) / 4)) (uIcc c (c + r)) :=
      fun y hy => by dsimp only; rw [uIcc_of_le (by linarith)] at hy; rw [abs_of_nonneg (by linarith [hy.1])]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_comp_sub_right (fun t => t ^ (-(3 : ℝ) / 4)) c]
    simp only [sub_self, add_sub_cancel_left]
    rw [integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero]; ring_nf
  rw [h1, h2]; ring

/-- For any `D : OuterStripDatum`, `δ ∈ (0, 1/4)`, and `x : ℝ`,
`y ↦ (deriv (D.dphi δ) y : ℂ) * phiY y x` is integrable on `(ξ_*, ∞)`. -/
lemma integrableOn_dphiOf_phiY_real (D : OuterStripDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (x : ℝ) :
    IntegrableOn (fun y => ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)) (Ioi xiStar) := by
  obtain ⟨C0, hC0, hb⟩ := outerS4aOf D
  have hg := integrableOn_dphiOf_deriv D hδ0 hδ1
  have hmeas_g := continuousOn_dphiOf_deriv D δ
  have hmeas_phi : AEStronglyMeasurable (fun y => phiY y (x : ℂ)) (volume.restrict (Ioi xiStar)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop)
      (f := fun n : ℕ => fun y => phiY y ((x : ℂ) + ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.I)) ?_ ?_
    · intro n
      have hpos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
      have hlt : ((n : ℝ) + 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hb_in : ((x : ℂ) + ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.I) ∈ imStrip := by
        simp only [imStrip, Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
        exact ⟨hpos, hlt⟩
      exact (continuous_phiY_y hb_in).aestronglyMeasurable
    · have hne1 : ∀ᵐ y ∂(volume.restrict (Ioi xiStar)), y ≠ x := by
        rw [ae_iff]; exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton x)
      have hne2 : ∀ᵐ y ∂(volume.restrict (Ioi xiStar)), y ≠ -x := by
        rw [ae_iff]; exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton (-x))
      filter_upwards [hne1, hne2] with y hy1 hy2
      refine (tendsto_phiY_real hy1.symm (by intro h; apply hy2; linarith)).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul tendsto_const_nhds)
      · exact Eventually.of_forall fun n => by
          simp only [upperHalf, Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
            Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
          positivity
  have hmeas : AEStronglyMeasurable (fun y => ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ))
      (volume.restrict (Ioi xiStar)) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (hmeas_g.aestronglyMeasurable measurableSet_Ioi)).mul hmeas_phi
  set R : ℝ := max (xiStar + 1) (|x| + 2)
  have hxiR : xiStar ≤ R := by linarith [le_max_left (xiStar + 1) (|x| + 2)]
  have hpi := Real.pi_pos
  have hα := D.hDecayRateX_pos
  rw [← Ioc_union_Ioi_eq_Ioi hxiR]
  refine IntegrableOn.union ?_ ?_
  · set C1 : ℝ := C0 * max 1 (R - xiStar) ^ ((1 : ℝ) / 2)
    set K : ℝ := C1 * (4 * (π / 2) ^ (-(1 : ℝ) / 4))
    have hK : 0 ≤ K := by positivity
    have hI0 : IntegrableOn (fun y => (π + 2 * Real.log 5) * ‖deriv (D.dphi δ) y‖) (Ioc xiStar R) :=
      (hg.mono_set Ioc_subset_Ioi_self).norm.const_mul _
    have hI1 : IntegrableOn (fun y => (2 * K) * |y - xiStar| ^ (-(3 : ℝ) / 4)) (Ioc xiStar R) :=
      (integrableOn_rpow_neg_three_quarter' xiStar xiStar R hxiR).const_mul _
    have hI2 : IntegrableOn (fun y => K * |y - x| ^ (-(3 : ℝ) / 4)) (Ioc xiStar R) :=
      (integrableOn_rpow_neg_three_quarter' x xiStar R hxiR).const_mul _
    have hI3 : IntegrableOn (fun y => K * |y - (-x)| ^ (-(3 : ℝ) / 4)) (Ioc xiStar R) :=
      (integrableOn_rpow_neg_three_quarter' (-x) xiStar R hxiR).const_mul _
    refine Integrable.mono' (((hI0.add hI1).add hI2).add hI3) (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    have hne1 : ∀ᵐ y ∂(volume.restrict (Ioc xiStar R)), y ≠ x := by
      rw [ae_iff]; exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton x)
    have hne2 : ∀ᵐ y ∂(volume.restrict (Ioc xiStar R)), y ≠ -x := by
      rw [ae_iff]; exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton (-x))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1, hne2] with y hy hnx1 hnx2
    have hyx : xiStar < y := hy.1
    have hyR : y ≤ R := hy.2
    have hphi := norm_phiY_real_le' hnx1.symm (by intro h; apply hnx2; linarith)
    rw [abs_sub_comm x y, show |x + y| = |y - (-x)| by rw [sub_neg_eq_add, add_comm]] at hphi
    have hg_bd : |deriv (D.dphi δ) y| ≤ C1 * (y - xiStar) ^ (-(1 : ℝ) / 2) := by
      have hbd := (hb δ hδ0 hδ1 y hyx).1
      have he : Real.exp (-(D.decayRateX * y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := xiStar_pos; nlinarith)
      have hm_le : (min (y - xiStar) 1) ^ (-(1 : ℝ) / 2) ≤
          max 1 (R - xiStar) ^ ((1 : ℝ) / 2) * (y - xiStar) ^ (-(1 : ℝ) / 2) := by
        rcases le_total (y - xiStar) 1 with hm | hm
        · rw [min_eq_left hm]
          exact le_mul_of_one_le_left (Real.rpow_nonneg (by linarith : 0 ≤ y - xiStar) _)
            (Real.one_le_rpow (le_max_left (1 : ℝ) (R - xiStar)) (by norm_num))
        · rw [min_eq_right hm, Real.one_rpow]
          have h1 : 0 < y - xiStar := by linarith
          have h3 := Real.rpow_le_rpow h1.le (le_trans (by linarith) (le_max_right (1 : ℝ) (R - xiStar))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h4 : (y - xiStar) ^ ((1 : ℝ) / 2) * (y - xiStar) ^ (-(1 : ℝ) / 2) = 1 := by
            rw [← Real.rpow_add h1]; norm_num
          nlinarith [Real.rpow_pos_of_pos h1 (-(1 : ℝ) / 2)]
      calc |deriv (D.dphi δ) y|
          ≤ C0 * (min (y - xiStar) 1) ^ (-(1 : ℝ) / 2) * Real.exp (-(D.decayRateX * y)) := hbd
        _ ≤ C0 * (min (y - xiStar) 1) ^ (-(1 : ℝ) / 2) * 1 :=
            mul_le_mul_of_nonneg_left he (mul_nonneg hC0.le (Real.rpow_nonneg (lt_min (by linarith) one_pos).le _))
        _ ≤ C0 * (max 1 (R - xiStar) ^ ((1 : ℝ) / 2) * (y - xiStar) ^ (-(1 : ℝ) / 2)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hm_le hC0.le
        _ = C1 * (y - xiStar) ^ (-(1 : ℝ) / 2) := by dsimp only [C1]; ring
    have hyx_pos : 0 < y - xiStar := by linarith
    have hyx1_pos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hnx1)
    have hyx2_pos : 0 < |y - (-x)| := abs_pos.mpr (sub_ne_zero.mpr hnx2)
    have hY1 := young_three_halves' (Real.rpow_nonneg hyx_pos.le (-(1 : ℝ) / 2)) (Real.rpow_nonneg hyx1_pos.le (-(1 : ℝ) / 4))
    have hY2 := young_three_halves' (Real.rpow_nonneg hyx_pos.le (-(1 : ℝ) / 2)) (Real.rpow_nonneg hyx2_pos.le (-(1 : ℝ) / 4))
    have hp2 : (|y - x| ^ (-(1 : ℝ) / 4)) ^ (3 : ℝ) = |y - x| ^ (-(3 : ℝ) / 4) := by
      rw [← Real.rpow_mul hyx1_pos.le]; norm_num
    have hp3 : (|y - (-x)| ^ (-(1 : ℝ) / 4)) ^ (3 : ℝ) = |y - (-x)| ^ (-(3 : ℝ) / 4) := by
      rw [← Real.rpow_mul hyx2_pos.le]; norm_num
    rw [← Real.rpow_mul hyx_pos.le, show -(1 : ℝ) / 2 * (3 / 2) = -(3 : ℝ) / 4 by norm_num, hp2] at hY1
    rw [← Real.rpow_mul hyx_pos.le, show -(1 : ℝ) / 2 * (3 / 2) = -(3 : ℝ) / 4 by norm_num, hp3] at hY2
    rw [show (π * |y - x| / 2) ^ (-(1 : ℝ) / 4) = (π / 2) ^ (-(1 : ℝ) / 4) * |y - x| ^ (-(1 : ℝ) / 4) by
          rw [show π * |y - x| / 2 = (π / 2) * |y - x| by ring, Real.mul_rpow (by positivity) (abs_nonneg _)],
        show (π * |y - (-x)| / 2) ^ (-(1 : ℝ) / 4) = (π / 2) ^ (-(1 : ℝ) / 4) * |y - (-x)| ^ (-(1 : ℝ) / 4) by
          rw [show π * |y - (-x)| / 2 = (π / 2) * |y - (-x)| by ring, Real.mul_rpow (by positivity) (abs_nonneg _)]] at hphi
    rw [norm_mul, Complex.norm_real]
    have hprod1 : |deriv (D.dphi δ) y| * (4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - x| ^ (-(1 : ℝ) / 4))) ≤
        K * (|y - xiStar| ^ (-(3 : ℝ) / 4) + |y - x| ^ (-(3 : ℝ) / 4)) := by
      rw [abs_of_pos hyx_pos]
      calc |deriv (D.dphi δ) y| * (4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - x| ^ (-(1 : ℝ) / 4)))
          ≤ C1 * (y - xiStar) ^ (-(1 : ℝ) / 2) * (4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - x| ^ (-(1 : ℝ) / 4))) := by gcongr
        _ = K * ((y - xiStar) ^ (-(1 : ℝ) / 2) * |y - x| ^ (-(1 : ℝ) / 4)) := by dsimp only [K]; ring
        _ ≤ K * ((y - xiStar) ^ (-(3 : ℝ) / 4) + |y - x| ^ (-(3 : ℝ) / 4)) := by gcongr
    have hprod2 : |deriv (D.dphi δ) y| * (4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - (-x)| ^ (-(1 : ℝ) / 4))) ≤
        K * (|y - xiStar| ^ (-(3 : ℝ) / 4) + |y - (-x)| ^ (-(3 : ℝ) / 4)) := by
      rw [abs_of_pos hyx_pos]
      calc |deriv (D.dphi δ) y| * (4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - (-x)| ^ (-(1 : ℝ) / 4)))
          ≤ C1 * (y - xiStar) ^ (-(1 : ℝ) / 2) * (4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - (-x)| ^ (-(1 : ℝ) / 4))) := by gcongr
        _ = K * ((y - xiStar) ^ (-(1 : ℝ) / 2) * |y - (-x)| ^ (-(1 : ℝ) / 4)) := by dsimp only [K]; ring
        _ ≤ K * ((y - xiStar) ^ (-(3 : ℝ) / 4) + |y - (-x)| ^ (-(3 : ℝ) / 4)) := by gcongr
    have hnorm_g : ‖deriv (D.dphi δ) y‖ = |deriv (D.dphi δ) y| := Real.norm_eq_abs _
    calc ‖deriv (D.dphi δ) y‖ * ‖phiY y (x : ℂ)‖
        ≤ |deriv (D.dphi δ) y| * (π + 2 * Real.log 5 +
            4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - x| ^ (-(1 : ℝ) / 4)) +
            4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - (-x)| ^ (-(1 : ℝ) / 4))) := by
          rw [hnorm_g]; exact mul_le_mul_of_nonneg_left hphi (abs_nonneg _)
      _ ≤ (π + 2 * Real.log 5) * ‖deriv (D.dphi δ) y‖ + 2 * K * |y - xiStar| ^ (-(3 : ℝ) / 4) +
            K * |y - x| ^ (-(3 : ℝ) / 4) + K * |y - (-x)| ^ (-(3 : ℝ) / 4) := by rw [hnorm_g]; linarith
  · set M_far : ℝ := π + 2 * Real.log 5 + 8 * (π / 2) ^ (-(1 : ℝ) / 4)
    refine Integrable.mono' ((hg.mono_set (Ioi_subset_Ioi hxiR)).norm.mul_const M_far)
      (hmeas.mono_set (Ioi_subset_Ioi hxiR)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h1 : x < y := by linarith [le_abs_self x, le_max_right (xiStar + 1) (|x| + 2), mem_Ioi.mp hy]
    have h2 : -x < y := by linarith [neg_le_abs x, le_max_right (xiStar + 1) (|x| + 2), mem_Ioi.mp hy]
    have hphi := norm_phiY_real_le' h1.ne (by linarith)
    have hge1 : 1 ≤ |x - y| := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith [le_abs_self x, le_max_right (xiStar + 1) (|x| + 2), mem_Ioi.mp hy]
    have hge2 : 1 ≤ |x + y| := by
      rw [abs_of_pos (by linarith)]
      linarith [neg_le_abs x, le_max_right (xiStar + 1) (|x| + 2), mem_Ioi.mp hy]
    have hp1 : (π * |x - y| / 2) ^ (-(1 : ℝ) / 4) ≤ (π / 2) ^ (-(1 : ℝ) / 4) := by
      rw [show π * |x - y| / 2 = (π / 2) * |x - y| by ring, Real.mul_rpow (by positivity) (abs_nonneg _)]
      nlinarith [Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num : -(1 : ℝ) / 4 ≤ 0),
        Real.rpow_pos_of_pos (by positivity : 0 < π / 2) (-(1 : ℝ) / 4)]
    have hp2 : (π * |x + y| / 2) ^ (-(1 : ℝ) / 4) ≤ (π / 2) ^ (-(1 : ℝ) / 4) := by
      rw [show π * |x + y| / 2 = (π / 2) * |x + y| by ring, Real.mul_rpow (by positivity) (abs_nonneg _)]
      nlinarith [Real.rpow_le_one_of_one_le_of_nonpos hge2 (by norm_num : -(1 : ℝ) / 4 ≤ 0),
        Real.rpow_pos_of_pos (by positivity : 0 < π / 2) (-(1 : ℝ) / 4)]
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (by dsimp only [M_far]; linarith) (norm_nonneg _)

private lemma norm_integral_B_le_of (D : OuterStripDatum) {δ C0 : ℝ} (hC0 : 0 < C0)
    (hbd : ∀ y > xiStar, |deriv (D.dphi δ) y| ≤ C0 * (min (y - xiStar) 1) ^ (-(1 : ℝ) / 2) * Real.exp (-(D.decayRateX * y)))
    (x R r0 : ℝ) (hr0_gt : 0 < r0) (b : ℂ) (hb0 : 0 < b.im) (hb1 : b.im ≤ 1 / 2)
    {h_tail : ℝ → ℝ} (h_tail_int : IntegrableOn h_tail (Ioc xiStar R))
    (hh_tail_le : ∀ y : ℝ, (π + 2 * Real.log 5) * ‖deriv (D.dphi δ) y‖ +
      2 * (C0 * max 1 (R - xiStar) ^ ((1 : ℝ) / 2) * (4 * (π / 2) ^ (-(1 : ℝ) / 4))) *
        |y - xiStar| ^ (-(3 : ℝ) / 4) ≤ h_tail y)
    (hint_b : IntegrableOn (fun y => ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b) (Ioi xiStar)) :
    ‖∫ y in (Ioc xiStar R ∩ (Ioo (x - 2 * r0) (x + 2 * r0) ∪ Ioo (-x - 2 * r0) (-x + 2 * r0))),
        ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b‖ ≤
      (∫ y in (Ioc xiStar R ∩ (Ioo (x - 2 * r0) (x + 2 * r0) ∪ Ioo (-x - 2 * r0) (-x + 2 * r0))), h_tail y) +
        32 * (C0 * max 1 (R - xiStar) ^ ((1 : ℝ) / 2) * (4 * (π / 2) ^ (-(1 : ℝ) / 4))) * r0 ^ ((1 : ℝ) / 4) := by
  set B_set : Set ℝ := Ioc xiStar R ∩ (Ioo (x - 2 * r0) (x + 2 * r0) ∪ Ioo (-x - 2 * r0) (-x + 2 * r0))
  set C1 : ℝ := C0 * max 1 (R - xiStar) ^ ((1 : ℝ) / 2)
  set K : ℝ := C1 * (4 * (π / 2) ^ (-(1 : ℝ) / 4))
  have hK : 0 ≤ K := by positivity
  have hB_meas : MeasurableSet B_set := measurableSet_Ioc.inter (measurableSet_Ioo.union measurableSet_Ioo)
  have hB_sub : B_set ⊆ Ioi xiStar := fun _ hy => hy.1.1
  have h_meas_B_le : volume.real B_set ≤ 8 * r0 := by
    have h2 := (measureReal_mono (μ := volume) (inter_subset_right : B_set ⊆ _)
      (measure_union_lt_top measure_Ioo_lt_top measure_Ioo_lt_top).ne).trans
      (measureReal_union_le (Ioo (x - 2 * r0) (x + 2 * r0)) (Ioo (-x - 2 * r0) (-x + 2 * r0)))
    rw [Real.volume_real_Ioo, Real.volume_real_Ioo,
      max_eq_left (by linarith : 0 ≤ x + 2 * r0 - (x - 2 * r0)),
      max_eq_left (by linarith : 0 ≤ -x + 2 * r0 - (-x - 2 * r0))] at h2
    linarith
  have h_int_ball : ∀ c : ℝ,
      ∫ y in B_set, ((Ioc (c - r0) (c + r0)).indicator (fun z => |z - c| ^ (-(3 : ℝ) / 4)) y + r0 ^ (-(3 : ℝ) / 4)) ≤
        16 * r0 ^ ((1 : ℝ) / 4) := by
    intro c
    have h_int_ind : IntegrableOn (fun y => (Ioc (c - r0) (c + r0)).indicator (fun z => |z - c| ^ (-(3 : ℝ) / 4)) y) B_set :=
      ((integrableOn_rpow_neg_three_quarter' c (c - r0) (c + r0) (by linarith)).integrable_indicator
        measurableSet_Ioc).integrableOn
    have h_int_c : IntegrableOn (fun _ : ℝ => r0 ^ (-(3 : ℝ) / 4)) B_set :=
      (integrableOn_const (hs := (measure_Ioc_lt_top (a := xiStar) (b := R)).ne)).mono_set inter_subset_left
    rw [integral_add h_int_ind h_int_c]
    have hA : ∫ y in B_set, (Ioc (c - r0) (c + r0)).indicator (fun z => |z - c| ^ (-(3 : ℝ) / 4)) y ≤
        8 * r0 ^ ((1 : ℝ) / 4) := by
      calc ∫ y in B_set, (Ioc (c - r0) (c + r0)).indicator (fun z => |z - c| ^ (-(3 : ℝ) / 4)) y
          ≤ ∫ y : ℝ, (Ioc (c - r0) (c + r0)).indicator (fun z => |z - c| ^ (-(3 : ℝ) / 4)) y :=
            setIntegral_le_integral
              ((integrableOn_rpow_neg_three_quarter' c (c - r0) (c + r0) (by linarith)).integrable_indicator measurableSet_Ioc)
              (ae_of_all _ fun y => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
        _ = ∫ y in Ioc (c - r0) (c + r0), |y - c| ^ (-(3 : ℝ) / 4) := integral_indicator measurableSet_Ioc
        _ = 8 * r0 ^ ((1 : ℝ) / 4) := integral_rpow_neg_three_quarter_ball' c r0 hr0_gt
    have hB : ∫ _ in B_set, r0 ^ (-(3 : ℝ) / 4) ≤ 8 * r0 ^ ((1 : ℝ) / 4) := by
      rw [setIntegral_const, smul_eq_mul]
      calc volume.real B_set * r0 ^ (-(3 : ℝ) / 4)
          ≤ (8 * r0) * r0 ^ (-(3 : ℝ) / 4) := mul_le_mul_of_nonneg_right h_meas_B_le (Real.rpow_nonneg hr0_gt.le _)
        _ = 8 * (r0 ^ (1 : ℝ) * r0 ^ (-(3 : ℝ) / 4)) := by rw [Real.rpow_one]; ring
        _ = 8 * r0 ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hr0_gt]; norm_num
    linarith
  have h_i1 : IntegrableOn (fun y => (Ioc (b.re - r0) (b.re + r0)).indicator (fun z => |z - b.re| ^ (-(3 : ℝ) / 4)) y + r0 ^ (-(3 : ℝ) / 4)) B_set :=
    ((integrableOn_rpow_neg_three_quarter' b.re (b.re - r0) (b.re + r0) (by linarith)).integrable_indicator
      measurableSet_Ioc).integrableOn.add
      ((integrableOn_const (hs := (measure_Ioc_lt_top (a := xiStar) (b := R)).ne)).mono_set inter_subset_left)
  have h_i2 : IntegrableOn (fun y => (Ioc (-b.re - r0) (-b.re + r0)).indicator (fun z => |z - (-b.re)| ^ (-(3 : ℝ) / 4)) y + r0 ^ (-(3 : ℝ) / 4)) B_set :=
    ((integrableOn_rpow_neg_three_quarter' (-b.re) (-b.re - r0) (-b.re + r0) (by linarith)).integrable_indicator
      measurableSet_Ioc).integrableOn.add
      ((integrableOn_const (hs := (measure_Ioc_lt_top (a := xiStar) (b := R)).ne)).mono_set inter_subset_left)
  have h_dom_B : IntegrableOn (fun y : ℝ =>
      h_tail y + K * ((Ioc (b.re - r0) (b.re + r0)).indicator (fun z => |z - b.re| ^ (-(3 : ℝ) / 4)) y + r0 ^ (-(3 : ℝ) / 4)) +
        K * ((Ioc (-b.re - r0) (-b.re + r0)).indicator (fun z => |z - (-b.re)| ^ (-(3 : ℝ) / 4)) y + r0 ^ (-(3 : ℝ) / 4)))
      B_set :=
    ((h_tail_int.mono_set inter_subset_left).add (h_i1.const_mul K)).add (h_i2.const_mul K)
  have h_mono : ‖∫ y in B_set, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b‖ ≤
      ∫ y in B_set, (h_tail y + K * ((Ioc (b.re - r0) (b.re + r0)).indicator (fun z => |z - b.re| ^ (-(3 : ℝ) / 4)) y + r0 ^ (-(3 : ℝ) / 4)) +
        K * ((Ioc (-b.re - r0) (-b.re + r0)).indicator (fun z => |z - (-b.re)| ^ (-(3 : ℝ) / 4)) y + r0 ^ (-(3 : ℝ) / 4))) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_ae_restrict ((hint_b.mono_set hB_sub).norm) h_dom_B ?_
    have hne1 : ∀ᵐ y ∂(volume.restrict B_set), y ≠ b.re := by
      rw [ae_iff]; exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton b.re)
    have hne2 : ∀ᵐ y ∂(volume.restrict B_set), y ≠ -b.re := by
      rw [ae_iff]; exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton (-b.re))
    filter_upwards [ae_restrict_mem hB_meas, hne1, hne2] with y hy hnb1 hnb2
    have hyx : xiStar < y := hy.1.1
    have hyR : y ≤ R := hy.1.2
    have hphi := norm_phiY_le_upperHalf' hb0 hb1 hnb1.symm (by intro h; apply hnb2; linarith)
    rw [abs_sub_comm b.re y, show |b.re + y| = |y - (-b.re)| by rw [sub_neg_eq_add, add_comm]] at hphi
    have hg_bd : |deriv (D.dphi δ) y| ≤ C1 * (y - xiStar) ^ (-(1 : ℝ) / 2) := by
      have he : Real.exp (-(D.decayRateX * y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := xiStar_pos; have := D.hDecayRateX_pos; nlinarith)
      have hm_le : (min (y - xiStar) 1) ^ (-(1 : ℝ) / 2) ≤
          max 1 (R - xiStar) ^ ((1 : ℝ) / 2) * (y - xiStar) ^ (-(1 : ℝ) / 2) := by
        rcases le_total (y - xiStar) 1 with hm | hm
        · rw [min_eq_left hm]
          exact le_mul_of_one_le_left (Real.rpow_nonneg (by linarith : 0 ≤ y - xiStar) _)
            (Real.one_le_rpow (le_max_left (1 : ℝ) (R - xiStar)) (by norm_num))
        · rw [min_eq_right hm, Real.one_rpow]
          have h1 : 0 < y - xiStar := by linarith
          have h3 := Real.rpow_le_rpow h1.le (le_trans (by linarith) (le_max_right (1 : ℝ) (R - xiStar))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h4 : (y - xiStar) ^ ((1 : ℝ) / 2) * (y - xiStar) ^ (-(1 : ℝ) / 2) = 1 := by
            rw [← Real.rpow_add h1]; norm_num
          nlinarith [Real.rpow_pos_of_pos h1 (-(1 : ℝ) / 2)]
      calc |deriv (D.dphi δ) y|
          ≤ C0 * (min (y - xiStar) 1) ^ (-(1 : ℝ) / 2) * Real.exp (-(D.decayRateX * y)) := hbd y hyx
        _ ≤ C0 * (min (y - xiStar) 1) ^ (-(1 : ℝ) / 2) * 1 := by gcongr
        _ ≤ C0 * (max 1 (R - xiStar) ^ ((1 : ℝ) / 2) * (y - xiStar) ^ (-(1 : ℝ) / 2)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hm_le hC0.le
        _ = C1 * (y - xiStar) ^ (-(1 : ℝ) / 2) := by dsimp only [C1]; ring
    have hyx_pos : 0 < y - xiStar := by linarith
    have hyx1_pos : 0 < |y - b.re| := abs_pos.mpr (sub_ne_zero.mpr hnb1)
    have hyx2_pos : 0 < |y - (-b.re)| := abs_pos.mpr (sub_ne_zero.mpr hnb2)
    have hY1 := young_three_halves' (Real.rpow_nonneg hyx_pos.le (-(1 : ℝ) / 2)) (Real.rpow_nonneg hyx1_pos.le (-(1 : ℝ) / 4))
    have hY2 := young_three_halves' (Real.rpow_nonneg hyx_pos.le (-(1 : ℝ) / 2)) (Real.rpow_nonneg hyx2_pos.le (-(1 : ℝ) / 4))
    have hp1 : ((y - xiStar) ^ (-(1 : ℝ) / 2)) ^ ((3 : ℝ) / 2) = |y - xiStar| ^ (-(3 : ℝ) / 4) := by
      rw [← Real.rpow_mul hyx_pos.le, abs_of_pos hyx_pos]; norm_num
    have hp2 : (|y - b.re| ^ (-(1 : ℝ) / 4)) ^ (3 : ℝ) = |y - b.re| ^ (-(3 : ℝ) / 4) := by
      rw [← Real.rpow_mul hyx1_pos.le]; norm_num
    have hp3 : (|y - (-b.re)| ^ (-(1 : ℝ) / 4)) ^ (3 : ℝ) = |y - (-b.re)| ^ (-(3 : ℝ) / 4) := by
      rw [← Real.rpow_mul hyx2_pos.le]; norm_num
    rw [hp1, hp2] at hY1; rw [hp1, hp3] at hY2
    have h_ind_le : ∀ c : ℝ, |y - c| ^ (-(3 : ℝ) / 4) ≤
        (Ioc (c - r0) (c + r0)).indicator (fun z => |z - c| ^ (-(3 : ℝ) / 4)) y + r0 ^ (-(3 : ℝ) / 4) := by
      intro c
      by_cases hc : y ∈ Ioc (c - r0) (c + r0)
      · rw [Set.indicator_of_mem hc]; linarith [Real.rpow_nonneg hr0_gt.le (-(3 : ℝ) / 4)]
      · rw [Set.indicator_of_notMem hc, zero_add]
        have hge : r0 ≤ |y - c| := by
          rcases le_or_gt y (c - r0) with h | h
          · rw [abs_of_nonpos (by linarith)]; linarith
          · have : c + r0 < y := by by_contra h'; exact hc ⟨h, not_lt.mp h'⟩
            rw [abs_of_pos (by linarith)]; linarith
        exact Real.rpow_le_rpow_of_nonpos hr0_gt hge (by norm_num)
    rw [show (π * |y - b.re| / 2) ^ (-(1 : ℝ) / 4) = (π / 2) ^ (-(1 : ℝ) / 4) * |y - b.re| ^ (-(1 : ℝ) / 4) by
          rw [show π * |y - b.re| / 2 = (π / 2) * |y - b.re| by ring, Real.mul_rpow (by positivity) (abs_nonneg _)],
        show (π * |y - (-b.re)| / 2) ^ (-(1 : ℝ) / 4) = (π / 2) ^ (-(1 : ℝ) / 4) * |y - (-b.re)| ^ (-(1 : ℝ) / 4) by
          rw [show π * |y - (-b.re)| / 2 = (π / 2) * |y - (-b.re)| by ring, Real.mul_rpow (by positivity) (abs_nonneg _)]] at hphi
    rw [norm_mul, Complex.norm_real]
    have hnorm_g : ‖deriv (D.dphi δ) y‖ = |deriv (D.dphi δ) y| := Real.norm_eq_abs _
    have hp_tail := hh_tail_le y
    have hprod1 : |deriv (D.dphi δ) y| * (4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - b.re| ^ (-(1 : ℝ) / 4))) ≤
        K * ((y - xiStar) ^ (-(1 : ℝ) / 2) * |y - b.re| ^ (-(1 : ℝ) / 4)) := by
      calc _ ≤ C1 * (y - xiStar) ^ (-(1 : ℝ) / 2) * (4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - b.re| ^ (-(1 : ℝ) / 4))) := by gcongr
        _ = K * ((y - xiStar) ^ (-(1 : ℝ) / 2) * |y - b.re| ^ (-(1 : ℝ) / 4)) := by dsimp only [K]; ring
    have hprod2 : |deriv (D.dphi δ) y| * (4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - (-b.re)| ^ (-(1 : ℝ) / 4))) ≤
        K * ((y - xiStar) ^ (-(1 : ℝ) / 2) * |y - (-b.re)| ^ (-(1 : ℝ) / 4)) := by
      calc _ ≤ C1 * (y - xiStar) ^ (-(1 : ℝ) / 2) * (4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - (-b.re)| ^ (-(1 : ℝ) / 4))) := by gcongr
        _ = K * ((y - xiStar) ^ (-(1 : ℝ) / 2) * |y - (-b.re)| ^ (-(1 : ℝ) / 4)) := by dsimp only [K]; ring
    calc ‖deriv (D.dphi δ) y‖ * ‖phiY y b‖
        ≤ |deriv (D.dphi δ) y| * (π + 2 * Real.log 5 +
            4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - b.re| ^ (-(1 : ℝ) / 4)) +
            4 * ((π / 2) ^ (-(1 : ℝ) / 4) * |y - (-b.re)| ^ (-(1 : ℝ) / 4))) := by
          rw [hnorm_g]; exact mul_le_mul_of_nonneg_left hphi (abs_nonneg _)
      _ ≤ (π + 2 * Real.log 5) * ‖deriv (D.dphi δ) y‖ + 2 * K * |y - xiStar| ^ (-(3 : ℝ) / 4) +
            K * |y - b.re| ^ (-(3 : ℝ) / 4) + K * |y - (-b.re)| ^ (-(3 : ℝ) / 4) := by
          have hKY1 := mul_le_mul_of_nonneg_left hY1 hK
          have hKY2 := mul_le_mul_of_nonneg_left hY2 hK
          rw [hnorm_g]; linarith
      _ ≤ _ := by
          have hKi1 := mul_le_mul_of_nonneg_left (h_ind_le b.re) hK
          have hKi2 := mul_le_mul_of_nonneg_left (h_ind_le (-b.re)) hK
          linarith
  refine h_mono.trans ?_
  have h1 := integral_add (h_tail_int.mono_set inter_subset_left) (h_i1.const_mul K)
  have h2 := integral_add ((h_tail_int.mono_set inter_subset_left).add (h_i1.const_mul K)) (h_i2.const_mul K)
  simp only [Pi.add_apply] at h1 h2
  rw [h2, h1, integral_const_mul, integral_const_mul]
  nlinarith [h_int_ball b.re, h_int_ball (-b.re)]

/-- Boundary limit `D.DeltaPhi δ b → D.DeltaPhi δ x` as `b → x` in `Im b > 0`, for any
`D : OuterStripDatum` (`cts:smooth-env` (2), general weight). -/
theorem tendsto_DeltaPhiOf_real (D : OuterStripDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (x : ℝ) :
    Tendsto (D.DeltaPhi δ) (𝓝[upperHalf] (x : ℂ)) (𝓝 (D.DeltaPhi δ (x : ℂ))) := by
  unfold OuterStripDatum.DeltaPhi
  refine Tendsto.const_mul (1 / (π : ℂ)) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C0, hC0, hb_a⟩ := outerS4aOf D
  have hg := integrableOn_dphiOf_deriv D hδ0 hδ1
  have hint_x := integrableOn_dphiOf_phiY_real D hδ0 hδ1 x
  set R : ℝ := max (xiStar + 1) (|x| + 2) with hRdef
  have hxiR : xiStar ≤ R := by linarith [le_max_left (xiStar + 1) (|x| + 2)]
  set C1 : ℝ := C0 * max 1 (R - xiStar) ^ ((1 : ℝ) / 2) with hC1def
  set K : ℝ := C1 * (4 * (π / 2) ^ (-(1 : ℝ) / 4)) with hKdef
  have hK : 0 ≤ K := by positivity
  set B : ℝ → Set ℝ := fun r => Ioc xiStar R ∩ (Ioo (x - 2 * r) (x + 2 * r) ∪ Ioo (-x - 2 * r) (-x + 2 * r))
  have hB_meas : ∀ r, MeasurableSet (B r) := fun r =>
    measurableSet_Ioc.inter (measurableSet_Ioo.union measurableSet_Ioo)
  have hB_sub : ∀ r, B r ⊆ Ioi xiStar := fun r _ hy => hy.1.1
  set h_tail : ℝ → ℝ := fun y =>
    (π + 2 * Real.log 5) * ‖deriv (D.dphi δ) y‖ + 2 * K * |y - xiStar| ^ (-(3 : ℝ) / 4) +
      ‖((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)‖ with hh_tail
  have h_tail_int : IntegrableOn h_tail (Ioc xiStar R) :=
    (((hg.mono_set Ioc_subset_Ioi_self).norm.const_mul _).add
      ((integrableOn_rpow_neg_three_quarter' xiStar xiStar R hxiR).const_mul _)).add
      ((hint_x.mono_set Ioc_subset_Ioi_self).norm)
  have h_tail_lim : Tendsto (fun r : ℝ => ∫ y in B r, h_tail y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h_ae : ∀ᵐ y ∂(volume.restrict (Ioc xiStar R)),
        Tendsto (fun r : ℝ => (B r).indicator h_tail y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hne1 : ∀ᵐ y ∂(volume.restrict (Ioc xiStar R)), y ≠ x := by
        rw [ae_iff]; exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton x)
      have hne2 : ∀ᵐ y ∂(volume.restrict (Ioc xiStar R)), y ≠ -x := by
        rw [ae_iff]; exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton (-x))
      filter_upwards [hne1, hne2] with y hy1 hy2
      set d0 : ℝ := min |y - x| |y - (-x)| / 2 with hd0def
      have hd0 : 0 < d0 := div_pos (lt_min (abs_pos.mpr (sub_ne_zero.mpr hy1)) (abs_pos.mpr (sub_ne_zero.mpr hy2))) two_pos
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hd0] with r hr
      have hnot : y ∉ B r := by
        intro ⟨_, hmem⟩
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : |y - x| < 2 * r := abs_lt.mpr ⟨by linarith, by linarith⟩
          linarith [min_le_left |y - x| |y - (-x)|, hr.2, hd0def]
        · have : |y - (-x)| < 2 * r := abs_lt.mpr ⟨by linarith, by linarith⟩
          linarith [min_le_right |y - x| |y - (-x)|, hr.2, hd0def]
      simp [Set.indicator_of_notMem hnot]
    have h_dct := tendsto_integral_filter_of_dominated_convergence (fun y => ‖h_tail y‖)
      (Eventually.of_forall fun r => (h_tail_int.aestronglyMeasurable).indicator (hB_meas r))
      (Eventually.of_forall fun r => Eventually.of_forall fun y => by
        by_cases hy : y ∈ B r <;> simp [hy]) h_tail_int.norm h_ae
    simp only [integral_zero] at h_dct
    exact h_dct.congr fun r => by rw [setIntegral_indicator (hB_meas r), inter_eq_right.mpr inter_subset_left]
  have h_rpow_lim : Tendsto (fun r : ℝ => 32 * K * r ^ ((1 : ℝ) / 4)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => r ^ ((1 : ℝ) / 4)) :=
      continuous_id.rpow_const fun _ => Or.inr (by norm_num)
    simpa using ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul (32 * K)
  have h_sum_lim := h_tail_lim.add h_rpow_lim
  simp only [add_zero] at h_sum_lim
  obtain ⟨r0, hr0_mem, hr0_pos⟩ := ((h_sum_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hr0_gt : 0 < r0 := hr0_pos.1
  have hr0_lt : r0 < 1 / 2 := hr0_pos.2
  set S : Set ℝ := Ioi xiStar \ B r0
  have hS_meas : MeasurableSet S := measurableSet_Ioi.diff (hB_meas r0)
  have hS_union : B r0 ∪ S = Ioi xiStar := union_sdiff_cancel (hB_sub r0)
  have hS_disj : Disjoint (B r0) S := disjoint_sdiff_self_right
  set M_S : ℝ := π + 2 * Real.log 5 + 8 * (π * r0 / 2) ^ (-(1 : ℝ) / 4)
  have h_unif_S : ∀ b : ℂ, |b.re - x| < r0 → 0 < b.im → b.im ≤ 1 / 2 →
      ∀ y ∈ S, y ≠ b.re ∧ y ≠ -b.re → ‖phiY y b‖ ≤ M_S := by
    intro b hbre hb0 hb1 y hy ⟨hne1, hne2⟩
    have hphi := norm_phiY_le_upperHalf' hb0 hb1 hne1.symm (by intro h; apply hne2; linarith)
    have hge_r0 : r0 ≤ |b.re - y| ∧ r0 ≤ |b.re + y| := by
      rcases le_or_gt y R with hyR | hyR
      · have hy_out : ¬ (y ∈ Ioo (x - 2 * r0) (x + 2 * r0) ∨ y ∈ Ioo (-x - 2 * r0) (-x + 2 * r0)) :=
          fun hmem => hy.2 ⟨⟨hy.1, hyR⟩, hmem⟩
        rw [not_or] at hy_out
        constructor
        · rcases le_or_gt y (x - 2 * r0) with h | h
          · rw [abs_sub_comm, abs_of_nonpos (by linarith [abs_lt.mp hbre])]; linarith [abs_lt.mp hbre]
          · have : x + 2 * r0 ≤ y := by by_contra h'; exact hy_out.1 ⟨h, not_le.mp h'⟩
            rw [abs_sub_comm, abs_of_pos (by linarith [abs_lt.mp hbre])]; linarith [abs_lt.mp hbre]
        · rcases le_or_gt y (-x - 2 * r0) with h | h
          · rw [abs_of_nonpos (by linarith [abs_lt.mp hbre])]; linarith [abs_lt.mp hbre]
          · have : -x + 2 * r0 ≤ y := by by_contra h'; exact hy_out.2 ⟨h, not_le.mp h'⟩
            rw [abs_of_pos (by linarith [abs_lt.mp hbre])]; linarith [abs_lt.mp hbre]
      · have h1 : 1 ≤ y - b.re := by linarith [abs_lt.mp hbre, le_max_right (xiStar + 1) (|x| + 2), le_abs_self x, hRdef, hr0_lt]
        have h2 : 1 ≤ b.re + y := by linarith [abs_lt.mp hbre, le_max_right (xiStar + 1) (|x| + 2), neg_le_abs x, hRdef, hr0_lt]
        exact ⟨by rw [abs_sub_comm, abs_of_pos (by linarith [h1])]; linarith [h1, hr0_lt],
          by rw [abs_of_pos (by linarith [h2])]; linarith [h2, hr0_lt]⟩
    have hp1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < π * r0 / 2)
      (by have := Real.pi_pos; nlinarith [hge_r0.1] : π * r0 / 2 ≤ π * |b.re - y| / 2) (by norm_num : -(1 : ℝ) / 4 ≤ 0)
    have hp2 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < π * r0 / 2)
      (by have := Real.pi_pos; nlinarith [hge_r0.2] : π * r0 / 2 ≤ π * |b.re + y| / 2) (by norm_num : -(1 : ℝ) / 4 ≤ 0)
    dsimp only [M_S]; linarith
  have hev_b_loc : ∀ᶠ b in 𝓝[upperHalf] (x : ℂ), |b.re - x| < r0 ∧ 0 < b.im ∧ b.im ≤ 1 / 2 := by
    have h1 : ∀ᶠ b in 𝓝[upperHalf] (x : ℂ), |b.re - x| < r0 := by
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Metric.tendsto_nhds.mp (Complex.continuous_re.tendsto (x : ℂ)) r0 hr0_gt] with b hb
      simpa [Real.dist_eq] using hb
    have h3 : ∀ᶠ b in 𝓝[upperHalf] (x : ℂ), b.im ≤ 1 / 2 :=
      nhdsWithin_le_nhds (((Complex.continuous_im.tendsto (x : ℂ)).eventually
        (gt_mem_nhds (by simp : (x : ℂ).im < 1 / 2))).mono fun _ h => h.le)
    filter_upwards [h1, self_mem_nhdsWithin, h3] with b hb1 hb2 hb3
    exact ⟨hb1, hb2, hb3⟩
  have h_S_lim : Tendsto (fun b : ℂ => ∫ y in S, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b)
      (𝓝[upperHalf] (x : ℂ)) (𝓝 (∫ y in S, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖deriv (D.dphi δ) y‖ * M_S) ?_ ?_
      ((hg.mono_set sdiff_subset).norm.mul_const M_S) ?_
    · filter_upwards [hev_b_loc] with b ⟨_, hb0, hb1⟩
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((continuousOn_dphiOf_deriv D δ).mono sdiff_subset).aestronglyMeasurable hS_meas)).mul
        (continuous_phiY_y ⟨hb0, by linarith⟩).aestronglyMeasurable
    · filter_upwards [hev_b_loc] with b ⟨hbre, hb0, hb1⟩
      have hne1 : ∀ᵐ y ∂(volume.restrict S), y ≠ b.re := by
        rw [ae_iff]; exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton b.re)
      have hne2 : ∀ᵐ y ∂(volume.restrict S), y ≠ -b.re := by
        rw [ae_iff]; exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton (-b.re))
      filter_upwards [ae_restrict_mem hS_meas, hne1, hne2] with y hy h1 h2
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (h_unif_S b hbre hb0 hb1 y hy ⟨h1, h2⟩) (norm_nonneg _)
    · have hne1 : ∀ᵐ y ∂(volume.restrict S), y ≠ x := by
        rw [ae_iff]; exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton x)
      have hne2 : ∀ᵐ y ∂(volume.restrict S), y ≠ -x := by
        rw [ae_iff]; exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton (-x))
      filter_upwards [hne1, hne2] with y hy1 hy2
      exact Tendsto.const_mul _ (tendsto_phiY_real hy1.symm (by intro h; apply hy2; linarith))
  have hev_S_close : ∀ᶠ b in 𝓝[upperHalf] (x : ℂ),
      ‖(∫ y in S, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b) -
        (∫ y in S, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ))‖ < ε / 3 := by
    rw [Metric.tendsto_nhds] at h_S_lim
    filter_upwards [h_S_lim (ε / 3) (by positivity)] with b hb
    rwa [dist_eq_norm] at hb
  filter_upwards [hev_S_close, hev_b_loc] with b hS_close ⟨hbre, hb0, hb1⟩
  have hbs : b ∈ imStrip := ⟨hb0, by linarith⟩
  have hint_b : IntegrableOn (fun y => ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b) (Ioi xiStar) := by
    set εb := min (b.im / 2) ((1 - b.im) / 2)
    have hεb0 : 0 < εb := lt_min (by linarith) (by linarith)
    have hεb1 : εb < 1 / 2 := by
      have h1 : εb ≤ b.im / 2 := min_le_left _ _
      have h2 : εb ≤ (1 - b.im) / 2 := min_le_right _ _
      linarith
    have hbb : b ∈ stripEps εb := ⟨by linarith [min_le_left (b.im / 2) ((1 - b.im) / 2)],
      by linarith [min_le_right (b.im / 2) ((1 - b.im) / 2)]⟩
    exact integrable_param hg (continuous_phiY_y hbs) (fun y => norm_phiY_le_of_stripEps hεb0 hεb1 hbb)
  have h_split_b : (∫ y in Ioi xiStar, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b) =
      (∫ y in B r0, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b) +
      (∫ y in S, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b) := by
    rw [← hS_union]; exact setIntegral_union hS_disj hS_meas (hint_b.mono_set (hB_sub r0)) (hint_b.mono_set sdiff_subset)
  have h_split_x : (∫ y in Ioi xiStar, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)) =
      (∫ y in B r0, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)) +
      (∫ y in S, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)) := by
    rw [← hS_union]; exact setIntegral_union hS_disj hS_meas (hint_x.mono_set (hB_sub r0)) (hint_x.mono_set sdiff_subset)
  have h_Bx : ‖∫ y in B r0, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)‖ ≤ ∫ y in B r0, h_tail y := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (hint_x.mono_set (hB_sub r0)).norm (h_tail_int.mono_set inter_subset_left) (hB_meas r0) ?_
    intro y _; simp only [hh_tail]
    have : 0 ≤ (π + 2 * Real.log 5) * ‖deriv (D.dphi δ) y‖ :=
      mul_nonneg (by have := Real.log_pos (by norm_num : (1 : ℝ) < 5); positivity) (norm_nonneg _)
    have : 0 ≤ 2 * K * |y - xiStar| ^ (-(3 : ℝ) / 4) := by positivity
    linarith
  have h_Bb : ‖∫ y in B r0, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b‖ ≤
      (∫ y in B r0, h_tail y) + 32 * K * r0 ^ ((1 : ℝ) / 4) := by
    simpa only [← hC1def, ← hKdef] using
      norm_integral_B_le_of D hC0 (fun y hy => (hb_a δ hδ0 hδ1 y hy).1) x R r0 hr0_gt b hb0 hb1
        h_tail_int (fun y => by simp only [hh_tail, hKdef, hC1def]; linarith [norm_nonneg (((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ))])
        hint_b
  have h_rpow_nonneg : 0 ≤ 32 * K * r0 ^ ((1 : ℝ) / 4) := by positivity
  rw [dist_eq_norm, h_split_b, h_split_x]
  calc ‖(∫ y in B r0, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b) +
          (∫ y in S, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b) -
          ((∫ y in B r0, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)) +
          (∫ y in S, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)))‖
      = ‖(∫ y in B r0, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b) -
          (∫ y in B r0, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)) +
          ((∫ y in S, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b) -
          (∫ y in S, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)))‖ := by congr 1; ring
    _ ≤ ‖∫ y in B r0, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b‖ +
          ‖∫ y in B r0, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)‖ +
          ‖(∫ y in S, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b) -
          (∫ y in S, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ))‖ := by
        refine (norm_add_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

lemma dphiOf_xiStar (D : OuterStripDatum) (δ : ℝ) : D.dphi δ xiStar = 0 := by
  unfold OuterStripDatum.dphi OuterStripDatum.thetaOutX
  rw [tauOfX_xiStar, D.thetaOutT_zero, yOfX_xiStar, mul_zero, Real.arctan_zero, sub_self, mul_zero, neg_zero, add_zero]

private lemma continuousOn_dphiOf (D : OuterStripDatum) (δ : ℝ) : ContinuousOn (D.dphi δ) (Ici xiStar) := by
  unfold OuterStripDatum.dphi OuterStripDatum.thetaOutX yOfX tauOfX
  have hc_theta : Continuous D.thetaOutT := D.continuous_thetaOutT
  have hc_arcosh : ContinuousOn (fun x : ℝ => (2 / π) * Real.arcosh (Real.cosh (π * x) / √2)) (Ici xiStar) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.congr (f := fun x : ℝ =>
        Real.log (Real.cosh (π * x) / √2 + √((Real.cosh (π * x) / √2) ^ 2 - 1)))
      (ContinuousOn.log (by fun_prop) fun x hx => ?_) (fun _ _ => rfl)
    have hge : 1 ≤ Real.cosh (π * x) / √2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), one_mul, ← cosh_pi_xiStar, Real.cosh_le_cosh]
      have hpi := Real.pi_pos
      rw [abs_of_pos (mul_pos hpi xiStar_pos), abs_of_pos (mul_pos hpi (lt_of_lt_of_le xiStar_pos hx))]
      exact mul_le_mul_of_nonneg_left hx hpi.le
    linarith [Real.sqrt_nonneg ((Real.cosh (π * x) / √2) ^ 2 - 1)]
  have hc_y : Continuous (fun x : ℝ => √((Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2))) := by
    refine Continuous.sqrt (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)
    have := Real.cosh_pos (π * x); have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2); positivity
  exact (hc_theta.comp_continuousOn hc_arcosh).neg.add
    (continuousOn_const.mul ((Real.continuous_arctan.comp (continuous_const.mul hc_y)).sub
      (Real.continuous_arctan.comp hc_y)).continuousOn)

private lemma hasDerivAt_dphiOf (D : OuterStripDatum) {δ y : ℝ} (hy : xiStar < y) :
    HasDerivAt (D.dphi δ) (deriv (D.dphi δ) y) y := by
  obtain ⟨_, -, Θ1, _, hd1, -, -⟩ := D.thetaOutT_data
  have h1 : HasDerivAt (fun τ => -D.thetaOutT τ + gfun (1 - δ) τ)
      (-Θ1 (tauOfX y) + g1 (1 - δ) (tauOfX y)) (tauOfX y) :=
    (hd1 (tauOfX y)).neg.add (hasDerivAt_gfun _ (tauOfX y))
  have hth : HasDerivAt (fun w => -D.thetaOutT (tauOfX w) + gfun (1 - δ) (tauOfX w))
      ((-Θ1 (tauOfX y) + g1 (1 - δ) (tauOfX y)) * tx y) y :=
    h1.scomp y (hasDerivAt_tauOfX hy) |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hev : ∀ᶠ w in 𝓝 y, xiStar < w := Ioi_mem_nhds hy
  have hF : D.dphi δ =ᶠ[𝓝 y] fun w => -D.thetaOutT (tauOfX w) + gfun (1 - δ) (tauOfX w) :=
    hev.mono fun w hw => dphiOf_eq D hw
  exact (hth.congr_of_eventuallyEq hF).differentiableAt.hasDerivAt

theorem im_DeltaPhiOf_real_ge (D : OuterStripDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {x : ℝ} (hx : xiStar ≤ x) : (D.DeltaPhi δ (x : ℂ)).im = -D.dphi δ x := by
  have hint := integrableOn_dphiOf_phiY_real D hδ0 hδ1 x
  have hpi := Real.pi_pos
  have h_im_eq : (D.DeltaPhi δ (x : ℂ)).im =
      (1 / π) * ∫ y in Ioi xiStar, deriv (D.dphi δ) y * (phiY y (x : ℂ)).im := by
    unfold OuterStripDatum.DeltaPhi
    rw [show (1 / (π : ℂ)) = (((1 / π : ℝ)) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
    congr 1
    have hcomm := Complex.imCLM.integral_comp_comm hint
    simp only [Complex.imCLM_apply] at hcomm
    rw [← hcomm]
    exact integral_congr_ae (ae_of_all _ fun y => by simp [Complex.mul_im])
  rw [h_im_eq]
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · have h0 : ∀ y ∈ Ioi xiStar, deriv (D.dphi δ) y * (phiY y (xiStar : ℂ)).im = 0 := fun y hy => by
      rw [im_phiY_real_of_abs_lt (by have := xiStar_pos; linarith [mem_Ioi.mp hy]) hy, mul_zero]
    rw [setIntegral_eq_zero_of_forall_eq_zero h0, mul_zero, dphiOf_xiStar, neg_zero]
  · have hint_im : IntegrableOn (fun y => deriv (D.dphi δ) y * (phiY y (x : ℂ)).im) (Ioi xiStar) := by
      have : (fun y => deriv (D.dphi δ) y * (phiY y (x : ℂ)).im) =
          fun y => (((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)).im := by funext y; simp [Complex.mul_im]
      rw [this]; exact Complex.imCLM.integrable_comp hint
    have hsplit := setIntegral_union (s := Ioc xiStar x) (t := Ioi x)
      Ioc_disjoint_Ioi_same measurableSet_Ioi (hint_im.mono_set Ioc_subset_Ioi_self)
      (hint_im.mono_set (Ioi_subset_Ioi hx_gt.le))
    rw [Ioc_union_Ioi_eq_Ioi hx_gt.le] at hsplit; rw [hsplit]
    have h_zero_tail : ∫ y in Ioi x, deriv (D.dphi δ) y * (phiY y (x : ℂ)).im = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
        rw [im_phiY_real_of_abs_lt (by have := xiStar_pos; linarith [mem_Ioi.mp hy]) hy, mul_zero]
    have h_left : ∫ y in Ioc xiStar x, deriv (D.dphi δ) y * (phiY y (x : ℂ)).im =
        (-π) * ∫ y in Ioc xiStar x, deriv (D.dphi δ) y := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hne : ∀ᵐ y, y ∈ Ioc xiStar x → y ≠ x := by
        rw [← ae_restrict_iff' measurableSet_Ioc, ae_iff]
        exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton x)
      filter_upwards [hne] with y hny hy
      rw [im_phiY_real_of_gt (lt_trans xiStar_pos hy.1) (lt_of_le_of_ne hy.2 (hny hy)), mul_comm]
    have hFTC : ∫ y in Ioc xiStar x, deriv (D.dphi δ) y = D.dphi δ x := by
      rw [← intervalIntegral.integral_of_le hx_gt.le]
      have h_int : IntervalIntegrable (deriv (D.dphi δ)) volume xiStar x :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hx_gt.le).mpr
          ((integrableOn_dphiOf_deriv D hδ0 hδ1).mono_set Ioc_subset_Ioi_self)
      have h_sub := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        ((continuousOn_dphiOf D δ).mono (by rw [uIcc_of_le hx_gt.le]; exact Icc_subset_Ici_self))
        (fun y hy => by rw [min_eq_left hx_gt.le] at hy; exact (hasDerivAt_dphiOf D hy.1).hasDerivWithinAt) h_int
      rw [h_sub, dphiOf_xiStar, sub_zero]
    rw [h_zero_tail, add_zero, h_left, hFTC]; field_simp

theorem im_DeltaPhiOf_real_abs_lt (D : OuterStripDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {x : ℝ} (hx : |x| < xiStar) : (D.DeltaPhi δ (x : ℂ)).im = 0 := by
  have hint := integrableOn_dphiOf_phiY_real D hδ0 hδ1 x
  unfold OuterStripDatum.DeltaPhi
  rw [show (1 / (π : ℂ)) = (((1 / π : ℝ)) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
  have hcomm := Complex.imCLM.integral_comp_comm hint
  simp only [Complex.imCLM_apply] at hcomm; rw [← hcomm]
  have h0 : ∀ y ∈ Ioi xiStar, (((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)).im = 0 := fun y hy => by
    have h1 : -y < x := by linarith [neg_le_abs x, abs_lt.mp hx, mem_Ioi.mp hy]
    have h2 : x < y := by linarith [le_abs_self x, abs_lt.mp hx, mem_Ioi.mp hy]
    simp [Complex.mul_im, im_phiY_real_of_abs_lt h1 h2]
  rw [setIntegral_eq_zero_of_forall_eq_zero h0, mul_zero]

theorem im_DeltaPhiOf_real_lt_neg (D : OuterStripDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {x : ℝ} (hx : x < -xiStar) : (D.DeltaPhi δ (x : ℂ)).im = D.dphi δ (-x) := by
  have hint := integrableOn_dphiOf_phiY_real D hδ0 hδ1 x
  have hpi := Real.pi_pos
  have hx_gt : xiStar < -x := by linarith
  have h_im_eq : (D.DeltaPhi δ (x : ℂ)).im =
      (1 / π) * ∫ y in Ioi xiStar, deriv (D.dphi δ) y * (phiY y (x : ℂ)).im := by
    unfold OuterStripDatum.DeltaPhi
    rw [show (1 / (π : ℂ)) = (((1 / π : ℝ)) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
    congr 1
    have hcomm := Complex.imCLM.integral_comp_comm hint
    simp only [Complex.imCLM_apply] at hcomm; rw [← hcomm]
    exact integral_congr_ae (ae_of_all _ fun y => by simp [Complex.mul_im])
  rw [h_im_eq]
  have hint_im : IntegrableOn (fun y => deriv (D.dphi δ) y * (phiY y (x : ℂ)).im) (Ioi xiStar) := by
    have : (fun y => deriv (D.dphi δ) y * (phiY y (x : ℂ)).im) =
        fun y => (((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y (x : ℂ)).im := by funext y; simp [Complex.mul_im]
    rw [this]; exact Complex.imCLM.integrable_comp hint
  have hsplit := setIntegral_union (s := Ioc xiStar (-x)) (t := Ioi (-x))
    Ioc_disjoint_Ioi_same measurableSet_Ioi (hint_im.mono_set Ioc_subset_Ioi_self)
    (hint_im.mono_set (Ioi_subset_Ioi hx_gt.le))
  rw [Ioc_union_Ioi_eq_Ioi hx_gt.le] at hsplit; rw [hsplit]
  have h_zero_tail : ∫ y in Ioi (-x), deriv (D.dphi δ) y * (phiY y (x : ℂ)).im = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
      have hy' : -x < y := hy
      rw [im_phiY_real_of_abs_lt (by linarith) (by have := xiStar_pos; linarith), mul_zero]
  have h_left : ∫ y in Ioc xiStar (-x), deriv (D.dphi δ) y * (phiY y (x : ℂ)).im =
      π * ∫ y in Ioc xiStar (-x), deriv (D.dphi δ) y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ y, y ∈ Ioc xiStar (-x) → y ≠ -x := by
      rw [← ae_restrict_iff' measurableSet_Ioc, ae_iff]
      exact measure_mono_null (fun y hy => by simpa using hy) (measure_singleton (-x))
    filter_upwards [hne] with y hny hy
    have hlt : x < -y := by linarith [lt_of_le_of_ne hy.2 (hny hy)]
    rw [im_phiY_real_of_lt_neg (lt_trans xiStar_pos hy.1) hlt, mul_comm]
  have hFTC : ∫ y in Ioc xiStar (-x), deriv (D.dphi δ) y = D.dphi δ (-x) := by
    rw [← intervalIntegral.integral_of_le hx_gt.le]
    have h_int : IntervalIntegrable (deriv (D.dphi δ)) volume xiStar (-x) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx_gt.le).mpr
        ((integrableOn_dphiOf_deriv D hδ0 hδ1).mono_set Ioc_subset_Ioi_self)
    have h_sub := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      ((continuousOn_dphiOf D δ).mono (by rw [uIcc_of_le hx_gt.le]; exact Icc_subset_Ici_self))
      (fun y hy => by rw [min_eq_left hx_gt.le] at hy; exact (hasDerivAt_dphiOf D hy.1).hasDerivWithinAt) h_int
    rw [h_sub, dphiOf_xiStar, sub_zero]
  rw [h_zero_tail, add_zero, h_left, hFTC]; field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.differentiableOn_DeltaPhiOf_imStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms differentiableOn_DeltaPhiOf_imStrip

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.abs_re_DeltaPhiOf_interior_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_re_DeltaPhiOf_interior_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.tendsto_DeltaPhiOf_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_DeltaPhiOf_real

end FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
