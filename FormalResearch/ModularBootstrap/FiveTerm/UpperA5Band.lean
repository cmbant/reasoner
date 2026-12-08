module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandPoint
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Reduce
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Final

/-!
# C14: the macroscopic comb estimate
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5Band

open UpperDesign UpperA5Outer UpperA5Slit UpperA5BandMean UpperA5BandPoint UpperA5Reduce UpperE3 OuterStrip
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Membership

private theorem c14_band_substitution_gen (prob : FixedWeightProblem) (h : ℂ → ℂ) {Fc c s : ℝ}
    (hc : 0 < c) (hs : 0 < s)
    (hcont : ContinuousOn (envProfile c h) (Ici 0))
    (hint : IntegrableOn (fun t => envProfile c h t * prob.cardyV (c / 12) t) (Ioi 0))
    (hden : IntegrableOn (fun x : ℝ => (h (x : ℂ)).re * prob.cardyV (c / 12) (c * x ^ 2 / 3) * (2 * c * x / 3) / Fc) (Ioi s)) :
    (∫ t in Ioi (c / 3 * s ^ 2), envProfile c h t * prob.cardyV (c / 12) t) / Fc =
      ∫ x in Ioi s, (h (x : ℂ)).re * prob.cardyV (c / 12) (c * x ^ 2 / 3) * (2 * c * x / 3) / Fc := by
  let f : ℝ → ℝ := fun x => c * x ^ 2 / 3
  let f' : ℝ → ℝ := fun x => 2 * c * x / 3
  let g : ℝ → ℝ := fun t => envProfile c h t * prob.cardyV (c / 12) t / Fc
  have hfd : ∀ x, HasDerivAt f (f' x) x := by
    intro x
    exact (((hasDerivAt_id x).pow 2).const_mul c |>.div_const 3).congr_deriv (by simp only [f', id_eq, Nat.cast_ofNat]; ring)
  have htop : Tendsto f atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc).atTop_div_const (by norm_num)
  have hge : ∀ x ∈ Ici s, ((g ∘ f) x * f' x) =
      (h (x : ℂ)).re * prob.cardyV (c / 12) (c * x ^ 2 / 3) * (2 * c * x / 3) / Fc := by
    intro x hx
    have he : envProfile c h (c * x ^ 2 / 3) = (h (x : ℂ)).re := by
      unfold envProfile
      rw [xOf_comp hc (hs.le.trans hx)]
    simp only [g, f, f', Function.comp_apply, he]
    ring
  have hgi : IntegrableOn g (Ioi 0) := hint.div_const _
  have hgc : ContinuousOn g (Ici 0) := (hcont.mul (continuous_cardyV prob (c / 12)).continuousOn).div_const _
  have hsub : f '' Ici s ⊆ Ioi (0 : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxp : 0 < x := hs.trans_le hx
    change 0 < c * x ^ 2 / 3
    positivity
  have hgci : ∀ x ∈ Ici s, 0 ≤ f x := fun x _ => by unfold f; positivity
  have hi : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici s) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hden.congr_fun (fun x hx => (hge x hx.le).symm) measurableSet_Ioi
  have hs' := integral_comp_mul_deriv_Ioi (f := f) (f' := f') (g := g) (a := s)
    (by unfold f; fun_prop) htop (fun x _ => (hfd x).hasDerivWithinAt)
    (hgc.mono (by rintro _ ⟨x, hx, rfl⟩; exact hgci x hx.le)) (hgi.mono_set hsub) hi
  rw [← integral_div, show c / 3 * s ^ 2 = f s by unfold f; ring, ← hs']
  exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => hge x hx.le)

private theorem c14_comb_band_at_gen (D : UpperDatum) {r C₁ C₆ : ℝ} (hr : 0 < r)
    (hC₁ : 1 ≤ C₁) (hC₆ : 0 ≤ C₆) (P : UpperParams) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (h : ℂ → ℂ) (c s : ℝ), Real.exp 1 ≤ c → max 1 (24 * D.prob.totalShift) ≤ c →
      0 < delta P.toCutoffParams c → delta P.toCutoffParams c < 1 →
      xiStar + r ≤ s →
      ContinuousOn (envProfile c h) (Ici 0) →
      IntegrableOn (fun t => envProfile c h t * VkerOf D c t) (Ioi 0) →
      (∀ x : ℝ, s ≤ x →
        C₁⁻¹ * (c * (1 + x)) ≤ deriv (UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c) x ∧
        |deriv (deriv (UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c)) x| ≤ C₁ * c) →
      (∀ x : ℝ, s ≤ x → epsTip c x ≤ 1 ∧
        |(h (x : ℂ)).re * Real.exp (c * Lfun x) /
          (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
            (1 + coshm1II P c x - Real.cos (2 * π * UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2))| ≤
          C₆ * c⁻¹ * Real.log c) →
      |(∫ t in Ioi (c / 3 * s ^ 2), envProfile c h t * VkerOf D c t) / FcOf D c +
          slitVacuumMain c (yOfX s)| ≤ K * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨Kp, hKp, hp⟩ := c14_band_pointwise_core D hr P hC₆
  obtain ⟨Kφ, hKφ, hφ⟩ := c14_band_phase_boundOf D.toOuterStripDatum hr hC₁
  obtain ⟨B, hB, hBnd⟩ := c14_band_density_bounds hr
  have hfac : 0 ≤ alphaC / cStar := div_nonneg alphaC_pos.le cStar_pos.le
  refine ⟨alphaC / cStar * (Kp * B / π + Kφ), by positivity,
    fun h c s hc hV hδ₀ hδ₁ hs hcont hint hphase hE => ?_⟩
  have hsp : 0 < s := xiStar_pos.trans ((lt_add_of_pos_right xiStar hr).trans_le hs)
  have hcp := (Real.exp_pos (1 : ℝ)).trans_le hc
  have hc₁ : 1 ≤ c := (Real.one_le_exp (by norm_num : 0 ≤ (1 : ℝ))).trans hc
  have hlog : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hcp).mpr hc
  have hscale : 0 ≤ slitBandScale c := by
    unfold slitBandScale
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hcp.le _) cStar_pos.le) alphaC_pos.le
  let L := c⁻¹ * Real.log c
  have hL : 0 ≤ L := by unfold L; positivity
  let dens : ℝ → ℝ := fun x => (h (x : ℂ)).re * VkerOf D c (c * x ^ 2 / 3) * (2 * c * x / 3) / FcOf D c
  let φ : ℝ → ℝ := fun x => Real.cos (2 * π * UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2)
  let M : ℝ → ℝ := fun x => slitBandScale c * slitMeanDensity c x
  let O : ℝ → ℝ := fun x => slitBandScale c * (slitOscDensity c x * φ x)
  let E : ℝ → ℝ := fun x => dens x - (M x - O x)
  have hxt : ∀ x ∈ Ici s, xiStar < x := fun x hx =>
    (lt_add_of_pos_right xiStar hr).trans_le (hs.trans hx)
  let G : ℝ → ℝ := fun x => Real.exp (-π * x)
  have hGi : IntegrableOn G (Ioi s) := integrableOn_exp_mul_Ioi (neg_neg_of_pos Real.pi_pos) _
  have hGbd : ∫ x in Ioi s, G x ≤ 1 / π := by
    unfold G
    rw [integral_exp_mul_Ioi (neg_neg_of_pos Real.pi_pos)]
    have he : Real.exp (-π * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [Real.pi_pos]) hsp.le)
    rw [neg_div_neg_eq]
    exact div_le_div_of_nonneg_right he Real.pi_pos.le
  have hMc : ContinuousOn M (Ici s) :=
    ((slitMeanDensity_continuousOn c).mono hxt).const_mul _
  have hOc : ContinuousOn O (Ici s) := by
    refine ContinuousOn.const_mul (ContinuousOn.mul ?_ ?_) _
    · exact fun x hx => (slitOscDensity_differentiableAt c (hxt x hx)).continuousAt.continuousWithinAt
    · unfold φ
      have hmc : ContinuousOn (UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c) (Ici s) :=
        fun x hx => (UpperE1.hasDerivAt_McOf D.toOuterStripDatum P.toCutoffParams c (hxt x hx)).continuousAt.continuousWithinAt
      exact Real.continuous_cos.comp_continuousOn ((hmc.const_mul (2 * π)).add continuousOn_const)
  have hmac : ContinuousOn dens (Ici s) := by
    have hu : ContinuousOn (fun x => envProfile c h (c * x ^ 2 / 3)) (Ici s) :=
      hcont.comp (by fun_prop) (fun x _ => by show 0 ≤ c * x ^ 2 / 3; positivity)
    have hcomp : ContinuousOn (fun x : ℝ => (h (x : ℂ)).re) (Ici s) :=
      hu.congr fun x hx => by
        change (h (x : ℂ)).re = (h (Upper.Membership.xOf c (c * x ^ 2 / 3) : ℂ)).re
        rw [xOf_comp hcp (hsp.le.trans hx)]
    unfold dens VkerOf
    refine ((hcomp.mul ((continuous_cardyV D.prob (c / 12)).comp (by fun_prop)).continuousOn).mul
      (by fun_prop)).div_const _
  have hEpt : ∀ x ∈ Ioi s, |E x| ≤ (Kp * slitBandScale c * B * L) * G x := by
    intro x hx
    have hpt := hp c x (h (x : ℂ)).re hc hV hδ₀ hδ₁ (hs.trans hx.le) (hE x hx.le).1 (hE x hx.le).2
    have he := (hBnd c hc₁ x (hs.trans hx.le)).2.1
    have hEq : E x = dens x -
        slitBandScale c * (slitMeanDensity c x - slitOscDensity c x * φ x) := by unfold E M O; ring
    rw [hEq]
    refine hpt.trans ?_
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (show 0 ≤ Kp * slitBandScale c by positivity)) hL
    simpa only [G, neg_mul] using hmul.trans_eq (by ring)
  have hEi : IntegrableOn E (Ioi s) := by
    refine (hGi.const_mul (Kp * slitBandScale c * B * L)).mono' ?_ ?_
    · exact ((hmac.sub (hMc.sub hOc)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs]
      exact hEpt x hx
  have hMi : IntegrableOn M (Ioi s) := by
    refine (hGi.const_mul (slitBandScale c * (2 * B))).mono'
      ((hMc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨ha₀, ha, ho, -⟩ := hBnd c hc₁ x (hs.trans hx.le)
    have hy := UpperE1.yOfX_mem (hxt x hx.le)
    have hq := qSlit_bounds hy.1 hy.2
    simp only [Real.norm_eq_abs, M, slitMeanDensity, abs_mul, abs_of_nonneg hscale, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hscale
    rw [abs_mul, abs_of_nonneg ha₀, abs_of_nonneg ((sq_nonneg _).trans hq.1)]
    have hh := mul_le_mul ha hq.2.1 ((sq_nonneg _).trans hq.1) (by positivity)
    simp only [G, neg_mul]
    linarith only [ho, hh]
  have hOi : IntegrableOn O (Ioi s) := by
    refine (hGi.const_mul (slitBandScale c * B)).mono'
      ((hOc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have ho := (hBnd c hc₁ x (hs.trans hx.le)).2.2.1
    simp only [O, φ, Real.norm_eq_abs, abs_mul, abs_of_nonneg hscale, mul_assoc, G, neg_mul]
    refine mul_le_mul_of_nonneg_left ?_ hscale
    simpa only [mul_one] using mul_le_mul ho (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
  have hdi : IntegrableOn dens (Ioi s) :=
    ((hMi.sub hOi).add hEi).congr_fun (fun x _ => by simp only [Pi.add_apply, Pi.sub_apply, E]; ring)
      measurableSet_Ioi
  have hI := c14_band_substitution_gen D.prob h hcp hsp hcont hint hdi
  have hmain := c14_band_mean_Ioi hc₁ hr hs
  have hsplit : (∫ x in Ioi s, dens x) + slitVacuumMain c (yOfX s) =
      (∫ x in Ioi s, E x) - ∫ x in Ioi s, O x := by
    have heq : (∫ x in Ioi s, dens x) =
        (∫ x in Ioi s, M x) - (∫ x in Ioi s, O x) + ∫ x in Ioi s, E x := by
      rw [← integral_sub hMi hOi]
      change _ = (∫ x in Ioi s, (M - O) x) + ∫ x in Ioi s, E x
      rw [← integral_add (hMi.sub hOi) hEi]
      exact setIntegral_congr_fun measurableSet_Ioi (fun x _ => by simp only [E, Pi.sub_apply]; ring)
    rw [heq, show (∫ x in Ioi s, M x) = -slitVacuumMain c (yOfX s) from hmain]
    ring
  have heint : |∫ x in Ioi s, E x| ≤ (Kp * slitBandScale c * B * L) * (1 / π) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hGi.const_mul (Kp * slitBandScale c * B * L)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs]
      exact hEpt x hx
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hGbd (by positivity)
  have hoint : |∫ x in Ioi s, O x| ≤ slitBandScale c * (Kφ / c) := by
    unfold O
    rw [integral_const_mul, abs_mul, abs_of_nonneg hscale]
    exact mul_le_mul_of_nonneg_left (hφ P.toCutoffParams c s hc₁ hs hphase) hscale
  change |(∫ t in Ioi (c / 3 * s ^ 2), envProfile c h t * D.prob.cardyV (c / 12) t) / FcOf D c +
    slitVacuumMain c (yOfX s)| ≤ _
  rw [hI]
  change |(∫ x in Ioi s, dens x) + slitVacuumMain c (yOfX s)| ≤ _
  rw [hsplit]
  refine ((abs_sub ..).trans (add_le_add heint hoint)).trans ?_
  have hφL : Kφ / c ≤ Kφ * L := by
    unfold L
    calc Kφ / c = Kφ * c⁻¹ * 1 := by ring
      _ ≤ Kφ * c⁻¹ * Real.log c := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hφL hscale)).trans_eq ?_
  unfold slitBandScale L
  rw [show (-(4 / 3) : ℝ) = -(1 / 3) + (-1) by norm_num, Real.rpow_add hcp, Real.rpow_neg_one]
  ring

/-- General-weight pointwise macroscopic comb band bound (`cts:upper-vac`, `ctu:upper-transfer`):
integrates the pointwise error and applies the signed oscillatory estimate over `D : UpperDatum`. -/
theorem c14_comb_band_atOf (D : UpperDatum) {r C₁ C₆ : ℝ} (hr : 0 < r) (hC₁ : 1 ≤ C₁) (hC₆ : 0 ≤ C₆)
    (P : UpperParams) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c d : ℝ, Real.exp 1 ≤ c → max 1 (24 * D.prob.totalShift) ≤ c →
      0 < delta P.toCutoffParams c → delta P.toCutoffParams c < 1 →
      xiStar + r ≤ UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c →
      ContinuousOn (envProfile c (h0Of D P c d)) (Ici 0) →
      IntegrableOn (fun t => envProfile c (h0Of D P c d) t * VkerOf D c t) (Ioi 0) →
      (∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
        C₁⁻¹ * (c * (1 + x)) ≤ deriv (UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c) x ∧
        |deriv (deriv (UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c)) x| ≤ C₁ * c) →
      (∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x → epsTip c x ≤ 1 ∧
        |uProfOf D P c d x * Real.exp (c * Lfun x) /
          (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
            (1 + coshm1II P c x - Real.cos (2 * π * UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2))| ≤
          C₆ * c⁻¹ * Real.log c) →
      C14BandOf D 0 K P c d := by
  obtain ⟨K, hK, hgen⟩ := c14_comb_band_at_gen D hr hC₁ hC₆ P
  exact ⟨K, hK, fun c d hc hV hδ₀ hδ₁ hs hcont hint hphase hE =>
    hgen (h0Of D P c d) c (UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c)
      hc hV hδ₀ hδ₁ hs hcont hint hphase hE⟩

/-- Integrate the pointwise error and use the signed oscillatory estimate. The
constant is fixed once the E1 and E6 constants and the cutoff gap are fixed. -/
theorem c14_comb_band_at {r C₁ C₆ : ℝ} (hr : 0 < r) (hC₁ : 1 ≤ C₁) (hC₆ : 0 ≤ C₆)
    (P : UpperParams) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c d : ℝ, Real.exp 1 ≤ c → 48 + 4 / xiStar ≤ c →
      0 < delta P.toCutoffParams c → delta P.toCutoffParams c < 1 →
      xiStar + r ≤ xsplit P.toCutoffParams c →
      ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0) →
      IntegrableOn (fun t => envProfile c (h0Vir P c d) t * Vker c t) (Ioi 0) →
      (∀ x : ℝ, xsplit P.toCutoffParams c ≤ x →
        C₁⁻¹ * (c * (1 + x)) ≤ deriv (Mc P.toCutoffParams c) x ∧
        |deriv (deriv (Mc P.toCutoffParams c)) x| ≤ C₁ * c) →
      (∀ x : ℝ, xsplit P.toCutoffParams c ≤ x → epsTip c x ≤ 1 ∧
        |uProf P c d x * Real.exp (c * Lfun x) /
          (combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
            (1 + coshm1II P c x - Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2))| ≤ C₆ * c⁻¹ * Real.log c) →
      C14Band 0 K P c d := by
  obtain ⟨K, hK, hgen⟩ := c14_comb_band_at_gen virasoroUpperDatum hr hC₁ hC₆ P
  refine ⟨K, hK, fun c d hc hV hδ₀ hδ₁ hs hcont hint hphase hE => ?_⟩
  have hV' : max 1 (24 * virasoroUpperDatum.prob.totalShift) ≤ c := by
    rw [virasoroUpperDatum_prob, Crossing.virasoroProblem_totalShift]
    have h4 : 0 ≤ 4 / xiStar := div_nonneg (by norm_num) xiStar_pos.le
    exact max_le (by linarith only [hV, h4]) (by linarith only [hV, h4])
  rw [← VkerOf_virasoro] at hint
  have h := hgen (h0Vir P c d) c (xsplit P.toCutoffParams c) hc hV' hδ₀ hδ₁ hs hcont hint hphase hE
  simpa only [C14Band, VkerOf_virasoro, FcOf_virasoro] using h

private theorem c14_comb_band_of_clausesOf (D : UpperDatum)
    (h1 : UniformEst fun _ C P c _ =>
      ∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
        C⁻¹ * (c * (1 + x)) ≤ deriv (UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c) x ∧
        |deriv (deriv (UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c)) x| ≤ C * c)
    (h5 : E5Of D)
    (h6 : UniformEstBuf fun _ _ C' P c d =>
      ∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
        |uProfOf D P c d x * Real.exp (c * Lfun x) /
            (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
            (1 + coshm1II P c x - Real.cos (2 * π * UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2))| ≤
          C' * c⁻¹ * Real.log c) :
    UniformEstBuf fun rs _ C P c d => C14BandOf D rs C P c d := by
  obtain ⟨r₁, hr₁, h1⟩ := h1
  obtain ⟨r₅, hr₅, h5⟩ := h5
  obtain ⟨r₆, hr₆, h6⟩ := h6
  refine ⟨min r₁ (min r₅ r₆), lt_min hr₁ (lt_min hr₅ hr₆), fun rs hrs hsr => ?_⟩
  obtain ⟨R₁, hR₁, h1⟩ := h1 rs hrs (hsr.trans (min_le_left _ _))
  have hsr' := hsr.trans (min_le_right _ _)
  obtain ⟨R₅, hR₅, h5⟩ := h5 rs hrs (hsr'.trans (min_le_left _ _))
  obtain ⟨R₆, hR₆, h6⟩ := h6 rs hrs (hsr'.trans (min_le_right _ _))
  let R : ParamRange :=
    ⟨min (kTip / 10) (min R₁.ν0max (min R₅.ν0max R₆.ν0max)),
      fun ν => max (R₁.Kmin ν) (max (R₅.Kmin ν) (R₆.Kmin ν)),
      max R₁.CIlin (max R₅.CIlin R₆.CIlin), max R₁.n0min (max R₅.n0min R₆.n0min)⟩
  have hk := kTip_pos
  have hR : 0 < R.ν0max := lt_min (by positivity) (lt_min hR₁ (lt_min hR₅ hR₆))
  refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
  have hν : P₀.ν0 ≤ kTip / 10 := hP₀.1.trans (min_le_left _ _)
  have hν' := hP₀.1.trans (min_le_right _ _)
  have hν'' := hν'.trans (min_le_right _ _)
  have hP₁ : R₁.ok0 P₀ := ⟨hν'.trans (min_le_left _ _), (le_max_left _ _).trans hP₀.2⟩
  have hP₅ : R₅.ok0 P₀ := ⟨hν''.trans (min_le_left _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans hP₀.2)⟩
  have hP₆ : R₆.ok0 P₀ := ⟨hν''.trans (min_le_right _ _),
    (le_max_right _ _).trans ((le_max_right _ _).trans hP₀.2)⟩
  obtain ⟨C₁, hC₁, h1⟩ := h1 P₀ hP₁
  obtain ⟨C₅, -, h5⟩ := h5 P₀ hP₅
  obtain ⟨C₆, -, h6⟩ := h6 P₀ hP₆
  obtain ⟨r, hr, c₀, -, hgap⟩ := UpperE1.xsplit_geOf D.toOuterTipDatum P₀ hν
  obtain ⟨cε, -, hε⟩ := UpperE6.epsTip_le_one_far hr
  refine ⟨1, le_rfl, fun P hP hPR => ?_⟩
  have hPR₁ : R₁.ok P := ⟨hP ▸ hP₁, (add_le_add le_rfl (le_max_left _ _)).trans hPR.2.1,
    (le_max_left _ _).trans hPR.2.2⟩
  have hPR₅ : R₅.ok P := ⟨hP ▸ hP₅,
    (add_le_add le_rfl ((le_max_left _ _).trans (le_max_right _ _))).trans hPR.2.1,
    (le_max_left _ _).trans ((le_max_right _ _).trans hPR.2.2)⟩
  have hPR₆ : R₆.ok P := ⟨hP ▸ hP₆,
    (add_le_add le_rfl ((le_max_right _ _).trans (le_max_right _ _))).trans hPR.2.1,
    (le_max_right _ _).trans ((le_max_right _ _).trans hPR.2.2)⟩
  obtain ⟨C₆', hC₆', h6⟩ := h6 P hP hPR₆
  obtain ⟨K, hK, hK'⟩ := c14_comb_band_atOf D hr hC₁ hC₆' P
  refine ⟨K, hK, fun Db hD => ?_⟩
  obtain ⟨c₁, h1⟩ := h1 P hP hPR₁ Db hD
  obtain ⟨c₅, h5⟩ := h5 P hP hPR₅ Db hD
  obtain ⟨c₆, h6⟩ := h6 Db hD
  classical
  let limits : Finset ℝ :=
    {c₀, cε, c₁, c₅, c₆, Real.exp 1, max 1 (24 * D.prob.totalShift), (16 * P.Kδ) ^ 2 + 1}
  have hne : limits.Nonempty := ⟨c₀, by simp [limits]⟩
  refine ⟨limits.max' hne, fun c hc d hd => ?_⟩
  have large : ∀ m ∈ limits, m ≤ c := fun m hm => (Finset.le_max' _ _ hm).trans hc
  have hexp : Real.exp 1 ≤ c := large _ (by simp [limits])
  have hV : max 1 (24 * D.prob.totalShift) ≤ c := large _ (by simp [limits])
  have hlarge : (16 * P.Kδ) ^ 2 + 1 ≤ c := large _ (by simp [limits])
  have hc₁' : 1 < c := (Real.one_lt_exp_iff.2 zero_lt_one).trans_le hexp
  have hc₀' := zero_lt_one.trans hc₁'
  have hδ := UpperE1.delta_pos P.toCutoffParams hc₁'
  have hδ' := (UpperE1.delta_lt_quarter P.toCutoffParams hlarge).trans (by norm_num : (1 : ℝ) / 4 < 1)
  have hgap' : xiStar + r ≤ UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c :=
    hP.symm ▸ hgap c (large _ (by simp [limits]))
  obtain ⟨C, -, -, hcont, -, hdec, -⟩ := h5 c (large _ (by simp [limits])) d hd
  have hshift : D.prob.totalShift ≤ c / 12 := by
    have h24 : 24 * D.prob.totalShift ≤ c := (le_max_right _ _).trans hV
    linarith [D.prob.totalShift_nonneg]
  have hint := integrableOn_mul_cardyV hshift hcont
    (kernelIntegrable_of_decay (w := D.prob.w) D.prob.hw hc₀' hcont hdec)
  have hphase := h1 c (large _ (by simp [limits])) d hd
  have hE := h6 c (large _ (by simp [limits])) d hd
  exact hK' c d hexp hV hδ hδ' hgap' hcont hint hphase
    (fun x hx => ⟨hε c (large _ (by simp [limits])) x (hgap'.trans hx), hE x hx⟩)

/-- General-weight macroscopic comb band estimate (`cts:upper-vac`, `ctu:upper-transfer`),
with its buffer-dependent error constant fixed before the bound on the first-site correction. -/
theorem c14_comb_band_ofOf (D : UpperDatum) (h1 : UpperE1.E1Of D) (h5 : E5Of D)
    (h6 : UpperE6.E6Of D) :
    UniformEstBuf fun rs _ C P c d => C14BandOf D rs C P c d := by
  have h1' : UniformEst fun _ C P c _ =>
      ∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
        C⁻¹ * (c * (1 + x)) ≤ deriv (UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c) x ∧
        |deriv (deriv (UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c)) x| ≤ C * c :=
    UniformEst.imp h1 ⟨1, fun _ _ _ _ _ _ h => fun x hx => ⟨(h.2.2.1 x hx).1, (h.2.2.1 x hx).2.2.1⟩⟩
  have h6' : UniformEstBuf fun _ _ C' P c d =>
      ∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
        |uProfOf D P c d x * Real.exp (c * Lfun x) /
            (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
            (1 + coshm1II P c x - Real.cos (2 * π * UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2))| ≤
          C' * c⁻¹ * Real.log c := by
    obtain ⟨r₀, hr₀, h6⟩ := h6
    refine ⟨r₀, hr₀, fun rs hrs hsr => ?_⟩
    obtain ⟨R, hR, h6⟩ := h6 rs hrs hsr
    refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
    obtain ⟨C, hC, h6⟩ := h6 P₀ hP₀
    refine ⟨C, hC, fun P hP hPR => ?_⟩
    obtain ⟨C', hC', h6⟩ := h6 P hP hPR
    refine ⟨C', hC', fun Db hD => ?_⟩
    obtain ⟨c₀, h6⟩ := h6 Db hD
    exact ⟨c₀, fun c hc d hd => (h6 c hc d hd).2⟩
  exact c14_comb_band_of_clausesOf D h1' h5 h6'

/-- The macroscopic comb estimate, with its buffer-dependent error constant fixed
before the bound on the first-site correction. -/
theorem c14_comb_band_of (h1 : E1) (h5 : E5) (h6 : E6) :
    UniformEstBuf fun rs _ C P c d => C14Band rs C P c d := by
  have h1' : UniformEst fun _ C P c _ =>
      ∀ x : ℝ, UpperE1.xsplitOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c ≤ x →
        C⁻¹ * (c * (1 + x)) ≤ deriv (UpperE1.McOf virasoroUpperDatum.toOuterStripDatum P.toCutoffParams c) x ∧
        |deriv (deriv (UpperE1.McOf virasoroUpperDatum.toOuterStripDatum P.toCutoffParams c)) x| ≤ C * c :=
    uniformEst_virasoro_transfer h1 fun _ _ P c _ _ _ hxsp h =>
      fun x hx => by
        have hx' : xsplit P.toCutoffParams c ≤ x := by
          rwa [virasoroUpperDatum_toOuterTipDatum, hxsp] at hx
        exact ⟨(h.2.2.1 x hx').1, (h.2.2.1 x hx').2.2.1⟩
  have hw : virasoroUpperDatum.prob.w = srcVir.w := rfl
  have h5' : E5Of virasoroUpperDatum :=
    uniformEst_virasoro_transfer h5 fun _ _ P c d _ hh0 _ h => by
      obtain ⟨C, hC, hbd, hcu, hch, hdu, hdh, hst⟩ := h
      refine ⟨C, hC, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hu : uProfOf virasoroUpperDatum P c d x = uProf P c d x := by
          unfold uProfOf uProf; rw [hh0]
        have hh : hhatProfOf virasoroUpperDatum P c d x = hhatProf P c d x := by
          unfold hhatProfOf hhatProf; rw [hh0]; rfl
        rw [hu, hh]; exact hbd x hx
      · simpa only [hh0] using hcu
      · simpa only [hh0, hw] using hch
      · simpa only [hh0] using hdu
      · simpa only [hh0, hw] using hdh
      · simpa only [hh0] using hst
  have h6' : UniformEstBuf fun _ _ C' P c d =>
      ∀ x : ℝ, UpperE1.xsplitOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c ≤ x →
        |uProfOf virasoroUpperDatum P c d x * Real.exp (c * Lfun x) /
            (combAmpOf virasoroUpperDatum.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
            (1 + coshm1II P c x - Real.cos (2 * π * UpperE1.McOf virasoroUpperDatum.toOuterStripDatum P.toCutoffParams c x + π / 2))| ≤
          C' * c⁻¹ * Real.log c :=
    uniformEstBuf_virasoro_transfer h6 fun _ _ _ P c d _ hh0 hxsp h =>
      fun x hx => by
        have hx' : xsplit P.toCutoffParams c ≤ x := by
          rwa [virasoroUpperDatum_toOuterTipDatum, hxsp] at hx
        have hu : uProfOf virasoroUpperDatum P c d x = uProf P c d x := by
          unfold uProfOf uProf; rw [hh0]
        rw [hu]
        exact h.2 x hx'
  exact uniformEstBuf_virasoro_transfer (c14_comb_band_of_clausesOf virasoroUpperDatum h1' h5' h6')
    fun _ _ _ _ _ _ _ hh0 hxsp h => by
      simpa only [C14BandOf, C14Band, virasoroUpperDatum_toOuterTipDatum, hxsp, hh0,
        VkerOf_virasoro, FcOf_virasoro] using h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Band.c14_comb_band_atOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_comb_band_atOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Band.c14_comb_band_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_comb_band_at

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Band.c14_comb_band_ofOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_comb_band_ofOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Band.c14_comb_band_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_comb_band_of

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5Band
