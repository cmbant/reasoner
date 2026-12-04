module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Cov
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Fpp
public import FormalResearch.ModularBootstrap.Upper.Ramped.LangerTauBounds

/-!
# FIVE-U package E2, part 5: `c Φ_0 + ΔΦ_δ` as the integral of `2 φ_y dM_c`

For `b` in the band `{|Im b - 1/2| < 1/8}`, `phiY y b = phiZeta y b` (`y > 0`), and
`c Φ_0(b) + ΔΦ_δ(b) = ∫_{ξ_*}^∞ 2 M_c'(y) φ_y(b) dy` (`potential_eq_integral`), since `2 M_c' = c ρ_U + δφ_δ'/π`.
Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE2
open UpperDesign OuterStrip UpperE1

private lemma band_open : IsOpen {b : ℂ | |b.im - 1 / 2| < 1 / 8} :=
  isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const

private lemma band_preconnected : IsPreconnected {b : ℂ | |b.im - 1 / 2| < 1 / 8} := by
  have h : {b : ℂ | |b.im - 1 / 2| < 1 / 8} = {z : ℂ | (3 / 8 : ℝ) < z.im} ∩ {z : ℂ | z.im < 5 / 8} := by
    ext b
    simp only [Set.mem_ofPred_eq, mem_inter_iff, abs_lt]
    constructor <;> intro hb <;> constructor <;> linarith only [hb.1, hb.2]
  rw [h]
  exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected

/-- `phiY y b = phiZeta y b` on the band, for `y > 0`. -/
lemma phiY_eq_phiZeta {y : ℝ} (hy : 0 < y) {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) :
    phiY y b = phiZeta (y : ℂ) b := by
  have hsub : {b : ℂ | |b.im - 1 / 2| < 1 / 8} ⊆ combNOpen := fun b hb =>
    hb.trans (by norm_num : (1 / 8 : ℝ) < 9 / 32)
  have hsub2 : {b : ℂ | |b.im - 1 / 2| < 1 / 8} ⊆ imStrip := fun b hb =>
    band_sub_strip (hb.trans (by norm_num : (1 / 8 : ℝ) < 1 / 4))
  have hy' : (y : ℂ) ∈ combZOpen := by
    constructor
    · change (-1 / 4 : ℝ) < y
      linarith only [hy]
    · simp
  have h₁ : ∀ b ∈ {b : ℂ | |b.im - 1 / 2| < 1 / 8}, HasDerivAt (phiY y) (phiYDeriv y b) b :=
    fun b hb => hasDerivAt_phiY (hsub2 hb)
  have h₂ : ∀ b ∈ {b : ℂ | |b.im - 1 / 2| < 1 / 8}, HasDerivAt (phiZeta (y : ℂ))
      (sinhKernel (b - (y : ℂ)) + sinhKernel (b + (y : ℂ))) b :=
    fun b hb => hasDerivAt_phiZeta_b (hsub hb) hy'
  have hb0 : Complex.I / 2 ∈ {b : ℂ | |b.im - 1 / 2| < 1 / 8} := by
    change |(Complex.I / 2).im - 1 / 2| < 1 / 8
    norm_num
  refine (band_open.eqOn_of_deriv_eq band_preconnected
    (fun b hb => (h₁ b hb).differentiableAt.differentiableWithinAt)
    (fun b hb => (h₂ b hb).differentiableAt.differentiableWithinAt) ?_ hb0 ?_) hb
  · intro b hb
    rw [(h₁ b hb).deriv, (h₂ b hb).deriv]
    unfold phiYDeriv sinhKernel
    ring
  · rw [phiZeta_half_I]
    simp [phiY]

lemma continuous_phiZeta_real {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) :
    ContinuousOn (fun y : ℝ => phiZeta (y : ℂ) b) (Ioi 0) := by
  intro y hy
  have hy' : (y : ℂ) ∈ combZOpen := by
    constructor
    · change (-1 / 4 : ℝ) < y
      have := hy.out; linarith only [this]
    · simp
  have := (hasDerivAt_phiZeta_zeta (b := b) (hb.trans (by norm_num : (1 / 8 : ℝ) < 9 / 32)) hy').continuousAt
  exact (this.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt

lemma integrableOn_rhoU_exp :
    IntegrableOn (fun y : ℝ => rhoU y * Real.exp (-π * y)) (Ioi xiStar) := by
  have hpi := Real.pi_pos
  have hcont : ContinuousOn (fun y : ℝ => rhoU y * Real.exp (-π * y)) (Ioi xiStar) :=
    (continuousOn_rhoU.mono Ioi_subset_Ici_self).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  set T : ℝ := 3 * kTip / 2 + 4 / 3 with hT
  have hT0 : 0 < T := by have := kTip_pos; positivity
  have hdom : IntegrableOn (fun y : ℝ => T * ((1 + y) * Real.exp (-π * y))) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun y : ℝ => y * Real.exp (-π * y)) (Ioi (0 : ℝ)) volume := by
      have hle : ∀ y ∈ Ioi (0 : ℝ), ‖y * Real.exp (-π * y)‖ ≤ (2 / π) * Real.exp (-(π / 2) * y) := by
        intro y hy
        have hy0 : 0 < y := hy
        rw [Real.norm_of_nonneg (mul_nonneg hy0.le (Real.exp_pos _).le)]
        have hexp : (π / 2) * y ≤ Real.exp ((π / 2) * y) := by
          linarith [Real.add_one_lt_exp (show (π / 2) * y ≠ 0 by positivity)]
        calc y * Real.exp (-π * y) = (2 / π) * ((π / 2) * y) * Real.exp (-π * y) := by
              field_simp [hpi.ne']
          _ ≤ (2 / π) * Real.exp ((π / 2) * y) * Real.exp (-π * y) := by
              gcongr
          _ = (2 / π) * Real.exp (-(π / 2) * y) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      exact ((integrableOn_exp_mul_Ioi (by linarith : -(π / 2) < 0) 0).const_mul (2 / π)).mono'
        (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi hle)
    have h2 : IntegrableOn (fun y : ℝ => Real.exp (-π * y)) (Ioi (0 : ℝ)) volume :=
      integrableOn_exp_mul_Ioi (by linarith : -π < 0) 0
    have heq : (fun y : ℝ => T * ((1 + y) * Real.exp (-π * y))) =
        fun y => T * (Real.exp (-π * y)) + T * (y * Real.exp (-π * y)) := by
      ext y; ring
    rw [heq]
    exact (h2.const_mul _).add (h1.const_mul _)
  refine (hdom.mono_set (Ioi_subset_Ioi xiStar_pos.le)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_)
  have hy0 : xiStar < y := hy
  rw [Real.norm_of_nonneg (mul_nonneg (rhoU_nonneg y) (Real.exp_pos _).le)]
  have := rhoU_le_linear (r := y - xiStar) (by linarith)
  rw [show xiStar + (y - xiStar) = y by ring] at this
  have h3 : rhoU y ≤ T * (1 + y) := by
    refine this.trans ?_
    have := xiStar_pos
    exact mul_le_mul_of_nonneg_left (by linarith) hT0.le
  calc rhoU y * Real.exp (-π * y) ≤ T * (1 + y) * Real.exp (-π * y) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = T * ((1 + y) * Real.exp (-π * y)) := by ring

lemma integrableOn_rhoU_phiZeta {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) :
    IntegrableOn (fun y : ℝ => (rhoU y : ℂ) * phiZeta (y : ℂ) b) (Ioi xiStar) := by
  obtain ⟨C, hC, hbd⟩ := norm_phiZeta_le
  have hbN : b ∈ combN := (hb.trans (by norm_num : (1 / 8 : ℝ) < 1 / 4)).le
  have hmeas : AEStronglyMeasurable (fun y : ℝ => (rhoU y : ℂ) * phiZeta (y : ℂ) b)
      (volume.restrict (Ioi xiStar)) := by
    have hcont : ContinuousOn (fun y : ℝ => (rhoU y : ℂ) * phiZeta (y : ℂ) b) (Ioi xiStar) :=
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_rhoU.mono Ioi_subset_Ici_self)).mul
        ((continuous_phiZeta_real hb).mono (Ioi_subset_Ioi xiStar_pos.le))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine ((integrableOn_rhoU_exp.const_mul (C * Real.exp (π * |b.re|)))).mono' hmeas
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_)
  have hy0 : xiStar < y := hy
  have hζ : (y : ℂ) ∈ combZ := ⟨by simpa using (xiStar_pos.trans hy0).le, by simp⟩
  have h1 := (hbd hbN hζ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  have hexp : C * Real.exp (-π * (y - |b.re|)) = C * Real.exp (π * |b.re|) * Real.exp (-π * y) := by
    rw [show -π * (y - |b.re|) = π * |b.re| + -π * y by ring, Real.exp_add]; ring
  simp only [Complex.ofReal_re] at h1
  rw [hexp] at h1
  calc ‖(rhoU y : ℂ) * phiZeta (y : ℂ) b‖ = rhoU y * ‖phiZeta (y : ℂ) b‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rhoU_nonneg y)]
    _ ≤ rhoU y * (C * Real.exp (π * |b.re|) * Real.exp (-π * y)) := by
        gcongr; exact rhoU_nonneg y
    _ = C * Real.exp (π * |b.re|) * (rhoU y * Real.exp (-π * y)) := by ring

lemma integrableOn_dphiOf_phiZeta (D : OuterStripDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {b : ℂ}
    (hb : |b.im - 1 / 2| < 1 / 8) :
    IntegrableOn (fun y : ℝ => ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiZeta (y : ℂ) b) (Ioi xiStar) := by
  obtain ⟨C, hC, hbd⟩ := norm_phiZeta_le
  have hbN : b ∈ combN := (hb.trans (by norm_num : (1 / 8 : ℝ) < 1 / 4)).le
  have hint := (integrableOn_dphiOf_deriv D hδ0 hδ1).ofReal (𝕜 := ℂ)
  have hmeas : AEStronglyMeasurable (fun y : ℝ => phiZeta (y : ℂ) b) (volume.restrict (Ioi xiStar)) :=
    ((continuous_phiZeta_real hb).mono (Ioi_subset_Ioi xiStar_pos.le)).aestronglyMeasurable measurableSet_Ioi
  have := MeasureTheory.Integrable.mul_bdd (c := C) hint hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => by
    have hy0 : xiStar < y := hy
    have hζ : (y : ℂ) ∈ combZ := ⟨by simpa using (xiStar_pos.trans hy0).le, by simp⟩
    have h1 := (hbd hbN hζ).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le)
    simpa using h1)
  exact this

lemma integrableOn_dphi_phiZeta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {b : ℂ}
    (hb : |b.im - 1 / 2| < 1 / 8) :
    IntegrableOn (fun y : ℝ => ((deriv (dphi δ) y : ℝ) : ℂ) * phiZeta (y : ℂ) b) (Ioi xiStar) :=
  integrableOn_dphiOf_phiZeta virasoroOuterStripDatum hδ0 hδ1 hb

lemma two_deriv_McOf (D : OuterStripDatum) (P : CutoffParams) (c : ℝ) {y : ℝ} (hy : xiStar < y) :
    2 * deriv (McOf D P c) y = c * rhoU y + deriv (D.dphi (delta P c)) y / π := by
  rw [deriv_McOf D P c hy]
  have := Real.pi_pos
  field_simp

lemma two_deriv_Mc (P : CutoffParams) (c : ℝ) {y : ℝ} (hy : xiStar < y) :
    2 * deriv (Mc P c) y = c * rhoU y + deriv (dphi (delta P c)) y / π :=
  two_deriv_McOf virasoroOuterStripDatum P c hy

/-- `c Φ_0 + ΔΦ_δ^{(D)} = ∫_{ξ_*}^∞ 2 (M_c^{(D)})'(y) φ_y(b) dy` over `D : OuterStripDatum`. -/
theorem potential_eq_integralOf (D : OuterStripDatum) (P : CutoffParams) (c : ℝ)
    (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1 / 4)
    {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) :
    ∫ y in Ioi xiStar, ((2 * deriv (McOf D P c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b =
      (c : ℂ) * Phi0 b + D.DeltaPhi (delta P c) b := by
  have h1 := integrableOn_rhoU_phiZeta hb
  have h2 := integrableOn_dphiOf_phiZeta D hδ0 hδ1 hb
  have hpt : ∀ y ∈ Ioi xiStar, ((2 * deriv (McOf D P c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b =
      (c : ℂ) * ((rhoU y : ℂ) * phiZeta (y : ℂ) b) +
        (1 / (π : ℂ)) * (((deriv (D.dphi (delta P c)) y : ℝ) : ℂ) * phiZeta (y : ℂ) b) := by
    intro y hy
    have hy' : xiStar < y := hy
    rw [two_deriv_McOf D P c hy']
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add (h1.const_mul _) (h2.const_mul _),
    integral_const_mul, integral_const_mul]
  unfold Phi0 OuterStripDatum.DeltaPhi
  congr 2
  · exact setIntegral_congr_fun measurableSet_Ioi (fun y hy => by
      rw [phiY_eq_phiZeta (xiStar_pos.trans hy) hb]) |>.symm
  · exact setIntegral_congr_fun measurableSet_Ioi (fun y hy => by
      rw [phiY_eq_phiZeta (xiStar_pos.trans hy) hb]) |>.symm

/-- `c Φ_0 + ΔΦ_δ = ∫_{ξ_*}^∞ 2 M_c'(y) φ_y(b) dy`. -/
theorem potential_eq_integral (P : CutoffParams) (c : ℝ) (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1 / 4)
    {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) :
    ∫ y in Ioi xiStar, ((2 * deriv (Mc P c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b =
      (c : ℂ) * Phi0 b + DeltaPhi (delta P c) b :=
  potential_eq_integralOf virasoroOuterStripDatum P c hδ0 hδ1 hb

/-- `2 (M_c^{(D)})' φ_y` is integrable on `(ξ_*, ∞)` over `D : OuterStripDatum`. -/
lemma integrableOn_two_deriv_McOf_phi (D : OuterStripDatum) (P : CutoffParams) (c : ℝ)
    (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1 / 4)
    {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) :
    IntegrableOn (fun y : ℝ => ((2 * deriv (McOf D P c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b) (Ioi xiStar) := by
  have h1 := integrableOn_rhoU_phiZeta hb
  have h2 := integrableOn_dphiOf_phiZeta D hδ0 hδ1 hb
  have h3 : IntegrableOn (fun y : ℝ => (c : ℂ) * ((rhoU y : ℂ) * phiZeta (y : ℂ) b) +
      (1 / (π : ℂ)) * (((deriv (D.dphi (delta P c)) y : ℝ) : ℂ) * phiZeta (y : ℂ) b)) (Ioi xiStar) :=
    (h1.const_mul (c : ℂ)).add (h2.const_mul (1 / (π : ℂ)))
  refine h3.congr_fun (fun y (hy : y ∈ Ioi xiStar) => ?_) measurableSet_Ioi
  have hy' : xiStar < y := hy
  rw [two_deriv_McOf D P c hy']
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp

/-- `2 M_c' φ_y` is integrable on `(ξ_*, ∞)`. -/
lemma integrableOn_two_deriv_Mc_phi (P : CutoffParams) (c : ℝ) (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1 / 4)
    {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) :
    IntegrableOn (fun y : ℝ => ((2 * deriv (Mc P c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b) (Ioi xiStar) :=
  integrableOn_two_deriv_McOf_phi virasoroOuterStripDatum P c hδ0 hδ1 hb

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
