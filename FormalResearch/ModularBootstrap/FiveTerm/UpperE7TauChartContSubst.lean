module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartContReal
public import FormalResearch.Special.AiryGclIntegral

/-!
# FIVE-U E7 counting measures in the Langer coordinates

Change of variables for the two finite logarithmic potentials in
`ctu:tip-kernel` (1). The exact count is parameterized by the unshifted
Langer variable and the model count by the shifted variable.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Ramped

/-- The exact count of `ctu:tip-kernel` (1) as a function of the unshifted
Langer variable. The density is supported to the right of zero. -/
noncomputable def tauChartExactCount (P : CutoffParams) (c w : ℝ) : ℝ :=
  c * kTip * (max w 0) ^ (3 / 2 : ℝ) +
    3 / 2 * kTip * √(max w 0) * psiDelta (delta P c) w

/-- The model count of `ctu:tip-kernel` (1) in the unscaled shifted variable. -/
noncomputable def tauChartModelCount (c s : ℝ) : ℝ :=
  c * kTip * (max s 0) ^ (3 / 2 : ℝ)

/-- The physical count equals the exact Langer count on the positive branch. -/
theorem Mc_eq_tauChartExactCount (P : CutoffParams) (c : ℝ) {y : ℝ} (hy : xiStar < y) :
    Mc P c y = tauChartExactCount P c (langerTau y) := by
  rw [Mc_eq_langer_count P c hy, tauChartExactCount, max_eq_left (langerTau_pos_of_gt hy).le]

/-- At the two finite cuts in `ctu:tip-kernel` (1), the exact and model counts agree. -/
theorem tauChartExactCount_cut_eq_model (P : CutoffParams) {c : ℝ} (hc : 0 < c)
    (hY : xiStar < pieceYc P c) :
    tauChartExactCount P c (langerTau (pieceYc P c)) =
      tauChartModelCount c (lam c * (tauChartCut P c) ^ (2 / 3 : ℝ)) := by
  have hA : 0 ≤ lam c * (tauChartCut P c) ^ (2 / 3 : ℝ) := by
    unfold tauChartCut
    have := lam_pos7 hc
    positivity
  rw [← Mc_eq_tauChartExactCount P c hY, tauChartModelCount, max_eq_left hA, tauChartCut_model_count P hc]

private theorem hasDerivAt_tauChartExactCount (P : CutoffParams) (c : ℝ) {w : ℝ}
    (hw : 0 < w) : HasDerivAt (tauChartExactCount P c)
      (deriv (tauChartExactCount P c) w) w := by
  have hD := (hasDerivAt_Mc P c (UpperE0.langerTauInv_gt hw)).comp w (hasDerivAt_langerTauInv hw)
  have hev : (fun s => Mc P c (langerTauInv s)) =ᶠ[nhds w] tauChartExactCount P c := by
    filter_upwards [Ioi_mem_nhds hw] with s hs
    rw [Mc_eq_tauChartExactCount P c (UpperE0.langerTauInv_gt hs), langerTau_langerTauInv hs.le]
  exact (hD.congr_of_eventuallyEq hev.symm).differentiableAt.hasDerivAt

private theorem deriv_Mc_eq_deriv_tauChartExactCount (P : CutoffParams) (c : ℝ)
    {y : ℝ} (hy : xiStar < y) :
    deriv (Mc P c) y =
      deriv (tauChartExactCount P c) (langerTau y) * deriv langerTau y := by
  have hD := (hasDerivAt_tauChartExactCount P c (langerTau_pos_of_gt hy)).comp y
    (hasDerivAt_langerTau_pos (xiStar_pos.trans hy))
  refine (hD.congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hy] with z hz
  exact Mc_eq_tauChartExactCount P c hz

/-- The exact logarithmic potential in `ctu:tip-kernel` (1), after the substitution
`w = τ(y)`. The shifted point in the log is written directly using `Ψ_δ`. -/
theorem integral_Mc_shifted_log_eq (P : CutoffParams) (c t : ℝ) {Y : ℝ}
    (hY : xiStar ≤ Y) :
    (∫ y in Ioc xiStar Y, 2 * deriv (Mc P c) y * Real.log |tauHat P c y - t|) =
      ∫ w in Ioc 0 (langerTau Y), 2 * deriv (tauChartExactCount P c) w *
        Real.log |w + c⁻¹ * psiDelta (delta P c) w - t| := by
  let G : ℝ → ℝ := fun w => 2 * deriv (tauChartExactCount P c) w *
    Real.log |w + c⁻¹ * psiDelta (delta P c) w - t|
  have hτpos : ∀ y ∈ Icc xiStar Y, 0 < y := fun _ hy => xiStar_pos.trans_le hy.1
  have hm := langerTau_strictMonoOn.mono (show Icc xiStar Y ⊆ Ioi 0 from hτpos)
  have hcont : ContinuousOn langerTau (Icc xiStar Y) :=
    fun _ hy => (hasDerivAt_langerTau_pos (hτpos _ hy)).continuousAt.continuousWithinAt
  have himg := hcont.image_Ioc_of_strictMonoOn hY hm
  rw [langerTau_xiStar] at himg
  have hD : ∀ y ∈ Ioc xiStar Y, HasDerivWithinAt langerTau (deriv langerTau y) (Ioc xiStar Y) y :=
    fun _ hy => (hasDerivAt_langerTau_pos (xiStar_pos.trans hy.1)).hasDerivWithinAt
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hD
    (hm.injOn.mono Ioc_subset_Icc_self) G
  rw [himg] at H
  change _ = ∫ w in Ioc 0 (langerTau Y), G w
  rw [H]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
  rw [abs_of_pos (deriv_langerTau_pos (xiStar_pos.trans hy.1)), smul_eq_mul,
    deriv_Mc_eq_deriv_tauChartExactCount P c hy.1, tauHat]
  dsimp only [G]
  ring

/-- The exact count of `ctu:tip-kernel` (1) has zero density on the negative
Langer branch. -/
theorem deriv_tauChartExactCount_of_neg (P : CutoffParams) (c : ℝ) {w : ℝ}
    (hw : w < 0) : deriv (tauChartExactCount P c) w = 0 := by
  have heq : tauChartExactCount P c =ᶠ[nhds w] (fun _ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hw] with s hs
    rw [tauChartExactCount, max_eq_right hs.le]
    simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  rw [heq.deriv_eq, deriv_const]

/-- The derivative of the model count of `ctu:tip-kernel` (1), including
the joining point between the Airy band and lobe. -/
theorem hasDerivAt_tauChartModelCount (c s : ℝ) :
    HasDerivAt (tauChartModelCount c) (3 / 2 * c * kTip * √(max s 0)) s := by
  have h0 : tauChartModelCount c 0 = 0 := by
    simp [tauChartModelCount, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [max_eq_right hs.le, Real.sqrt_zero, mul_zero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with z hz
    rw [tauChartModelCount, max_eq_right hz.le]
    simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [max_self, Real.sqrt_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hC : Continuous (fun z : ℝ => c * kTip * √(max z 0)) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.max continuous_const))
    have hlim := (hC.continuousAt (x := 0)).continuousWithinAt
        (s := ({0} : Set ℝ)ᶜ)
    have hVal : c * kTip * √(max (0 : ℝ) 0) = 0 := by simp
    rw [ContinuousWithinAt, hVal] at hlim
    refine hlim.congr' (Eventually.of_forall fun z => ?_)
    rw [slope_def_field, h0, sub_zero, sub_zero, tauChartModelCount]
    rcases le_or_gt z 0 with hz | hz
    · rw [max_eq_right hz]
      simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    · rw [max_eq_left hz.le, rpow_three_halves' hz.le]
      field_simp
  · have ho : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    rw [max_eq_left hs.le, Real.sqrt_eq_rpow, ← ho]
    have hD := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hs.ne')).const_mul (c * kTip)
    refine (hD.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with z hz
    rw [tauChartModelCount, max_eq_left hz.le]

private theorem integral_from_nonpos_of_zero {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {g : ℝ → ℝ} (hg : ∀ s < 0, g s = 0) :
    (∫ s in a..b, g s) = ∫ s in 0..b, g s := by
  rw [intervalIntegral.integral_of_le (ha.trans hb), intervalIntegral.integral_of_le hb]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (f := g) (μ := volume)
    measurableSet_Ioc.nullMeasurableSet (Ioc_subset_Ioc_left ha) ?_
  filter_upwards [volume.ae_ne 0] with s hs₀ hs
  by_contra hne
  have hlt : 0 < s := lt_of_le_of_ne (le_of_not_gt fun h => hne (hg s h)) hs₀.symm
  exact hs.2 ⟨hlt, hs.1.2⟩

/-- In the exact potential of `ctu:tip-kernel` (1) the lower limit can move
to any nonpositive point. -/
theorem integral_tauChartExactCount_from_nonpos (P : CutoffParams) (c : ℝ) (g : ℝ → ℝ)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∫ s in a..b, 2 * deriv (tauChartExactCount P c) s * g s) =
      ∫ s in 0..b, 2 * deriv (tauChartExactCount P c) s * g s := by
  apply integral_from_nonpos_of_zero ha hb
  intro s hs
  rw [deriv_tauChartExactCount_of_neg P c hs, mul_zero, zero_mul]

/-- In the model potential of `ctu:tip-kernel` (1) the lower limit can move
to any nonpositive point. -/
theorem integral_tauChartModelCount_from_nonpos (c : ℝ) (g : ℝ → ℝ)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∫ s in a..b, 2 * deriv (tauChartModelCount c) s * g s) =
      ∫ s in 0..b, 2 * deriv (tauChartModelCount c) s * g s := by
  apply integral_from_nonpos_of_zero ha hb
  intro s hs
  rw [(hasDerivAt_tauChartModelCount c s).deriv, max_eq_right hs.le, Real.sqrt_zero,
    mul_zero, mul_zero, zero_mul]

/-- The Airy logarithmic potential in `ctu:tip-kernel` (1) after removing the
constant log factor and transporting counting measure to the shifted chart.
The evaluation point is strictly below the finite model cut. -/
theorem airyGcl_sub_log_eq_model_potential {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 0 ≤ a)
    {t : ℝ} (ht : t < lam c * a ^ (2 / 3 : ℝ)) :
    airyGcl a (-(kappaComb * (t / lam c))) - 2 * a * Real.log (kappaComb / lam c) =
      ∫ s in 0..(lam c * a ^ (2 / 3 : ℝ)),
        2 * deriv (tauChartModelCount c) s * Real.log |s - t| := by
  let A := lam c * a ^ (2 / 3 : ℝ)
  let g : ℝ → ℝ := fun ν => 2 * Real.log |lam c * ν ^ (2 / 3 : ℝ) - t|
  have hl := lam_pos7 hc
  have hk := kappaComb_pos
  have hq := mul_pos hc kTip_pos
  have hcut : 0 < -(kappaComb * (t / lam c)) + airyCell a := by
    change 0 < -(kappaComb * (t / lam c)) + kappaComb * a ^ (2 / 3 : ℝ)
    have ht' := (div_lt_iff₀ hl).2 (show t < a ^ (2 / 3 : ℝ) * lam c by simpa [mul_comm] using ht)
    exact (sub_pos.mpr (mul_lt_mul_of_pos_left ht' hk)).trans_eq (by ring)
  have hG := airyGcl_eq_integral ha hcut.ne'
  have hI := intervalIntegrable_airy_log ha (-(kappaComb * (t / lam c)))
  have hA : 0 ≤ A := mul_nonneg hl.le (Real.rpow_nonneg ha _)
  have hscale (s : ℝ) (hs : 0 ≤ s) :
      lam c * (c * kTip * s ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = s := by
    rw [Real.mul_rpow hq.le (Real.rpow_nonneg hs _), ← Real.rpow_mul hs]
    have he : (3 / 2 : ℝ) * (2 / 3) = 1 := by norm_num
    have hInv : lam c * (c * kTip) ^ (2 / 3 : ℝ) = 1 := by
      unfold lam lambdaComb
      rw [mul_comm c kTip, ← Real.rpow_add (mul_pos kTip_pos hc)]
      norm_num
    rw [he, Real.rpow_one, ← mul_assoc, hInv, one_mul]
  have hEnd : tauChartModelCount c A = a := by
    rw [tauChartModelCount, max_eq_left hA]
    change c * kTip * (lam c * a ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = a
    rw [Real.mul_rpow hl.le (Real.rpow_nonneg ha _), ← Real.rpow_mul ha,
      ← lam_rpow_inv_three_halves hc, ← mul_assoc, ← Real.rpow_add hl]
    norm_num
  have hStart : tauChartModelCount c 0 = 0 := by
    simp [tauChartModelCount, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hcont : ContinuousOn (tauChartModelCount c) (uIcc 0 A) :=
    (continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      (fun _ => Or.inr (by norm_num)))).continuousOn
  have hD : ∀ s ∈ Ioo (min (0 : ℝ) A) (max 0 A),
      HasDerivAt (tauChartModelCount c) (deriv (tauChartModelCount c) s) s :=
    fun s _ => (hasDerivAt_tauChartModelCount c s).differentiableAt.hasDerivAt
  have hb : ∀ s ∈ Ioo (min (0 : ℝ) A) (max 0 A), 0 ≤ deriv (tauChartModelCount c) s := by
    intro s _
    rw [(hasDerivAt_tauChartModelCount c s).deriv]
    have := kTip_pos
    positivity
  have ht := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hcont hD hb
  rw [hStart, hEnd] at ht
  have hmodel : (∫ s in 0..A, 2 * deriv (tauChartModelCount c) s * Real.log |s - t|) =
      ∫ ν in 0..a, g ν := by
    rw [← ht]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hA] at hs
    have hcomp : lam c * tauChartModelCount c s ^ (2 / 3 : ℝ) = s := by
      rw [tauChartModelCount, max_eq_left hs.1]
      exact hscale s hs.1
    rw [Function.comp_apply]
    dsimp only [g]
    rw [hcomp]
    ring
  rw [hmodel, hG]
  have heq : (∫ ν in 0..a, g ν) =
      ∫ ν in 0..a, 2 * Real.log (-(kappaComb * (t / lam c)) + airyCell ν) -
        2 * Real.log (kappaComb / lam c) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hMiss := volume.ae_ne (c * kTip * t ^ (3 / 2 : ℝ))
    filter_upwards [hMiss] with ν hνI hν
    rw [uIoc_of_le ha] at hν
    have hνpos : 0 ≤ ν := hν.1.le
    have hn : lam c * ν ^ (2 / 3 : ℝ) - t ≠ 0 := by
      intro hz
      have he := sub_eq_zero.mp hz
      have hh : 0 ≤ t := he ▸ mul_nonneg hl.le (Real.rpow_nonneg hνpos _)
      apply hνI
      rw [← he, Real.mul_rpow hl.le (Real.rpow_nonneg hνpos _), ← Real.rpow_mul hνpos,
        ← lam_rpow_inv_three_halves hc, ← mul_assoc, ← Real.rpow_add hl]
      norm_num
    have hfactor : -(kappaComb * (t / lam c)) + airyCell ν =
        (kappaComb / lam c) * (lam c * ν ^ (2 / 3 : ℝ) - t) := by
      change -(kappaComb * (t / lam c)) + kappaComb * ν ^ (2 / 3 : ℝ) = _
      field_simp
      ring
    rw [hfactor, Real.log_mul (div_pos hk hl).ne' hn]
    simp only [g, Real.log_abs]
    ring
  rw [heq, intervalIntegral.integral_sub hI intervalIntegrable_const, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- The finite-cut real-side comparison in `ctu:tip-kernel` (1), expressed
in Langer variables. The exact and model potentials have the same total
counts at their upper limits, and the two smooth endpoint terms retain
their original normalization. -/
theorem tauChartCont_eq_langer_potentials (P : UpperParams) {c : ℝ}
    (hc : 0 < c) (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 4)
    (d : ℝ) {x : ℝ} (hx : 0 < x) (hY : xiStar ≤ pieceYc P.toCutoffParams c)
    (hcont : ContinuousOn (chartKer P.toCutoffParams c x) (Icc xiStar (pieceYc P.toCutoffParams c)))
    (hhat : ∀ y ∈ Ioc xiStar (pieceYc P.toCutoffParams c), y ≠ x →
      tauHat P.toCutoffParams c x ≠ tauHat P.toCutoffParams c y)
    (hcut : tauHat P.toCutoffParams c x < lam c * (tauChartCut P.toCutoffParams c) ^ (2 / 3 : ℝ)) :
    let Q := P.toCutoffParams
    let t := tauHat Q c x
    tauChartCont P c d x =
      (∫ s in 0..(lam c * (tauChartCut Q c) ^ (2 / 3 : ℝ)),
        2 * deriv (tauChartModelCount c) s * Real.log |s - t|) -
      (∫ w in 0..(langerTau (pieceYc Q c)), 2 * deriv (tauChartExactCount Q c) w *
        Real.log |w + c⁻¹ * psiDelta (delta Q c) w - t|) +
      lobeTerm Q c x + 2 * π * c * kTip * (max (-t) 0) ^ (3 / 2 : ℝ) -
      3 / 2 * chartKer Q c x xiStar -
      |airyZero 1| * lam c / kappaComb * deriv (chartKer Q c x) xiStar := by
  let Q := P.toCutoffParams
  let t := tauHat Q c x
  have hC : 0 ≤ tauChartCut Q c := by unfold tauChartCut; positivity
  have hτY : 0 ≤ langerTau (pieceYc Q c) :=
    langerTau_xiStar ▸ langerTau_strictMonoOn.monotoneOn xiStar_pos (xiStar_pos.trans_le hY) hY
  have hEq : (∫ y in Ioc xiStar (pieceYc Q c),
        2 * deriv (Mc Q c) y * Real.log |tauHat Q c x - tauHat Q c y|) =
      ∫ w in 0..(langerTau (pieceYc Q c)), 2 * deriv (tauChartExactCount Q c) w *
        Real.log |w + c⁻¹ * psiDelta (delta Q c) w - t| := by
    rw [intervalIntegral.integral_of_le hτY, ← integral_Mc_shifted_log_eq Q c t hY]
    simp only [t, Q, abs_sub_comm (tauHat P.toCutoffParams c x)]
  dsimp only
  rw [tauChartCont_eq_shifted_potential P hc hδ0 hδ1 d hx hY hcont hhat, sigmaHat,
    airyGcl_sub_log_eq_model_potential hc hC hcut, hEq]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.Mc_eq_tauChartExactCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mc_eq_tauChartExactCount

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartExactCount_cut_eq_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartExactCount_cut_eq_model

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integral_Mc_shifted_log_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_Mc_shifted_log_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airyGcl_sub_log_eq_model_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyGcl_sub_log_eq_model_potential

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.deriv_tauChartExactCount_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deriv_tauChartExactCount_of_neg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.hasDerivAt_tauChartModelCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_tauChartModelCount

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integral_tauChartExactCount_from_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_tauChartExactCount_from_nonpos

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integral_tauChartModelCount_from_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_tauChartModelCount_from_nonpos

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartCont_eq_langer_potentials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartCont_eq_langer_potentials

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The exact count of `ctu:tip-kernel` (1) as a function of the unshifted
Langer variable. The density is supported to the right of zero. -/
noncomputable def tauChartExactCountOf (D : OuterTipDatum) (P : CutoffParams) (c w : ℝ) : ℝ :=
  c * kTip * (max w 0) ^ (3 / 2 : ℝ) +
    3 / 2 * kTip * √(max w 0) * UpperE0.psiDeltaOf D (delta P c) w


/-- The physical count equals the exact Langer count on the positive branch. -/
theorem Mc_eq_tauChartExactCountOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {y : ℝ} (hy : xiStar < y) :
    McOf D.toOuterStripDatum P c y = tauChartExactCountOf D P c (langerTau y) := by
  rw [Mc_eq_langer_countOf D P c hy, tauChartExactCountOf, max_eq_left (langerTau_pos_of_gt hy).le]


/-- At the two finite cuts in `ctu:tip-kernel` (1), the exact and model counts agree. -/
theorem tauChartExactCount_cut_eq_modelOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c)
    (hY : xiStar < pieceYcOf D P c) :
    tauChartExactCountOf D P c (langerTau (pieceYcOf D P c)) =
      tauChartModelCount c (lam c * (tauChartCut P c) ^ (2 / 3 : ℝ)) := by
  have hA : 0 ≤ lam c * (tauChartCut P c) ^ (2 / 3 : ℝ) := by
    unfold tauChartCut
    have := lam_pos7 hc
    positivity
  rw [← Mc_eq_tauChartExactCountOf D P c hY, tauChartModelCount, max_eq_left hA, tauChartCut_model_countOf D P hc]


private theorem hasDerivAt_tauChartExactCountOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {w : ℝ}
    (hw : 0 < w) : HasDerivAt (tauChartExactCountOf D P c)
      (deriv (tauChartExactCountOf D P c) w) w := by
  have hD := (hasDerivAt_McOf D.toOuterStripDatum P c (UpperE0.langerTauInv_gt hw)).comp w (hasDerivAt_langerTauInv hw)
  have hev : (fun s => McOf D.toOuterStripDatum P c (langerTauInv s)) =ᶠ[nhds w] tauChartExactCountOf D P c := by
    filter_upwards [Ioi_mem_nhds hw] with s hs
    rw [Mc_eq_tauChartExactCountOf D P c (UpperE0.langerTauInv_gt hs), langerTau_langerTauInv hs.le]
  exact (hD.congr_of_eventuallyEq hev.symm).differentiableAt.hasDerivAt


private theorem deriv_Mc_eq_deriv_tauChartExactCountOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ)
    {y : ℝ} (hy : xiStar < y) :
    deriv (McOf D.toOuterStripDatum P c) y =
      deriv (tauChartExactCountOf D P c) (langerTau y) * deriv langerTau y := by
  have hD := (hasDerivAt_tauChartExactCountOf D P c (langerTau_pos_of_gt hy)).comp y
    (hasDerivAt_langerTau_pos (xiStar_pos.trans hy))
  refine (hD.congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hy] with z hz
  exact Mc_eq_tauChartExactCountOf D P c hz


/-- The exact logarithmic potential in `ctu:tip-kernel` (1), after the substitution
`w = τ(y)`. The shifted point in the log is written directly using `Ψ_δ`. -/
theorem integral_Mc_shifted_log_eqOf (D : OuterTipDatum) (P : CutoffParams) (c t : ℝ) {Y : ℝ}
    (hY : xiStar ≤ Y) :
    (∫ y in Ioc xiStar Y, 2 * deriv (McOf D.toOuterStripDatum P c) y * Real.log |tauHatOf D P c y - t|) =
      ∫ w in Ioc 0 (langerTau Y), 2 * deriv (tauChartExactCountOf D P c) w *
        Real.log |w + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) w - t| := by
  let G : ℝ → ℝ := fun w => 2 * deriv (tauChartExactCountOf D P c) w *
    Real.log |w + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) w - t|
  have hτpos : ∀ y ∈ Icc xiStar Y, 0 < y := fun _ hy => xiStar_pos.trans_le hy.1
  have hm := langerTau_strictMonoOn.mono (show Icc xiStar Y ⊆ Ioi 0 from hτpos)
  have hcont : ContinuousOn langerTau (Icc xiStar Y) :=
    fun _ hy => (hasDerivAt_langerTau_pos (hτpos _ hy)).continuousAt.continuousWithinAt
  have himg := hcont.image_Ioc_of_strictMonoOn hY hm
  rw [langerTau_xiStar] at himg
  have hD : ∀ y ∈ Ioc xiStar Y, HasDerivWithinAt langerTau (deriv langerTau y) (Ioc xiStar Y) y :=
    fun _ hy => (hasDerivAt_langerTau_pos (xiStar_pos.trans hy.1)).hasDerivWithinAt
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hD
    (hm.injOn.mono Ioc_subset_Icc_self) G
  rw [himg] at H
  change _ = ∫ w in Ioc 0 (langerTau Y), G w
  rw [H]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
  rw [abs_of_pos (deriv_langerTau_pos (xiStar_pos.trans hy.1)), smul_eq_mul,
    deriv_Mc_eq_deriv_tauChartExactCountOf D P c hy.1, tauHatOf]
  dsimp only [G]
  ring


/-- The exact count of `ctu:tip-kernel` (1) has zero density on the negative
Langer branch. -/
theorem deriv_tauChartExactCount_of_negOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {w : ℝ}
    (hw : w < 0) : deriv (tauChartExactCountOf D P c) w = 0 := by
  have heq : tauChartExactCountOf D P c =ᶠ[nhds w] (fun _ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hw] with s hs
    rw [tauChartExactCountOf, max_eq_right hs.le]
    simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  rw [heq.deriv_eq, deriv_const]


/-- In the exact potential of `ctu:tip-kernel` (1) the lower limit can move
to any nonpositive point. -/
theorem integral_tauChartExactCount_from_nonposOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) (g : ℝ → ℝ)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∫ s in a..b, 2 * deriv (tauChartExactCountOf D P c) s * g s) =
      ∫ s in 0..b, 2 * deriv (tauChartExactCountOf D P c) s * g s := by
  apply integral_from_nonpos_of_zero ha hb
  intro s hs
  rw [deriv_tauChartExactCount_of_negOf D P c hs, mul_zero, zero_mul]


/-- The finite-cut real-side comparison in `ctu:tip-kernel` (1), expressed
in Langer variables. The exact and model potentials have the same total
counts at their upper limits, and the two smooth endpoint terms retain
their original normalization. -/
theorem tauChartCont_eq_langer_potentialsOf (D : OuterTipDatum) (P : UpperParams) {c : ℝ}
    (hc : 0 < c) (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 4)
    (d : ℝ) {x : ℝ} (hx : 0 < x) (hY : xiStar ≤ pieceYcOf D P.toCutoffParams c)
    (hcont : ContinuousOn (chartKerOf D P.toCutoffParams c x) (Icc xiStar (pieceYcOf D P.toCutoffParams c)))
    (hhat : ∀ y ∈ Ioc xiStar (pieceYcOf D P.toCutoffParams c), y ≠ x →
      tauHatOf D P.toCutoffParams c x ≠ tauHatOf D P.toCutoffParams c y)
    (hcut : tauHatOf D P.toCutoffParams c x < lam c * (tauChartCut P.toCutoffParams c) ^ (2 / 3 : ℝ)) :
    let Q := P.toCutoffParams
    let t := tauHatOf D Q c x
    tauChartContOf D P c d x =
      (∫ s in 0..(lam c * (tauChartCut Q c) ^ (2 / 3 : ℝ)),
        2 * deriv (tauChartModelCount c) s * Real.log |s - t|) -
      (∫ w in 0..(langerTau (pieceYcOf D Q c)), 2 * deriv (tauChartExactCountOf D Q c) w *
        Real.log |w + c⁻¹ * UpperE0.psiDeltaOf D (delta Q c) w - t|) +
      lobeTermOf D Q c x + 2 * π * c * kTip * (max (-t) 0) ^ (3 / 2 : ℝ) -
      3 / 2 * chartKerOf D Q c x xiStar -
      |airyZero 1| * lam c / kappaComb * deriv (chartKerOf D Q c x) xiStar := by
  let Q := P.toCutoffParams
  let t := tauHatOf D Q c x
  have hC : 0 ≤ tauChartCut Q c := by unfold tauChartCut; positivity
  have hτY : 0 ≤ langerTau (pieceYcOf D Q c) :=
    langerTau_xiStar ▸ langerTau_strictMonoOn.monotoneOn xiStar_pos (xiStar_pos.trans_le hY) hY
  have hEq : (∫ y in Ioc xiStar (pieceYcOf D Q c),
        2 * deriv (McOf D.toOuterStripDatum Q c) y * Real.log |tauHatOf D Q c x - tauHatOf D Q c y|) =
      ∫ w in 0..(langerTau (pieceYcOf D Q c)), 2 * deriv (tauChartExactCountOf D Q c) w *
        Real.log |w + c⁻¹ * UpperE0.psiDeltaOf D (delta Q c) w - t| := by
    rw [intervalIntegral.integral_of_le hτY, ← integral_Mc_shifted_log_eqOf D Q c t hY]
    simp only [t, Q, abs_sub_comm (tauHatOf D P.toCutoffParams c x)]
  dsimp only
  rw [tauChartCont_eq_shifted_potentialOf D P hc hδ0 hδ1 d hx hY hcont hhat, sigmaHatOf,
    airyGcl_sub_log_eq_model_potential hc hC hcut, hEq]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.Mc_eq_tauChartExactCountOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mc_eq_tauChartExactCountOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartExactCount_cut_eq_modelOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartExactCount_cut_eq_modelOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integral_Mc_shifted_log_eqOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_Mc_shifted_log_eqOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.deriv_tauChartExactCount_of_negOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deriv_tauChartExactCount_of_negOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integral_tauChartExactCount_from_nonposOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_tauChartExactCount_from_nonposOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartCont_eq_langer_potentialsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartCont_eq_langer_potentialsOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
