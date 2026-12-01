module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Kernel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Phi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Fexact

/-!
# The exact even envelope in the FIVE-U tip chart

The square-root chart makes the signed slit coordinate holomorphic.
An identity on positive real square-root parameters determines the outer
factor on the lobe, where the odd logarithm in the definition of
`Fexact` cancels the corresponding odd factors.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE10

open UpperE0 UpperDesign OuterStrip FormalResearch.ModularBootstrap.Upper.Ramped

/-- The elementary geometric amplitude in the physical frequency. -/
noncomputable def tipThermal (x : ℂ) : ℂ :=
  (x / (xiStar : ℂ)) ^ (1 / 2 : ℂ) *
    ((1 - Complex.exp (-(4 * π * x))) / (1 - Complex.exp (-(4 * π * (xiStar : ℂ))))) ^ 2

/-- The corresponding real geometric amplitude. -/
noncomputable def tipThermalReal (x : ℝ) : ℝ :=
  √(x / xiStar) *
    ((1 - Real.exp (-(4 * π * x))) / (1 - Real.exp (-(4 * π * xiStar)))) ^ 2

private lemma tipThermalTrace {x : ℝ} (hx : 0 < x) :
    tipThermal (x : ℂ) = (tipThermalReal x : ℂ) := by
  have hξ := xiStar_pos
  unfold tipThermal tipThermalReal
  rw [Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity),
    Complex.ofReal_div, Complex.ofReal_pow]
  push_cast
  ring_nf

private lemma tipThermalAnalytic : AnalyticAt ℂ tipThermal (xiStar : ℂ) := by
  have hx := xiStar_pos
  have hξ : (xiStar : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hb : 0 < 1 - Real.exp (-(4 * π * xiStar)) := by
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
  have hb' : (1 : ℂ) - Complex.exp (-(4 * π * (xiStar : ℂ))) ≠ 0 := by
    exact_mod_cast hb.ne'
  have hu : AnalyticAt ℂ (fun x : ℂ => x / (xiStar : ℂ)) (xiStar : ℂ) :=
    analyticAt_id.div_const
  have hs : (xiStar : ℂ) / (xiStar : ℂ) ∈ slitPlane := by rw [div_self hξ]; exact one_mem_slitPlane
  have he : AnalyticAt ℂ (fun x : ℂ => Complex.exp (-(4 * π * x))) (xiStar : ℂ) := by
    exact ((analyticAt_const.mul analyticAt_id).neg).cexp
  exact (hu.cpow analyticAt_const hs).mul
    (((analyticAt_const.sub he).div analyticAt_const hb').pow 2)

private lemma tipThermalPos {x : ℝ} (hx : 0 < x) : 0 < tipThermalReal x := by
  have he : ∀ y : ℝ, 0 < y → 0 < 1 - Real.exp (-(4 * π * y)) := by
    intro y hy
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
  unfold tipThermalReal
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hx xiStar_pos))
    (pow_pos (div_pos (he x hx) (he xiStar xiStar_pos)) _)

/-- The signed square of the slit coordinate. -/
noncomputable def tipSlitSquare (t : ℂ) : ℂ := t * psiBase.Y0 t

private noncomputable def tipSlitRoot (s : ℂ) : ℂ :=
  Complex.I * s * (psiBase.Y0 (s ^ 2)) ^ (1 / 2 : ℂ)

private noncomputable def tipSlitW (t : ℂ) : ℂ :=
  tipThermal (tipChartX t) /
    ((1 - tipSlitSquare t) * (1 + 6 * tipSlitSquare t + tipSlitSquare t ^ 2) ^ (1 / 2 : ℂ))

private lemma tipSlitWReal {x : ℝ} {t : ℝ} (hx : 0 < x) (hX : tipChartX (t : ℂ) = (x : ℂ))
    (ht : |t| < psiBase.rY) (hq : 0 ≤ 1 + 6 * (t * Yr t) + (t * Yr t) ^ 2) :
    tipSlitW (t : ℂ) =
      ((tipThermalReal x / ((1 - t * Yr t) * √(1 + 6 * (t * Yr t) + (t * Yr t) ^ 2)) : ℝ) : ℂ) := by
  unfold tipSlitW tipSlitSquare
  rw [hX, tipThermalTrace hx, Y0_real ht, Real.sqrt_eq_rpow, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_cpow hq]
  push_cast
  ring_nf

private lemma tipSlitRootReal {s : ℝ} (hs : |s ^ 2| < psiBase.rY) :
    tipSlitRoot (s : ℂ) = Complex.I * ((s * √(Yr (s ^ 2)) : ℝ) : ℂ) := by
  unfold tipSlitRoot
  rw [← Complex.ofReal_pow, Y0_real hs, Real.sqrt_eq_rpow,
    Complex.ofReal_mul, Complex.ofReal_cpow (Yr_pos hs).le, mul_assoc]
  norm_num

private lemma tipOuterHolomorphic :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s ∈ ball (0 : ℂ) ρ, ‖tipSlitRoot s‖ < 1 / 4 ∧
        (tipSlitRoot s ∈ closure halfDisc → Gout (tipSlitRoot s) =
          tipSlitW (s ^ 2) * Complex.exp (tipSlitRoot s * psiBase.Tout (tipSlitSquare (s ^ 2)))) := by
  obtain ⟨r, hr, hrY, hXd, hX0, hX, hQ⟩ := tipChart
  obtain ⟨Gl, rG, hrG, hrG4, hg, hGl⟩ := gout_local
  have hY : 0 < slitY := by unfold slitY; positivity
  have hYa : AnalyticAt ℂ psiBase.Y0 0 :=
    psiBase.hY0_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self psiBase.hrY_pos))
  have hQa : AnalyticAt ℂ tipSlitSquare 0 := analyticAt_id.mul hYa
  have hQ0 : tipSlitSquare 0 = 0 := zero_mul _
  have hXa := hXd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hWa : AnalyticAt ℂ tipSlitW 0 := by
    have haa : AnalyticAt ℂ (fun t => 1 + 6 * tipSlitSquare t + tipSlitSquare t ^ 2) 0 :=
      (analyticAt_const.add (analyticAt_const.mul hQa)).add (hQa.pow 2)
    have hsp : 1 + 6 * tipSlitSquare 0 + tipSlitSquare 0 ^ 2 ∈ slitPlane := by
      simp only [hQ0, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      exact one_mem_slitPlane
    refine (tipThermalAnalytic.comp_of_eq hXa hX0).div
      ((analyticAt_const.sub hQa).mul (haa.cpow analyticAt_const hsp)) ?_
    simp only [hQ0, sub_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
      Complex.one_cpow, mul_one]
    exact one_ne_zero
  have hza : AnalyticAt ℂ tipSlitRoot 0 := by
    have hYc := hYa.comp_of_eq (analyticAt_id.pow 2) (by norm_num : (0 : ℂ) ^ 2 = 0)
    refine (analyticAt_const.mul analyticAt_id).mul (hYc.cpow analyticAt_const ?_)
    change psiBase.Y0 ((0 : ℂ) ^ 2) ∈ slitPlane
    simp only [zero_pow (by decide : 2 ≠ 0), psiBase.hY0_0]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa only [ofReal_re] using hY))
  have hz0 : tipSlitRoot 0 = 0 := by simp only [tipSlitRoot, mul_zero, zero_mul]
  have hGa : AnalyticAt ℂ (fun s => Gl (tipSlitRoot s)) 0 :=
    (hg.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hrG))).comp_of_eq hza hz0
  have hTa : AnalyticAt ℂ psiBase.Tout 0 :=
    psiBase.hTout_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self psiBase.hrTout_pos))
  have hqa : AnalyticAt ℂ (fun s : ℂ => tipSlitSquare (s ^ 2)) 0 := hQa.comp_of_eq (analyticAt_id.pow 2) (by norm_num : (0 : ℂ) ^ 2 = 0)
  have hFa : AnalyticAt ℂ (fun s => tipSlitW (s ^ 2) *
      Complex.exp (tipSlitRoot s * psiBase.Tout (tipSlitSquare (s ^ 2)))) 0 :=
    (hWa.comp_of_eq (analyticAt_id.pow 2) (by norm_num : (0 : ℂ) ^ 2 = 0)).mul
      (hza.mul (hTa.comp_of_eq hqa (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hQ0))).cexp
  have htz : ∀ᶠ s : ℂ in 𝓝 0, s ^ 2 ∈ ball (0 : ℂ) r := by
    have hc : ContinuousAt (fun s : ℂ => s ^ 2) 0 := (continuous_id.pow 2).continuousAt
    have h0 : (0 : ℂ) ^ 2 ∈ ball (0 : ℂ) r := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using mem_ball_self (x := (0 : ℂ)) hr
    exact hc.eventually (isOpen_ball.mem_nhds h0)
  have hzsmall : ∀ᶠ s : ℂ in 𝓝 0, ‖tipSlitRoot s‖ < min rG psiBase.yTout := by
    have h : ‖tipSlitRoot 0‖ < min rG psiBase.yTout := by
      rw [hz0, norm_zero]
      exact lt_min hrG psiBase.hyTout_pos
    exact hza.continuousAt.norm.eventually (gt_mem_nhds h)
  have hfreq : ∃ᶠ s : ℂ in 𝓝[≠] (0 : ℂ),
      Gl (tipSlitRoot s) =
        tipSlitW (s ^ 2) * Complex.exp (tipSlitRoot s * psiBase.Tout (tipSlitSquare (s ^ 2))) := by
    have htend : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using ne_of_gt hs
    refine htend.frequently ?_
    apply Filter.Eventually.frequently
    have he : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        (s : ℂ) ^ 2 ∈ ball (0 : ℂ) r ∧ ‖tipSlitRoot (s : ℂ)‖ < min rG psiBase.yTout :=
      ((Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually
        (htz.and hzsmall)
    filter_upwards [he, self_mem_nhdsWithin] with s hs hs0
    have hspos : 0 < s := hs0
    let t := s ^ 2
    have ht0 : 0 < t := pow_pos hspos _
    have ht : t < r := by
      change s ^ 2 < r
      simpa only [← Complex.ofReal_pow, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (pow_pos hspos 2)] using hs.1
    have htY : |t| < psiBase.rY := by rw [abs_of_pos ht0]; exact ht.trans_le hrY
    let x := xiStar + (psiBase.rC (t : ℂ)).re
    obtain ⟨hxδ, -, -, hxτ, -, -⟩ := psiBase.hY0_band t ht0 (ht.trans_le hrY)
    have hx : xiStar < x := by dsimp only [x]; linarith only [hxδ]
    have hx0 := xiStar_pos.trans hx
    have hxτ' : langerTau x = t := (langerTau_eq_tauPhase hx.le).trans hxτ
    have hxabs : |langerTau x| < r := by rwa [hxτ', abs_of_pos ht0]
    have hXC : tipChartX (t : ℂ) = (x : ℂ) := by
      rw [← hxτ']; exact (hX x hx0 hxabs).1
    have hQx := tipSlitSquareReal (hX x hx0 hxabs).1
      (hQ _ (by rw [hxτ', Complex.ofReal_pow]; exact hs.1)) (hxabs.trans_le hrY)
    have hyq : yOfX x ^ 2 = t * Yr t := by
      rw [UpperE1.yOfX_sq_eq hx.le, ← hxτ']
      exact hQx
    have hy := yOfX_mem hx
    have hyEq : s * √(Yr t) = yOfX x := by
      apply (sq_eq_sq₀ (mul_nonneg hspos.le (Real.sqrt_nonneg _)) hy.1.le).mp
      rw [mul_pow, Real.sq_sqrt (Yr_pos htY).le, hyq]
    have hz : tipSlitRoot (s : ℂ) = Complex.I * (yOfX x : ℂ) := by
      rw [tipSlitRootReal htY, hyEq]
    have hyS : yOfX x < min rG psiBase.yTout := by
      simpa only [hz, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy.1] using hs.2
    have hWC : tipSlitW (t : ℂ) = (Wslit (yOfX x) : ℂ) := by
      have hYr := Yr_pos htY
      have hp : 0 ≤ 1 + 6 * (t * Yr t) + (t * Yr t) ^ 2 := by positivity
      rw [tipSlitWReal hx0 hXC htY hp, ← hyq]
      unfold Wslit tipThermalReal
      rw [UpperE8.xOf_yOfX hx, show (yOfX x ^ 2) ^ 2 = yOfX x ^ 4 by ring]
    have hTout : psiBase.Tout ((yOfX x ^ 2 : ℝ) : ℂ) =
        (((psiBase.Tout ((yOfX x ^ 2 : ℝ) : ℂ)).re : ℝ) : ℂ) := by
      apply Tout_real
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsq : (yOfX x) ^ 2 < psiBase.yTout ^ 2 :=
        pow_lt_pow_left₀ (hyS.trans_le (min_le_right _ _)) hy.1.le (by decide)
      linarith only [hsq, psiBase.hy2_le, psiBase.hrTout_pos]
    have hp := (psiBase.hTout_real (yOfX x) hy.1 (hyS.trans_le (min_le_right _ _))).1
    have hphase : tipSlitRoot (s : ℂ) * psiBase.Tout (tipSlitSquare ((s : ℂ) ^ 2)) =
        Complex.I * (thetaOut (yOfX x) : ℂ) := by
      rw [hz, ← Complex.ofReal_pow, tipSlitSquare, Y0_real htY, ← Complex.ofReal_mul, ← hyq, hTout,
        mul_assoc, ← Complex.ofReal_mul, hp]
    rw [hphase, ← Complex.ofReal_pow, hWC, hz,
      ← hGl _ (slit_mem_diff hy).1 (by
        simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hy.1] using hyS.trans_le (min_le_left _ _)),
      gout_polar hy]
  obtain ⟨ρ, hρ, hEq⟩ := Metric.eventually_nhds_iff_ball.mp
    (((hGa.frequently_eq_iff_eventually_eq hFa).mp hfreq).and hzsmall)
  refine ⟨ρ, hρ, fun s hs => ?_⟩
  obtain ⟨he, hsmall⟩ := hEq s hs
  have hsmall' := hsmall.trans_le (min_le_left _ _)
  exact ⟨hsmall'.trans_le hrG4, fun hc => (hGl _ hc hsmall').trans he⟩



/-- The modulus of the outer factor below the tip, with its exact odd part. -/
theorem tipOuterLobeNorm :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, 0 < x → x < xiStar → |langerTau x| < r →
      let t := langerTau x
      let q := t * Yr t
      let u := zetaDReal x
      0 ≤ u ∧ u < 1 / 4 ∧ q = -u ^ 2 ∧
        ‖Gout (u : ℂ)‖ =
          tipThermalReal x / ((1 - q) * √(1 + 6 * q + q ^ 2)) *
            Real.exp (u * (psiBase.Tout (q : ℂ)).re) := by
  obtain ⟨ρ, hρ, hO⟩ := tipOuterHolomorphic
  obtain ⟨r, hr, hrY, -, -, hX, hQ⟩ := tipChart
  refine ⟨min r (ρ ^ 2), lt_min hr (pow_pos hρ _), fun x hx hxs ht => ?_⟩
  dsimp only
  let t := langerTau x
  let q := t * Yr t
  let u := zetaDReal x
  have ht0 : t < 0 := by
    have h := langerTau_strictMonoOn (mem_Ioi.mpr hx) (mem_Ioi.mpr xiStar_pos) hxs
    rwa [langerTau_xiStar] at h
  have ht' : |t| < r := ht.trans_le (min_le_left _ _)
  have htY := ht'.trans_le hrY
  have hz : (t : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact ht'
  have hQx := tipSlitSquareReal (hX x hx ht').1 (hQ _ hz) htY
  have hu : u = √(-q) := by
    unfold u zetaDReal
    congr 1
    change _ = -(langerTau x * Yr (langerTau x))
    rw [← hQx, ← neg_div, add_comm (√2 : ℝ), neg_sub]
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.sqrt_nonneg _
  have hqneg : q < 0 := mul_neg_of_neg_of_pos ht0 (Yr_pos htY)
  have huq : q = -u ^ 2 := by
    rw [hu, Real.sq_sqrt (neg_nonneg.mpr hqneg.le), neg_neg]
  set s : ℂ := -Complex.I * (√(-t) : ℂ) with hsdef
  have hs2 : s ^ 2 = (t : ℂ) := by
    have ht2 : ((√(-t) : ℝ) : ℂ) ^ 2 = -(t : ℂ) := by
      exact_mod_cast Real.sq_sqrt (neg_nonneg.mpr ht0.le)
    rw [hsdef, mul_pow, neg_sq, Complex.I_sq, ht2]
    ring
  have hs : s ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, hsdef, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sqrt_lt' hρ, ← abs_of_neg ht0]
    exact ht.trans_le (min_le_right _ _)
  have hroot : tipSlitRoot s = (u : ℂ) := by
    unfold tipSlitRoot
    rw [hs2, Y0_real htY, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (Yr_pos htY).le, ← Real.sqrt_eq_rpow, hu]
    rw [show Complex.I * s = (√(-t) : ℂ) by
      rw [hsdef, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (neg_nonneg.mpr ht0.le)]
    congr 2
    dsimp only [q]
    ring
  obtain ⟨hsmall, hG⟩ := hO s hs
  have hsmall' : u < 1 / 4 := by
    simpa only [hroot, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0] using hsmall
  have hcls : tipSlitRoot s ∈ closure halfDisc := by
    rw [hroot]
    apply mem_closure_halfDisc
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
      linarith only [hsmall']
    · simpa only [Complex.ofReal_re] using hu0
  have hpoly : 0 < 1 + 6 * q + q ^ 2 := by
    rw [huq]
    have hu2 : u * u ≤ (1 / 4) * (1 / 4 : ℝ) :=
      mul_le_mul hsmall'.le hsmall'.le hu0 (by norm_num)
    nlinarith only [hu2, sq_nonneg (-u ^ 2)]
  have hQpos : 0 < 1 - q := by linarith only [hqneg]
  have hWpos : 0 < tipThermalReal x / ((1 - q) * √(1 + 6 * q + q ^ 2)) :=
    div_pos (tipThermalPos hx) (mul_pos hQpos (Real.sqrt_pos.mpr hpoly))
  have hform := hG hcls
  rw [hroot, hs2, tipSlitWReal hx (hX x hx ht').1 htY hpoly.le] at hform
  have hqC : tipSlitSquare (t : ℂ) = (q : ℂ) := by
    rw [tipSlitSquare, Y0_real htY, ← Complex.ofReal_mul]
  rw [hqC] at hform
  refine ⟨hu0, hsmall', huq, ?_⟩
  rw [hform, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWpos, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.tipOuterLobeNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipOuterLobeNorm



private lemma tipRegulatorEven {δ u : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu : |u| < 1) :
    ‖mEps δ (u : ℂ)‖ *
      Real.exp (-((Complex.log (mEps δ (u : ℂ)) -
        Complex.log (mEps δ ((-u : ℝ) : ℂ))) / 2).re) =
      ((1 - u ^ 2) / (1 - (1 - δ) ^ 2 * u ^ 2)) ^ (1 / 4 : ℝ) := by
  have hmul : |(1 - δ) * u| < 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hδ1)]
    exact (mul_le_mul_of_nonneg_right (show 1 - δ ≤ 1 by linarith only [hδ])
      (abs_nonneg _)).trans_lt (by simpa only [one_mul] using hu)
  have hu' := abs_lt.mp hu
  have hm' := abs_lt.mp hmul
  have hp₁ : 0 < 1 - u := by linarith only [hu'.2]
  have hp₂ : 0 < 1 + u := by linarith only [hu'.1]
  have hq₁ : 0 < 1 - (1 - δ) * u := by linarith only [hm'.2]
  have hq₂ : 0 < 1 + (1 - δ) * u := by linarith only [hm'.1]
  have hpm : (1 - u) * (1 + u) = 1 - u ^ 2 := by ring
  have hqm : (1 - (1 - δ) * u) * (1 + (1 - δ) * u) = 1 - (1 - δ) ^ 2 * u ^ 2 := by ring
  have hp : 0 < 1 - u ^ 2 := hpm ▸ mul_pos hp₁ hp₂
  have hq : 0 < 1 - (1 - δ) ^ 2 * u ^ 2 := hqm ▸ mul_pos hq₁ hq₂
  have hn : 0 < ‖mEps δ (u : ℂ)‖ := norm_pos_iff.mpr (mEps_ne_zero _ _)
  rw [← Real.exp_log hn, ← Real.exp_add, Real.rpow_def_of_pos (div_pos hp hq)]
  congr 1
  rw [← Complex.log_re, Complex.div_ofNat_re, Complex.sub_re,
    re_log_mEps hδ hδ1 hu, re_log_mEps hδ hδ1 (by rwa [abs_neg]),
    Real.log_div hp.ne' hq.ne', ← hpm, ← hqm,
    Real.log_mul hp₁.ne' hp₂.ne', Real.log_mul hq₁.ne' hq₂.ne']
  ring_nf

/-- Exact signed real trace of the envelope after multiplication by the
elementary geometric amplitude. The right hand side only uses the signed
slit square and supplies its holomorphic continuation. -/
theorem tipEnvelope :
    ∃ r : ℝ, 0 < r ∧ r ≤ psiBase.rY ∧
      ∀ (P : CutoffParams) (c x : ℝ), 0 < delta P c → delta P c < 1 / 4 → 0 < x →
        |langerTau x| < r →
        let q := langerTau x * Yr (langerTau x)
        tipThermalReal x * Fexact P c x =
          (1 - q) ^ 2 * √(1 + 6 * q + q ^ 2) *
            ((1 + q) / (1 + (1 - delta P c) ^ 2 * q)) ^ (1 / 4 : ℝ) := by
  obtain ⟨rL, hrL, hL⟩ := tipOuterLobeNorm
  obtain ⟨rC, hrC, hrY, -, -, hX, hQ⟩ := tipChart
  refine ⟨min rL rC, lt_min hrL hrC, (min_le_right _ _).trans hrY,
    fun P c x hδ hδQ hx ht => ?_⟩
  let δ := delta P c
  let t := langerTau x
  let q := t * Yr t
  change tipThermalReal x * Fexact P c x =
    (1 - q) ^ 2 * √(1 + 6 * q + q ^ 2) * ((1 + q) / (1 + (1 - δ) ^ 2 * q)) ^ (1 / 4 : ℝ)
  have htC : |t| < rC := ht.trans_le (min_le_right _ _)
  have htY := htC.trans_le hrY
  rcases lt_trichotomy x xiStar with hxs | rfl | hxs
  · let u := zetaDReal x
    obtain ⟨hu0, hu4, hqu, hG⟩ := hL x hx hxs (ht.trans_le (min_le_left _ _))
    change q = -u ^ 2 at hqu
    have hu : |u| < 1 := by rw [abs_of_nonneg hu0]; linarith only [hu4]
    have ht0 : t < 0 := by
      have := langerTau_strictMonoOn (mem_Ioi.mpr hx) (mem_Ioi.mpr xiStar_pos) hxs
      rwa [langerTau_xiStar] at this
    have hy : zetaD (x : ℂ) = (u : ℂ) := UpperE7.zetaD_le hxs.le hx
    have hψ : 3 * π * kTip * √(-t) * psiDelta δ t = oddLogF δ u := by
      unfold psiDelta
      rw [ite_eq_right ht0.not_gt, ite_eq_left ht0, xOfTauNeg_eq hx hxs rfl, hy, Complex.ofReal_re]
      have hK := kTip_pos
      have hS := Real.sqrt_pos.mpr (neg_pos.mpr ht0)
      field_simp
    have hF : Fexact P c x = ‖fDelta Gout δ (u : ℂ)‖ * Real.exp (-(oddLogF δ u)) := by
      unfold Fexact
      rw [hy, max_eq_left (neg_nonneg.mpr ht0.le), ← Real.sqrt_eq_rpow]
      rw [hψ]
    have hN : ‖(1 : ℂ) + (u : ℂ) ^ 2‖ = 1 - q := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), hqu]
      ring
    have hO := tipRegulatorEven (δ := δ) hδ.le (by linarith only [hδQ]) hu
    have hq0 : 0 < 1 - q := by rw [hqu]; nlinarith only [sq_nonneg u]
    have hp : 0 < 1 + 6 * q + q ^ 2 := by
      rw [hqu]
      have hu2 := mul_le_mul hu4.le hu4.le hu0 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      nlinarith only [hu2, sq_nonneg (-u ^ 2)]
    have hpos := tipThermalPos hx
    rw [hF, fDelta, fStar, norm_mul, norm_div, hN, hG]
    unfold oddLogF
    rw [neg_sub, Real.exp_sub]
    change tipThermalReal x *
      (‖mEps δ (u : ℂ)‖ * ((1 - q) /
        (tipThermalReal x / ((1 - q) * √(1 + 6 * q + q ^ 2)) *
          Real.exp (u * (psiBase.Tout (q : ℂ)).re))) *
        (Real.exp (u * (psiBase.Tout (((-u ^ 2 : ℝ)) : ℂ)).re) /
          Real.exp (((Complex.log (mEps δ (u : ℂ)) -
            Complex.log (mEps δ ((-u : ℝ) : ℂ))) / 2).re))) = _
    rw [← hqu]
    calc
      _ = (1 - q) ^ 2 * √(1 + 6 * q + q ^ 2) *
          (‖mEps δ (u : ℂ)‖ * Real.exp
            (-((Complex.log (mEps δ (u : ℂ)) - Complex.log (mEps δ ((-u : ℝ) : ℂ))) / 2).re)) := by
          rw [Real.exp_neg]
          have hs := Real.sqrt_pos.mpr hp
          field_simp [hpos.ne', hq0.ne', hs.ne', Real.exp_ne_zero]
      _ = _ := by rw [hO, hqu]; ring_nf
  · have hTherm : tipThermalReal xiStar = 1 := by
      have hξ := xiStar_pos
      have he : Real.exp (-(4 * π * xiStar)) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
      simp only [tipThermalReal, div_self hξ.ne', Real.sqrt_one, div_self (sub_pos.mpr he).ne',
        one_pow, one_mul]
    have hz : zetaD (xiStar : ℂ) = 0 := by
      rw [UpperE7.zetaD_le le_rfl xiStar_pos, zetaDReal, cosh_pi_xiStar]
      simp only [sub_self, zero_div, Real.sqrt_zero, Complex.ofReal_zero]
    have ht0 : q = 0 := by simp only [q, t, langerTau_xiStar, zero_mul]
    rw [hTherm, ht0]
    unfold Fexact
    rw [hz, langerTau_xiStar, fDelta, fStar, mEps_zero, gout_zero]
    norm_num
  · have hz : (t : ℂ) ∈ ball (0 : ℂ) rC := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact htC
    have hQx := tipSlitSquareReal (hX x hx htC).1 (hQ _ hz) htY
    let y := yOfX x
    have hy := yOfX_mem hxs
    have hyq : y ^ 2 = q := (UpperE1.yOfX_sq_eq hxs.le).trans hQx
    have hYp : 0 < 1 - y ^ 2 := by
      have h1 := mul_lt_mul hy.2 hy.2.le hy.1 (show (0 : ℝ) ≤ 1 by norm_num)
      nlinarith only [h1]
    have hW : 0 < Wslit y := Wslit_pos' hy
    have hMp : 0 < ((1 + y ^ 2) / (1 + (1 - δ) ^ 2 * y ^ 2)) ^ (1 / 4 : ℝ) := by positivity
    have hnorm' : ‖fDelta Gout δ (Complex.I * (y : ℂ))‖ =
        (1 - y ^ 2) / Wslit y * ((1 + y ^ 2) / (1 + (1 - δ) ^ 2 * y ^ 2)) ^ (1 / 4 : ℝ) := by
      rw [fDelta_slit_polar (δ := δ) (show y ∈ Ioo 0 1 from hy)]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hYp hW), abs_of_pos hMp, Complex.norm_exp, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
        Real.exp_zero, mul_one]
    have hFE : Fexact P c x = ‖fDelta Gout δ (Complex.I * (y : ℂ))‖ := by
      have hτ := langerTau_pos_of_gt hxs
      unfold Fexact
      rw [UpperE7.zetaD_ge hxs.le, max_eq_right (neg_nonpos.mpr hτ.le),
        Real.zero_rpow (by norm_num)]
      simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
      rfl
    rw [hFE, hnorm', ← hyq]
    unfold Wslit
    rw [UpperE8.xOf_yOfX (show xiStar < x from hxs), show y ^ 4 = (y ^ 2) ^ 2 by ring]
    change tipThermalReal x * ((1 - y ^ 2) /
      (tipThermalReal x / ((1 - y ^ 2) * √(1 + 6 * y ^ 2 + (y ^ 2) ^ 2))) * _) = _
    have hTherm := tipThermalPos hx
    have hSq : 0 < √(1 + 6 * y ^ 2 + (y ^ 2) ^ 2) := by positivity
    field_simp [hYp.ne', hTherm.ne', hSq.ne']

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.tipEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipEnvelope

end FormalResearch.ModularBootstrap.FiveTerm.UpperE10
