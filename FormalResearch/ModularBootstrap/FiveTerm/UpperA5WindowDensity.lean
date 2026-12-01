module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Density
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBridge
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandConst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandIdentity
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipLink
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Fexact

/-! Exact normalizations of the leading Cardy density in the C14 window. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity

open UpperDesign OuterStrip UpperE3 UpperA5Slit UpperA5Density
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.Upper.Comb
open UpperA4Pref UpperA4MidBridge FormalResearch.Special

/-- The leading Cardy weight with the Jacobian of `t = c x² / 3` and the
vacuum normalization included. -/
noncomputable def windowCardyDensity (c x : ℝ) : ℝ :=
  Qfun x / √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcVir c

/-- The unshifted transform coefficient in the first comparison of E4. -/
noncomputable def windowCpreLimit (x : ℝ) : ℝ :=
  2 * √(2 / (3 * x)) * (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re

/-- The comb prefactor gives the normalized weight in the unshifted Langer
coordinate. The shifted coordinate changes the Jacobian by
`langerTau' / tauHat'`. -/
theorem window_comb_normalization (P : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    windowCardyDensity c x * PrefA4 P c x =
      (Ggeo P c x * Real.exp (-(|airyZero 1| * lam c / kappaComb *
        deriv (fun y => langerK x y) xiStar))) * (kappaComb * deriv langerTau x / lam c) := by
  have hs3 : (0 : ℝ) < √3 := by positivity
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc
  have hsx : 0 < √x := Real.sqrt_pos.mpr hx
  have hξ := xiStar_pos
  have hκ := kappaComb_pos
  have hLam := UpperE7.lam_pos' hc
  have hp := Real.pi_pos
  have hQ : 0 < 1 - Real.exp (-(4 * π * xiStar)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  have hn : 0 < deriv langerTau x := by
    exact deriv_langerTau_pos hx
  have hcv : √(2 * π * (c * Lfun x)) = (2 * π * √c * √x) / √3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by unfold Lfun; positivity) (by positivity)]
    unfold Lfun
    have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcs : (√c) ^ 2 = c := Real.sq_sqrt hc.le
    have hxs : (√x) ^ 2 = x := Real.sq_sqrt hx.le
    field_simp
    rw [h3, hcs, hxs]
    ring
  unfold windowCardyDensity PrefA4
  rw [hcv]
  unfold FcVir Ggeo Qfun
  rw [Real.sqrt_div hx.le, div_pow]
  have hpos : 0 < (2 * √2 / (π * lam c)) ^ (3 / 2 : ℝ) := by positivity
  field_simp [hn.ne', hQ.ne', hpos.ne', hκ.ne']
  have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs : (√c) ^ 2 = c := Real.sq_sqrt hc.le
  have hxs : (√x) ^ 2 = x := Real.sq_sqrt hx.le
  ring_nf
  simp only [h3, hcs, hxs]
  ring

/-- The leading mean comb weight before shifting the Langer coordinate. -/
theorem window_density_unshifted (P : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    windowCardyDensity c x * combAmp (delta P c) x =
      Ggeo P c x * (kappaComb * deriv langerTau x / lam c) /
        (2 * π * (kappaComb * (langerTau x / lam c)) ^ (3 / 2 : ℝ)) := by
  have h := window_comb_normalization P hc (xiStar_pos.trans hx)
  rw [prefA4_eq P hc hx] at h
  have hκ := kappaComb_pos
  have hLam := UpperE7.lam_pos' hc
  have hτ := langerTau_pos_of_gt hx
  let v := kappaComb * (langerTau x / lam c)
  have hr : 0 < 2 * π * v ^ (3 / 2 : ℝ) := by dsimp only [v]; positivity
  change _ = _ / (2 * π * v ^ (3 / 2 : ℝ))
  rw [eq_div_iff hr.ne']
  have he := (Real.exp_pos (-(|airyZero 1| * lam c / kappaComb *
    deriv (fun y => langerK x y) xiStar))).ne'
  apply mul_right_cancel₀ he
  linear_combination h

/-- The surviving transform term, in the unshifted chart, has the slit
density with the exact factor `qSlit`. -/
theorem window_transform_slit_density :
    ∃ r : ℝ, 0 < r ∧ ∀ {c x : ℝ}, 0 < c → xiStar < x → x - xiStar < r →
      windowCardyDensity c x * (windowCpreLimit x * c ^ (1 / 3 : ℝ) *
        (2 ^ (-(1 / 3) : ℝ) * √π * (kappaComb * (langerTau x / lam c)) ^ (-(1 / 2) : ℝ))) =
      c ^ (-(1 / 3) : ℝ) / cStar * alphaC *
        ((1 - yOfX x ^ 2) * qSlit (yOfX x) / yOfX x ^ 2 * slitJacobian (yOfX x)) := by
  obtain ⟨r, κ, _, hr, hκ, -, hchart⟩ := upperTip_chart
  obtain ⟨a₀, ha₀, hsad⟩ := Metric.eventually_nhds_iff.mp (saddle_data.and saddle_Vs_sq)
  refine ⟨min r (κ * a₀), lt_min hr (mul_pos hκ ha₀), ?_⟩
  intro c x hc hx hxr
  have hxp := xiStar_pos.trans hx
  have hxabs : |x - xiStar| < min r (κ * a₀) := by rwa [abs_of_pos (sub_pos.mpr hx)]
  obtain ⟨-, hxa, hX, hneg, -, -, hlink⟩ := hchart x (hxabs.trans_le (min_le_left _ _))
  let a := aOfX x
  have ha : a < 0 := hneg hx
  have haabs : |a| < a₀ :=
    lt_of_mul_lt_mul_left (hxa.trans_lt (hxabs.trans_le (min_le_right _ _))) hκ.le
  have hnear : a ∈ Metric.ball (0 : ℝ) a₀ := by rwa [Metric.mem_ball, Real.dist_eq, sub_zero]
  obtain ⟨h1, h2⟩ := hsad hnear
  obtain ⟨v, hv, hV, hθ, hexp, -⟩ := h1 ha
  obtain ⟨w, _, hV', hF, hwi, hwpos, hwsq⟩ := h2 ha
  have hvw : v = w := Complex.ofReal_injective (hV.symm.trans hV')
  subst w
  have hs : 0 < √(-a) := Real.sqrt_pos.mpr (neg_pos.mpr ha)
  have hF' : edgeF v = x := by rw [hF, hX, Complex.ofReal_re]
  obtain ⟨-, -, hb⟩ := band_identity hs hv hV hθ hexp hwi hwpos hwsq
  rw [hF'] at hb
  have hB0 := B0ev_eq_B0raw_saddle ha hV hexp
  let y := yOfX x
  obtain ⟨hy, hy1⟩ := UpperE1.yOfX_mem hx
  have hW : 0 < Wslit y := Wslit_pos ⟨hy, hy1⟩
  have hτ := langerTau_pos_of_gt hx
  have hscale := scale_identity hc hτ hτ
  rw [div_self hτ.ne', Real.sqrt_one] at hscale
  have haeq : -a = (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * langerTau x := by
    dsimp only [a]
    rw [hlink hx.le]
    ring
  rw [← haeq] at hscale
  have hsScale : c ^ (1 / 3 : ℝ) *
      (2 ^ (-(1 / 3) : ℝ) * (kappaComb * (langerTau x / lam c)) ^ (-(1 / 2) : ℝ)) = 1 / √(-a) :=
    (eq_div_iff hs.ne').mpr hscale
  have hroot : √(2 / (3 * x)) * √π = √(2 * π / (3 * x)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hpre : windowCpreLimit x * c ^ (1 / 3 : ℝ) *
      (2 ^ (-(1 / 3) : ℝ) * √π * (kappaComb * (langerTau x / lam c)) ^ (-(1 / 2) : ℝ)) =
      8 * (1 - y ^ 2) / (y * (1 + y ^ 2) ^ 2 * Wslit y) := by
    unfold windowCpreLimit
    rw [hB0]
    calc
      _ = (2 * (√(2 / (3 * x)) * √π) * (B0raw (√(-a) : ℂ) (a : ℂ)).re) *
          (c ^ (1 / 3 : ℝ) *
            (2 ^ (-(1 / 3) : ℝ) * (kappaComb * (langerTau x / lam c)) ^ (-(1 / 2) : ℝ))) := by ring
      _ = _ := by rw [hroot, hsScale, mul_one_div]; exact hb
  have hslit := bandAmplitude_cardy hc hx
  rw [hpre]
  calc
    _ = (2 / y ^ 3 * Qfun x / √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcVir c) *
        ((1 - y ^ 2) * qSlit y / Wslit y) := by
      unfold windowCardyDensity qSlit
      field_simp [show y ≠ 0 from hy.ne']
      ring
    _ = _ := by
      rw [show 2 / y ^ 3 * Qfun x / √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcVir c =
        c ^ (-(1 / 3) : ℝ) / cStar * alphaC * (Wslit y / y ^ 2 * slitJacobian y) from hslit]
      change _ = c ^ (-(1 / 3) : ℝ) / cStar * alphaC * ((1 - y ^ 2) * qSlit y / y ^ 2 * slitJacobian y)
      field_simp [hW.ne', show y ≠ 0 from hy.ne']

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.window_comb_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_comb_normalization

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.window_density_unshifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_density_unshifted

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.window_transform_slit_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_transform_slit_density

noncomputable def transformWindowModel (c x : ℝ) : ℝ :=
  windowCardyDensity c x * (windowCpreLimit x * c ^ (1 / 3 : ℝ) *
    (2 ^ (-(1 / 3) : ℝ) * √π * (kappaComb * (langerTau x / lam c)) ^ (-(1 / 2) : ℝ)))

/-- The entire unshifted leading transform term has a finite primitive at
the tip. Its contribution is the (q)-part of the regular slit primitive. -/
theorem window_transform_slit_integral :
    ∃ r : ℝ, 0 < r ∧ ∀ {c s : ℝ}, 0 < c → xiStar < s → s - xiStar < r →
      MeasureTheory.IntegrableOn (transformWindowModel c) (Ioc xiStar s) ∧
      (∫ x in Ioc xiStar s, transformWindowModel c x) =
        c ^ (-(1 / 3) : ℝ) / cStar * alphaC * (4 * yOfX s / (1 + yOfX s ^ 2)) := by
  obtain ⟨r, hr, hid⟩ := window_transform_slit_density
  refine ⟨r, hr, ?_⟩
  intro c s hc hs hsr
  let C := c ^ (-(1 / 3) : ℝ) / cStar * alphaC
  let P (x : ℝ) := C * (4 * yOfX x / (1 + yOfX x ^ 2))
  have hPc : Continuous P :=
    continuous_const.mul ((continuous_const.mul UpperE7.continuous_yOfX).div
      (continuous_const.add (UpperE7.continuous_yOfX.pow 2)) (fun _ => by positivity))
  have hp : ∀ x ∈ Ioo xiStar s, HasDerivAt P (transformWindowModel c x) x := by
    intro x hx
    let y := yOfX x
    have hy0 : 0 < y := (UpperE1.yOfX_mem hx.1).1
    have hden : 1 + y ^ 2 ≠ 0 := by positivity
    have hd := (hasDerivAt_id y).const_mul 4 |>.div ((hasDerivAt_id y).pow 2 |>.const_add 1) hden
    have hP := (hd.comp x (hasDerivAt_yOfX_a5 hx.1)).const_mul C
    refine hP.congr_deriv ?_
    have hxR : x - xiStar < r := by linarith only [hx.2, hsr]
    have hi := hid hc hx.1 hxR
    unfold transformWindowModel
    rw [hi]
    simp only [qSlit, id_eq, Pi.pow_apply, Nat.cast_ofNat]
    dsimp only [y, C] at hden hy0 ⊢
    field_simp [hy0.ne', hden]
    ring
  have hpos : ∀ x ∈ Ioo xiStar s, 0 ≤ transformWindowModel c x := by
    intro x hx
    have hxR : x - xiStar < r := by linarith only [hx.2, hsr]
    have h := hid hc hx.1 hxR
    obtain ⟨hy, hy'⟩ := UpperE1.yOfX_mem hx.1
    have hsquare : yOfX x ^ 2 ≤ 1 := (pow_le_pow_left₀ hy.le hy'.le 2).trans_eq (by norm_num)
    have hy1 : 0 ≤ 1 - yOfX x ^ 2 := sub_nonneg.mpr hsquare
    have halpha := alphaC_pos
    have hstar := cStar_pos
    unfold transformWindowModel
    rw [h]
    unfold qSlit slitJacobian
    positivity
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hPc.continuousOn hp hpos
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hPc.continuousOn hp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mpr hi)
  rw [intervalIntegral.integral_of_le hs.le] at he
  refine ⟨hi, he.trans ?_⟩
  simp only [P, C, yOfX_xiStar, mul_zero, zero_div, sub_zero]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.window_transform_slit_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_transform_slit_integral

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity
