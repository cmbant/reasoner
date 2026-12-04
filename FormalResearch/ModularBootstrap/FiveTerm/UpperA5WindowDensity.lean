module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Density
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBridge
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandConst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandIdentity
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipLink
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Fexact
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Band
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Envelope

/-! Exact normalizations of the leading Cardy density in the C14 window. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity

open UpperDesign OuterStrip UpperE3 UpperA5Slit UpperA5Density EvenOddSplit
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.Upper.Comb
open UpperA4Pref UpperA4MidBridge FormalResearch.Special

/-- General-weight real thermal prefactor `(x / ξ_*)^{w - 1/2} Q(e^{-4πx}) / Q(e^{-4πξ_*})`
over `D : UpperDatum` (`ctu:moduli`, `ctu:V-exp`). -/
noncomputable def tipThermalOf (D : UpperDatum) (x : ℝ) : ℝ :=
  (x / xiStar) ^ ((D.prob.w : ℝ) - 1 / 2) *
    (D.prob.nullPoly (Real.exp (-(4 * π * x))) / D.prob.nullPoly (Real.exp (-(4 * π * xiStar))))

/-- Compatibility of `T : TipThermalDatum D.toOuterTipDatum` with `D.prob`'s leading Cardy
thermal factor on `(0, ∞)` (`ctu:moduli`, `ctu:tip-kernel` (2)). -/
def ThermalMatches (D : UpperDatum) (T : UpperE10.TipThermalDatum D.toOuterTipDatum) : Prop :=
  ∀ {x : ℝ}, 0 < x → T.thermReal x = tipThermalOf D x

lemma tipThermalOf_virasoro (x : ℝ) :
    tipThermalOf virasoroUpperDatum x = UpperE10.tipThermalReal x := by
  unfold tipThermalOf UpperE10.tipThermalReal
  rw [virasoroUpperDatum_prob, Crossing.virasoroProblem_w, Crossing.virasoroProblem_nullPoly,
    Crossing.virasoroProblem_nullPoly, Nat.cast_one,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, div_pow]

lemma thermalMatches_virasoro :
    ThermalMatches virasoroUpperDatum UpperE10.virasoroTipThermalDatum := fun {x} _ =>
  (tipThermalOf_virasoro x).symm

/-- General-weight leading Cardy weight with the Jacobian of `t = c x² / 3` and the vacuum
normalisation `FcOf D c` included (`cts:upper-vac`, `ctu:V-exp`, `ctu:upper-transfer`). -/
noncomputable def windowCardyDensityOf (D : UpperDatum) (c x : ℝ) : ℝ :=
  (2 * x) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x))) /
    √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcOf D c

/-- The leading Cardy weight with the Jacobian of `t = c x² / 3` and the
vacuum normalization included. -/
noncomputable def windowCardyDensity (c x : ℝ) : ℝ :=
  Qfun x / √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcVir c

lemma windowCardyDensityOf_virasoro :
    windowCardyDensityOf virasoroUpperDatum = windowCardyDensity := by
  ext c x
  unfold windowCardyDensityOf windowCardyDensity
  rw [FcOf_virasoro]
  simp [virasoroUpperDatum, Crossing.virasoroProblem_nullPoly, Qfun]

/-- General-weight `E7` window prefactor (without `Re W_tip` and `exp(E_win)`) over `D : OuterTipDatum`
(`cts:shifted-langer`, `cts:upper-vac`, `ctu:tip-kernel`). -/
noncomputable def windowPrefOf (D : OuterTipDatum) (P0 : CutoffParams) (c x : ℝ) : ℝ :=
  (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) *
    (4 * π * Real.sqrt kappaComb) * kappaComb * UpperE10.FexactOf D P0 c x *
    Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar))

/-- General-weight full geometric weight `G_geo^{(D,T)} exp(-D_tip)` from `E10`
(`cts:upper-vac`, `ctu:tip-kernel` (2)). -/
noncomputable def windowCombWeightOf (D : OuterTipDatum) (T : UpperE10.TipThermalDatum D)
    (P : CutoffParams) (c x : ℝ) : ℝ :=
  UpperE10.GgeoOf D T P c x *
    Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar))

/-- General-weight unshifted transform coefficient in the first comparison of `E4`
(`cts:upper-vac`, `ctu:B0`, `ctu:Csub`). -/
noncomputable def windowCpreLimitOf (D : UpperDatum) (x : ℝ) : ℝ :=
  2 * √(2 / (3 * x)) * (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re

/-- The unshifted transform coefficient in the first comparison of E4. -/
noncomputable def windowCpreLimit (x : ℝ) : ℝ :=
  2 * √(2 / (3 * x)) * (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re

lemma windowCpreLimitOf_virasoro :
    windowCpreLimitOf virasoroUpperDatum = windowCpreLimit := rfl

/-- Exact thermal-factor representation of `windowCardyDensityOf D` on the whole positive axis
`x > 0` (including the lobe `x < ξ_*`; `cts:upper-vac`, `ctu:V-exp`). -/
theorem windowCardyDensityOf_eq_thermal (D : UpperDatum) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    windowCardyDensityOf D c x =
      tipThermalOf D x / ((2 * √2 / (π * lam c)) ^ (3 / 2 : ℝ) * (4 * π * √kappaComb) * lam c) := by
  have hs3 : (0 : ℝ) < √3 := by positivity
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc
  have hsx : 0 < √x := Real.sqrt_pos.mpr hx
  have hξ := xiStar_pos
  have hκ := kappaComb_pos
  have hLam := UpperE7.lam_pos' hc
  have hp := Real.pi_pos
  have hQξ : 0 < D.prob.nullPoly (Real.exp (-(4 * π * xiStar))) :=
    D.prob.nullPoly_pos (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hcv : √(2 * π * (c * Lfun x)) = (2 * π * √c * √x) / √3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by unfold Lfun; positivity) (by positivity)]
    unfold Lfun
    have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcs : (√c) ^ 2 = c := Real.sq_sqrt hc.le
    have hxs : (√x) ^ 2 = x := Real.sq_sqrt hx.le
    field_simp
    rw [h3, hcs, hxs]
    ring
  have hpow : (x / xiStar) ^ ((D.prob.w : ℝ) - 1 / 2) =
      (2 * x) ^ (D.prob.w - 1) / (2 * xiStar) ^ (D.prob.w - 1) * (√x / √xiStar) := by
    have hexp : (D.prob.w : ℝ) - 1 / 2 = ((D.prob.w - 1 : ℕ) : ℝ) + 1 / 2 := by
      have hw : (D.prob.w - 1 : ℕ) + 1 = D.prob.w := Nat.sub_add_cancel D.prob.hw
      have hwc : ((D.prob.w - 1 : ℕ) : ℝ) + 1 = (D.prob.w : ℝ) := by exact_mod_cast hw
      linarith
    rw [hexp, Real.rpow_add (div_pos hx hξ), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      Real.sqrt_div hx.le, div_pow, mul_pow, mul_pow]
    have h2 : (2 : ℝ) ^ (D.prob.w - 1) ≠ 0 := by positivity
    field_simp [h2]
  unfold windowCardyDensityOf tipThermalOf FcOf
  rw [hcv, hpow]
  have hpos : 0 < (2 * √2 / (π * lam c)) ^ (3 / 2 : ℝ) := by positivity
  have h2x : (2 * xiStar) ^ (D.prob.w - 1) ≠ 0 := by positivity
  field_simp [hQξ.ne', hpos.ne', hκ.ne', h2x]
  have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs : (√c) ^ 2 = c := Real.sq_sqrt hc.le
  have hxs : (√x) ^ 2 = x := Real.sq_sqrt hx.le
  ring_nf
  simp only [h3, hcs, hxs]
  ring

/-- Algebraic comb normalisation for any real envelope value `F` on `x > 0` (`cts:upper-vac`,
`ctu:tip-kernel` (2)). -/
theorem windowCardyDensityOf_mul_pref (D : UpperDatum) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (F : ℝ) :
    windowCardyDensityOf D c x *
      ((2 * √2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) *
        (4 * π * √kappaComb) * kappaComb * F *
        Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar))) =
      ((tipThermalOf D x * Real.exp (-(3 * Ks x / 2)) * F / deriv langerTau x) *
        Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar))) *
        (kappaComb * deriv langerTau x / lam c) := by
  have hκ := kappaComb_pos
  have hLam := UpperE7.lam_pos' hc
  have hn : 0 < deriv langerTau x := deriv_langerTau_pos hx
  have hpos : 0 < (2 * √2 / (π * lam c)) ^ (3 / 2 : ℝ) := by positivity
  have hp := Real.pi_pos
  rw [windowCardyDensityOf_eq_thermal D hc hx, show 3 / 2 * Ks x = 3 * Ks x / 2 by ring]
  field_simp [hn.ne', hpos.ne', hκ.ne', hLam.ne', hp.ne']

/-- General-weight comb prefactor normalisation in the unshifted Langer coordinate on `x > 0`
(`cts:upper-vac`, `ctu:tip-kernel` (2)). -/
theorem window_comb_normalizationOf (D : UpperDatum)
    (T : UpperE10.TipThermalDatum D.toOuterTipDatum) (hT : ThermalMatches D T)
    (P : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    windowCardyDensityOf D c x * windowPrefOf D.toOuterTipDatum P c x =
      windowCombWeightOf D.toOuterTipDatum T P c x * (kappaComb * deriv langerTau x / lam c) := by
  unfold windowPrefOf windowCombWeightOf UpperE10.GgeoOf
  rw [hT hx]
  exact windowCardyDensityOf_mul_pref D hc hx (UpperE10.FexactOf D.toOuterTipDatum P c x)

/-- The comb prefactor gives the normalized weight in the unshifted Langer
coordinate. The shifted coordinate changes the Jacobian by
`langerTau' / tauHat'`. -/
theorem window_comb_normalization (P : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    windowCardyDensity c x * PrefA4 P c x =
      (Ggeo P c x * Real.exp (-(|airyZero 1| * lam c / kappaComb *
        deriv (fun y => langerK x y) xiStar))) * (kappaComb * deriv langerTau x / lam c) := by
  have h := windowCardyDensityOf_mul_pref virasoroUpperDatum hc hx (Fexact P c x)
  rw [windowCardyDensityOf_virasoro, tipThermalOf_virasoro] at h
  simpa only [PrefA4, prefOf, Ggeo, UpperE10.tipThermalReal, div_pow] using h

/-- **Exact closed-form slit identity for `windowCardyDensityOf D · combAmpOf D`** on `x > ξ_*`
(`cts:upper-vac`, `ctu:moduli`, `ctu:upper-transfer`): the right-hand side is completely
independent of `D`. -/
theorem density_mul_combAmpOf_eq (D : UpperDatum) {c δ x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    windowCardyDensityOf D c x * combAmpOf D.toOuterStripDatum δ x =
      c ^ (-(1 / 3) : ℝ) / cStar * alphaC *
        ((1 - yOfX x ^ 2) / yOfX x ^ 2 * slitJacobian (yOfX x) *
          ‖mEps δ (Complex.I * (yOfX x : ℂ))‖) := by
  have hy := OuterStrip.yOfX_mem hx
  obtain ⟨hy0, hy1⟩ := hy
  set y : ℝ := yOfX x with hydef
  have hW : 0 < D.Wslit y := D.hWslit_pos y ⟨hy0, hy1⟩
  have hT : (TXi x) ^ (-(3 / 2) : ℝ) = 1 / y ^ 3 := by
    rw [TXi_eq hx, ← hydef, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]
    norm_num
  have hGn : ‖D.Gout (Complex.I * (y : ℂ))‖ = D.Wslit y := by
    rw [D.gout_polar y ⟨hy0, hy1⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW,
      Complex.norm_exp]
    simp
  have hfs : ‖fStar D.Gout (Complex.I * (y : ℂ))‖ = (1 - y ^ 2) / D.Wslit y := by
    unfold fStar
    rw [norm_div, hGn]
    congr 1
    rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) by
        push_cast; rw [mul_pow, Complex.I_sq]; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith only [hy0, hy1])]
  have hfd : ‖fDelta D.Gout δ (Complex.I * (y : ℂ))‖ =
      ‖mEps δ (Complex.I * (y : ℂ))‖ * ((1 - y ^ 2) / D.Wslit y) := by
    unfold fDelta; rw [norm_mul, hfs]
  have hband := bandAmplitude_cardyOf D hc hx
  unfold windowCardyDensityOf combAmpOf
  rw [hT, ← hydef, hfd]
  have hstep :
      (2 * x) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x))) /
          √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcOf D c *
        (2 * (‖mEps δ (Complex.I * (y : ℂ))‖ * ((1 - y ^ 2) / D.Wslit y)) * (1 / y ^ 3)) =
      (2 / y ^ 3 * ((2 * x) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x)))) /
          √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcOf D c) *
        ((1 - y ^ 2) / D.Wslit y * ‖mEps δ (Complex.I * (y : ℂ))‖) := by
    ring
  rw [hstep, hydef, hband, ← hydef]
  field_simp [hW.ne', hy0.ne']

/-- **Weight-invariance of `density × comb amplitude`** (`cts:upper-vac`, `ctu:moduli`,
`ctu:upper-transfer`): for every `D : UpperDatum`, `c > 0`, `δ : ℝ`, and `x > ξ_*`,
`windowCardyDensityOf D c x * combAmpOf D.toOuterStripDatum δ x = windowCardyDensity c x * combAmp δ x`. -/
theorem density_combAmp_invariant (D : UpperDatum) {c δ x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    windowCardyDensityOf D c x * combAmpOf D.toOuterStripDatum δ x =
      windowCardyDensity c x * combAmp δ x := by
  rw [density_mul_combAmpOf_eq D hc hx, ← windowCardyDensityOf_virasoro, ← combAmpOf_virasoro,
    ← density_mul_combAmpOf_eq virasoroUpperDatum hc hx]
  rfl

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

/-- General-weight leading mean comb weight before shifting the Langer coordinate
(`cts:upper-vac`, `ctu:moduli`, `ctu:upper-transfer`), immediately reduced to Virasoro `Ggeo`
by `density_combAmp_invariant`. -/
theorem window_density_unshiftedOf (D : UpperDatum) (P : CutoffParams) {c x : ℝ}
    (hc : 0 < c) (hx : xiStar < x) :
    windowCardyDensityOf D c x * combAmpOf D.toOuterStripDatum (delta P c) x =
      Ggeo P c x * (kappaComb * deriv langerTau x / lam c) /
        (2 * π * (kappaComb * (langerTau x / lam c)) ^ (3 / 2 : ℝ)) := by
  rw [density_combAmp_invariant D hc hx]
  exact window_density_unshifted P hc hx

/-- General-weight leading mean comb weight stated in terms of `GgeoOf D T` (`cts:upper-vac`,
`ctu:tip-kernel` (2)). -/
theorem window_density_unshiftedOf_GgeoOf (D : UpperDatum)
    (T : UpperE10.TipThermalDatum D.toOuterTipDatum) (P : CutoffParams) {c x : ℝ}
    (hc : 0 < c) (hx : xiStar < x) :
    windowCardyDensityOf D c x * combAmpOf D.toOuterStripDatum (delta P c) x =
      UpperE10.GgeoOf D.toOuterTipDatum T P c x * (kappaComb * deriv langerTau x / lam c) /
        (2 * π * (kappaComb * (langerTau x / lam c)) ^ (3 / 2 : ℝ)) := by
  rw [(UpperE10.GgeoOf_eq_virasoro_slit D.toOuterTipDatum T P c hx.le).2]
  exact window_density_unshiftedOf D P hc hx

/-- At the real saddle `a < 0` small, `D.B0ev (-a) a = ampB0Of D (√(-a)) a` (`ctu:B0`, `ctu:Csub`). -/
theorem B0evOf_eq_ampB0Of_saddle (D : UpperDatum) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, a < 0 → |a| < r →
      D.B0ev (-(a : ℂ)) (a : ℂ) = ampB0Of D ((√(-a) : ℝ) : ℂ) (a : ℂ) := by
  obtain ⟨rB, hrB, hB0ev⟩ := D.hB0ev_eq
  obtain ⟨rO, hrO, hOdd⟩ := ampB0Of_oddPartI_saddle D
  refine ⟨min (min rB (rB ^ 2)) rO, lt_min (lt_min hrB (sq_pos_of_pos hrB)) hrO, fun a ha0 ha => ?_⟩
  have haB : |a| < rB := ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have haB2 : ‖-(a : ℂ)‖ < rB ^ 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have haO : |a| < rO := ha.trans_le (min_le_right _ _)
  have h1 : D.B0ev (-(a : ℂ)) (a : ℂ) = evenPart (fun s => ampB0Of D s (a : ℂ)) (-(a : ℂ)) :=
    hB0ev a haB (-(a : ℂ)) haB2
  have hsqrt : (-(a : ℂ)) ^ (2⁻¹ : ℂ) = ((√(-a) : ℝ) : ℂ) := by
    rw [show -(a : ℂ) = ((-a : ℝ) : ℂ) by push_cast; rfl,
      show (2⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ -a), ← Real.sqrt_eq_rpow]
  have h2 := (hOdd a ha0 haO).1
  rw [h1]
  unfold evenPart evenKernel
  rw [hsqrt]
  dsimp only
  rw [h2]
  ring

/-- General-weight surviving transform term in the unshifted chart has the exact weight-free slit
density with `qSlit` (`cts:upper-vac`, `ctu:B0`, `ctu:moduli`, `ctu:upper-transfer`). -/
theorem window_transform_slit_densityOf (D : UpperDatum) :
    ∃ r : ℝ, 0 < r ∧ ∀ {c x : ℝ}, 0 < c → xiStar < x → x - xiStar < r →
      windowCardyDensityOf D c x * (windowCpreLimitOf D x * c ^ (1 / 3 : ℝ) *
        (2 ^ (-(1 / 3) : ℝ) * √π * (kappaComb * (langerTau x / lam c)) ^ (-(1 / 2) : ℝ))) =
      c ^ (-(1 / 3) : ℝ) / cStar * alphaC *
        ((1 - yOfX x ^ 2) * qSlit (yOfX x) / yOfX x ^ 2 * slitJacobian (yOfX x)) := by
  obtain ⟨r, κ, _, hr, hκ, -, hchart⟩ := upperTip_chart
  obtain ⟨rE, hrE, hBeq⟩ := B0evOf_eq_ampB0Of_saddle D
  obtain ⟨rB, _, hrB, -, hBid⟩ := band_identityOf D
  set a₀ : ℝ := min rE rB
  have ha₀ : 0 < a₀ := lt_min hrE hrB
  refine ⟨min r (κ * a₀), lt_min hr (mul_pos hκ ha₀), ?_⟩
  intro c x hc hx hxr
  have hxp := xiStar_pos.trans hx
  have hxabs : |x - xiStar| < min r (κ * a₀) := by rwa [abs_of_pos (sub_pos.mpr hx)]
  obtain ⟨-, hxa, hX, hneg, -, -, hlink⟩ := hchart x (hxabs.trans_le (min_le_left _ _))
  let a := aOfX x
  have ha : a < 0 := hneg hx
  have haabs : |a| < a₀ :=
    lt_of_mul_lt_mul_left (hxa.trans_lt (hxabs.trans_le (min_le_right _ _))) hκ.le
  have hs : 0 < √(-a) := Real.sqrt_pos.mpr (neg_pos.mpr ha)
  have hB0 : D.B0ev (-(a : ℂ)) (a : ℂ) = ampB0Of D ((√(-a) : ℝ) : ℂ) (a : ℂ) :=
    hBeq a ha (haabs.trans_le (min_le_left _ _))
  obtain ⟨-, -, -, -, -, -, -, -, hb⟩ := hBid a ha (haabs.trans_le (min_le_right _ _))
  have hXre : (virXPrime (a : ℂ)).re = x := by rw [hX, Complex.ofReal_re]
  rw [hXre] at hb
  let y := yOfX x
  obtain ⟨hy, hy1⟩ := UpperE1.yOfX_mem hx
  have hW : 0 < D.Wslit y := D.hWslit_pos y ⟨hy, hy1⟩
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
  have hpre : windowCpreLimitOf D x * c ^ (1 / 3 : ℝ) *
      (2 ^ (-(1 / 3) : ℝ) * √π * (kappaComb * (langerTau x / lam c)) ^ (-(1 / 2) : ℝ)) =
      8 * (1 - y ^ 2) / (y * (1 + y ^ 2) ^ 2 * D.Wslit y) := by
    unfold windowCpreLimitOf
    rw [hB0]
    calc
      _ = (2 * (√(2 / (3 * x)) * √π) * (ampB0Of D (√(-a) : ℂ) (a : ℂ)).re) *
          (c ^ (1 / 3 : ℝ) *
            (2 ^ (-(1 / 3) : ℝ) * (kappaComb * (langerTau x / lam c)) ^ (-(1 / 2) : ℝ))) := by ring
      _ = _ := by rw [hroot, hsScale, mul_one_div]; exact hb
  have hslit := bandAmplitude_cardyOf D hc hx
  rw [hpre]
  calc
    _ = (2 / y ^ 3 * ((2 * x) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x)))) /
          √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcOf D c) *
        ((1 - y ^ 2) * qSlit y / D.Wslit y) := by
      unfold windowCardyDensityOf qSlit
      field_simp [show y ≠ 0 from hy.ne']
      ring
    _ = _ := by
      rw [show 2 / y ^ 3 * ((2 * x) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x)))) /
          √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcOf D c =
        c ^ (-(1 / 3) : ℝ) / cStar * alphaC * (D.Wslit y / y ^ 2 * slitJacobian y) from hslit]
      change _ = c ^ (-(1 / 3) : ℝ) / cStar * alphaC * ((1 - y ^ 2) * qSlit y / y ^ 2 * slitJacobian y)
      field_simp [hW.ne', show y ≠ 0 from hy.ne']

/-- The surviving transform term, in the unshifted chart, has the slit
density with the exact factor `qSlit`. -/
theorem window_transform_slit_density :
    ∃ r : ℝ, 0 < r ∧ ∀ {c x : ℝ}, 0 < c → xiStar < x → x - xiStar < r →
      windowCardyDensity c x * (windowCpreLimit x * c ^ (1 / 3 : ℝ) *
        (2 ^ (-(1 / 3) : ℝ) * √π * (kappaComb * (langerTau x / lam c)) ^ (-(1 / 2) : ℝ))) =
      c ^ (-(1 / 3) : ℝ) / cStar * alphaC *
        ((1 - yOfX x ^ 2) * qSlit (yOfX x) / yOfX x ^ 2 * slitJacobian (yOfX x)) := by
  simpa only [windowCardyDensityOf_virasoro, windowCpreLimitOf_virasoro] using
    window_transform_slit_densityOf virasoroUpperDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.windowCardyDensityOf_eq_thermal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms windowCardyDensityOf_eq_thermal

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.window_comb_normalizationOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_comb_normalizationOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.density_mul_combAmpOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms density_mul_combAmpOf_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.density_combAmp_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms density_combAmp_invariant

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.window_density_unshiftedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_density_unshiftedOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.B0evOf_eq_ampB0Of_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0evOf_eq_ampB0Of_saddle

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.window_transform_slit_densityOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_transform_slit_densityOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.window_comb_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_comb_normalization

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.window_density_unshifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_density_unshifted

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.window_transform_slit_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_transform_slit_density

/-- General-weight unshifted leading transform integrand (`cts:upper-vac`, `ctu:upper-transfer`). -/
noncomputable def transformWindowModelOf (D : UpperDatum) (c x : ℝ) : ℝ :=
  windowCardyDensityOf D c x * (windowCpreLimitOf D x * c ^ (1 / 3 : ℝ) *
    (2 ^ (-(1 / 3) : ℝ) * √π * (kappaComb * (langerTau x / lam c)) ^ (-(1 / 2) : ℝ)))

noncomputable def transformWindowModel (c x : ℝ) : ℝ :=
  windowCardyDensity c x * (windowCpreLimit x * c ^ (1 / 3 : ℝ) *
    (2 ^ (-(1 / 3) : ℝ) * √π * (kappaComb * (langerTau x / lam c)) ^ (-(1 / 2) : ℝ)))

lemma transformWindowModelOf_virasoro :
    transformWindowModelOf virasoroUpperDatum = transformWindowModel := by
  ext c x
  unfold transformWindowModelOf transformWindowModel
  rw [windowCardyDensityOf_virasoro, windowCpreLimitOf_virasoro]

/-- Weight-invariance of the unshifted leading transform integrand near the tip (`cts:upper-vac`,
`ctu:moduli`, `ctu:upper-transfer`). -/
theorem transformWindowModelOf_eq_virasoro (D : UpperDatum) :
    ∃ r : ℝ, 0 < r ∧ ∀ {c x : ℝ}, 0 < c → xiStar < x → x - xiStar < r →
      transformWindowModelOf D c x = transformWindowModel c x := by
  obtain ⟨rD, hrD, hD⟩ := window_transform_slit_densityOf D
  obtain ⟨rV, hrV, hV⟩ := window_transform_slit_density
  refine ⟨min rD rV, lt_min hrD hrV, fun hc hx hxr => ?_⟩
  unfold transformWindowModelOf transformWindowModel
  rw [hD hc hx (hxr.trans_le (min_le_left _ _)), hV hc hx (hxr.trans_le (min_le_right _ _))]

/-- General-weight unshifted leading transform term has the exact weight-free `q`-primitive at
the tip (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem window_transform_slit_integralOf (D : UpperDatum) :
    ∃ r : ℝ, 0 < r ∧ ∀ {c s : ℝ}, 0 < c → xiStar < s → s - xiStar < r →
      MeasureTheory.IntegrableOn (transformWindowModelOf D c) (Ioc xiStar s) ∧
      (∫ x in Ioc xiStar s, transformWindowModelOf D c x) =
        c ^ (-(1 / 3) : ℝ) / cStar * alphaC * (4 * yOfX s / (1 + yOfX s ^ 2)) := by
  obtain ⟨r, hr, hid⟩ := window_transform_slit_densityOf D
  refine ⟨r, hr, ?_⟩
  intro c s hc hs hsr
  let C := c ^ (-(1 / 3) : ℝ) / cStar * alphaC
  let P (x : ℝ) := C * (4 * yOfX x / (1 + yOfX x ^ 2))
  have hPc : Continuous P :=
    continuous_const.mul ((continuous_const.mul UpperE7.continuous_yOfX).div
      (continuous_const.add (UpperE7.continuous_yOfX.pow 2)) (fun _ => by positivity))
  have hp : ∀ x ∈ Ioo xiStar s, HasDerivAt P (transformWindowModelOf D c x) x := by
    intro x hx
    let y := yOfX x
    have hy0 : 0 < y := (UpperE1.yOfX_mem hx.1).1
    have hden : 1 + y ^ 2 ≠ 0 := by positivity
    have hd := (hasDerivAt_id y).const_mul 4 |>.div ((hasDerivAt_id y).pow 2 |>.const_add 1) hden
    have hP := (hd.comp x (hasDerivAt_yOfX_a5 hx.1)).const_mul C
    refine hP.congr_deriv ?_
    have hxR : x - xiStar < r := by linarith only [hx.2, hsr]
    have hi := hid hc hx.1 hxR
    unfold transformWindowModelOf
    rw [hi]
    simp only [qSlit, id_eq, Pi.pow_apply, Nat.cast_ofNat]
    dsimp only [y, C] at hden hy0 ⊢
    field_simp [hy0.ne', hden]
    ring
  have hpos : ∀ x ∈ Ioo xiStar s, 0 ≤ transformWindowModelOf D c x := by
    intro x hx
    have hxR : x - xiStar < r := by linarith only [hx.2, hsr]
    have h := hid hc hx.1 hxR
    obtain ⟨hy, hy'⟩ := UpperE1.yOfX_mem hx.1
    have hsquare : yOfX x ^ 2 ≤ 1 := (pow_le_pow_left₀ hy.le hy'.le 2).trans_eq (by norm_num)
    have hy1 : 0 ≤ 1 - yOfX x ^ 2 := sub_nonneg.mpr hsquare
    have halpha := alphaC_pos
    have hstar := cStar_pos
    unfold transformWindowModelOf
    rw [h]
    unfold qSlit slitJacobian
    positivity
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hPc.continuousOn hp hpos
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hPc.continuousOn hp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mpr hi)
  rw [intervalIntegral.integral_of_le hs.le] at he
  refine ⟨hi, he.trans ?_⟩
  simp only [P, C, yOfX_xiStar, mul_zero, zero_div, sub_zero]

/-- The entire unshifted leading transform term has a finite primitive at
the tip. Its contribution is the (q)-part of the regular slit primitive. -/
theorem window_transform_slit_integral :
    ∃ r : ℝ, 0 < r ∧ ∀ {c s : ℝ}, 0 < c → xiStar < s → s - xiStar < r →
      MeasureTheory.IntegrableOn (transformWindowModel c) (Ioc xiStar s) ∧
      (∫ x in Ioc xiStar s, transformWindowModel c x) =
        c ^ (-(1 / 3) : ℝ) / cStar * alphaC * (4 * yOfX s / (1 + yOfX s ^ 2)) := by
  simpa only [transformWindowModelOf_virasoro] using
    window_transform_slit_integralOf virasoroUpperDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.transformWindowModelOf_eq_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transformWindowModelOf_eq_virasoro

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.window_transform_slit_integralOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_transform_slit_integralOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity.window_transform_slit_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_transform_slit_integral

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity
