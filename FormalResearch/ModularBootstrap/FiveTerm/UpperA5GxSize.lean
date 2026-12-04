module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxAlg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Rho
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidComb

/-! # A5 step (3.2a): the size of the Cardy-weighted comb amplitude

The missing input of step 3.2 (notes, Run 10): `a k <= C_k λ v^{-1/2} v'`, `a = windowCardyDensity`, `k = combAmp * Rdel`, `v = κ σ̂`, `v' = κ σ̂'`.  It is
**unweighted** (no `Θ`): exact identity `a combAmp = G_geo (κ τ'/λ) / (2π v_u^{3/2})` (`window_density_unshifted`, `v_u = κτ/λ`),
`R_δ <= K_R (x - ξ_*) <= K_R (5/4) τ` (`Rdel_upper`, `langerTau_ge_lin`), `τ = λ v_u/κ`, so `a k <= (5 G_geo K_R /(8π)) τ' v_u^{-1/2}`;
`τ' <= 2 τ̂'` (shift) and `v_u >= v/2`.  `G_geo = w · e^{-ε_tip + |a_1|/v_u} <= M_w e^{2|a_1|}` (`tip_exponent_eq`, `ε_tip >= 0`).  Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxSize

open UpperDesign OuterStrip UpperA5WindowDensity UpperA5WindowCombQuad UpperA5WindowPhysical UpperE1
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped

/-- The abstract algebra of the size lemma. -/
theorem ak_abstract {κ la τ τ' t1 v vu v' Gg Gs R KR xs p : ℝ}
    (hκ : 0 < κ) (hla : 0 < la) (hτ : 0 < τ) (hτt : τ' ≤ 2 * t1)
    (hv' : v' = κ * t1 / la) (hvu : vu = κ * τ / la) (hv1 : 1 ≤ v) (hvv : v ≤ vu + 1 / 2)
    (hGg0 : 0 ≤ Gg) (hGg : Gg ≤ Gs) (hR : R ≤ KR * xs) (hxs : xs ≤ 5 / 4 * τ) (hKR : 0 ≤ KR)
    (hτ'0 : 0 ≤ τ')
    (hp : p = Gg * (κ * τ' / la) / (2 * π * (vu * Real.sqrt vu))) :
    p * R ≤ (5 * Real.sqrt 2 * Gs * KR / (4 * π * κ)) * la * (Real.sqrt v)⁻¹ * v' := by
  have hpi := Real.pi_pos
  have hvu0 : 0 < vu := by rw [hvu]; positivity
  have hsvu : 0 < Real.sqrt vu := Real.sqrt_pos.mpr hvu0
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hv0 : 0 < v := by linarith only [hv1]
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
  have hs2 : 0 < Real.sqrt 2 := by positivity
  -- step a
  have ha : p * R ≤ p * (KR * (5 / 4 * τ)) :=
    mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul_of_nonneg_left hxs hKR)) hp0
  -- step b: p * τ
  have hτe : τ = la * vu / κ := by rw [hvu]; field_simp
  have hpτ : p * τ = Gg * τ' / (2 * π * Real.sqrt vu) := by
    rw [hp, hτe]
    have : vu = vu * 1 := by ring
    field_simp
  have hb : p * (KR * (5 / 4 * τ)) = 5 * KR / 4 * (Gg * τ' / (2 * π * Real.sqrt vu)) := by
    rw [← hpτ]; ring
  -- vu >= v / 2
  have hvh : v / 2 ≤ vu := by linarith only [hv1, hvv]
  have hsq : Real.sqrt v / Real.sqrt 2 ≤ Real.sqrt vu := by
    rw [← Real.sqrt_div hv0.le]
    exact Real.sqrt_le_sqrt (by linarith only [hvh])
  have hinv : (Real.sqrt vu)⁻¹ ≤ Real.sqrt 2 * (Real.sqrt v)⁻¹ := by
    rw [inv_le_comm₀ hsvu (by positivity)]
    calc (Real.sqrt 2 * (Real.sqrt v)⁻¹)⁻¹ = Real.sqrt v / Real.sqrt 2 := by field_simp
      _ ≤ Real.sqrt vu := hsq
  have hτ2 : τ' ≤ 2 * la * v' / κ := by
    rw [hv']; calc τ' ≤ 2 * t1 := hτt
      _ = 2 * la * (κ * t1 / la) / κ := by field_simp
  have hc : 5 * KR / 4 * (Gg * τ' / (2 * π * Real.sqrt vu)) ≤
      5 * KR / 4 * (Gs * (2 * la * v' / κ) / (2 * π * Real.sqrt vu)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul hGg hτ2 hτ'0 (hGg0.trans hGg)
  have hv'0 : 0 ≤ v' := by
    rw [hv']
    have : 0 ≤ t1 := by linarith only [hτt, hτ'0]
    positivity
  have hGs : 0 ≤ Gs := hGg0.trans hGg
  calc p * R ≤ p * (KR * (5 / 4 * τ)) := ha
    _ = 5 * KR / 4 * (Gg * τ' / (2 * π * Real.sqrt vu)) := hb
    _ ≤ 5 * KR / 4 * (Gs * (2 * la * v' / κ) / (2 * π * Real.sqrt vu)) := hc
    _ = (5 * Gs * KR * la * v' / (4 * π * κ)) * (Real.sqrt vu)⁻¹ := by field_simp
    _ ≤ (5 * Gs * KR * la * v' / (4 * π * κ)) * (Real.sqrt 2 * (Real.sqrt v)⁻¹) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring

/-- `R_δ <= K_R (x - ξ_*)` for `ξ_* < x` (any `x`; for `x > ξ_* + 1` use `R_δ <= √2`). -/
theorem Rdel_le_lin : ∃ KR : ℝ, 0 < KR ∧ ∀ δ x : ℝ, 0 < δ → δ ≤ 1 / 4 → xiStar < x →
    Rdel δ x ≤ KR * (x - xiStar) := by
  refine ⟨7 * (OuterStrip.C1c * π * (OuterStrip.S1c + 1) / 8) + 2, ?_, fun δ x hδ0 hδ1 hx => ?_⟩
  · have h1 : 0 < OuterStrip.C1c := Real.cosh_pos _
    have h2 : 0 < OuterStrip.S1c := Real.sinh_pos_iff.2 (by have := xiStar_pos; positivity)
    positivity
  have hx0 : 0 < x - xiStar := sub_pos.mpr hx
  obtain ⟨-, h0, h1⟩ := UpperE1.Rdel_facts hx hδ0 hδ1
  by_cases hr : x - xiStar ≤ 1
  · have h2 := UpperE1.yOfX_sq_le' hx hr
    have h3 : 0 ≤ OuterStrip.C1c * π * (OuterStrip.S1c + 1) / 8 := by
      have h1 : 0 < OuterStrip.C1c := Real.cosh_pos _
      have h2 : 0 < OuterStrip.S1c := Real.sinh_pos_iff.2 (by have := xiStar_pos; positivity)
      positivity
    nlinarith only [h1, h2, hx0, h3]
  · have hr' : 1 < x - xiStar := not_le.mp hr
    have hs : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h3 : 0 ≤ 7 * (OuterStrip.C1c * π * (OuterStrip.S1c + 1) / 8) := by
      have h1 : 0 < OuterStrip.C1c := Real.cosh_pos _
      have h2 : 0 < OuterStrip.S1c := Real.sinh_pos_iff.2 (by have := xiStar_pos; positivity)
      positivity
    nlinarith only [h0, hs, hr', h3]

theorem epsTip_nonneg {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) : 0 ≤ epsTip c x := by
  have hy := UpperE1.yOfX_mem hx
  unfold epsTip
  have hβ := betaTip_pos
  have hz : (OuterStrip.yOfX x) ^ (-2 : ℤ) - (OuterStrip.yOfX x) ^ 2 ≥ 0 := by
    rw [zpow_neg, zpow_two]
    have h1 : OuterStrip.yOfX x ^ 2 ≤ 1 := by nlinarith only [hy.1, hy.2]
    have h2 : 1 ≤ (OuterStrip.yOfX x ^ 2)⁻¹ := one_le_inv_iff₀.mpr ⟨by have := hy.1; positivity, h1⟩
    have h3 : (OuterStrip.yOfX x ^ 2)⁻¹ - OuterStrip.yOfX x ^ 2 ≥ 0 := by linarith only [h1, h2]
    simpa [sq] using h3
  have h3 : 0 < |airyZero 1| / (betaTip * c ^ (2 / 3 : ℝ)) * (π / (2 * Real.sqrt 2)) := by
    have : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
    positivity
  exact mul_nonneg h3.le hz

/-- General-weight `G_geo^{(D,T)} ≤ M_w e^Z` when `|w^{(D,T)}| ≤ M_w` and `|a_1| λ/(κ τ) ≤ Z`
(`cts:upper-vac`, `ctu:tip-kernel` (2)). -/
theorem ggeoOf_le (D : OuterTipDatum) (T : UpperE10.TipThermalDatum D) (P : CutoffParams)
    {c x Mw Z : ℝ} (hc : 0 < c) (hx : xiStar < x)
    (hMw : |windowCombWeightOf D T P c x| ≤ Mw)
    (hZ : |airyZero 1| * lam c / (kappaComb * langerTau x) ≤ Z) :
    UpperE10.GgeoOf D T P c x ≤ Mw * Real.exp Z := by
  have hw : windowCombWeightOf D T P c x =
      UpperE10.GgeoOf D T P c x *
        Real.exp (epsTip c x - |airyZero 1| * lam c / (kappaComb * langerTau x)) := by
    unfold windowCombWeightOf
    rw [UpperDesign.tip_exponent_eq hc hx]
  have he : UpperE10.GgeoOf D T P c x =
      windowCombWeightOf D T P c x *
        Real.exp (-epsTip c x + |airyZero 1| * lam c / (kappaComb * langerTau x)) := by
    rw [hw, mul_assoc, ← Real.exp_add]; simp
  rw [he]
  have h1 : Real.exp (-epsTip c x + |airyZero 1| * lam c / (kappaComb * langerTau x)) ≤ Real.exp Z := by
    apply Real.exp_le_exp.mpr
    have := epsTip_nonneg hc hx
    linarith only [this, hZ]
  calc windowCombWeightOf D T P c x * Real.exp (-epsTip c x + |airyZero 1| * lam c / (kappaComb * langerTau x))
      ≤ |windowCombWeightOf D T P c x| * Real.exp (-epsTip c x + |airyZero 1| * lam c / (kappaComb * langerTau x)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    _ ≤ Mw * Real.exp Z := mul_le_mul hMw h1 (Real.exp_pos _).le ((abs_nonneg _).trans hMw)

/-- `G_geo <= M_w e^{Z}` when `|w| <= M_w` and `|a_1| λ/(κ τ) <= Z` (`w = G_geo e^{ε_tip - |a_1|λ/(κτ)}`, `ε_tip >= 0`). -/
theorem ggeo_le (P : CutoffParams) {c x Mw Z : ℝ} (hc : 0 < c) (hx : xiStar < x) (hMw : |windowCombWeight P c x| ≤ Mw)
    (hZ : |airyZero 1| * lam c / (kappaComb * langerTau x) ≤ Z) :
    Ggeo P c x ≤ Mw * Real.exp Z := by
  have h := ggeoOf_le virasoroOuterTipDatum UpperE10.virasoroTipThermalDatum P (Mw := Mw) hc hx
    (by rwa [windowCombWeightOf_eq_virasoro_slit virasoroOuterTipDatum UpperE10.virasoroTipThermalDatum P c hx.le]) hZ
  rwa [(UpperE10.GgeoOf_eq_virasoro_slit virasoroOuterTipDatum UpperE10.virasoroTipThermalDatum P c hx.le).2] at h

/-- **General-weight size input at a chart point** (`cts:upper-vac`, `ctu:upper-transfer`):
`a^{(D)} k^{(D)} ≤ C_k λ (v^{(D)})^{-1/2} (v^{(D)})'` with `C_k = 5 √2 M_w e^{2|a_1|} K_R / (4 π κ)`. -/
theorem ak_pointOf (D : UpperDatum) (T : UpperE10.TipThermalDatum D.toOuterTipDatum)
    (P : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) (hδ0 : 0 < delta P c)
    (hδ1 : delta P c ≤ 1 / 4) {Mw CΨ M t1 ψ' KR : ℝ} (hKR : 0 ≤ KR)
    (hRd : Rdel (delta P c) x ≤ KR * (x - xiStar))
    (hMw : |windowCombWeightOf D.toOuterTipDatum T P c x| ≤ Mw)
    (ht1d : HasDerivAt (UpperE1.tauHatOf D.toOuterTipDatum P c) t1 x)
    (hsh : |UpperE1.tauHatOf D.toOuterTipDatum P c x - langerTau x| ≤ CΨ / c)
    (ht1e : t1 = deriv langerTau x * (1 + c⁻¹ * ψ')) (hψ : |ψ'| ≤ M) (hM : M ≤ c / 2)
    (hCΨ : kappaComb * CΨ ≤ c * lam c / 2)
    (hv1 : 1 ≤ kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x) :
    windowCardyDensityOf D c x * (combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x) ≤
      (5 * Real.sqrt 2 * (Mw * Real.exp (2 * |airyZero 1|)) * KR / (4 * π * kappaComb)) * lam c *
        (Real.sqrt (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x))⁻¹ *
          (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P c) x) := by
  have hκ := kappaComb_pos
  have hla := UpperE7.lam_pos' hc
  have hpi := Real.pi_pos
  have hτ := langerTau_pos_of_gt hx
  have hτ'0 : 0 < deriv langerTau x := deriv_langerTau_pos (xiStar_pos.trans hx)
  set τ := langerTau x with hτdef
  set τ' := deriv langerTau x with hτ'def
  have hsd : HasDerivAt (UpperE1.sigmaHatOf D.toOuterTipDatum P c) (t1 / lam c) x :=
    ht1d.div_const (lam c)
  have hdsig : deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P c) x = t1 / lam c := hsd.deriv
  have hψc : |c⁻¹ * ψ'| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc)]
    calc c⁻¹ * |ψ'| ≤ c⁻¹ * (c / 2) := mul_le_mul_of_nonneg_left (hψ.trans hM) (inv_pos.mpr hc).le
      _ = 1 / 2 := by field_simp
  have hτt : τ' ≤ 2 * t1 := by
    rw [ht1e]
    have h1 := (abs_le.mp hψc).1
    nlinarith only [h1, hτ'0]
  have ht1pos : 0 ≤ t1 := by linarith only [hτt, hτ'0]
  set vu : ℝ := kappaComb * τ / lam c with hvudef
  have hvv : kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x ≤ vu + 1 / 2 := by
    have h1 : kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x - vu =
        kappaComb * (UpperE1.tauHatOf D.toOuterTipDatum P c x - τ) / lam c := by
      simp only [hvudef, UpperE1.sigmaHatOf]; field_simp
    have h2 : kappaComb * (UpperE1.tauHatOf D.toOuterTipDatum P c x - τ) / lam c ≤
        kappaComb * (CΨ / c) / lam c := by
      apply div_le_div_of_nonneg_right _ hla.le
      exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hsh) hκ.le
    have h3 : kappaComb * (CΨ / c) / lam c ≤ 1 / 2 := by
      rw [div_le_iff₀ hla]
      have : kappaComb * (CΨ / c) = kappaComb * CΨ / c := by ring
      rw [this, div_le_iff₀ hc]
      linarith only [hCΨ]
    linarith only [h1, h2, h3]
  have hvu12 : 1 / 2 ≤ vu := by linarith only [hv1, hvv]
  have hvu0 : 0 < vu := by linarith only [hvu12]
  have hdens := window_density_unshiftedOf_GgeoOf D T P hc hx
  have hp : windowCardyDensityOf D c x * combAmpOf D.toOuterStripDatum (delta P c) x =
      UpperE10.GgeoOf D.toOuterTipDatum T P c x * (kappaComb * τ' / lam c) / (2 * π * (vu * Real.sqrt vu)) := by
    rw [hdens, hτ'def]
    have : kappaComb * (langerTau x / lam c) = vu := by rw [hvudef, hτdef]; ring
    rw [this, rpow_three_halves' hvu0.le]
  have hpos : 0 ≤ windowCardyDensityOf D c x * combAmpOf D.toOuterStripDatum (delta P c) x :=
    mul_nonneg (UpperA5GxAlg.cdOf_nonneg D hc (xiStar_pos.trans hx))
      (combAmpOf_pos D hδ0 (by linarith only [hδ1]) hx).le
  have hGg0 : 0 ≤ UpperE10.GgeoOf D.toOuterTipDatum T P c x := by
    rw [hp] at hpos
    have hden : 0 < 2 * π * (vu * Real.sqrt vu) := by positivity
    have hnum := (div_nonneg_iff.mp hpos)
    rcases hnum with ⟨h, _⟩ | ⟨_, h⟩
    · have : 0 < kappaComb * τ' / lam c := by positivity
      exact nonneg_of_mul_nonneg_left h this
    · exact absurd h (not_le.mpr hden)
  have hZ : |airyZero 1| * lam c / (kappaComb * τ) ≤ 2 * |airyZero 1| := by
    have h1 : |airyZero 1| * lam c / (kappaComb * τ) = |airyZero 1| / vu := by
      rw [hvudef]; field_simp
    rw [h1, div_le_iff₀ hvu0]
    have : 0 ≤ |airyZero 1| := abs_nonneg _
    nlinarith only [this, hvu12]
  have hGg := ggeoOf_le D.toOuterTipDatum T P hc hx hMw hZ
  have hR0 : 0 ≤ Rdel (delta P c) x := (UpperE1.Rdel_facts (δ := delta P c) hx hδ0 hδ1).1.le
  have hxs : x - xiStar ≤ 5 / 4 * τ := by
    have := langerTau_ge_lin hx.le
    linarith only [this]
  have hfin := ak_abstract (κ := kappaComb) (la := lam c) (τ := τ) (τ' := τ') (t1 := t1)
    (v := kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x) (vu := vu)
    (v' := kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P c) x)
    (Gg := UpperE10.GgeoOf D.toOuterTipDatum T P c x) (Gs := Mw * Real.exp (2 * |airyZero 1|))
    (R := Rdel (delta P c) x) (KR := KR) (xs := x - xiStar)
    (p := windowCardyDensityOf D c x * combAmpOf D.toOuterStripDatum (delta P c) x)
    hκ hla hτ hτt (by rw [hdsig]; ring) rfl hv1 hvv hGg0 hGg hRd hxs hKR hτ'0.le hp
  rw [← mul_assoc]
  exact hfin

/-- **The size input at a chart point.**  `a k <= C_k λ v^{-1/2} v'` with `C_k = 5 √2 M_w e^{2|a_1|} K_R/(4 π κ)`. -/
theorem ak_point (P : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) (hδ0 : 0 < delta P c)
    (hδ1 : delta P c ≤ 1 / 4) {Mw CΨ M t1 ψ' KR : ℝ} (hKR : 0 ≤ KR)
    (hRd : Rdel (delta P c) x ≤ KR * (x - xiStar)) (hMw : |windowCombWeight P c x| ≤ Mw)
    (ht1d : HasDerivAt (tauHat P c) t1 x) (hsh : |tauHat P c x - langerTau x| ≤ CΨ / c)
    (ht1e : t1 = deriv langerTau x * (1 + c⁻¹ * ψ')) (hψ : |ψ'| ≤ M) (hM : M ≤ c / 2)
    (hCΨ : kappaComb * CΨ ≤ c * lam c / 2) (hv1 : 1 ≤ kappaComb * sigmaHat P c x) :
    windowCardyDensity c x * (combAmp (delta P c) x * Rdel (delta P c) x) ≤
      (5 * Real.sqrt 2 * (Mw * Real.exp (2 * |airyZero 1|)) * KR / (4 * π * kappaComb)) * lam c *
        (Real.sqrt (kappaComb * sigmaHat P c x))⁻¹ * (kappaComb * deriv (sigmaHat P c) x) := by
  have heqτ : UpperE1.tauHatOf virasoroOuterTipDatum P c =ᶠ[nhds x] tauHat P c := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact UpperE1.tauHatOf_virasoro P c (le_of_lt hy)
  have heqσ : UpperE1.sigmaHatOf virasoroOuterTipDatum P c =ᶠ[nhds x] sigmaHat P c := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact UpperE1.sigmaHatOf_virasoro P c (le_of_lt hy)
  have h := ak_pointOf virasoroUpperDatum UpperE10.virasoroTipThermalDatum P hc hx hδ0 hδ1 hKR hRd
    (by
      change |windowCombWeightOf virasoroOuterTipDatum UpperE10.virasoroTipThermalDatum P c x| ≤ Mw
      rw [windowCombWeightOf_eq_virasoro_slit virasoroOuterTipDatum UpperE10.virasoroTipThermalDatum P c hx.le]
      exact hMw)
    (ht1d.congr_of_eventuallyEq heqτ)
    (by rw [virasoroUpperDatum_toOuterTipDatum, UpperE1.tauHatOf_virasoro P c hx.le]; exact hsh)
    ht1e hψ hM hCΨ
    (by rw [virasoroUpperDatum_toOuterTipDatum, UpperE1.sigmaHatOf_virasoro P c hx.le]; exact hv1)
  rwa [windowCardyDensityOf_virasoro, virasoroUpperDatum_toOuterStripDatum, combAmpOf_virasoro,
    virasoroUpperDatum_toOuterTipDatum, UpperE1.sigmaHatOf_virasoro P c hx.le, heqσ.deriv_eq] at h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxSize.ggeoOf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ggeoOf_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxSize.ak_pointOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ak_pointOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxSize.ak_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ak_point

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxSize.Rdel_le_lin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rdel_le_lin

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxSize.ak_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ak_abstract

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxSize
