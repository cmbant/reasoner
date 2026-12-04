module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxErr
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxDens
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelX
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Mc
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Quantile
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-! # A5 step (3.2a): `∫_{x_1}^{x_split} (G_x - T) dx = O(c^{-4/3} log c)` on the chart window

Assembles `UpperA5GxErr.gx_T_integral` with the chart window `x ∈ [χ̃(T_1), χ̃(N)]` of `SiteModelOut`: every `x` there is a chart point `χ̃(t)`, `t ∈ [T_1, N]`
(`intermediate_value_Icc`), so `σ̂(x) = s_Ai(t)`, `κ σ̂ >= |a_2|`, `|w(x)| <= M_w <= C`, `σ̂' >= 1/(4λ)` (`window_chart_bounds`) and the size input
`UpperA5GxSize.ak_point` (shift bounds, `chart_deriv`).  The inputs taken as hypotheses (instances of E-contracts, restricted to the clauses used):
the E4 band clause with constant `Cb` for `x >= chi1`, the `ETauReg` two-sided bound with constant `Ct`, `ECsubReg`'s bound `Cs` on `[ξ_*, ξ_* + r0]`, and
`chi1 <= χ̃(T_1)`.  Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxWin

open UpperDesign OuterStrip UpperA5WindowDensity UpperA5ModelCut UpperA5ModelIntegrand UpperE1 UpperE8
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped UpperA5ModelJac UpperA5ModelX
  UpperA5WindowSiteModel UpperA5WindowCombQuad UpperA5ChartDeriv UpperA5ShiftBound UpperA5WindowChart
  UpperA5HatChart UpperA5WindowJ32 UpperA5WindowPhysical UpperA5WindowCardy UpperA5GxErr UpperA5GxSize
  UpperA5GxDens UpperA5WindowJets

/-- **General-weight `∫ (G_x^{(D)} - T^{(D)}) = O(c^{-4/3} log c)` on `[χ̃^{(D)}(T_1), x_split^{(D)}]`**
over `D : UpperDatum` and `T : TipThermalDatum D.toOuterTipDatum` (`cts:upper-vac`, `ctu:upper-transfer`).
Takes directly the three window bounds that `SiteModelOutOf` supplies (`|windowCombWeightOf| ≤ C`,
disc bound `|κ σ̂^{(D)}| < κ τ_0 / (2 λ)`, and chart identity `σ̂^{(D)}(χ̃^{(D)}(t)) = airySite t`). -/
theorem gx_T_windowOf (D : UpperDatum) (T : UpperE10.TipThermalDatum D.toOuterTipDatum)
    {r0 : ℝ} (hr0 : 0 < r0) {τ0 : ℝ} (hτ0 : 0 < τ0) {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hcs : ∀ x ∈ Icc xiStar (xiStar + r0), |D.CsubUp x| ≤ Cs) :
    ∃ rg : ℝ, 0 < rg ∧ ∀ P : UpperParams, P.ν0 ≤ kTip / 10 → P.ν0 ≤ r0 ^ 2 / 24 →
      ∀ rs : ℝ, 0 < rs → rs ≤ rg → ∀ C Cb Ct : ℝ, 0 ≤ C → 0 ≤ Cb → 0 < Ct →
      ∃ K c0 : ℝ, 0 ≤ K ∧ ∀ c : ℝ, c0 ≤ c → ∀ T1 : ℝ, 2 ≤ T1 →
        T1 ≤ (Nsplit P.toCutoffParams c : ℝ) →
        (∀ x : ℝ, xiStar < x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
          |windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x| ≤ C) →
        (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
          |kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x| < kappaComb * τ0 / (2 * lam c)) →
        (∀ t : ℝ, 2 ≤ t → t ≤ (Nsplit P.toCutoffParams c : ℝ) →
          xiStar - rs ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ∧
          chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c ∧
          sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) = airySite t) →
        ∀ Cpre : ℝ → ℝ,
        (∀ x ∈ Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
            (xsplitOf D.toOuterTipDatum P.toCutoffParams c),
          |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
              (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ^ (-(1 / 2) : ℝ)) -
            combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x| ≤
          Cb * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)⁻¹) *
            (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x)) →
        (∀ x ∈ Icc (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c),
          delta P.toCutoffParams c / Ct ≤ sigmaDelta (delta P.toCutoffParams c) (aOfX x) ∧
            sigmaDelta (delta P.toCutoffParams c) (aOfX x) ≤ Ct * delta P.toCutoffParams c) →
        |∫ x in chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1..chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
          (GxOf D P.toCutoffParams c x - windowPhysicalWeightOf D c x *
            (Cpre x * c ^ (1 / 3 : ℝ) * Mker (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)
                (tauReg P.toCutoffParams c (aOfX x)) -
              D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
                windowJ32Main (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)
                  (tauReg P.toCutoffParams c (aOfX x))))| ≤
          K * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨rg, hrg, -, hchart⟩ := window_chart_boundsOf D.toOuterTipDatum
  refine ⟨rg, hrg, fun P hν hνr rs hrs hrsr C Cb Ct hC hCb hCt => ?_⟩
  obtain ⟨c1a, hc1a, hch⟩ := chart_derivOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨CΨ, M, c1s, hCΨ, hM, hc1s, hsh⟩ := shift_boundsOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1x, hc1x, hxs⟩ := xsplit_ltOf D.toOuterTipDatum P.toCutoffParams hν hr0 hνr
  obtain ⟨A, hA, hcd⟩ := cd_leOf D xiStar_pos (X := xiStar + r0) (by linarith only [hr0])
  obtain ⟨KR, hKR, hRd⟩ := Rdel_le_lin
  obtain ⟨Cr, c1r, hCr, hc1r, hcr⟩ := window_cardy_c1Of D xiStar_pos (show xiStar ≤ xiStar + r0 by linarith only [hr0])
  obtain ⟨c2, hc2, hcl⟩ := c_lam_large (2 * kappaComb * CΨ)
  obtain ⟨c1w, hc1w⟩ := Filter.eventually_atTop.1 (hchart rs hrs hrsr P.toCutoffParams hν)
  have hκ := kappaComb_pos
  have hk := kTip_pos
  have hKδ := P.Kδ_pos
  set β : ℝ := 2 ^ (2 / 3 : ℝ) with hβdef
  set k0 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk0def
  set Vb : ℝ := kappaComb * τ0 / 2 with hVbdef
  set Ck : ℝ := 5 * Real.sqrt 2 * (C * Real.exp (2 * |airyZero 1|)) * KR / (4 * π * kappaComb) with hCkdef
  set tm : ℝ := P.Kδ / Ct with htmdef
  set Tm : ℝ := Ct * P.Kδ with hTmdef
  have hCk : 0 ≤ Ck := by positivity
  have htm : 0 < tm := by positivity
  have hTm : 0 ≤ Tm := by positivity
  have hVb : 0 ≤ Vb := by positivity
  set K : ℝ := 2 * (Cb + Cb * (β * Tm) + 2 * Cr) * Ck * Real.sqrt (Vb * k0) +
    8 * A * Cr * Cs * Real.sqrt β * k0 / (kappaComb * (β * tm * Real.sqrt (β * tm))) with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, max (max (max (max c1a c1s) (max c1x c1r)) (max c1w c2))
    (max (max 3 ((8 * P.Kδ) ^ 2 + 1)) (max (2 * M) ((2 * Cb + 1) ^ 3))), hK0, ?_⟩
  intro c hc T1 hT12 hT1N hwC hrad hch17 Cpre hband hτreg
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hca, hcs'⟩, ⟨hcx, hcr'⟩⟩, ⟨hcw, hc2'⟩⟩, ⟨⟨hc3, hcδ⟩, ⟨hc2M, hcCb⟩⟩⟩ := hc
  have hc0 : 0 < c := by linarith only [hc3]
  have hc1 : 1 ≤ c := by linarith only [hc3]
  have hla := UpperE7.lam_pos' hc0
  set N : ℝ := (Nsplit P.toCutoffParams c : ℝ) with hNdef
  obtain ⟨t1, ht1d, hmain⟩ := hch c hca
  obtain ⟨hlo0, hxihi, hN2, -, -, -, -, -, hdersig, hdc, -⟩ := hc1w c hcw
  have hχc : ContinuousOn (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (Icc T1 N) := fun t ht =>
    (hmain t (by linarith only [ht.1, hT12]) ht.2).2.2.continuousAt.continuousWithinAt
  have hmono : MonotoneOn (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (Icc T1 N) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t =>
      (t1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))⁻¹ * (lam c * airySite1 t))
      (convex_Icc T1 N) hχc (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hmain t (by linarith only [ht.1, hT12]) ht.2.le).2.2.hasDerivWithinAt
    · rw [interior_Icc] at ht
      have h1 := (hmain t (by linarith only [ht.1, hT12]) ht.2.le).2.1
      have h2 := airySite1_lower (t := t) (by linarith only [ht.1, hT12])
      have h3 : 0 ≤ 1 / 8 * t ^ (-(1 / 3) : ℝ) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith only [ht.1, hT12]) _)
      have : 0 ≤ airySite1 t := h3.trans h2
      have h4 : 0 < t1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) := by linarith only [h1]
      exact mul_nonneg (inv_nonneg.mpr h4.le) (mul_nonneg hla.le this)
  have hx1ξ : xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1 :=
    (hmain T1 (by linarith only [hT12]) hT1N).1
  have hxh : chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1 ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c N :=
    hmono ⟨le_rfl, hT1N⟩ ⟨hT1N, le_rfl⟩ hT1N
  have hsurj : ∀ x ∈ Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N),
      ∃ t ∈ Icc T1 N, chiTildeOf D.toOuterTipDatum P.toCutoffParams c t = x :=
    fun x hx => intermediate_value_Icc hT1N hχc hx
  have hxsN : xsplitOf D.toOuterTipDatum P.toCutoffParams c = chiTildeOf D.toOuterTipDatum P.toCutoffParams c N := rfl
  have hlo1 : xiStar - rs ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1 := (hch17 T1 hT12 hT1N).1
  have hhiN : chiTildeOf D.toOuterTipDatum P.toCutoffParams c N ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c := hxsN.ge
  have hhr0 : xsplitOf D.toOuterTipDatum P.toCutoffParams c < xiStar + r0 := hxs c hcx
  have hxwin : ∀ x ∈ Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N),
      xiStar < x ∧ xiStar - rs ≤ x ∧ x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c ∧ x < xiStar + r0 := by
    intro x hx
    exact ⟨lt_of_lt_of_le hx1ξ hx.1, hlo1.trans hx.1, hx.2.trans hhiN, lt_of_le_of_lt (hx.2.trans hhiN) hhr0⟩
  have hs2 : kappaComb * airySite 2 = |airyZero 2| := by
    have := airySite_nodes (k := 2) (by norm_num)
    have h2 : airySite 2 = |airyZero 2| / kappaComb := by simpa using this
    rw [h2]; field_simp
  have ha2 : 1 ≤ |airyZero 2| := by
    rw [abs_of_neg (airyZero_neg 2)]
    have := (airyZero_abs_bounds (n := 2) (by norm_num)).1
    have h3 : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    linarith only [this, h3]
  have hv1 : ∀ x ∈ Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N),
      1 ≤ kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hsurj x hx
    have h17 := hch17 t (by linarith only [ht.1, hT12]) ht.2
    rw [h17.2.2]
    have : airySite 2 ≤ airySite t :=
      airySite_monotoneOn (show (2 : ℝ) ∈ Ici 1 by norm_num) (show t ∈ Ici 1 by
        have := ht.1; simp only [mem_Ici]; linarith only [this, hT12]) (by linarith only [ht.1, hT12])
    nlinarith only [this, hs2, ha2, hκ]
  have hδ0 : 0 < delta P.toCutoffParams c := delta_pos P.toCutoffParams (by linarith only [hc3])
  have hδ1 : delta P.toCutoffParams c ≤ 1 / 4 := delta_le_quarter P.toCutoffParams hcδ
  have hlamΨ : 2 * kappaComb * CΨ ≤ c * lam c := hcl c hc2'
  have hσ : ∀ x ∈ Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N),
      HasDerivAt (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
        (deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) x := fun x hx =>
    (hdersig x ⟨hlo1.trans hx.1, hx.2.trans hhiN⟩).1
  have hσm : ∀ x ∈ Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N),
      1 / (4 * lam c) ≤ deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x := fun x hx =>
    (hdersig x ⟨hlo1.trans hx.1, hx.2.trans hhiN⟩).2
  have hσc : ContinuousOn (deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c))
      (Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N)) :=
    hdc.mono (Icc_subset_Icc hlo1 hhiN)
  have hV : kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N) ≤ Vb / lam c := by
    have hb := hrad (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N) (by linarith only [hlo1, hxh]) hhiN
    have hb' := (abs_lt.mp hb).2
    have : Vb / lam c = kappaComb * τ0 / (2 * lam c) := by rw [hVbdef]; field_simp
    rw [this]; exact hb'.le
  have hεs : Cb * (c⁻¹ + c ^ (-(1 / 3) : ℝ)) ≤ 1 := by
    have h1 : 2 * Cb + 1 ≤ c ^ (1 / 3 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hcCb (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
        Real.rpow_one] at this
    have h2 : c ^ (-(1 / 3) : ℝ) = (c ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg hc0.le _
    have h3 : c⁻¹ ≤ c ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have h4 : c ^ (-(1 / 3) : ℝ) ≤ (2 * Cb + 1)⁻¹ := by
      rw [h2]; exact inv_anti₀ (by positivity) h1
    have h5 : Cb * (c⁻¹ + c ^ (-(1 / 3) : ℝ)) ≤ Cb * (2 * (2 * Cb + 1)⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith only [h3, h4]) hCb
    refine h5.trans ?_
    rw [show Cb * (2 * (2 * Cb + 1)⁻¹) = 2 * Cb / (2 * Cb + 1) by field_simp, div_le_one (by positivity)]
    linarith only
  have hcd' : ∀ x ∈ Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N),
      windowCardyDensityOf D c x ≤ A * c ^ (-(1 / 3) : ℝ) := fun x hx =>
    hcd c hc1 x (hxwin x hx).1.le (hxwin x hx).2.2.2.le
  have hcδ' : c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c = P.Kδ * (c ^ (-(2 / 3) : ℝ) * Real.log c) := by
    unfold delta
    have : c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ) = c ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    calc c ^ (1 / 3 : ℝ) * (P.Kδ * c ^ (-1 : ℝ) * Real.log c)
        = P.Kδ * (c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ)) * Real.log c := by ring
      _ = _ := by rw [this]; ring
  have hτ' : ∀ x ∈ Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N),
      tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ tauReg P.toCutoffParams c (aOfX x) ∧
        tauReg P.toCutoffParams c (aOfX x) ≤ Tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) := by
    intro x hx
    obtain ⟨hl, hu⟩ := hτreg x ⟨(hxwin x hx).2.1, (hxwin x hx).2.2.1⟩
    have hc3' : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
    unfold tauReg
    constructor
    · calc tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) = c ^ (1 / 3 : ℝ) * (delta P.toCutoffParams c / Ct) := by
            rw [htmdef, show c ^ (1 / 3 : ℝ) * (delta P.toCutoffParams c / Ct) =
              (c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c) / Ct by ring, hcδ']; ring
        _ ≤ c ^ (1 / 3 : ℝ) * sigmaDelta (delta P.toCutoffParams c) (aOfX x) :=
            mul_le_mul_of_nonneg_left hl hc3'.le
    · calc c ^ (1 / 3 : ℝ) * sigmaDelta (delta P.toCutoffParams c) (aOfX x)
          ≤ c ^ (1 / 3 : ℝ) * (Ct * delta P.toCutoffParams c) := mul_le_mul_of_nonneg_left hu hc3'.le
        _ = Tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) := by
            rw [hTmdef, show c ^ (1 / 3 : ℝ) * (Ct * delta P.toCutoffParams c) =
              Ct * (c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c) by ring, hcδ']; ring
  have hband' : ∀ x ∈ Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N),
      |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
          (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ^ (-(1 / 2) : ℝ)) -
        combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x| ≤
      Cb * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)⁻¹) *
        (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x) := fun x hx =>
    hband x ⟨hx.1, hx.2.trans hhiN⟩
  have hr' : ∀ x ∈ Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N),
      |windowCardyRelativeOf D c x| ≤ Cr / c := fun x hx => by
    have := (hcr c hcr' x ⟨(hxwin x hx).1.le, (hxwin x hx).2.2.2.le⟩).2
    linarith only [this, abs_nonneg (deriv (windowCardyRelativeOf D c) x)]
  have hcsx : ∀ x ∈ Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N),
      |D.CsubUp x| ≤ Cs := fun x hx => hcs x ⟨(hxwin x hx).1.le, (hxwin x hx).2.2.2.le⟩
  have hak : ∀ x ∈ Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N),
      windowCardyDensityOf D c x * (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x) ≤
        Ck * lam c * (Real.sqrt (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))⁻¹ *
          (kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) := by
    intro x hx
    obtain ⟨hxξ, -, hhix, -⟩ := hxwin x hx
    obtain ⟨hΨ, -, hψ⟩ := hsh c hcs' x hxξ
    obtain ⟨ψ', hψM, hψe⟩ := hψ (t1 x) (ht1d x hxξ)
    exact ak_pointOf D T P.toCutoffParams hc0 hxξ hδ0 hδ1 hKR.le (hRd _ x hδ0 hδ1 hxξ) (hwC x hxξ hhix) (ht1d x hxξ) hΨ
      hψe hψM (by linarith only [hc2M]) (by linarith only [hlamΨ]) (hv1 x hx)
  exact gx_T_integralOf D P.toCutoffParams hc3 Cpre hCb hCr.le hA hCk hCs0 htm hTm hVb hx1ξ hxh hδ0 hδ1 hσ hσm hσc hv1
    hV hεs hcd' hτ' hband' hr' hcsx hak

theorem gx_T_window {r0 : ℝ} (hr0 : 0 < r0) {τ0 : ℝ} (hτ0 : 0 < τ0) {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hcs : ∀ x ∈ Icc xiStar (xiStar + r0), |CsubUp x| ≤ Cs) :
    ∃ rg : ℝ, 0 < rg ∧ ∀ P : UpperParams, P.ν0 ≤ kTip / 10 → P.ν0 ≤ r0 ^ 2 / 24 → ∀ rs : ℝ, 0 < rs → rs ≤ rg → ∀ C Cb Ct : ℝ, 0 ≤ C → 0 ≤ Cb → 0 < Ct →
      ∃ K c0 : ℝ, 0 ≤ K ∧ ∀ c : ℝ, c0 ≤ c → ∀ C' d a0 T1 : ℝ, 2 ≤ T1 →
        T1 ≤ (Nsplit P.toCutoffParams c : ℝ) → SiteModelOut τ0 a0 rs C C' P c d →
        chi1 P.toCutoffParams c d ≤ chiTilde P.toCutoffParams c T1 → ∀ Cpre : ℝ → ℝ,
        (∀ x : ℝ, chi1 P.toCutoffParams c d ≤ x → x ≤ xsplit P.toCutoffParams c →
          |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
              (kappaComb * sigmaHat P.toCutoffParams c x) ^ (-(1 / 2) : ℝ)) -
            combAmp (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x| ≤
          Cb * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHat P.toCutoffParams c x)⁻¹) *
            (combAmp (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x)) →
        (∀ x ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c),
          delta P.toCutoffParams c / Ct ≤ sigmaDelta (delta P.toCutoffParams c) (aOfX x) ∧
            sigmaDelta (delta P.toCutoffParams c) (aOfX x) ≤ Ct * delta P.toCutoffParams c) →
        |∫ x in chiTilde P.toCutoffParams c T1..chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
          (Gx P.toCutoffParams c x - windowPhysicalWeight c x *
            (Cpre x * c ^ (1 / 3 : ℝ) * Mker (kappaComb * sigmaHat P.toCutoffParams c x)
                (tauReg P.toCutoffParams c (aOfX x)) -
              CsubUp x * c ^ (-(1 / 3) : ℝ) *
                windowJ32Main (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x))))| ≤
          K * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨rg, hrg, hW⟩ := gx_T_windowOf virasoroUpperDatum UpperE10.virasoroTipThermalDatum hr0 hτ0 hCs0 hcs
  obtain ⟨ρe, hρe, hσeq⟩ := UpperE7.virasoro_tip_window_eq
  refine ⟨min rg (ρe / 2), lt_min hrg (half_pos hρe), fun P hν hνr rs hrs hrsr C Cb Ct hC hCb hCt => ?_⟩
  obtain ⟨K, c0, hK, hG⟩ := hW P hν hνr rs hrs (hrsr.trans (min_le_left _ _)) C Cb Ct hC hCb hCt
  obtain ⟨c1a, hc1a, hch⟩ := chart_deriv P.toCutoffParams hν
  refine ⟨K, max (max c0 c1a) (max (2 / P.ν0 + 1) 1), hK,
    fun c hc C' d a0 T1 hT12 hT1N hout hchi Cpre hband hτreg => ?_⟩
  have hc0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hca : c1a ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcν : 2 / P.ν0 ≤ c := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans hc; linarith
  have hcpos : 0 < c := lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hc)
  have hN1 : (1 / 2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    linarith [(UpperE1.nsplit_ge P.toCutoffParams hcν).1]
  have hxsp : xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c :=
    UpperE1.xsplitOf_virasoro P.toCutoffParams c (UpperE1.chiSh_spec_half P.toCutoffParams hcpos hN1).1.le
  have hct : ∀ t : ℝ, 2 ≤ t → t ≤ (Nsplit P.toCutoffParams c : ℝ) →
      chiTildeOf virasoroOuterTipDatum P.toCutoffParams c t = chiTilde P.toCutoffParams c t := fun t ht2 _ =>
    UpperE1.chiTildeOf_virasoro P.toCutoffParams c t
      (UpperE1.chiSh_spec_half P.toCutoffParams hcpos (by linarith only [ht2])).1.le
  have hσw : ∀ x : ℝ, xiStar - rs ≤ x →
      sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x = sigmaHat P.toCutoffParams c x := fun x hx => by
    unfold sigmaHatOf sigmaHat
    rw [(hσeq P.toCutoffParams c x (by linarith [hrsr.trans (min_le_right _ _), hρe])).1]
  obtain ⟨A', g1, Mw, Km, Kw, mt, W, hMw0, hMwC, -, -, -, hrad, -, hAb, hident, -, -, -, -, -, -, -, hch17, -⟩ := hout
  obtain ⟨t1, -, hmain⟩ := hch c hca
  have hT1ξ : xiStar < chiTilde P.toCutoffParams c T1 := (hmain T1 (by linarith only [hT12]) hT1N).1
  have hxh : chiTilde P.toCutoffParams c T1 ≤ chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ) :=
    (hch17 T1 hT12 hT1N).2.1
  have hwC : ∀ x : ℝ, xiStar < x → x ≤ xsplitOf virasoroOuterTipDatum P.toCutoffParams c →
      |windowCombWeightOf virasoroOuterTipDatum UpperE10.virasoroTipThermalDatum P.toCutoffParams c x| ≤ C := by
    intro x hxξ hhix
    rw [hxsp] at hhix
    rw [windowCombWeightOf_eq_virasoro_slit virasoroOuterTipDatum UpperE10.virasoroTipThermalDatum
      P.toCutoffParams c hxξ.le]
    have hlo : xiStar - rs ≤ x := by linarith only [hxξ, hrs]
    have hb := hrad x hlo hhix
    have hmem : (((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ)) : ℂ) ∈
        Metric.ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hb
    have h1 := hAb _ hmem
    rw [hident x hlo hhix, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.trans hMwC
  have hres := hG c hc0 T1 hT12 hT1N hwC
    (fun x h1 h2 => by rw [virasoroUpperDatum_toOuterTipDatum, hσw x h1]; exact hrad x h1 (hxsp ▸ h2))
    (fun t ht2 htN => by
      rw [virasoroUpperDatum_toOuterTipDatum, hct t ht2 htN, hxsp, hσw _ (hch17 t ht2 htN).1]
      exact ⟨(hch17 t ht2 htN).1, (hch17 t ht2 htN).2.1, (hch17 t ht2 htN).2.2.1⟩)
    Cpre
    (fun x hx => by
      rw [virasoroUpperDatum_toOuterTipDatum, hct T1 hT12 hT1N, hxsp] at hx
      have hxξ : xiStar < x := lt_of_lt_of_le hT1ξ hx.1
      rw [virasoroUpperDatum_toOuterStripDatum, combAmpOf_virasoro,
        virasoroUpperDatum_toOuterTipDatum, sigmaHatOf_virasoro P.toCutoffParams c hxξ.le]
      exact hband x (hchi.trans hx.1) hx.2)
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hxsp])
  rw [virasoroUpperDatum_toOuterTipDatum, hct T1 hT12 hT1N, hct (Nsplit P.toCutoffParams c : ℝ) (by linarith only [hT12, hT1N]) le_rfl] at hres
  have hint : ∫ x in chiTilde P.toCutoffParams c T1..chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
        (GxOf virasoroUpperDatum P.toCutoffParams c x - windowPhysicalWeightOf virasoroUpperDatum c x *
          (Cpre x * c ^ (1 / 3 : ℝ) *
              Mker (kappaComb * sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
            virasoroUpperDatum.CsubUp x * c ^ (-(1 / 3) : ℝ) *
              windowJ32Main (kappaComb * sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x)
                (tauReg P.toCutoffParams c (aOfX x)))) =
      ∫ x in chiTilde P.toCutoffParams c T1..chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
        (Gx P.toCutoffParams c x - windowPhysicalWeight c x *
          (Cpre x * c ^ (1 / 3 : ℝ) * Mker (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
            CsubUp x * c ^ (-(1 / 3) : ℝ) *
              windowJ32Main (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)))) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hxh] at hx
    have hxξ : xiStar ≤ x := (lt_of_lt_of_le hT1ξ hx.1).le
    rw [GxOf_virasoro P.toCutoffParams c hxξ, windowPhysicalWeightOf_virasoro,
      sigmaHatOf_virasoro P.toCutoffParams c hxξ, virasoroUpperDatum_CsubUp]
  rwa [hint] at hres

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxWin.gx_T_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gx_T_windowOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxWin.gx_T_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gx_T_window

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxWin
