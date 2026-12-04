module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatTotal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4A1A2GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTauRegGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4cAll
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfE4b
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-!
# General-weight A5 Hankel-side window estimate (`cts:upper-vac`, `ctu:upper-transfer`)

Assembles the Hankel side of the A5 window term over any `D : UpperDatum` and
`T : TipThermalDatum D.toOuterTipDatum` from the datum contracts `E4Of D`, `E5Of D`,
`ETauRegOf D`, and `ECsubRegOf D` (plus the weight-free Laplace–Airy kernel contracts
`E4cAll`, `E4b`, `E4bLobe`), and instantiates it unconditionally at
`(gwUpperDatum prob, gwTipThermalDatum prob)` for every `prob : FixedWeightProblem`:

* `window_hat_side_of_contracts`: discharges `E4Of D`, `E5Of D`, `ETauRegOf D`, `ECsubRegOf D`,
  `e4cAll`, `e4b`, `e4bLobe`, `amp_jets`, and `cpre_upperOf D` into `window_totalOf D T` and
  `window_split_of_continuousOf D`, producing both the window split and the `C_pre` witness
  satisfying the finite-part clauses together with the `O(c^{-4/3} log c)` Hankel-side comparison;
* `gw_window_hat_side`: unconditional general-weight instantiation at `(gwUpperDatum prob,
  gwTipThermalDatum prob)` discharging `gw_e4`, `gw_e5`, `gw_etauReg`, `gw_ecsubreg`;
* `probW2Q1_window_hat_side` (`w = 2, Q ≡ 1`, where `c₀* > 0`) and
  `probFracMu_window_hat_side` (`w = 1, m = 1, μ = 1/8 < 1/4`).
-/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatGW

open UpperDesign OuterStrip UpperE1 UpperE10
open UpperA5WindowHatSide UpperA5WindowPhysical UpperA5WindowDensity UpperA5ModelJac
open UpperA5HatAssembly UpperA5HatJets UpperA5HatTotal
open FormalResearch.Special FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.GeneralWeight FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Ramped

private def joinR (R₁ R₂ : ParamRange) : ParamRange :=
  ⟨min R₁.ν0max R₂.ν0max, fun ν => max (R₁.Kmin ν) (R₂.Kmin ν), max R₁.CIlin R₂.CIlin, max R₁.n0min R₂.n0min⟩

private theorem joinR_ok0_l {R₁ R₂ : ParamRange} {P₀ : CutoffParams} (h : (joinR R₁ R₂).ok0 P₀) : R₁.ok0 P₀ :=
  ⟨h.1.trans (min_le_left _ _), (le_max_left _ _).trans h.2⟩

private theorem joinR_ok0_r {R₁ R₂ : ParamRange} {P₀ : CutoffParams} (h : (joinR R₁ R₂).ok0 P₀) : R₂.ok0 P₀ :=
  ⟨h.1.trans (min_le_right _ _), (le_max_right _ _).trans h.2⟩

private theorem joinR_ok_l {R₁ R₂ : ParamRange} {P : UpperParams} (h : (joinR R₁ R₂).ok P) : R₁.ok P :=
  ⟨joinR_ok0_l h.1, (add_le_add le_rfl (le_max_left _ _)).trans h.2.1, (le_max_left _ _).trans h.2.2⟩

private theorem joinR_ok_r {R₁ R₂ : ParamRange} {P : UpperParams} (h : (joinR R₁ R₂).ok P) : R₂.ok P :=
  ⟨joinR_ok0_r h.1, (add_le_add le_rfl (le_max_right _ _)).trans h.2.1, (le_max_right _ _).trans h.2.2⟩

/-- **Hankel-side window package over a general `UpperDatum`** (`cts:upper-vac`,
`ctu:upper-transfer`): simultaneously packages the window split `window_split_of_continuousOf D`,
the `E4Of D` amplitude `C_pre` with its `FinitePartWindowOf D` pointwise clauses, and the
`O(c^{-4/3} log c)` comb-vs-hat comparison `window_totalOf D T` (`H2` in `window_of_parts`). -/
def WindowHatSideOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (τ0 T1 : ℝ) : Prop :=
  ∃ rg : ℝ, 0 < rg ∧ ∀ rs : ℝ, 0 < rs → rs ≤ rg →
    ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P₀ : CutoffParams, R.ok0 P₀ →
      ∃ CE KC0 : ℝ, 1 ≤ CE ∧ 0 ≤ KC0 ∧
        ∀ P : UpperParams, P.toCutoffParams = P₀ → R.ok P →
          ∀ Cm : ℝ, 0 ≤ Cm → ∃ K : ℝ, 0 ≤ K ∧
            ∀ D_ : ℝ, 0 < D_ → ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ,
              |d| ≤ D_ * c ^ (-(4 / 3) : ℝ) * Real.log c →
                let lo := xiStar - rs
                let hi := xsplitOf D.toOuterTipDatum P.toCutoffParams c
                ((∫ t in Ioc (c / 3 * lo ^ 2) (c / 3 * hi ^ 2),
                    (envProfile c (h0Of D P c d) t -
                      hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t) * VkerOf D c t) / FcOf D c =
                  (∫ x in lo..hi, windowPhysicalWeightOf D c x * (uProfOf D P c d x * Real.exp (c * Lfun x))) -
                    ∫ x in lo..hi, windowPhysicalWeightOf D c x * (hhatProfOf D P c d x * Real.exp (c * Lfun x))) ∧
                ∃ Cpre : ℝ → ℝ, ContDiff ℝ 1 Cpre ∧ |Cpre xiStar| ≤ KC0 ∧
                  (∀ x ∈ Icc lo hi,
                    0 < Cpre x ∧ |deriv Cpre x| ≤ CE ∧
                    (xiStar ≤ x →
                      |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
                        CE * (delta P.toCutoffParams c + c⁻¹) *
                          (2 * Real.sqrt (2 / (3 * x)) * |(D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|)) ∧
                    (chi1Of D.toOuterTipDatum P.toCutoffParams c d ≤ x →
                      |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
                            (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ^ (-(1 / 2) : ℝ)) -
                          combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x *
                            Rdel (delta P.toCutoffParams c) x| ≤
                        CE * (c⁻¹ + c ^ (-(1 / 3) : ℝ) *
                            (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)⁻¹) *
                          (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x *
                            Rdel (delta P.toCutoffParams c) x))) ∧
                  (∀ S Bmx : ℝ,
                    (∀ x : ℝ, xiStar < x → x ≤ hi →
                      |windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x| ≤ Cm) →
                    (∀ x : ℝ, lo ≤ x → x ≤ hi →
                      |kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x| <
                        kappaComb * τ0 / (2 * lam c)) →
                    (∀ t : ℝ, 2 ≤ t → t ≤ (Nsplit P.toCutoffParams c : ℝ) →
                      lo ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ∧
                      chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ≤ hi ∧
                      sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
                        (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) = airySite t) →
                    chi1Of D.toOuterTipDatum P.toCutoffParams c d ≤
                      chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1 →
                    IntervalIntegrable (GxOf D P.toCutoffParams c) volume
                      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
                      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ)) →
                    |S - ∫ x in chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1..chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
                      GxOf D P.toCutoffParams c x| ≤ Bmx * (c ^ (-(4 / 3) : ℝ) * Real.log c) →
                    |S +
                      (∫ x in lo..hi, windowPhysicalWeightOf D c x *
                        (-hhatProfOf D P c d x * Real.exp (c * Lfun x))) -
                      ∫ x in lo..hi, windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ) *
                        gfin (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)| ≤
                      (K + Bmx) * (c ^ (-(4 / 3) : ℝ) * Real.log c))

/-- **Hankel side of the A5 window term from the datum contracts** (`cts:upper-vac`,
`ctu:upper-transfer`): given `E4Of D`, `E5Of D`, `ETauRegOf D`, and `ECsubRegOf D`, discharges
all Hankel-side contracts into `WindowHatSideOf D T τ0 T1`. -/
theorem window_hat_side_of_contracts (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (h4 : E4Of D) (h5 : E5Of D) (hτ : ETauRegOf D) (hcs : ECsubRegOf D)
    {τ0 T1 : ℝ} (hτ0 : 0 < τ0) (hT1 : 2 ≤ T1) :
    WindowHatSideOf D T τ0 T1 := by
  obtain ⟨r0c, Cs, hr0c, hCs, hcsC2, hcsb⟩ := hcs
  obtain ⟨rt, Ka, K1, hrt, hKa, hK1, hamp⟩ := amp_jets
  obtain ⟨L, hL, hcpre⟩ := UpperA4Neg.cpre_upperOf D
  obtain ⟨r4, hr4, h4s⟩ := h4
  obtain ⟨rτ, hrτ, hτs⟩ := hτ
  obtain ⟨r5, hr5, h5s⟩ := h5
  set r0 : ℝ := min (min r0c 1) (rt / 2) with hr0def
  have hr0 : 0 < r0 := lt_min (lt_min hr0c one_pos) (by positivity)
  have hr01 : r0 ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hr0rt : r0 ≤ rt / 2 := min_le_right _ _
  have hr0c' : r0 ≤ r0c := (min_le_left _ _).trans (min_le_left _ _)
  have hcs' : ∀ x ∈ Icc (xiStar - r0) (xiStar + r0), |D.CsubUp x| ≤ Cs := fun x hx =>
    (hcsb x ⟨by linarith only [hx.1, hr0c'], by linarith only [hx.2, hr0c']⟩).1
  have hcsc' : ContinuousOn D.CsubUp (Icc (xiStar - r0) (xiStar + r0)) :=
    hcsC2.continuousOn.mono (Icc_subset_Icc (by linarith only [hr0c']) (by linarith only [hr0c']))
  obtain ⟨rgW, hrgW, hW⟩ := window_totalOf D T UpperDesign.e4cAll e4b
    UpperDesign.e4bLobe hr0 hr01 hr0rt hKa hK1 hamp hτ0 hCs.le hcs' hcsc'
  have hξp := xiStar_pos
  refine ⟨min (min (min rgW r4) (min rτ r5)) (xiStar / 2),
    lt_min (lt_min (lt_min hrgW hr4) (lt_min hrτ hr5)) (by positivity), fun rs hrs hrsr => ?_⟩
  have hrsξ : rs ≤ xiStar / 2 := hrsr.trans (min_le_right _ _)
  have hrsr' := hrsr.trans (min_le_left _ _)
  have hrsW : rs ≤ rgW := hrsr'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrs4 : rs ≤ r4 := hrsr'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrsτ : rs ≤ rτ := hrsr'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrs5 : rs ≤ r5 := hrsr'.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R4, hR4, h4P⟩ := h4s rs hrs hrs4
  obtain ⟨Rτ, hRτ, hτP⟩ := hτs rs hrs hrsτ
  obtain ⟨R5, hR5, h5P⟩ := h5s rs hrs hrs5
  have hk := kTip_pos
  let Rx : ParamRange := ⟨min (kTip / 10) (r0 ^ 2 / 24), fun _ => 0, 0, 0⟩
  have hRx : 0 < Rx.ν0max := lt_min (by positivity) (by positivity)
  refine ⟨joinR (joinR R4 Rτ) (joinR R5 Rx), lt_min (lt_min hR4 hRτ) (lt_min hR5 hRx), fun P₀ hP₀ => ?_⟩
  have hP₀x : Rx.ok0 P₀ := joinR_ok0_r (joinR_ok0_r hP₀)
  have hP₀5 : R5.ok0 P₀ := joinR_ok0_l (joinR_ok0_r hP₀)
  have hP₀4 : R4.ok0 P₀ := joinR_ok0_l (joinR_ok0_l hP₀)
  have hP₀τ : Rτ.ok0 P₀ := joinR_ok0_r (joinR_ok0_l hP₀)
  obtain ⟨CE, hCE, h4P'⟩ := h4P P₀ hP₀4
  obtain ⟨Ct, hCt, hτP'⟩ := hτP P₀ hP₀τ
  obtain ⟨C5, hC5, h5P'⟩ := h5P P₀ hP₀5
  have hν₁ : P₀.ν0 ≤ kTip / 10 := hP₀x.1.trans (min_le_left _ _)
  obtain ⟨rxs, hrxs, cg, hcg1, hgap⟩ := xsplit_geOf D.toOuterTipDatum P₀ hν₁
  have hKC0 : 0 ≤ (1 + 2 * CE) * (2 * Real.sqrt (2 / (3 * xiStar)) * L) := by
    have : 0 ≤ CE := zero_le_one.trans hCE
    positivity
  refine ⟨CE, (1 + 2 * CE) * (2 * Real.sqrt (2 / (3 * xiStar)) * L), hCE, hKC0, fun P hP hPR Cm hCm => ?_⟩
  have hPx : Rx.ok P := joinR_ok_r (joinR_ok_r hPR)
  have hP5 : R5.ok P := joinR_ok_l (joinR_ok_r hPR)
  have hP4 : R4.ok P := joinR_ok_l (joinR_ok_l hPR)
  have hPτ : Rτ.ok P := joinR_ok_r (joinR_ok_l hPR)
  have hν0 : P.ν0 ≤ min (kTip / 10) (r0 ^ 2 / 24) := hP ▸ hP₀x.1
  have hνk : P.ν0 ≤ kTip / 10 := hν0.trans (min_le_left _ _)
  have hνr : P.ν0 ≤ r0 ^ 2 / 24 := hν0.trans (min_le_right _ _)
  obtain ⟨K, c0t, hK, hWt⟩ := hW P hνk hνr T1 hT1 rs hrs hrsW CE Cm Ct
    ((1 + 2 * CE) * (2 * Real.sqrt (2 / (3 * xiStar)) * L)) hCE hCm (zero_lt_one.trans_le hCt) hKC0
  refine ⟨K, hK, fun D_ hD => ?_⟩
  obtain ⟨c04', h4c⟩ := h4P' P hP hP4 D_ hD
  obtain ⟨c0τ, hτc⟩ := hτP' P hP hPτ D_ hD
  obtain ⟨c05, h5c⟩ := h5P' P hP hP5 D_ hD
  refine ⟨max (max (max c0t c04') (max c0τ c05)) (max (max cg ((16 * P.Kδ) ^ 2 + 1)) (2 * T1 / P.toCutoffParams.ν0)),
    fun c hc d hd => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hc0t, hc04'⟩, ⟨hc0τ, hc05⟩⟩, ⟨⟨hcg, hcK⟩, hcT⟩⟩ := hc
  have hν0pos := P.toCutoffParams.ν0_pos
  have hc2 : 2 / P.toCutoffParams.ν0 ≤ c := le_trans (div_le_div_of_nonneg_right (by linarith only [hT1]) hν0pos.le) hcT
  have hT1N : T1 ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have hNge := nsplit_ge P.toCutoffParams hc2
    have : 2 * T1 ≤ c * P.toCutoffParams.ν0 := by rwa [div_le_iff₀ hν0pos] at hcT
    nlinarith only [hNge.2, this]
  have hc1 : 1 ≤ c := by nlinarith only [hcK, sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith only [hc1]
  have hc1' : 1 < c := by
    have hKδ := P.Kδ_pos
    have : 0 < (16 * P.Kδ) ^ 2 := by positivity
    linarith only [hcK, this]
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ4 := delta_lt_quarter P.toCutoffParams hcK
  obtain ⟨Cpre, B1, hCp, hB1, hE4⟩ := h4c c hc04' d hd
  obtain ⟨hsd, hτC2, hτder⟩ := hτc c hc0τ d hd
  obtain ⟨C5', -, -, henv, hhank, -⟩ := h5c c hc05 d hd
  have hglim : xiStar + rxs ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c := hP ▸ hgap c hcg
  have hlo0 : 0 < xiStar - rs := by linarith only [hrsξ, hξp]
  have hlh : xiStar - rs ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c := by linarith only [hglim, hrxs, hrs]
  have hξwin : xiStar ∈ Icc (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c) :=
    ⟨by linarith only [hrs], by linarith only [hglim, hrxs]⟩
  have hpt : ∀ x ∈ Icc (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c), _ :=
    fun x hx => hE4 x hx.1 hx.2
  have hCpK : |Cpre xiStar| ≤ (1 + 2 * CE) * (2 * Real.sqrt (2 / (3 * xiStar)) * L) := by
    have hpos0 := (hpt xiStar hξwin).1
    have hcp := hcpre Cpre CE (delta P.toCutoffParams c) c xiStar 0 hCp (by linarith only [hCE]) hδ0.le
      (by linarith only [hδ4]) hc1 le_rfl (by simp) (fun y hy => by
        have : y = xiStar := le_antisymm hy.2 hy.1
        subst this; exact (hpt _ hξwin).2.1) ((hpt xiStar hξwin).2.2.2.1 le_rfl)
    rw [abs_of_pos hpos0]
    linarith only [hcp]
  have hhat : ContinuousOn (hhatProfOf D P c d)
      (Icc (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) := by
    refine hhank.comp (by fun_prop : ContinuousOn (fun x : ℝ => c * x ^ 2 / 3) _) (fun x hx => ?_)
    show 0 ≤ c * x ^ 2 / 3
    have := hlo0.trans_le hx.1
    positivity
  refine ⟨window_split_of_continuousOf D P hc0 hlo0 hlh henv hhank, Cpre, hCp, hCpK,
    fun x hx => ⟨(hpt x hx).1, (hpt x hx).2.1, (hpt x hx).2.2.2.1, (hpt x hx).2.2.2.2.1⟩,
    fun S Bmx hwC hrad hwin hchi hGint hSum => ?_⟩
  have hlo1 : xiStar - rs ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1 := (hwin T1 hT1 hT1N).1
  exact hWt c hc0t d S Bmx hwC hrad hwin hGint hSum Cpre B1 hCp hB1 hCpK
    (fun x hx => ⟨(hpt x hx).2.1, (hpt x hx).2.2.1⟩) hτC2 (fun x hx => (hτder x hx).1) hsd hhat
    (fun x hx hv => (hpt x hx).2.2.2.2.2.1 hv)
    (fun x hx hv => (hpt x hx).2.2.2.2.2.2 hv)
    (fun x hx => (hpt x ⟨by linarith only [hlo1, hx.1], hx.2⟩).2.2.2.2.1 (hchi.trans hx.1))

/-- **Unconditional Hankel side of the A5 window term at general fixed weight** (`cts:upper-vac`,
`ctu:upper-transfer`): instantiates `window_hat_side_of_contracts` at `(gwUpperDatum prob,
gwTipThermalDatum prob)` from `gw_e4`, `gw_e5`, `gw_etauReg`, and `gw_ecsubreg` for every
`prob : FixedWeightProblem`. -/
theorem gw_window_hat_side (prob : FixedWeightProblem) {τ0 T1 : ℝ} (hτ0 : 0 < τ0) (hT1 : 2 ≤ T1) :
    WindowHatSideOf (gwUpperDatum prob) (gwTipThermalDatum prob) τ0 T1 :=
  window_hat_side_of_contracts (gwUpperDatum prob) (gwTipThermalDatum prob)
    (UpperE4A1A2GW.gw_e4 prob) (UpperE6GW.gw_e5 prob) (gw_etauReg prob) (UpperE8GW.gw_ecsubreg prob)
    hτ0 hT1

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): unconditional Hankel side of the A5 window term. -/
theorem probW2Q1_window_hat_side {τ0 T1 : ℝ} (hτ0 : 0 < τ0) (hT1 : 2 ≤ T1) :
    WindowHatSideOf (gwUpperDatum probW2Q1) (gwTipThermalDatum probW2Q1) τ0 T1 :=
  gw_window_hat_side probW2Q1 hτ0 hT1

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional Hankel side of the A5 window term. -/
theorem probFracMu_window_hat_side {τ0 T1 : ℝ} (hτ0 : 0 < τ0) (hT1 : 2 ≤ T1) :
    WindowHatSideOf (gwUpperDatum probFracMu) (gwTipThermalDatum probFracMu) τ0 T1 :=
  gw_window_hat_side probFracMu hτ0 hT1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatGW.window_hat_side_of_contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_hat_side_of_contracts

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatGW.gw_window_hat_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_window_hat_side

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatGW.probW2Q1_window_hat_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_window_hat_side

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatGW.probFracMu_window_hat_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_window_hat_side

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatGW
