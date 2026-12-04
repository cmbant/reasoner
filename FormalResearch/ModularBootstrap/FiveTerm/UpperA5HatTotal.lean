module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatWin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxWin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Chi1Le

/-! # A5 step (3b): the comb side against the hat side on the chart window

`window_total`: with `Σ = ∑_{n ∈ [2, N]} wCW(χ̃_n) Π_n` (the comb side), `hX = pw (-ĥ e^{cL})` (the E4 hat side) and `Lg = pw C_pre c^{1/3} g(κ σ̂)`,
`|Σ + ∫_{x_-}^{x_split} hX - ∫_{x_-}^{x_split} Lg| ≤ (K + C' + K_x C C') c^{-4/3} log c`,
the sum of `window_remainder_window` (the E4 remainder), `T_small` (the part of `T` below `χ̃(T_1)`), `gx_T_window` (`G_x - T` above it) and `model_to_x`
(`Σ` against `∫ G_x`).  Inputs: the E4 data (`C_pre`, `B_1`, the three clauses), `ETauReg`, `ECsubReg`, `E4b`, `E4bLobe`, `E4cAll` and a `SiteModelOut` witness.
Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatTotal

open UpperDesign OuterStrip UpperA5WindowChart UpperA5HatChart UpperA5WindowHatSide UpperA5WindowPhysical
  UpperA5WindowDensity UpperA5HatAssembly UpperA5WindowJ32 UpperA5WindowLaplace UpperE1 UpperA5WindowSiteModel
  UpperA5ModelJac UpperA5ModelX UpperA5WindowCombQuad UpperA5Chi1Le UpperA5ChartDeriv UpperA5HatWin UpperA5GxWin
  UpperA5HatComb FormalResearch.Special

/-- **General-weight comb side against the Hankel hat side on the chart window** over
`D : UpperDatum` and `T : TipThermalDatum D.toOuterTipDatum` (`cts:upper-vac`, `ctu:upper-transfer`):
combines `window_remainder_windowOf`, `T_small`, `gx_T_windowOf`, and an abstract comb-sum-to-`GxOf`
estimate `|S - ∫_{χ̃^{(D)}(T_1)}^{x_split^{(D)}} G_x^{(D)}| ≤ B_mx c^{-4/3} log c`. -/
theorem window_totalOf (D : UpperDatum) (T : UpperE10.TipThermalDatum D.toOuterTipDatum)
    (h : E4cAll) (h4b : E4b) (h4bL : E4bLobe)
    {r0 : ℝ} (hr0 : 0 < r0) (hr01 : r0 ≤ 1)
    {rt Ka K1 : ℝ} (hr0rt : r0 ≤ rt / 2) (hKa : 0 ≤ Ka) (hK1 : 0 ≤ K1)
    (hamp : ∀ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 → ∀ M x : ℝ, |x - xiStar| < rt → |B1 (aOfX x)| ≤ M →
      |deriv B1 (aOfX x)| ≤ M →
      HasDerivAt (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y))
        (deriv (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) x) x ∧
      |4 * π * Real.sqrt (2 * π / (3 * x)) * B1 (aOfX x)| ≤ Ka * M ∧
      |deriv (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) x| ≤ K1 * M)
    {τ0 : ℝ} (hτ0 : 0 < τ0) {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hcs : ∀ x ∈ Icc (xiStar - r0) (xiStar + r0), |D.CsubUp x| ≤ Cs)
    (hcsc : ContinuousOn D.CsubUp (Icc (xiStar - r0) (xiStar + r0))) :
    ∃ rg : ℝ, 0 < rg ∧ ∀ P : UpperParams, P.ν0 ≤ kTip / 10 → P.ν0 ≤ r0 ^ 2 / 24 →
      ∀ T1 : ℝ, 2 ≤ T1 →
      ∀ rs : ℝ, 0 < rs → rs ≤ rg → ∀ C Cm Ct KC0 : ℝ, 1 ≤ C → 0 ≤ Cm → 0 < Ct → 0 ≤ KC0 →
      ∃ K c0 : ℝ, 0 ≤ K ∧ ∀ c : ℝ, c0 ≤ c → ∀ d S Bmx : ℝ,
        (∀ x : ℝ, xiStar < x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
          |windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x| ≤ Cm) →
        (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
          |kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x| < kappaComb * τ0 / (2 * lam c)) →
        (∀ t : ℝ, 2 ≤ t → t ≤ (Nsplit P.toCutoffParams c : ℝ) →
          xiStar - rs ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ∧
          chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c ∧
          sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) = airySite t) →
        IntervalIntegrable (GxOf D P.toCutoffParams c) volume
          (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
          (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ)) →
        |S - ∫ x in chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1..chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
          GxOf D P.toCutoffParams c x| ≤ Bmx * (c ^ (-(4 / 3) : ℝ) * Real.log c) →
        ∀ Cpre B1 : ℝ → ℝ, ContDiff ℝ 1 Cpre → ContDiff ℝ 1 B1 →
        |Cpre xiStar| ≤ KC0 →
        (∀ x ∈ Icc (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c),
          |deriv Cpre x| ≤ C ∧ |B1 (aOfX x)| + |deriv B1 (aOfX x)| ≤ C * c ^ (-(2 / 3) : ℝ)) →
        ContDiffOn ℝ 2 (fun x => tauReg P.toCutoffParams c (aOfX x))
          (Icc (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) →
        (∀ x ∈ Icc (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c),
          |derivWithin (fun x => tauReg P.toCutoffParams c (aOfX x))
            (Icc (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) x| ≤ Ct * c ^ (-(2 / 3) : ℝ) * Real.log c) →
        (∀ x ∈ Icc (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c),
          delta P.toCutoffParams c / Ct ≤ sigmaDelta (delta P.toCutoffParams c) (aOfX x) ∧
            sigmaDelta (delta P.toCutoffParams c) (aOfX x) ≤ Ct * delta P.toCutoffParams c) →
        ContinuousOn (hhatProfOf D P c d) (Icc (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) →
        (∀ x ∈ Icc (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c),
          -1 < kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x →
          |windowEtildeOf D P c d Cpre B1 x| ≤
            C * (c ^ (-(2 / 3) : ℝ) * (1 + max (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
              c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) 0) ^ (1 / 2 : ℝ) *
                Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c (aOfX x) *
                  max (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) 0)))) →
        (∀ x ∈ Icc (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c),
          kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x ≤ -1 →
          |windowEtildeOf D P c d Cpre B1 x| ≤
            C * (c ^ (-(2 / 3) : ℝ) *
                Real.exp (-(|kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x| ^ (3 / 2 : ℝ) / C)) + c ^ (-(3 / 2) : ℝ))) →
        (∀ x ∈ Icc (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
            (xsplitOf D.toOuterTipDatum P.toCutoffParams c),
          |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
              (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ^ (-(1 / 2) : ℝ)) -
            combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x| ≤
          C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)⁻¹) *
            (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x)) →
        |S +
          (∫ x in (xiStar - rs)..(xsplitOf D.toOuterTipDatum P.toCutoffParams c),
            windowPhysicalWeightOf D c x * (-hhatProfOf D P c d x * Real.exp (c * Lfun x))) -
          ∫ x in (xiStar - rs)..(xsplitOf D.toOuterTipDatum P.toCutoffParams c),
            windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ) *
              gfin (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)| ≤
        (K + Bmx) * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨rg1, hrg1, h1⟩ := window_remainder_windowOf D h h4b h4bL hr0 hr01 hr0rt hKa hK1 hamp hτ0 hCs0 hcs hcsc
  obtain ⟨rg2, hrg2, h2⟩ := gx_T_windowOf D T hr0 hτ0 hCs0 (fun x hx => hcs x ⟨by linarith only [hx.1, hr0], hx.2⟩)
  refine ⟨min rg1 rg2, lt_min hrg1 hrg2, fun P hν hνr T1 hT12 rs hrs hrsr C Cm Ct KC0 hC hCm hCt hKC0 => ?_⟩
  have hV1 : 0 ≤ kappaComb * airySite T1 := by
    have := airySite_gt (a := T1) (by linarith only [hT12])
    have := kappaComb_pos
    positivity
  have hν0 := P.toCutoffParams.ν0_pos
  obtain ⟨K1', K2', c01, hK1', hK2', hR1⟩ := h1 P hν hνr _ hV1 rs hrs (hrsr.trans (min_le_left _ _)) C Ct KC0 hC hCt hKC0
  obtain ⟨K3, c03, hK3, hG⟩ := h2 P hν hνr rs hrs (hrsr.trans (min_le_right _ _)) Cm C Ct hCm (by linarith only [hC]) hCt
  refine ⟨K1' + K2' + K3, max (max c01 c03) (2 * T1 / P.toCutoffParams.ν0), by positivity,
    fun c hc d S Bmx hwC hrad hwin hGint hSum Cpre B1 hCpC hB1C hCpK hCB hτC2 hτreg hτs hhat hE1 hE2 hband => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc01, hc03⟩, hcT⟩ := hc
  have hc2 : 2 / P.toCutoffParams.ν0 ≤ c := by
    refine le_trans ?_ hcT
    exact div_le_div_of_nonneg_right (by linarith only [hT12]) hν0.le
  have hNge := nsplit_ge P.toCutoffParams hc2
  have hT1N : T1 ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have : 2 * T1 ≤ c * P.toCutoffParams.ν0 := by rwa [div_le_iff₀ hν0] at hcT
    nlinarith only [hNge.2, this]
  obtain ⟨hxi, hxs, hσT1⟩ := hwin T1 hT12 hT1N
  have hvT1 : kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1) = kappaComb * airySite T1 := by
    rw [hσT1]
  obtain ⟨⟨hRint, hRbd⟩, hTs, hhXi, hLgi⟩ := hR1 c hc01 d Cpre B1 hCpC hB1C hCpK hCB hrad hτC2 hτreg hτs hhat hE1 hE2
  have hGT := hG c hc03 T1 hT12 hT1N hwC hrad hwin Cpre hband hτs
  have hhi : xsplitOf D.toOuterTipDatum P.toCutoffParams c =
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ) := rfl
  have hvpos : 0 ≤ kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1) := by
    rw [hvT1]; exact hV1
  have hTs' := hTs _ hxi hxs hvpos (hvT1 ▸ le_rfl)
  have hTint : IntervalIntegrable (fun x => windowPhysicalWeightOf D c x * (Cpre x * c ^ (1 / 3 : ℝ) *
        Mker (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
      D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
        windowJ32Main (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)
          (tauReg P.toCutoffParams c (aOfX x))))
      volume (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c) := by
    refine ((hRint.sub hhXi).add hLgi).congr (fun x _ => ?_)
    ring
  have hmain' := comb_abstract (lo := xiStar - rs) (x1 := chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
    (hi := xsplitOf D.toOuterTipDatum P.toCutoffParams c) hxi hxs
    (hX := fun x => windowPhysicalWeightOf D c x * (-hhatProfOf D P c d x * Real.exp (c * Lfun x)))
    (Lg := fun x => windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ) *
      gfin (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))
    (Tf := fun x => windowPhysicalWeightOf D c x * (Cpre x * c ^ (1 / 3 : ℝ) *
        Mker (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
      D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
        windowJ32Main (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)
          (tauReg P.toCutoffParams c (aOfX x))))
    (Rp := fun x => windowPhysicalWeightOf D c x * (-hhatProfOf D P c d x * Real.exp (c * Lfun x)) -
            windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ) *
              gfin (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) +
            windowPhysicalWeightOf D c x * (Cpre x * c ^ (1 / 3 : ℝ) *
                Mker (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
              D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
                windowJ32Main (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)
                  (tauReg P.toCutoffParams c (aOfX x))))
    (Gx := GxOf D P.toCutoffParams c) (fun x _ => rfl) hhXi hLgi hTint hGint hRbd hTs' hGT hSum
  have e : K1' * (c ^ (-(4 / 3) : ℝ) * Real.log c) + K2' * (c ^ (-(4 / 3) : ℝ) * Real.log c) +
      K3 * (c ^ (-(4 / 3) : ℝ) * Real.log c) + Bmx * (c ^ (-(4 / 3) : ℝ) * Real.log c) =
      (K1' + K2' + K3 + Bmx) * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by ring
  rw [e] at hmain'
  exact hmain'

theorem window_total (h : E4cAll) (h4b : E4b) (h4bL : E4bLobe)
    {r0 : ℝ} (hr0 : 0 < r0) (hr01 : r0 ≤ 1)
    {rt Ka K1 : ℝ} (hr0rt : r0 ≤ rt / 2) (hKa : 0 ≤ Ka) (hK1 : 0 ≤ K1)
    (hamp : ∀ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 → ∀ M x : ℝ, |x - xiStar| < rt → |B1 (aOfX x)| ≤ M →
      |deriv B1 (aOfX x)| ≤ M →
      HasDerivAt (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y))
        (deriv (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) x) x ∧
      |4 * π * Real.sqrt (2 * π / (3 * x)) * B1 (aOfX x)| ≤ Ka * M ∧
      |deriv (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) x| ≤ K1 * M)
    {τ0 : ℝ} (hτ0 : 0 < τ0) (a0 : ℝ) {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hcs : ∀ x ∈ Icc (xiStar - r0) (xiStar + r0), |CsubUp x| ≤ Cs)
    (hcsc : ContinuousOn CsubUp (Icc (xiStar - r0) (xiStar + r0))) :
    ∃ rg : ℝ, 0 < rg ∧ ∀ P : UpperParams, P.ν0 ≤ kTip / 10 → P.ν0 ≤ r0 ^ 2 / 24 →
      ∀ rs : ℝ, 0 < rs → rs ≤ rg → ∀ C Cm Ct KC0 : ℝ, 1 ≤ C → 0 ≤ Cm → 0 < Ct → 0 ≤ KC0 →
      ∃ K Kx c0 : ℝ, 0 ≤ K ∧ 0 ≤ Kx ∧ ∀ c : ℝ, c0 ≤ c → ∀ C' d : ℝ, |d| ≤ 1 / 100 →
        SiteModelOut τ0 a0 rs Cm C' P c d → ∀ Cpre B1 : ℝ → ℝ, ContDiff ℝ 1 Cpre → ContDiff ℝ 1 B1 →
        |Cpre xiStar| ≤ KC0 →
        (∀ x ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c),
          |deriv Cpre x| ≤ C ∧ |B1 (aOfX x)| + |deriv B1 (aOfX x)| ≤ C * c ^ (-(2 / 3) : ℝ)) →
        ContDiffOn ℝ 2 (fun x => tauReg P.toCutoffParams c (aOfX x))
          (Icc (xiStar - rs) (xsplit P.toCutoffParams c)) →
        (∀ x ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c),
          |derivWithin (fun x => tauReg P.toCutoffParams c (aOfX x))
            (Icc (xiStar - rs) (xsplit P.toCutoffParams c)) x| ≤ Ct * c ^ (-(2 / 3) : ℝ) * Real.log c) →
        (∀ x ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c),
          delta P.toCutoffParams c / Ct ≤ sigmaDelta (delta P.toCutoffParams c) (aOfX x) ∧
            sigmaDelta (delta P.toCutoffParams c) (aOfX x) ≤ Ct * delta P.toCutoffParams c) →
        ContinuousOn (hhatProf P c d) (Icc (xiStar - rs) (xsplit P.toCutoffParams c)) →
        (∀ x ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c), -1 < kappaComb * sigmaHat P.toCutoffParams c x →
          |windowEtilde P c d Cpre B1 x| ≤
            C * (c ^ (-(2 / 3) : ℝ) * (1 + max (kappaComb * sigmaHat P.toCutoffParams c x) 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
              c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max (kappaComb * sigmaHat P.toCutoffParams c x) 0) ^ (1 / 2 : ℝ) *
                Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c (aOfX x) *
                  max (kappaComb * sigmaHat P.toCutoffParams c x) 0)))) →
        (∀ x ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c), kappaComb * sigmaHat P.toCutoffParams c x ≤ -1 →
          |windowEtilde P c d Cpre B1 x| ≤
            C * (c ^ (-(2 / 3) : ℝ) *
                Real.exp (-(|kappaComb * sigmaHat P.toCutoffParams c x| ^ (3 / 2 : ℝ) / C)) + c ^ (-(3 / 2) : ℝ))) →
        (∀ x : ℝ, chi1 P.toCutoffParams c d ≤ x → x ≤ xsplit P.toCutoffParams c →
          |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
              (kappaComb * sigmaHat P.toCutoffParams c x) ^ (-(1 / 2) : ℝ)) -
            combAmp (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x| ≤
          C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHat P.toCutoffParams c x)⁻¹) *
            (combAmp (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x)) →
        |(∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
            windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) * Pi0 P c n) +
          (∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
            windowPhysicalWeight c x * (-hhatProf P c d x * Real.exp (c * Lfun x))) -
          ∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
            windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ) * gfin (kappaComb * sigmaHat P.toCutoffParams c x)| ≤
        (K + C' + Kx * (Cm * C')) * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨rg, hrg, hT⟩ := window_totalOf virasoroUpperDatum UpperE10.virasoroTipThermalDatum h h4b h4bL hr0 hr01 hr0rt
    hKa hK1 hamp hτ0 hCs0 hcs hcsc
  obtain ⟨ρe, hρe, hσeq⟩ := UpperE7.virasoro_tip_window_eq
  refine ⟨min rg (ρe / 2), lt_min hrg (half_pos hρe), fun P hν hνr rs hrs hrsr C Cm Ct KC0 hC hCm hCt hKC0 => ?_⟩
  obtain ⟨T1, Kx, c0x, hT12, hKx, hmx⟩ := model_to_x hτ0 a0 P hν
  obtain ⟨K, c0t, hK, hTot⟩ := hT P hν hνr T1 hT12 rs hrs (hrsr.trans (min_le_left _ _)) C Cm Ct KC0 hC hCm hCt hKC0
  obtain ⟨c1c, hc1c, hch1⟩ := chi1_le_chiTilde P
  obtain ⟨c1a, hc1a, hch⟩ := chart_deriv P.toCutoffParams hν
  obtain ⟨c1m, _, hm⟩ := UpperE1.mid_point P.toCutoffParams hν
  have hν0 := P.toCutoffParams.ν0_pos
  refine ⟨K, Kx, max (max (max c0t c0x) (max c1c c1a)) (max c1m (max (2 * T1 / P.toCutoffParams.ν0) 1)), hK, hKx,
    fun c hc C' d hd hout Cpre B1 hCpC hB1C hCpK hCB hτC2 hτreg hτs hhat hE1 hE2 hband => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hc0t, hc0x⟩, ⟨hc1c', hc1a'⟩⟩, ⟨hcm, hcT, hc1⟩⟩ := hc
  have hcpos : 0 < c := lt_of_lt_of_le one_pos hc1
  have hc2 : 2 / P.toCutoffParams.ν0 ≤ c := by
    refine le_trans ?_ hcT
    exact div_le_div_of_nonneg_right (by linarith only [hT12]) hν0.le
  have hNge := nsplit_ge P.toCutoffParams hc2
  have hT1N : T1 ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have : 2 * T1 ≤ c * P.toCutoffParams.ν0 := by rwa [div_le_iff₀ hν0] at hcT
    nlinarith only [hNge.2, this]
  have hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j =>
    (UpperE1.chiSh_spec_half P.toCutoffParams hcpos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le
  have hctm : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) := fun k hk2 hkN =>
    (hm c hcm k hk2 hkN).1.le
  have hN1 : (1 / 2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith [hNge.1]
  have hxsp : xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c :=
    UpperE1.xsplitOf_virasoro P.toCutoffParams c (UpperE1.chiSh_spec_half P.toCutoffParams hcpos hN1).1.le
  have hct : ∀ t : ℝ, 2 ≤ t → t ≤ (Nsplit P.toCutoffParams c : ℝ) →
      chiTildeOf virasoroOuterTipDatum P.toCutoffParams c t = chiTilde P.toCutoffParams c t := fun t ht2 _ =>
    UpperE1.chiTildeOf_virasoro P.toCutoffParams c t
      (UpperE1.chiSh_spec_half P.toCutoffParams hcpos (by linarith only [ht2])).1.le
  have hhhat : hhatProfOf virasoroUpperDatum P c d = hhatProf P c d := hhatProfOf_virasoro P c d hsh hctm
  have hσw : ∀ x : ℝ, xiStar - rs ≤ x →
      sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x = sigmaHat P.toCutoffParams c x := fun x hx => by
    unfold sigmaHatOf sigmaHat
    rw [(hσeq P.toCutoffParams c x (by linarith [hrsr.trans (min_le_right _ _), hρe])).1]
  have hEt_eq : ∀ x : ℝ, xiStar - rs ≤ x →
      windowEtildeOf virasoroUpperDatum P c d Cpre B1 x = windowEtilde P c d Cpre B1 x := fun x hx => by
    unfold windowEtildeOf windowEtilde windowEoddOf windowEodd
    rw [hhhat, virasoroUpperDatum_toOuterTipDatum, hσw x hx, virasoroUpperDatum_CsubUp]
  obtain ⟨t1, -, hmain⟩ := hch c hc1a'
  have hξT1 : xiStar < chiTilde P.toCutoffParams c T1 := (hmain T1 (by linarith only [hT12]) hT1N).1
  have hchi := hch1 c hc1c' d hd T1 hT12 hT1N hout hξT1
  obtain ⟨hGint, hSum⟩ := hmx c hc0x rs Cm C' d hout
  obtain ⟨A', g1, Mw, Km, Kw, mt, W, -, hMwC, -, -, -, hrad, -, hAb, hident, -, -, -, -, -, -, -, hch17, -⟩ := hout
  have hxi : xiStar - rs ≤ chiTilde P.toCutoffParams c T1 := (hch17 T1 hT12 hT1N).1
  have hxs : chiTilde P.toCutoffParams c T1 ≤ xsplit P.toCutoffParams c := (hch17 T1 hT12 hT1N).2.1
  have hlh : xiStar - rs ≤ xsplit P.toCutoffParams c := hxi.trans hxs
  have hwC : ∀ x : ℝ, xiStar < x → x ≤ xsplitOf virasoroOuterTipDatum P.toCutoffParams c →
      |windowCombWeightOf virasoroOuterTipDatum UpperE10.virasoroTipThermalDatum P.toCutoffParams c x| ≤ Cm := by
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
  have hGeq : ∀ x ∈ Icc (chiTilde P.toCutoffParams c T1) (xsplit P.toCutoffParams c),
      GxOf virasoroUpperDatum P.toCutoffParams c x = Gx P.toCutoffParams c x := fun x hx =>
    GxOf_virasoro P.toCutoffParams c (lt_of_lt_of_le hξT1 hx.1).le
  have hxs' : chiTilde P.toCutoffParams c T1 ≤ chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ) := hxs
  have hGint' : IntervalIntegrable (GxOf virasoroUpperDatum P.toCutoffParams c) volume
      (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c T1)
      (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ)) := by
    rw [hct T1 hT12 hT1N, hct (Nsplit P.toCutoffParams c : ℝ) (by linarith only [hT12, hT1N]) le_rfl]
    exact hGint.congr fun x hx => by
      rw [uIoc_of_le hxs'] at hx
      exact (hGeq x ⟨hx.1.le, hx.2⟩).symm
  have hSum' : |(∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) * Pi0 P c n) -
      ∫ x in chiTildeOf virasoroOuterTipDatum P.toCutoffParams c T1..chiTildeOf virasoroOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
        GxOf virasoroUpperDatum P.toCutoffParams c x| ≤ (C' + Kx * (Cm * C')) * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
    rw [hct T1 hT12 hT1N, hct (Nsplit P.toCutoffParams c : ℝ) (by linarith only [hT12, hT1N]) le_rfl]
    have he := intervalIntegral.integral_congr (μ := volume)
      (a := chiTilde P.toCutoffParams c T1) (b := chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ))
      (fun x hx => hGeq x (uIcc_of_le hxs' ▸ hx))
    rwa [he]
  have hres := hTot c hc0t d (∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
      windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) * Pi0 P c n) (C' + Kx * (Cm * C'))
    hwC
    (fun x h1 h2 => by rw [virasoroUpperDatum_toOuterTipDatum, hσw x h1]; exact hrad x h1 (hxsp ▸ h2))
    (fun t ht2 htN => by
      rw [virasoroUpperDatum_toOuterTipDatum, hct t ht2 htN, hxsp, hσw _ (hch17 t ht2 htN).1]
      exact ⟨(hch17 t ht2 htN).1, (hch17 t ht2 htN).2.1, (hch17 t ht2 htN).2.2.1⟩)
    hGint' hSum' Cpre B1 hCpC hB1C hCpK
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hxsp])
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hxsp])
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hxsp])
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hxsp])
    (by rwa [hhhat, virasoroUpperDatum_toOuterTipDatum, hxsp])
    (fun x hx hv => by
      rw [virasoroUpperDatum_toOuterTipDatum, hxsp] at hx
      rw [virasoroUpperDatum_toOuterTipDatum, hσw x hx.1] at hv ⊢
      rw [hEt_eq x hx.1]
      exact hE1 x hx hv)
    (fun x hx hv => by
      rw [virasoroUpperDatum_toOuterTipDatum, hxsp] at hx
      rw [virasoroUpperDatum_toOuterTipDatum, hσw x hx.1] at hv ⊢
      rw [hEt_eq x hx.1]
      exact hE2 x hx hv)
    (fun x hx => by
      rw [virasoroUpperDatum_toOuterTipDatum, hct T1 hT12 hT1N, hxsp] at hx
      have hxξ : xiStar < x := lt_of_lt_of_le hξT1 hx.1
      rw [virasoroUpperDatum_toOuterStripDatum, combAmpOf_virasoro,
        virasoroUpperDatum_toOuterTipDatum, sigmaHatOf_virasoro P.toCutoffParams c hxξ.le]
      exact hband x (hchi.trans hx.1) hx.2)
  rw [virasoroUpperDatum_toOuterTipDatum, hxsp] at hres
  have hI1 : ∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
        windowPhysicalWeightOf virasoroUpperDatum c x * (-hhatProfOf virasoroUpperDatum P c d x * Real.exp (c * Lfun x)) =
      ∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
        windowPhysicalWeight c x * (-hhatProf P c d x * Real.exp (c * Lfun x)) :=
    intervalIntegral.integral_congr fun x _ => by rw [windowPhysicalWeightOf_virasoro, hhhat]
  have hI2 : ∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
        windowPhysicalWeightOf virasoroUpperDatum c x * Cpre x * c ^ (1 / 3 : ℝ) *
          gfin (kappaComb * sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x) =
      ∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
        windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ) * gfin (kappaComb * sigmaHat P.toCutoffParams c x) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hlh] at hx
      rw [windowPhysicalWeightOf_virasoro, hσw x hx.1]
  rw [hI1, hI2] at hres
  refine hres.trans (le_of_eq ?_)
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatTotal.window_totalOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_totalOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatTotal.window_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_total

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatTotal
