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

open UpperDesign UpperA5WindowChart UpperA5WindowHatSide UpperA5WindowPhysical UpperA5HatAssembly UpperA5WindowJ32 UpperA5WindowLaplace
  UpperE1 UpperA5WindowSiteModel UpperA5ModelJac UpperA5ModelX UpperA5WindowCombQuad UpperA5Chi1Le UpperA5ChartDeriv
  UpperA5HatWin UpperA5GxWin UpperA5HatComb FormalResearch.Special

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
  obtain ⟨rg1, hrg1, h1⟩ := window_remainder_window h h4b h4bL hr0 hr01 hr0rt hKa hK1 hamp hτ0 hCs0 hcs hcsc
  obtain ⟨rg2, hrg2, h2⟩ := gx_T_window hr0 hτ0 hCs0 (fun x hx => hcs x ⟨by linarith only [hx.1, hr0], hx.2⟩)
  refine ⟨min rg1 rg2, lt_min hrg1 hrg2, fun P hν hνr rs hrs hrsr C Cm Ct KC0 hC hCm hCt hKC0 => ?_⟩
  obtain ⟨T1, Kx, c0x, hT12, hKx, hmx⟩ := model_to_x hτ0 a0 P hν
  have hV1 : 0 ≤ kappaComb * airySite T1 := by
    have := airySite_gt (a := T1) (by linarith only [hT12])
    have := kappaComb_pos
    positivity
  obtain ⟨c1c, hc1c, hch1⟩ := chi1_le_chiTilde P
  obtain ⟨c1a, hc1a, hch⟩ := chart_deriv P.toCutoffParams hν
  have hν0 := P.toCutoffParams.ν0_pos
  obtain ⟨K1', K2', c01, hK1', hK2', hR1⟩ := h1 P hν hνr _ hV1 rs hrs (hrsr.trans (min_le_left _ _)) C Ct KC0 hC hCt hKC0
  obtain ⟨K3, c03, hK3, hG⟩ := h2 P hν hνr rs hrs (hrsr.trans (min_le_right _ _)) Cm C Ct hCm (by linarith only [hC]) hCt
  refine ⟨K1' + K2' + K3, Kx, max (max (max c01 c03) (max c0x c1c)) (max c1a (2 * T1 / P.toCutoffParams.ν0)), by positivity,
    hKx, fun c hc C' d hd hout Cpre B1 hCpC hB1C hCpK hCB hτC2 hτreg hτs hhat hE1 hE2 hband => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hc01, hc03⟩, hc0x, hc1c'⟩, hc1a', hcT⟩ := hc
  have hc2 : 2 / P.toCutoffParams.ν0 ≤ c := by
    refine le_trans ?_ hcT
    exact div_le_div_of_nonneg_right (by linarith only [hT12]) hν0.le
  have hNge := nsplit_ge P.toCutoffParams hc2
  have hT1N : T1 ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have : 2 * T1 ≤ c * P.toCutoffParams.ν0 := by rwa [div_le_iff₀ hν0] at hcT
    nlinarith only [hNge.2, this]
  obtain ⟨t1, -, hmain⟩ := hch c hc1a'
  have hξT1 : xiStar < chiTilde P.toCutoffParams c T1 := (hmain T1 (by linarith only [hT12]) hT1N).1
  have hchi := hch1 c hc1c' d hd T1 hT12 hT1N hout hξT1
  obtain ⟨hxi, hxs, -⟩ : xiStar - rs ≤ chiTilde P.toCutoffParams c T1 ∧ chiTilde P.toCutoffParams c T1 ≤ xsplit P.toCutoffParams c ∧
      True := by
    obtain ⟨A, g1, Mw, Km, Kw, mt, W, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hwin, -⟩ := hout
    exact ⟨(hwin T1 hT12 hT1N).1, (hwin T1 hT12 hT1N).2.1, trivial⟩
  have hrad : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P.toCutoffParams c →
      |kappaComb * sigmaHat P.toCutoffParams c x| < kappaComb * τ0 / (2 * lam c) := by
    obtain ⟨A, g1, Mw, Km, Kw, mt, W, -, -, -, -, -, hradx, -⟩ := hout
    exact hradx
  have hvT1 : kappaComb * sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c T1) = kappaComb * airySite T1 := by
    obtain ⟨A, g1, Mw, Km, Kw, mt, W, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hwin, -⟩ := hout
    rw [(hwin T1 hT12 hT1N).2.2.1]
  obtain ⟨⟨hRint, hRbd⟩, hTs, hhXi, hLgi⟩ := hR1 c hc01 d Cpre B1 hCpC hB1C hCpK hCB hrad hτC2 hτreg hτs hhat hE1 hE2
  have hGT := hG c hc03 C' d a0 T1 hT12 hT1N hout hchi Cpre hband hτs
  obtain ⟨hGint, hSum⟩ := hmx c hc0x rs Cm C' d hout
  have hhi : xsplit P.toCutoffParams c = chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ) := rfl
  have hvpos : 0 ≤ kappaComb * sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c T1) := by
    rw [hvT1]; exact hV1
  have hTs' := hTs _ hxi hxs hvpos (hvT1 ▸ le_rfl)
  have hlh : xiStar - rs ≤ xsplit P.toCutoffParams c := hxi.trans hxs
  have hTint : IntervalIntegrable (fun x => windowPhysicalWeight c x * (Cpre x * c ^ (1 / 3 : ℝ) *
        Mker (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
      CsubUp x * c ^ (-(1 / 3) : ℝ) *
        windowJ32Main (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x))))
      volume (xiStar - rs) (xsplit P.toCutoffParams c) := by
    refine ((hRint.sub hhXi).add hLgi).congr (fun x _ => ?_)
    ring
  have hmain' := comb_abstract (lo := xiStar - rs) (x1 := chiTilde P.toCutoffParams c T1)
    (hi := xsplit P.toCutoffParams c) hxi hxs
    (hX := fun x => windowPhysicalWeight c x * (-hhatProf P c d x * Real.exp (c * Lfun x)))
    (Lg := fun x => windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ) * gfin (kappaComb * sigmaHat P.toCutoffParams c x))
    (Tf := fun x => windowPhysicalWeight c x * (Cpre x * c ^ (1 / 3 : ℝ) *
        Mker (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
      CsubUp x * c ^ (-(1 / 3) : ℝ) *
        windowJ32Main (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x))))
    (Rp := fun x => windowPhysicalWeight c x * (-hhatProf P c d x * Real.exp (c * Lfun x)) -
            windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ) * gfin (kappaComb * sigmaHat P.toCutoffParams c x) +
            windowPhysicalWeight c x * (Cpre x * c ^ (1 / 3 : ℝ) *
                Mker (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
              CsubUp x * c ^ (-(1 / 3) : ℝ) *
                windowJ32Main (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x))))
    (Gx := Gx P.toCutoffParams c) (fun x _ => rfl) hhXi hLgi hTint hGint hRbd hTs' hGT hSum
  have e : K1' * (c ^ (-(4 / 3) : ℝ) * Real.log c) + K2' * (c ^ (-(4 / 3) : ℝ) * Real.log c) +
      K3 * (c ^ (-(4 / 3) : ℝ) * Real.log c) + (C' + Kx * (Cm * C')) * (c ^ (-(4 / 3) : ℝ) * Real.log c) =
      (K1' + K2' + K3 + C' + Kx * (Cm * C')) * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by ring
  rw [e] at hmain'
  exact hmain'

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatTotal.window_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_total

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatTotal
