module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatAssembly
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatComb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJets
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPw
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowHatSide
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-! # A5 step (3.2b): the window remainder on the chart window `[ξ_* - r_s, x_split]`

`window_remainder_window`: instantiates `UpperA5HatRemainder.remainder_integral` with the concrete objects of the window (`σ̂`, `pw = windowPhysicalWeight`,
`C_pre`, `B_1`, `τ_reg(a(x))`, `C^up_sub`, `ĥ`) from `window_chart_bounds`, `vprime_jets`, `pw_jets`, `amp_jets` and the contracts `E4` (clauses), `ETauReg`, `ECsubReg`,
and states the result as `∫ (pw hX - pw C_pre c^{1/3} g + T) = O(c^{-4/3} log c)` (`hX = -ĥ e^{c L}`).  Class: proved (given the named inputs). -/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatWin

open UpperDesign OuterStrip UpperA5WindowChart UpperA5HatChart UpperA5WindowHatSide UpperA5WindowPhysical
  UpperA5HatRemainder UpperA5HatAssembly UpperA5WindowJ32 UpperA5WindowLaplace UpperA5HatJets UpperE1
  FormalResearch.Special

/-- **General-weight window remainder on `[ξ_* - r_s, x_split^{(D)}]`** over `D : UpperDatum`
(`cts:upper-vac`, `ctu:upper-transfer`): instantiates `remainder_integralOf` and `T_small` with the
window objects (`σ̂^{(D)}`, `pw^{(D)}`, `C_pre`, `B_1`, `τ_reg(a(x))`, `D.CsubUp`, `ĥ^{(D)}`). -/
theorem window_remainder_windowOf (D : UpperDatum) (h : E4cAll) (h4b : E4b) (h4bL : E4bLobe)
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
    ∃ rg : ℝ, 0 < rg ∧ ∀ P : UpperParams, P.ν0 ≤ kTip / 10 → P.ν0 ≤ r0 ^ 2 / 24 → ∀ V1 : ℝ, 0 ≤ V1 →
      ∀ rs : ℝ, 0 < rs → rs ≤ rg → ∀ C Ct KC0 : ℝ, 1 ≤ C → 0 < Ct → 0 ≤ KC0 →
      ∃ K K2 c0 : ℝ, 0 ≤ K ∧ 0 ≤ K2 ∧ ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ, ∀ Cpre B1 : ℝ → ℝ, ContDiff ℝ 1 Cpre → ContDiff ℝ 1 B1 →
        |Cpre xiStar| ≤ KC0 →
        (∀ x ∈ Icc (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c),
          |deriv Cpre x| ≤ C ∧ |B1 (aOfX x)| + |deriv B1 (aOfX x)| ≤ C * c ^ (-(2 / 3) : ℝ)) →
        (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
          |kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x| < kappaComb * τ0 / (2 * lam c)) →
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
        (IntervalIntegrable (fun x => windowPhysicalWeightOf D c x * (-hhatProfOf D P c d x * Real.exp (c * Lfun x)) -
              windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ) *
                gfin (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) +
              windowPhysicalWeightOf D c x * (Cpre x * c ^ (1 / 3 : ℝ) *
                  Mker (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
                D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
                  windowJ32Main (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x))))
            volume (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ∧
          |∫ x in (xiStar - rs)..(xsplitOf D.toOuterTipDatum P.toCutoffParams c),
            (windowPhysicalWeightOf D c x * (-hhatProfOf D P c d x * Real.exp (c * Lfun x)) -
              windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ) *
                gfin (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) +
              windowPhysicalWeightOf D c x * (Cpre x * c ^ (1 / 3 : ℝ) *
                  Mker (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
                D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
                  windowJ32Main (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x))))| ≤
            K * (c ^ (-(4 / 3) : ℝ) * Real.log c)) ∧
        (∀ x1 : ℝ, xiStar - rs ≤ x1 → x1 ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
          0 ≤ kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x1 →
          kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x1 ≤ V1 →
          |∫ x in (xiStar - rs)..x1, windowPhysicalWeightOf D c x * (Cpre x * c ^ (1 / 3 : ℝ) *
                Mker (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
              D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
                windowJ32Main (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)))| ≤
            K2 * (c ^ (-(4 / 3) : ℝ) * Real.log c)) ∧
        IntervalIntegrable (fun x => windowPhysicalWeightOf D c x * (-hhatProfOf D P c d x * Real.exp (c * Lfun x)))
          volume (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ∧
        IntervalIntegrable (fun x => windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ) *
            gfin (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))
          volume (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c) := by
  obtain ⟨rgc, hrgc, hrgcξ, hchart⟩ := window_chart_boundsOf D.toOuterTipDatum
  obtain ⟨ρ, hρ, hρξ, hvj⟩ := vprime_jetsOf D.toOuterTipDatum
  refine ⟨min (min rgc ρ) r0, lt_min (lt_min hrgc hρ) hr0, fun P hν hνr V1 hV1 rs hrs hrsr C Ct KC0 hC hCt hKC0 => ?_⟩
  have hrs_c : rs ≤ rgc := (hrsr.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hrs_ρ : rs ≤ ρ := (hrsr.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hrs_r0 : rs ≤ r0 := hrsr.trans (min_le_right _ _)
  have hξ := xiStar_pos
  have hlo0 : 0 < xiStar - rs := by linarith only [hrs_c, hrgcξ]
  obtain ⟨Apw, Pd, c1p, hApw, hPd, hc1p, hpwj⟩ :=
    UpperA5HatPw.pw_jetsOf D (x0 := xiStar - rs) (X := xiStar + r0) hlo0 (by linarith only [hrs, hr0])
  obtain ⟨M, c1v, hM, hc1v, hvjP⟩ := hvj P.toCutoffParams
  obtain ⟨c1w, hc1w⟩ := Filter.eventually_atTop.1 (hchart rs hrs hrs_c P.toCutoffParams hν)
  obtain ⟨c1x, hc1x, hxs⟩ := xsplit_ltOf D.toOuterTipDatum P.toCutoffParams hν hr0 hνr
  have hκ := kappaComb_pos
  have hk := kTip_pos
  have hKδ := P.Kδ_pos
  have hν0 := P.ν0_pos
  set k0 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk0
  have hk0p : 0 < k0 := Real.rpow_pos_of_pos hk _
  set β : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) with hβ
  set Kv : ℝ := kappaComb * M / k0 with hKv
  set tm : ℝ := P.Kδ / Ct with htm
  set Tm : ℝ := Ct * P.Kδ with hTm
  set Vb : ℝ := kappaComb * τ0 / 2 with hVb
  set Kb : ℝ := 5 / 2 * (P.ν0 / 2) ^ (2 / 3 : ℝ) with hKb
  set Kl : ℝ := kappaComb * rs / (8 * k0) with hKl
  set KC : ℝ := KC0 + C * 2 with hKC
  have hC0 : 0 ≤ C := by linarith only [hC]
  obtain ⟨K, hK0, hKrem⟩ := remainder_integralOf D.toOuterTipDatum h h4b h4bL P.toCutoffParams (C := C) (Apw := Apw)
    (Pd := Pd) (KC := KC) (Cd := C) (Ka := Ka * C) (K1 := K1 * C) (Kv := Kv) (Tt := Ct) (tm := tm) (Vb := Vb)
    (Cs0 := Cs) (W := 2) (Kb := Kb) (Kl := Kl) (by linarith only [hC]) hApw hPd (by positivity) hC0 (by positivity)
    (by positivity) (by positivity) hCt.le (by positivity) (by positivity) hCs0 (by norm_num) (by positivity)
    (by positivity)
  obtain ⟨K2, hK2, hTsm⟩ := T_small (Apw := Apw) (KC := KC) (Cs0 := Cs) (Tm := Tm) (V1 := V1) (μ := 4 * k0 / kappaComb)
    hApw (by positivity) hCs0 (by positivity) hV1 (by positivity)
  refine ⟨K, K2, max (max (max (max c1p c1v) (max c1w c1x)) (max 3 ((3 * Tm + 1) ^ 3))) 1, hK0, hK2, ?_⟩
  intro c hc d Cpre B1 hCpC hB1C hC0' hCB hrad hτC2 hτreg hτs hhat hE1 hE2
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcp, hcv⟩, ⟨hcw, hcx⟩⟩, ⟨hc3, hcT⟩⟩, hc1⟩ := hc
  have hc0 : 0 < c := by linarith only [hc3]
  have hℓ := UpperA5GxErr.log_ge_one hc3
  have hla := UpperE7.lam_pos' hc0
  set L : ℝ := c ^ (-(1 / 3) : ℝ) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos hc0 _
  have hL2 : c ^ (-(2 / 3) : ℝ) = L ^ 2 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hlam : lam c = k0 * c ^ (-(2 / 3) : ℝ) := UpperE1.lam_eq hc0
  obtain ⟨hlo0', hξhi, hN2, ⟨hNlo, hNhi⟩, hS, hL10, hLk, hchi, hdersig, hdc, -⟩ := hc1w c hcw
  have hxs' : xsplitOf D.toOuterTipDatum P.toCutoffParams c < xiStar + r0 := hxs c hcx
  set lo : ℝ := xiStar - rs with hlodef
  set hi : ℝ := xsplitOf D.toOuterTipDatum P.toCutoffParams c with hhidef
  have hlh : lo ≤ hi := by linarith only [hξhi, hrs]
  have hwin : Icc lo hi ⊆ Icc (xiStar - r0) (xiStar + r0) := Icc_subset_Icc (by linarith only [hrs_r0]) hxs'.le
  have hrtw : ∀ x ∈ Icc lo hi, |x - xiStar| < rt := by
    intro x hx
    rw [abs_lt]
    constructor <;> linarith only [hx.1, hx.2, hrs_r0, hxs', hr0rt, hr0]
  have hW : hi - lo ≤ 2 := by linarith only [hxs', hrs_r0, hr01]
  have hvlo : kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c lo ≤ -1 := by
    have : windowChartUOf D.toOuterTipDatum P.toCutoffParams c lo =
        -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c lo) := rfl
    linarith only [hL10, this]
  have hvhiN : kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi =
      -airyZero (Nsplit P.toCutoffParams c) := by
    have : windowChartUOf D.toOuterTipDatum P.toCutoffParams c hi =
        -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi) := rfl
    linarith only [hchi, this]
  have hvhi1 : 1 ≤ kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi := by
    rw [hvhiN]
    have : 10 ≤ |airyZero (Nsplit P.toCutoffParams c)| := hS
    rw [abs_of_neg (airyZero_neg _)] at this
    linarith only [this]
  have hVb' : Vb / lam c = kappaComb * τ0 / (2 * lam c) := by rw [hVb]; field_simp
  have hvloV : -(Vb / lam c) ≤ kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c lo := by
    have := (abs_lt.mp (hrad lo le_rfl hlh)).1
    rw [hVb']; linarith only [this]
  have hvhiV : kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi ≤ Vb / lam c := by
    have := (abs_lt.mp (hrad hi hlh le_rfl)).2
    rw [hVb']; linarith only [this]
  have hvhiK : Kb ≤ kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi * c ^ (-(2 / 3) : ℝ) := by
    rw [hvhiN]
    have hb := (airyZero_abs_bounds (n := Nsplit P.toCutoffParams c) hN2).1
    have h1 : (P.ν0 / 2 * c) ^ (2 / 3 : ℝ) ≤ ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hNlo]) (by norm_num)
    rw [Real.mul_rpow (by positivity) hc0.le] at h1
    have h2 : c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) = 1 := by rw [← Real.rpow_add hc0]; norm_num
    have h3 : 0 ≤ c ^ (-(2 / 3) : ℝ) := by positivity
    have h4 : 5 / 2 * (P.ν0 / 2) ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) ≤ -airyZero (Nsplit P.toCutoffParams c) := by
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 5 / 2 by norm_num)
      linarith only [this, hb]
    have := mul_le_mul_of_nonneg_right h4 h3
    calc Kb = 5 / 2 * (P.ν0 / 2) ^ (2 / 3 : ℝ) * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ)) := by rw [h2, mul_one]
      _ = 5 / 2 * (P.ν0 / 2) ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) := by ring
      _ ≤ _ := this
  have hvloK : Kl ≤ -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c lo) * c ^ (-(2 / 3) : ℝ) := by
    have h1 : windowChartUOf D.toOuterTipDatum P.toCutoffParams c lo =
        -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c lo) := rfl
    rw [← h1]
    have h3 : 0 ≤ c ^ (-(2 / 3) : ℝ) := by positivity
    have h4 := mul_le_mul_of_nonneg_right hLk h3
    have h5 : kappaComb * rs / (8 * lam c) * c ^ (-(2 / 3) : ℝ) = Kl := by
      rw [hlam, hKl]
      have : c ^ (-(2 / 3) : ℝ) ≠ 0 := by positivity
      field_simp
    linarith only [h4, h5]
  have hσ : ∀ x ∈ Icc lo hi,
      HasDerivAt (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
        (deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) x := fun x hx => (hdersig x hx).1
  have hσm : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x :=
    fun x hx => (hdersig x hx).2
  have hv2 : ∀ x ∈ Icc lo hi,
      HasDerivAt (fun y => kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) y)
        (deriv (fun y => kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) y) x) x ∧
      |deriv (fun y => kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) y) x| ≤
        Kv * c ^ (2 / 3 : ℝ) := by
    intro x hx
    exact hvjP c hcv x ⟨by linarith only [hx.1, hrs_ρ], by linarith only [hx.2, hxs', hr0, hr01]⟩
  have hxwin : ∀ x ∈ Icc lo hi, xiStar - rs ≤ x ∧ x ≤ xiStar + r0 := fun x hx =>
    ⟨hx.1, by linarith only [hx.2, hxs']⟩
  have hpwb : ∀ x ∈ Icc lo hi, HasDerivAt (windowPhysicalWeightOf D c) (deriv (windowPhysicalWeightOf D c) x) x ∧
      |windowPhysicalWeightOf D c x| ≤ Apw * c ^ (-(1 / 3) : ℝ) ∧
      |deriv (windowPhysicalWeightOf D c) x| ≤ Pd * c ^ (-(1 / 3) : ℝ) := fun x hx => hpwj c hcp x (hxwin x hx)
  have hξmem : xiStar ∈ Icc lo hi := ⟨by linarith only [hrs], hξhi.le⟩
  have hCpd : ∀ x ∈ Icc lo hi, HasDerivAt Cpre (deriv Cpre x) x := fun x _ =>
    ((hCpC.differentiable one_ne_zero) x).hasDerivAt
  have hCpb : ∀ x ∈ Icc lo hi, |Cpre x| ≤ KC ∧ |deriv Cpre x| ≤ C := by
    intro x hx
    refine ⟨?_, (hCB x hx).1⟩
    have hmv := (convex_Icc lo hi).norm_image_sub_le_of_norm_deriv_le (f := Cpre) (C := C)
      (fun y _ => (hCpC.differentiable one_ne_zero) y) (fun y hy => by rw [Real.norm_eq_abs]; exact (hCB y hy).1) hξmem hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hd : |x - xiStar| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hx.1, hx.2, hξmem.1, hξmem.2, hW]
    have h1 : |Cpre x| ≤ |Cpre xiStar| + |Cpre x - Cpre xiStar| := by
      have := abs_add_le (Cpre xiStar) (Cpre x - Cpre xiStar)
      simpa using this
    have h2 : C * |x - xiStar| ≤ C * 2 := mul_le_mul_of_nonneg_left hd hC0
    rw [hKC]
    linarith only [h1, hmv, h2, hC0']
  have hAad : ∀ x ∈ Icc lo hi, HasDerivAt (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y))
      (deriv (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) x) x ∧
      |4 * π * Real.sqrt (2 * π / (3 * x)) * B1 (aOfX x)| ≤ Ka * C * c ^ (-(2 / 3) : ℝ) ∧
      |deriv (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) x| ≤ K1 * C * c ^ (-(2 / 3) : ℝ) := by
    intro x hx
    obtain ⟨hd, hb, hb'⟩ := hamp B1 hB1C (C * c ^ (-(2 / 3) : ℝ)) x (hrtw x hx)
      (by have := (hCB x hx).2; linarith only [this, abs_nonneg (deriv B1 (aOfX x))])
      (by have := (hCB x hx).2; linarith only [this, abs_nonneg (B1 (aOfX x))])
    refine ⟨hd, ?_, ?_⟩
    · calc _ ≤ Ka * (C * c ^ (-(2 / 3) : ℝ)) := hb
        _ = _ := by ring
    · calc _ ≤ K1 * (C * c ^ (-(2 / 3) : ℝ)) := hb'
        _ = _ := by ring
  have hCsx : ∀ x ∈ Icc lo hi, |D.CsubUp x| ≤ Cs := fun x hx => hcs x (hwin hx)
  have hCsc : ContinuousOn D.CsubUp (Icc lo hi) := hcsc.mono hwin
  have hlt : lo < hi := by linarith only [hξhi, hrs]
  have hτc : ContinuousOn (fun x => tauReg P.toCutoffParams c (aOfX x)) (Icc lo hi) := hτC2.continuousOn
  have hτd : ∀ x ∈ Ioo lo hi, HasDerivAt (fun x => tauReg P.toCutoffParams c (aOfX x))
      (deriv (fun x => tauReg P.toCutoffParams c (aOfX x)) x) x := fun x hx =>
    (((hτC2.differentiableOn (by norm_num)).differentiableAt (Icc_mem_nhds hx.1 hx.2))).hasDerivAt
  have hτ' : ∀ x ∈ Icc lo hi, |deriv (fun x => tauReg P.toCutoffParams c (aOfX x)) x| ≤
      Ct * (c ^ (-(2 / 3) : ℝ) * Real.log c) := by
    intro x hx
    by_cases hd : DifferentiableAt ℝ (fun x => tauReg P.toCutoffParams c (aOfX x)) x
    · rw [← hd.derivWithin (uniqueDiffOn_Icc hlt x hx)]
      have := hτreg x hx
      linarith only [this, mul_assoc Ct (c ^ (-(2 / 3) : ℝ)) (Real.log c)]
    · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
      have : 0 ≤ c ^ (-(2 / 3) : ℝ) * Real.log c := mul_nonneg (by positivity) (by linarith only [hℓ])
      positivity
  have hcδ' : c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c = P.Kδ * (c ^ (-(2 / 3) : ℝ) * Real.log c) := by
    unfold delta
    have : c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ) = c ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    calc c ^ (1 / 3 : ℝ) * (P.Kδ * c ^ (-1 : ℝ) * Real.log c)
        = P.Kδ * (c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ)) * Real.log c := by ring
      _ = _ := by rw [this]; ring
  have hτb : ∀ x ∈ Icc lo hi, tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ tauReg P.toCutoffParams c (aOfX x) ∧
      tauReg P.toCutoffParams c (aOfX x) ≤ Tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) := by
    intro x hx
    obtain ⟨hl, hu⟩ := hτs x hx
    have hc3' : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
    unfold tauReg
    constructor
    · calc tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) = c ^ (1 / 3 : ℝ) * (delta P.toCutoffParams c / Ct) := by
            rw [htm, show c ^ (1 / 3 : ℝ) * (delta P.toCutoffParams c / Ct) =
              (c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c) / Ct by ring, hcδ']; ring
        _ ≤ c ^ (1 / 3 : ℝ) * sigmaDelta (delta P.toCutoffParams c) (aOfX x) :=
            mul_le_mul_of_nonneg_left hl hc3'.le
    · calc c ^ (1 / 3 : ℝ) * sigmaDelta (delta P.toCutoffParams c) (aOfX x)
          ≤ c ^ (1 / 3 : ℝ) * (Ct * delta P.toCutoffParams c) := mul_le_mul_of_nonneg_left hu hc3'.le
        _ = Tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) := by
            rw [hTm, show c ^ (1 / 3 : ℝ) * (Ct * delta P.toCutoffParams c) =
              Ct * (c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c) by ring, hcδ']; ring
  have hlogb : Real.log c ≤ 3 * c ^ (1 / 3 : ℝ) := by
    have := Real.log_le_rpow_div hc0.le (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [div_div_eq_mul_div, div_one] at this
    linarith only [this]
  have hc13 : 3 * Tm + 1 ≤ c ^ (1 / 3 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hcT (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at this
  have hτ1 : ∀ x ∈ Icc lo hi, tauReg P.toCutoffParams c (aOfX x) < 1 := by
    intro x hx
    have hu := (hτb x hx).2
    have hTm0 : 0 ≤ Tm := by positivity
    have h1 : c ^ (-(2 / 3) : ℝ) * Real.log c ≤ 3 * L := by
      have h2 : c ^ (-(2 / 3) : ℝ) * (3 * c ^ (1 / 3 : ℝ)) = 3 * L := by
        rw [hLdef, show c ^ (-(2 / 3) : ℝ) * (3 * c ^ (1 / 3 : ℝ)) = 3 * (c ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) by ring,
          ← Real.rpow_add hc0]; norm_num
      calc _ ≤ c ^ (-(2 / 3) : ℝ) * (3 * c ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogb (by positivity)
        _ = 3 * L := h2
    have hLc : L * c ^ (1 / 3 : ℝ) = 1 := by rw [hLdef, ← Real.rpow_add hc0]; norm_num
    have hL' : L * (3 * Tm + 1) ≤ 1 := by
      calc L * (3 * Tm + 1) ≤ L * c ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hc13 hL.le
        _ = 1 := hLc
    have h3 : Tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ Tm * (3 * L) := mul_le_mul_of_nonneg_left h1 hTm0
    nlinarith only [hu, h3, hL', hL, hTm0]
  have hτr : ∀ x ∈ Icc lo hi, 0 < tauReg P.toCutoffParams c (aOfX x) ∧ tauReg P.toCutoffParams c (aOfX x) < 1 := by
    intro x hx
    refine ⟨lt_of_lt_of_le ?_ (hτb x hx).1, hτ1 x hx⟩
    have : 0 < c ^ (-(2 / 3) : ℝ) * Real.log c := mul_pos (by positivity) (by linarith only [hℓ])
    have htm0 : 0 < tm := by rw [htm]; positivity
    positivity
  have hex : ContinuousOn (fun x : ℝ => Real.exp (c * Lfun x)) (Icc lo hi) := by
    unfold Lfun; fun_prop
  have hXc : ContinuousOn (fun x => -hhatProfOf D P c d x * Real.exp (c * Lfun x)) (Icc lo hi) := hhat.neg.mul hex
  have hEt : ∀ x ∈ Icc lo hi, windowEtildeOf D P c d Cpre B1 x =
      (fun x => -hhatProfOf D P c d x * Real.exp (c * Lfun x)) x -
      Cpre x * c ^ (1 / 3 : ℝ) * Ihalf (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))
        (tauReg P.toCutoffParams c (aOfX x)) -
      D.CsubUp x * c ^ (-(1 / 3) : ℝ) * J32 (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)
        (tauReg P.toCutoffParams c (aOfX x)) -
      (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) x *
        (airyAi (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) *
          airyAi' (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))) *
          (if 1 ≤ kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x then 1 else 0) := by
    intro x _
    unfold windowEtildeOf windowEoddOf
    ring
  have hrem := hKrem hc3 hlh hW (windowPhysicalWeightOf D c) Cpre D.CsubUp
    (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) (fun x => tauReg P.toCutoffParams c (aOfX x))
    (fun x => -hhatProfOf D P c d x * Real.exp (c * Lfun x)) (windowEtildeOf D P c d Cpre B1) hσ hσm hdc hv2 hvlo hvloV hvhi1
    hvhiV hvhiK hvloK (fun x hx => (hpwb x hx).1) (fun x hx => ⟨(hpwb x hx).2.1, (hpwb x hx).2.2⟩) hCpd hCpb hCsc hCsx
    (fun x hx => (hAad x hx).1) (fun x hx => ⟨(hAad x hx).2.1, (hAad x hx).2.2⟩) hτc hτd hτr
    (fun x hx => (hτb x hx).1) hτ' hXc hEt (fun x hx => hE1 x hx) (fun x hx => hE2 x hx)
  have hpwc : ContinuousOn (windowPhysicalWeightOf D c) (Icc lo hi) := fun x hx =>
    (hpwb x hx).1.continuousAt.continuousWithinAt
  have hvc : ContinuousOn (fun x => kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (Icc lo hi) :=
    fun x hx => ((hσ x hx).const_mul kappaComb).continuousAt.continuousWithinAt
  have hmc : 0 < kappaComb / (4 * lam c) := by positivity
  have hvmc : ∀ x ∈ Icc lo hi,
      kappaComb / (4 * lam c) ≤ kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x := by
    intro x hx
    have := mul_le_mul_of_nonneg_left (hσm x hx) hκ.le
    rw [show kappaComb / (4 * lam c) = kappaComb * (1 / (4 * lam c)) by ring]
    exact this
  have hvdc : ∀ x ∈ Icc lo hi,
      HasDerivAt (fun x => kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)
        (kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) x :=
    fun x hx => (hσ x hx).const_mul kappaComb
  obtain ⟨x0, hx0, hvx0, -⟩ := UpperA5HatRemainder.chart_x0 hlh hmc hvdc hvmc (by linarith only [hvlo])
    (by linarith only [hvhi1])
  have hsmc := UpperA5HatDom.chart_mono (lo := lo) (hi := hi) hmc hvdc hvmc
  have hlowc := UpperA5HatAssembly.v_lower hvdc hvmc hx0 hvx0
  have hnegc : ∀ x ∈ Icc lo x0, kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x ≤ 0 := by
    intro x hx
    have := hsmc.monotoneOn ⟨hx.1, hx.2.trans hx0.2⟩ hx0 hx.2
    linarith only [this, hvx0]
  have hc13p : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hLc' : L * c ^ (1 / 3 : ℝ) = 1 := by rw [hLdef, ← Real.rpow_add hc0]; norm_num
  have hLgi : IntervalIntegrable (fun x => windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ) *
      gfin (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) volume lo hi := by
    refine UpperA5HatComb.lg_integrable (u := fun x => windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ))
      (Bu := Apw * KC) hx0.1 hx0.2 hmc hvc
      (((hpwc.mul hCpC.continuous.continuousOn).mul continuousOn_const)) hlowc hnegc (fun x hx => ?_)
    have h1 := (hpwb x hx).2.1
    have h2 := (hCpb x hx).1
    have hKC0' : 0 ≤ KC := by rw [hKC]; positivity
    rw [abs_mul, abs_mul, abs_of_pos hc13p]
    calc |windowPhysicalWeightOf D c x| * |Cpre x| * c ^ (1 / 3 : ℝ) ≤ (Apw * L) * KC * c ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) hc13p.le
      _ = Apw * KC * (L * c ^ (1 / 3 : ℝ)) := by ring
      _ = Apw * KC := by rw [hLc', mul_one]
  have hhXi : IntervalIntegrable (fun x => windowPhysicalWeightOf D c x * (-hhatProfOf D P c d x * Real.exp (c * Lfun x)))
      volume lo hi := (hpwc.mul hXc).intervalIntegrable_of_Icc hlh
  refine ⟨assembly_of_remainder hlh hrem (fun x hx => ?_), fun x1 hlx1 hx1h hv0 hv1 => ?_, hhXi, hLgi⟩
  · exact remainder_identityOf D.toOuterTipDatum P.toCutoffParams x (windowPhysicalWeightOf D c) Cpre D.CsubUp
      (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) (fun x => tauReg P.toCutoffParams c (aOfX x))
      (fun x => -hhatProfOf D P c d x * Real.exp (c * Lfun x)) (windowEtildeOf D P c d Cpre B1) (hEt x hx)
  · have hsub : ∀ x ∈ Icc lo x1, x ∈ Icc lo hi := fun x hx => ⟨hx.1, hx.2.trans hx1h⟩
    exact hTsm (c := c) (lo := lo) (xT := x1) hc3 hlx1
      (fun x => kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)
      (fun x => kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)
      (windowPhysicalWeightOf D c) Cpre D.CsubUp (fun x => tauReg P.toCutoffParams c (aOfX x))
      (fun x hx => ((hσ x (hsub x hx)).const_mul kappaComb))
      (fun x hx => by
        have h1 := mul_le_mul_of_nonneg_left (hσm x (hsub x hx))
          (show 0 ≤ 4 * k0 / kappaComb * c ^ (-(2 / 3) : ℝ) * kappaComb by positivity)
        have h2 : 4 * k0 / kappaComb * c ^ (-(2 / 3) : ℝ) * kappaComb * (1 / (4 * lam c)) = 1 := by
          rw [hlam]
          have : c ^ (-(2 / 3) : ℝ) ≠ 0 := by positivity
          have : k0 ≠ 0 := hk0p.ne'
          have := hκ.ne'
          field_simp
        have h3 : 4 * k0 / kappaComb * c ^ (-(2 / 3) : ℝ) * kappaComb *
            deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x =
            4 * k0 / kappaComb * c ^ (-(2 / 3) : ℝ) *
              (kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) := by ring
        linarith only [h1, h2, h3])
      (by linarith only [hvlo]) hv0 hv1 (fun x hx => (hpwb x (hsub x hx)).2.1)
      (fun x hx => (hCpb x (hsub x hx)).1) (fun x hx => hCsx x (hsub x hx))
      (fun x hx => ⟨(hτr x (hsub x hx)).1, (hτb x (hsub x hx)).2⟩)

theorem window_remainder_window (h : E4cAll) (h4b : E4b) (h4bL : E4bLobe)
    {r0 : ℝ} (hr0 : 0 < r0) (hr01 : r0 ≤ 1)
    {rt Ka K1 : ℝ} (hr0rt : r0 ≤ rt / 2) (hKa : 0 ≤ Ka) (hK1 : 0 ≤ K1)
    (hamp : ∀ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 → ∀ M x : ℝ, |x - xiStar| < rt → |B1 (aOfX x)| ≤ M →
      |deriv B1 (aOfX x)| ≤ M →
      HasDerivAt (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y))
        (deriv (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) x) x ∧
      |4 * π * Real.sqrt (2 * π / (3 * x)) * B1 (aOfX x)| ≤ Ka * M ∧
      |deriv (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) x| ≤ K1 * M)
    {τ0 : ℝ} (hτ0 : 0 < τ0) {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hcs : ∀ x ∈ Icc (xiStar - r0) (xiStar + r0), |CsubUp x| ≤ Cs)
    (hcsc : ContinuousOn CsubUp (Icc (xiStar - r0) (xiStar + r0))) :
    ∃ rg : ℝ, 0 < rg ∧ ∀ P : UpperParams, P.ν0 ≤ kTip / 10 → P.ν0 ≤ r0 ^ 2 / 24 → ∀ V1 : ℝ, 0 ≤ V1 →
      ∀ rs : ℝ, 0 < rs → rs ≤ rg → ∀ C Ct KC0 : ℝ, 1 ≤ C → 0 < Ct → 0 ≤ KC0 →
      ∃ K K2 c0 : ℝ, 0 ≤ K ∧ 0 ≤ K2 ∧ ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ, ∀ Cpre B1 : ℝ → ℝ, ContDiff ℝ 1 Cpre → ContDiff ℝ 1 B1 →
        |Cpre xiStar| ≤ KC0 →
        (∀ x ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c),
          |deriv Cpre x| ≤ C ∧ |B1 (aOfX x)| + |deriv B1 (aOfX x)| ≤ C * c ^ (-(2 / 3) : ℝ)) →
        (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P.toCutoffParams c →
          |kappaComb * sigmaHat P.toCutoffParams c x| < kappaComb * τ0 / (2 * lam c)) →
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
        (IntervalIntegrable (fun x => windowPhysicalWeight c x * (-hhatProf P c d x * Real.exp (c * Lfun x)) -
              windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ) * gfin (kappaComb * sigmaHat P.toCutoffParams c x) +
              windowPhysicalWeight c x * (Cpre x * c ^ (1 / 3 : ℝ) *
                  Mker (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
                CsubUp x * c ^ (-(1 / 3) : ℝ) *
                  windowJ32Main (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x))))
            volume (xiStar - rs) (xsplit P.toCutoffParams c) ∧
          |∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
            (windowPhysicalWeight c x * (-hhatProf P c d x * Real.exp (c * Lfun x)) -
              windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ) * gfin (kappaComb * sigmaHat P.toCutoffParams c x) +
              windowPhysicalWeight c x * (Cpre x * c ^ (1 / 3 : ℝ) *
                  Mker (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
                CsubUp x * c ^ (-(1 / 3) : ℝ) *
                  windowJ32Main (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x))))| ≤
            K * (c ^ (-(4 / 3) : ℝ) * Real.log c) ) ∧
        (∀ x1 : ℝ, xiStar - rs ≤ x1 → x1 ≤ xsplit P.toCutoffParams c → 0 ≤ kappaComb * sigmaHat P.toCutoffParams c x1 →
          kappaComb * sigmaHat P.toCutoffParams c x1 ≤ V1 →
          |∫ x in (xiStar - rs)..x1, windowPhysicalWeight c x * (Cpre x * c ^ (1 / 3 : ℝ) *
                Mker (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
              CsubUp x * c ^ (-(1 / 3) : ℝ) *
                windowJ32Main (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)))| ≤
            K2 * (c ^ (-(4 / 3) : ℝ) * Real.log c)) ∧
        IntervalIntegrable (fun x => windowPhysicalWeight c x * (-hhatProf P c d x * Real.exp (c * Lfun x)))
          volume (xiStar - rs) (xsplit P.toCutoffParams c) ∧
        IntervalIntegrable (fun x => windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ) *
            gfin (kappaComb * sigmaHat P.toCutoffParams c x)) volume (xiStar - rs) (xsplit P.toCutoffParams c) := by
  obtain ⟨rg, hrg, hW⟩ := window_remainder_windowOf virasoroUpperDatum h h4b h4bL hr0 hr01 hr0rt hKa hK1 hamp hτ0 hCs0
    hcs hcsc
  obtain ⟨ρe, hρe, hσeq⟩ := UpperE7.virasoro_tip_window_eq
  refine ⟨min rg (ρe / 2), lt_min hrg (half_pos hρe), fun P hν hνr V1 hV1 rs hrs hrsr C Ct KC0 hC hCt hKC0 => ?_⟩
  obtain ⟨K, K2, c0, hK, hK2, hR⟩ := hW P hν hνr V1 hV1 rs hrs (hrsr.trans (min_le_left _ _)) C Ct KC0 hC hCt hKC0
  obtain ⟨c1m, _, hm⟩ := UpperE1.mid_point P.toCutoffParams hν
  refine ⟨K, K2, max (max c0 c1m) (max (4 / P.ν0 + 1) 1), hK, hK2,
    fun c hc d Cpre B1 hCpC hB1C hC0' hCB hrad hτC2 hτreg hτs hhat hE1 hE2 => ?_⟩
  have hc0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc4ν : 4 / P.ν0 ≤ c := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans hc; linarith
  have hcν : 2 / P.ν0 ≤ c := by
    have hνp := P.toCutoffParams.ν0_pos
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hνp.le
    linarith only [this, hc4ν]
  have hcpos : 0 < c := lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hc)
  have hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j =>
    (UpperE1.chiSh_spec_half P.toCutoffParams hcpos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le
  have hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) := fun k hk2 hkN =>
    (hm c hcm k hk2 hkN).1.le
  have hNge := UpperE1.nsplit_ge P.toCutoffParams hcν
  have hN1 : (1 / 2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith [hNge.1]
  have hN2 : 2 ≤ Nsplit P.toCutoffParams c := by
    have hνp := P.toCutoffParams.ν0_pos
    have h4 : 4 ≤ c * P.toCutoffParams.ν0 := (div_le_iff₀ hνp).mp hc4ν
    have : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith only [hNge.2, h4]
    exact_mod_cast this
  have hxsp : xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c :=
    UpperE1.xsplitOf_virasoro P.toCutoffParams c (UpperE1.chiSh_spec_half P.toCutoffParams hcpos hN1).1.le
  have hhhat : hhatProfOf virasoroUpperDatum P c d = hhatProf P c d := hhatProfOf_virasoro P c d hsh hct
  have hσw : ∀ x : ℝ, xiStar - rs ≤ x →
      sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x = sigmaHat P.toCutoffParams c x := fun x hx => by
    unfold sigmaHatOf sigmaHat
    rw [(hσeq P.toCutoffParams c x (by linarith [hrsr.trans (min_le_right _ _), hρe])).1]
  have hEt_eq : ∀ x : ℝ, xiStar - rs ≤ x →
      windowEtildeOf virasoroUpperDatum P c d Cpre B1 x = windowEtilde P c d Cpre B1 x := fun x hx => by
    unfold windowEtildeOf windowEtilde windowEoddOf windowEodd
    rw [hhhat, virasoroUpperDatum_toOuterTipDatum, hσw x hx, virasoroUpperDatum_CsubUp]
  have hlh : xiStar - rs ≤ xsplit P.toCutoffParams c := by
    have := (hm c hcm (Nsplit P.toCutoffParams c) hN2 le_rfl).1
    change xiStar < xsplit P.toCutoffParams c at this
    linarith only [this, hrs]
  obtain ⟨⟨hRint, hRbd⟩, hTs, hhXi, hLgi⟩ := hR c hc0 d Cpre B1 hCpC hB1C hC0'
    (by rwa [virasoroUpperDatum_toOuterTipDatum, hxsp])
    (fun x h1 h2 => by
      rw [virasoroUpperDatum_toOuterTipDatum, hσw x h1]
      exact hrad x h1 (by rwa [virasoroUpperDatum_toOuterTipDatum, hxsp] at h2))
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
  rw [virasoroUpperDatum_toOuterTipDatum, hxsp] at hRint hRbd hTs hhXi hLgi
  have hcongrR : ∀ x ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c),
      (windowPhysicalWeightOf virasoroUpperDatum c x * (-hhatProfOf virasoroUpperDatum P c d x * Real.exp (c * Lfun x)) -
        windowPhysicalWeightOf virasoroUpperDatum c x * Cpre x * c ^ (1 / 3 : ℝ) *
          gfin (kappaComb * sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x) +
        windowPhysicalWeightOf virasoroUpperDatum c x * (Cpre x * c ^ (1 / 3 : ℝ) *
            Mker (kappaComb * sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
          virasoroUpperDatum.CsubUp x * c ^ (-(1 / 3) : ℝ) *
            windowJ32Main (kappaComb * sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)))) =
      (windowPhysicalWeight c x * (-hhatProf P c d x * Real.exp (c * Lfun x)) -
        windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ) * gfin (kappaComb * sigmaHat P.toCutoffParams c x) +
        windowPhysicalWeight c x * (Cpre x * c ^ (1 / 3 : ℝ) *
            Mker (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
          CsubUp x * c ^ (-(1 / 3) : ℝ) *
            windowJ32Main (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)))) := fun x hx => by
    rw [windowPhysicalWeightOf_virasoro, hhhat, hσw x hx.1, virasoroUpperDatum_CsubUp]
  refine ⟨⟨hRint.congr fun x hx => by rw [uIoc_of_le hlh] at hx; exact hcongrR x ⟨hx.1.le, hx.2⟩, ?_⟩,
    fun x1 hlx1 hx1h hv0 hv1 => ?_, ?_, ?_⟩
  · have he := intervalIntegral.integral_congr (μ := volume) (a := xiStar - rs) (b := xsplit P.toCutoffParams c)
      (fun x hx => hcongrR x (uIcc_of_le hlh ▸ hx))
    rwa [he] at hRbd
  · have hT1 := hTs x1 hlx1 hx1h (by rwa [hσw x1 hlx1]) (by rwa [hσw x1 hlx1])
    have he : (∫ x in (xiStar - rs)..x1, windowPhysicalWeightOf virasoroUpperDatum c x * (Cpre x * c ^ (1 / 3 : ℝ) *
            Mker (kappaComb * sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
          virasoroUpperDatum.CsubUp x * c ^ (-(1 / 3) : ℝ) *
            windowJ32Main (kappaComb * sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)))) =
        ∫ x in (xiStar - rs)..x1, windowPhysicalWeight c x * (Cpre x * c ^ (1 / 3 : ℝ) *
            Mker (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x)) -
          CsubUp x * c ^ (-(1 / 3) : ℝ) *
            windowJ32Main (kappaComb * sigmaHat P.toCutoffParams c x) (tauReg P.toCutoffParams c (aOfX x))) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hlx1] at hx
      rw [windowPhysicalWeightOf_virasoro, hσw x hx.1, virasoroUpperDatum_CsubUp]
    rwa [he] at hT1
  · exact hhXi.congr fun x _ => by rw [windowPhysicalWeightOf_virasoro, hhhat]
  · exact hLgi.congr fun x hx => by
      rw [uIoc_of_le hlh] at hx
      rw [windowPhysicalWeightOf_virasoro, hσw x hx.1.le]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatWin.window_remainder_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_remainder_windowOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatWin.window_remainder_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_remainder_window

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatWin
