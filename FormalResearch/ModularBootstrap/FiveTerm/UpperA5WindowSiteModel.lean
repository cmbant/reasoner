module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidModelSum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowJets
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidModel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidClean
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ChartReal

/-! # A5 step (2): the weighted site sum against the midpoint integral of the model (`cts:upper-vac`,
`ctu:upper-transfer`)

`window_site_model_ofOf D T h10`: with `g(t) = Re A(-κ s_Ai(t))` (`A` the `E10Of D.toOuterTipDatum T`
weight), `mt` the continuous model weight and `W` the buffer-free height over `D`,
`|∑_{n=2}^N w^{(D,T)}(χ̃^{(D)}_n) Π_n^{(D)}(0) - ∫_1^N g (mt W)| ≤ C c^{-4/3} log c`, packaged as
`SiteModelOutOf D T`. The Virasoro `window_site_model_of` is re-derived from it. Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSiteModel

open UpperDesign OuterStrip UpperA5WindowCombQuad UpperA5WindowChart UpperA5HatChart
open UpperA5WindowDensity UpperE8 UpperE1 UpperE10 FormalResearch.Special UpperA5WindowShell
open UpperA5WindowCombSide UpperA5MidModelSum UpperA5WindowJets UpperA5SiteError
open UpperA5MidGronwall UpperA5MidCore
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb

/-- The E8 (iii) model weight. -/
noncomputable def modelWt (n : ℕ) : ℝ :=
  (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|))

/-- General-weight exported package of the site model over `D : UpperDatum` and
`T : TipThermalDatum D.toOuterTipDatum` (`cts:upper-vac`, `ctu:upper-transfer`): the `E10Of` weight
`A` (holomorphic on `B(0, R')`, `R' = κ τ0/(2λ)`, bound `Mw`, identity with `windowCombWeightOf`,
Taylor clause), the continuous model weight `mt` and buffer-free height `W` (both `WOn (3N)`, with
their real-index formulas), the flat bound of `mt * W`, the window chart identities on `[2, N]`,
and the comparison of the weighted site sum with `∫_1^N Re A(-κ s_Ai) mt W`. -/
def SiteModelOutOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (τ0 a0 : ℝ) (rs C C' : ℝ) (P : UpperParams) (c _d : ℝ) : Prop :=
  ∃ (A : ℂ → ℂ) (g1 Mw Km Kw : ℝ) (mt W : ℝ → ℝ),
    0 ≤ Mw ∧ Mw ≤ C ∧ 0 ≤ Km ∧ 0 ≤ Kw ∧
    |airyZero (Nsplit P.toCutoffParams c + 1)| < kappaComb * τ0 / (2 * lam c) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
      |kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x| < kappaComb * τ0 / (2 * lam c)) ∧
    DifferentiableOn ℂ A (Metric.ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c))) ∧
    (∀ u ∈ Metric.ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)), ‖A u‖ ≤ Mw) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
      A ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ) =
        ((windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x : ℝ) : ℂ)) ∧
    |g1 - g1GeoZero| ≤ Mw * delta P.toCutoffParams c ∧
    (∀ u ∈ Metric.ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)),
      ‖A u - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * u / (kappaComb : ℂ))‖ ≤
        Mw * (lam c ^ 2 * (1 + ‖u‖ ^ 2) + c⁻¹)) ∧
    WOn (3 * (Nsplit P.toCutoffParams c : ℝ)) mt Km ∧ WOn (3 * (Nsplit P.toCutoffParams c : ℝ)) W Kw ∧
    (∀ a : ℝ, 2 * a0 ≤ a → mt a = kappaComb * airySite1 a ^ 2 / (2 * π ^ 2) / (airySite a - airySite 1)) ∧
    (∀ a : ℝ, 2 * a0 ≤ a → a ≤ (Nsplit P.toCutoffParams c : ℝ) →
      W a = (1 - airySite 1 / airySite a) *
        Real.exp (|airyZero 1| * lam c / kappaComb *
          deriv (fun y => langerK (chiTildeOf D.toOuterTipDatum P.toCutoffParams c a) y) xiStar) *
        (Rdel (delta P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c a) *
            (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
              (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c a)) * (kappaComb * airySite a)))) -
          qsAmpOf D P.toCutoffParams c a)) ∧
    (∀ t : ℝ, 1 ≤ t → t ≤ (Nsplit P.toCutoffParams c : ℝ) →
      mt t * W t ≤ C' * (c ^ (-(4 / 3) : ℝ) * Real.log c)) ∧
    (∀ t : ℝ, 2 ≤ t → t ≤ (Nsplit P.toCutoffParams c : ℝ) →
      xiStar - rs ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ∧
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c ∧
      sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) = airySite t ∧
      (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re =
        windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t)) ∧
    |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
          (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * Pi0Of D P c n -
      ∫ t in (1 : ℝ)..(Nsplit P.toCutoffParams c : ℝ),
        (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re * (mt t * W t)| ≤
      C' * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- The exported package of the site model (Virasoro specialization). -/
def SiteModelOut (τ0 a0 : ℝ) (rs C C' : ℝ) (P : UpperParams) (c _d : ℝ) : Prop :=
  ∃ (A : ℂ → ℂ) (g1 Mw Km Kw : ℝ) (mt W : ℝ → ℝ),
    0 ≤ Mw ∧ Mw ≤ C ∧ 0 ≤ Km ∧ 0 ≤ Kw ∧
    |airyZero (Nsplit P.toCutoffParams c + 1)| < kappaComb * τ0 / (2 * lam c) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P.toCutoffParams c →
      |kappaComb * sigmaHat P.toCutoffParams c x| < kappaComb * τ0 / (2 * lam c)) ∧
    DifferentiableOn ℂ A (Metric.ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c))) ∧
    (∀ u ∈ Metric.ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)), ‖A u‖ ≤ Mw) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P.toCutoffParams c →
      A ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ) =
        ((windowCombWeight P.toCutoffParams c x : ℝ) : ℂ)) ∧
    |g1 - g1GeoZero| ≤ Mw * delta P.toCutoffParams c ∧
    (∀ u ∈ Metric.ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)),
      ‖A u - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * u / (kappaComb : ℂ))‖ ≤
        Mw * (lam c ^ 2 * (1 + ‖u‖ ^ 2) + c⁻¹)) ∧
    WOn (3 * (Nsplit P.toCutoffParams c : ℝ)) mt Km ∧ WOn (3 * (Nsplit P.toCutoffParams c : ℝ)) W Kw ∧
    (∀ a : ℝ, 2 * a0 ≤ a → mt a = kappaComb * airySite1 a ^ 2 / (2 * π ^ 2) / (airySite a - airySite 1)) ∧
    (∀ a : ℝ, 2 * a0 ≤ a → a ≤ (Nsplit P.toCutoffParams c : ℝ) →
      W a = (1 - airySite 1 / airySite a) *
        Real.exp (|airyZero 1| * lam c / kappaComb *
          deriv (fun y => langerK (chiTilde P.toCutoffParams c a) y) xiStar) *
        (Rdel (delta P.toCutoffParams c) (chiTilde P.toCutoffParams c a) *
            (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c (aOfX (chiTilde P.toCutoffParams c a)) *
              (kappaComb * airySite a)))) -
          qsAmp P.toCutoffParams c a)) ∧
    (∀ t : ℝ, 1 ≤ t → t ≤ (Nsplit P.toCutoffParams c : ℝ) →
      mt t * W t ≤ C' * (c ^ (-(4 / 3) : ℝ) * Real.log c)) ∧
    (∀ t : ℝ, 2 ≤ t → t ≤ (Nsplit P.toCutoffParams c : ℝ) →
      xiStar - rs ≤ chiTilde P.toCutoffParams c t ∧ chiTilde P.toCutoffParams c t ≤ xsplit P.toCutoffParams c ∧
      sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c t) = airySite t ∧
      (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re = windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c t)) ∧
    |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) * Pi0 P c n -
      ∫ t in (1 : ℝ)..(Nsplit P.toCutoffParams c : ℝ),
        (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re * (mt t * W t)| ≤
      C' * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- Extracting the comb-side hypotheses (`hwC`, `hrad`, `hwin`) that `WindowHatSideOf` consumes
directly from a `SiteModelOutOf D T` witness (`cts:upper-vac`, `ctu:upper-transfer`). -/
lemma SiteModelOutOf.comb_hypotheses {D : UpperDatum} {T : TipThermalDatum D.toOuterTipDatum}
    {τ0 a0 rs C C' : ℝ} {P : UpperParams} {c d : ℝ} (hrs : 0 < rs)
    (hout : SiteModelOutOf D T τ0 a0 rs C C' P c d) :
    (∀ x : ℝ, xiStar < x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
      |windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x| ≤ C) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
      |kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x| < kappaComb * τ0 / (2 * lam c)) ∧
    (∀ t : ℝ, 2 ≤ t → t ≤ (Nsplit P.toCutoffParams c : ℝ) →
      xiStar - rs ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ∧
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c ∧
      sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
        (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) = airySite t) := by
  obtain ⟨A, g1, Mw, Km, Kw, mt, W, -, hMwC, -, -, -, hrad, -, hAb, hident, -, -, -, -, -, -, -, hwin, -⟩ := hout
  refine ⟨fun x hxξ hxhi => ?_, hrad, fun t ht2 htN =>
    ⟨(hwin t ht2 htN).1, (hwin t ht2 htN).2.1, (hwin t ht2 htN).2.2.1⟩⟩
  have hlo : xiStar - rs ≤ x := by linarith only [hxξ, hrs]
  have hb := hrad x hlo hxhi
  have hmem : ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ) ∈
      Metric.ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hb
  have h1 := hAb _ hmem
  rw [hident x hlo hxhi, Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1.trans hMwC

/-- **General-weight site model** over `D : UpperDatum` and `T : TipThermalDatum D.toOuterTipDatum`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem window_site_model_ofOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (h10 : E10Of D.toOuterTipDatum T) :
    ∃ τ0 : ℝ, 0 < τ0 ∧ ∃ a0 : ℝ, 1 ≤ a0 ∧ UniformEstBuf (SiteModelOutOf D T τ0 a0) := by
  have hse := window_site_error_ofOf D T h10
  obtain ⟨τ0, hτ0, h10u⟩ := h10
  obtain ⟨a0m, Km, ha0m, hKm, hmtw⟩ := mt_wOn
  obtain ⟨a0c, ha0c, νs, hνs, hclean⟩ := midCleanOf_wOn D
  refine ⟨τ0, hτ0, max a0m a0c, le_max_of_le_left ha0m, ?_⟩
  have A1 := UniformEstBuf.plus hse
  have A5 := UniformEstBuf.plus (UniformEst.toBuf h10u)
  have hall := UniformEstBuf.and A1 A5 MonoSt.plus MonoSt.plus
  refine UniformEstBuf.bind' hall ?_
  obtain ⟨rg, hrg, hrgξ, hgeo⟩ := window_chart_boundsOf D.toOuterTipDatum
  obtain ⟨Cm, hCm, nb, hnb2, hclose⟩ := model_close
  obtain ⟨νM, hνM, hbufall⟩ := coshm1Of_mid_size D
  obtain ⟨νp, hνp, hpiall⟩ := pi_model_sizeOf D
  obtain ⟨ν1, hν1, hrad⟩ := radius_cap τ0 hτ0
  have hk10 : 0 < kTip / 10 := by have := kTip_pos; positivity
  refine ⟨rg, hrg, fun rs hrs hrsr => ⟨⟨min (min νs νM) (min (min νp ν1) (kTip / 10)), fun _ => 0, 0, 0⟩,
    lt_min (lt_min hνs hνM) (lt_min (lt_min hνp hν1) hk10), fun P₀ hP₀ C₁ hC₁ =>
    ⟨C₁, hC₁, fun P hP hPR C₁' hC₁' => ?_⟩⟩⟩
  have hν0 : P.toCutoffParams.ν0 ≤ min (min νs νM) (min (min νp ν1) (kTip / 10)) := hP ▸ hP₀.1
  have hνs' : P.toCutoffParams.ν0 ≤ νs := hν0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hνM' : P.ν0 ≤ νM := hν0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hνp' : P.ν0 ≤ νp := hν0.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hν1' : P.toCutoffParams.ν0 ≤ ν1 :=
    hν0.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hν10 : P.toCutoffParams.ν0 ≤ kTip / 10 := hν0.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Kc, c1c, hKc, hc1c, hcl⟩ := hclean P.toCutoffParams hνs'
  obtain ⟨Cb0, Cb, c1b, hbuf⟩ := hbufall P hνM'
  obtain ⟨Cp0, c1p, hpi⟩ := hpiall P hνp'
  have hk := kappaComb_pos
  have hkT := kTip_pos
  have hn0 : 2 ≤ P.n0 := P.two_le_n0
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, K0 = max (max P.n0 nb) ⌈2 * max a0m a0c⌉₊ := ⟨_, rfl⟩
  obtain ⟨Kk, hKk⟩ : ∃ Kk : ℝ, Kk = Km + Kc + 2 * Km * Kc := ⟨_, rfl⟩
  have hKk0 : 0 ≤ Kk := by rw [hKk]; positivity
  obtain ⟨Fk, hFk⟩ : ∃ Fk : ℝ, Fk = (2 * ((K0 + 1 : ℕ) : ℝ)) ^ Kk := ⟨_, rfl⟩
  have hFk0 : 0 ≤ Fk := by rw [hFk]; positivity
  obtain ⟨Cm0, hCm0⟩ : ∃ Cm0 : ℝ, Cm0 = (36 * π ^ 2) ^ 2 / (2 * π ^ 2 * (4 / 5)) := ⟨_, rfl⟩
  have hCm00 : 0 ≤ Cm0 := by rw [hCm0]; positivity
  obtain ⟨Kbuf, hKbuf⟩ : ∃ Kbuf : ℝ, Kbuf = 4 + 3 * P.ν0 ^ (1 / 3 : ℝ) * (2 + kTip ^ (-(2 / 3) : ℝ)) +
      3 / 2 * P.ν0 ^ (2 / 3 : ℝ) * (kTip ^ (-(2 / 3) : ℝ) + 1) := ⟨_, rfl⟩
  have hKbuf0 : 0 ≤ Kbuf := by
    rw [hKbuf]; have := P.ν0_pos; positivity
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = (K0 + 1) * Fk * (2 * |Cp0|) + (K0 + 1) * |Cp0| + Cm0 * |Cb| * Kbuf +
      4 * Cm * |Cp0| + 3 * max 1 (600000000000000 * (1 + 2 * Kk) + Kk) * Fk * (2 * |Cp0|) := ⟨_, rfl⟩
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; positivity
  refine ⟨C₁' + C₁ * Θ, by have := zero_le_one.trans hC₁; positivity, fun D_ hD => ?_⟩
  have hev := hgeo rs hrs hrsr P.toCutoffParams hν10
  have hνpos := P.ν0_pos
  obtain ⟨c1mo, hc1mo, hmo⟩ := chiTildeOf_mono D.toOuterTipDatum P.toCutoffParams hν10
  obtain ⟨c1sg, hc1sg, hsg⟩ := sigmaHatOf_chiTildeOf_real D.toOuterTipDatum P.toCutoffParams hν10
  obtain ⟨c₀, hc₀⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop
    (max (max (max (max c1c c1b) c1p) (max 3 (2 * (a0m + K0 + 1) / P.ν0))) (max c1mo c1sg))))
  refine ⟨c₀, fun c hc d hd hS => ?_⟩
  obtain ⟨hG, hcc⟩ := hc₀ c hc
  simp only [max_le_iff] at hcc
  obtain ⟨⟨⟨⟨hcc1, hcc2⟩, hcc3⟩, hc3, hcν⟩, hcmo, hcsg⟩ := hcc
  obtain ⟨⟨_, Cs', -, -, hCs', hCs'le, hsite⟩, ⟨Mw, _, hMw, hMwle, -, -, h10c⟩⟩ := hS
  obtain ⟨hlo, hhi, hN, ⟨hNlo, hNhi⟩, hS', hL, hLlo, huhi, hderiv, hcont, hχ⟩ := hG
  obtain ⟨hRad, hchart, A, g1, hA, hAb, hident, hg, hjet⟩ := h10c
  set N := Nsplit P.toCutoffParams c with hNdef
  have hc0 : 0 < c := by linarith
  have hlog : 1 ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]; have := Real.exp_one_lt_d9; linarith only [this, hc3]
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = c ^ (-(4 / 3) : ℝ) * Real.log c := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; have := Real.rpow_nonneg hc0.le (-(4 / 3) : ℝ); positivity
  have hNbig : a0m + K0 + 1 ≤ (N : ℝ) := by
    have h1 : 2 * (a0m + K0 + 1) ≤ P.ν0 * c := by
      have := (div_le_iff₀ hνpos).mp hcν
      linarith only [this]
    linarith only [h1, hNlo]
  have hNK : K0 + 1 ≤ N := by
    have : ((K0 + 1 : ℕ) : ℝ) ≤ N := by push_cast; linarith only [hNbig, ha0m]
    exact_mod_cast this
  obtain ⟨W, hW, hWk, hWr⟩ := hcl c hcc1
  obtain ⟨mt, hmt, hmtf⟩ := hmtw (3 * (N : ℝ)) (by linarith only [hNbig, hKk0, ha0c, hNlo])
  have hNA : (N : ℝ) ≤ 3 * (N : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hR : 0 < kappaComb * τ0 / (2 * lam c) := by
    have : 0 < lam c := by unfold lam lambdaComb; positivity
    positivity
  have hMw0 : 0 ≤ Mw := by
    have := hAb 0 (by simpa using hR)
    exact (norm_nonneg _).trans this
  obtain ⟨g, g1', g2', hgeq, hgd1, hgd2, hgb0, hgb1, hgb2⟩ := window_weight_jets_site (A := A) (N := (N : ℝ))
    hR hA hAb (fun t ht => hrad P.toCutoffParams hν1' c hc0 hN t ht.1 ht.2)
  -- integers in the window
  have hairy : ∀ n ∈ Finset.Icc 2 N, -(kappaComb * airySite (n : ℝ)) = airyZero n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [airySite_nodes (by omega), abs_of_neg (airyZero_neg n)]
    field_simp
  have hgw : ∀ n ∈ Finset.Icc 2 N, g n =
      windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
        (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) := by
    intro n hn
    obtain ⟨hx, hxz⟩ := hχ n hn
    have hn1 : (n : ℝ) ∈ Icc 1 (N : ℝ) := by
      rw [Finset.mem_Icc] at hn
      exact ⟨by exact_mod_cast (by omega : 1 ≤ n), by exact_mod_cast hn.2⟩
    rw [hgeq _ hn1, hairy n hn]
    have h1 := hident (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) hx.1 hx.2
    have h2 : -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
        (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n)) = airyZero n := hxz
    rw [h2] at h1
    rw [h1, Complex.ofReal_re]
    rfl
  -- the integer data
  have hkey : ∀ k : ℕ, K0 < k → k ≤ N →
      P.n0 < k ∧ 2 * a0m ≤ (k : ℝ) ∧ 2 * a0c ≤ (k : ℝ) ∧ nb ≤ k := by
    intro k hk1 hk2
    have h1 : 2 * max a0m a0c ≤ (k : ℝ) := by
      have : ⌈2 * max a0m a0c⌉₊ ≤ k := by rw [hK0] at hk1; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    refine ⟨by rw [hK0] at hk1; omega, by linarith only [h1, le_max_left a0m a0c],
      by linarith only [h1, le_max_right a0m a0c], by rw [hK0] at hk1; omega⟩
  have hbs0 : ∀ k : ℕ, 0 ≤ bufSize c (lam c) (k : ℝ) := by
    intro k
    have hl : 0 ≤ lam c := by unfold lam lambdaComb; positivity
    have hlg : 0 ≤ Real.log c := by linarith only [hlog]
    unfold bufSize
    positivity
  have hdata : ∀ k : ℕ, K0 < k → k ≤ N →
      (0 ≤ W k ∧ W k ≤ coshm1Of D P c k ∧ 0 ≤ modelWt k ∧ 0 ≤ mt k ∧
        |modelWt k - mt k| ≤ Cm * (k : ℝ) ^ (-2 : ℝ) * mt k ∧ mt k ≤ 2 * modelWt k ∧
        modelWt k * (coshm1Of D P c k - W k) ≤ Cm0 * |Cb| * ((k : ℝ) ^ (-(4 / 3) : ℝ) * bufSize c (lam c) k) ∧
        modelWt k * coshm1Of D P c k ≤ Cp0 * ε) := by
    intro k hk1 hk2
    obtain ⟨hkn0, hka, hkc, hknb⟩ := hkey k hk1 hk2
    have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk2
    have hk2' : 2 ≤ k := by omega
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    obtain ⟨-, -, hW0, hWc, hbf⟩ := hbuf c hcc2 k hkn0 hk2
    have hWeq := hWk k hkc hkN
    obtain ⟨hmw, hmw0⟩ := model_weight_le hk2'
    obtain ⟨hcl1, hcl2⟩ := hclose k hknb
    have hmtk := hmtf (k : ℝ) hka
    have hmtpos : 0 < mt k := hmt.pos hk1r (hkN.trans hNA)
    have hpk := (hpi c hcc3 k hkn0 hk2).1
    have hmeq : modelWt k = (1 / airyAi' (airyZero k) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero k| - |airyZero 1|)) := rfl
    rw [hWeq]
    rw [hmtk]
    refine ⟨hW0, hWc, hmw0, by rw [← hmtk]; exact hmtpos.le, hcl1, hcl2, ?_, by rw [hε]; exact hpk⟩
    have h1 : 0 ≤ coshm1Of D P c k - Upsilon c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) k *
        (Rdel (delta P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
            (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
          qSubOf D P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) := by
      linarith only [hWc]
    have h2 : coshm1Of D P c k - Upsilon c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) k *
        (Rdel (delta P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
            (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
          qSubOf D P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) ≤
        |Cb| * bufSize c (lam c) k :=
      hbf.trans (mul_le_mul_of_nonneg_right (le_abs_self Cb) (hbs0 k))
    have hmm : modelWt k ≤ Cm0 * (k : ℝ) ^ (-(4 / 3) : ℝ) := by rw [hCm0]; exact hmw
    calc modelWt k * _ ≤ (Cm0 * (k : ℝ) ^ (-(4 / 3) : ℝ)) * (|Cb| * bufSize c (lam c) k) :=
          mul_le_mul hmm h2 h1 (by have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) k) (-(4 / 3) : ℝ); positivity)
      _ = _ := by ring
  -- flat bound of the product
  have hBi0 : 0 ≤ 2 * |Cp0| * ε := by positivity
  have hint : ∀ k : ℕ, K0 + 1 ≤ k → k ≤ N → (fun a => mt a * W a) k ≤ 2 * |Cp0| * ε := by
    intro k hk1 hk2
    obtain ⟨hW0, hWc, hm0, hmt0, -, hm2, -, hpk⟩ := hdata k (by omega) hk2
    show mt k * W k ≤ _
    have h1 : mt k * W k ≤ (2 * modelWt k) * coshm1Of D P c k := mul_le_mul hm2 hWc hW0 (by positivity)
    have h2 : 2 * (modelWt k * coshm1Of D P c k) ≤ 2 * (|Cp0| * ε) :=
      mul_le_mul_of_nonneg_left (hpk.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε0)) (by norm_num)
    nlinarith only [h1, h2]
  have hflat : ∀ t : ℝ, 1 ≤ t → t ≤ N → mt t * W t ≤ Fk * (2 * |Cp0| * ε) := by
    intro t ht1 htN
    rw [hFk, hKk]
    exact wOn_flat (hmt.mul hW) (by omega) hNK hNA hBi0 hint ht1 htN
  -- the midpoint comparison
  have hmid := mid_model_abstract (N := N) (k0 := K0 + 1) hN (Mg := Mw) (Kg := 600000000000000 * Mw)
    (Bi := 2 * |Cp0| * ε) (by omega) hNK hNA hmt hW hMw0 (by positivity) hBi0 hgd1 hgd2 hgb0
    (fun t ht => (hgb1 t ht).trans (div_le_div_of_nonneg_right (by nlinarith only [hMw0]) (by linarith only [ht.1])))
    (fun t ht => (hgb2 t ht).trans (div_le_div_of_nonneg_right (by nlinarith only [hMw0]) (by positivity)))
    hint
  -- the discrete comparison
  have hdisc := site_model_abstract (N := N) (n0 := P.n0) (K0 := K0) (by rw [hK0]; omega) (by omega)
    (Mw := Mw) (Bflat := Fk * (2 * |Cp0| * ε)) (Bm := |Cp0| * ε) (Cm := Cm) hMw0 hCm (by positivity) (by positivity)
    (g := g) (mtf := mt) (Wf := W) (m := modelWt) (coshm := fun k => coshm1Of D P c k)
    (bs := fun k => Cm0 * |Cb| * ((k : ℝ) ^ (-(4 / 3) : ℝ) * bufSize c (lam c) k))
    (fun k hk => by
      rw [Finset.mem_Icc] at hk
      have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.2
      exact hgb0 k ⟨hk1r, hkN⟩)
    (fun k hk => by
      rw [Finset.mem_Icc] at hk
      have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.2
      exact ⟨mul_nonneg (hmt.pos hk1r (hkN.trans hNA)).le (hW.pos hk1r (hkN.trans hNA)).le, hflat _ hk1r hkN⟩)
    (fun k hk => by
      rw [Finset.mem_Ioc] at hk
      obtain ⟨-, -, hW0, hWc, -⟩ := hbuf c hcc2 k hk.1 hk.2
      have hpk := (hpi c hcc3 k hk.1 hk.2).1
      have hm0 := (model_weight_le (by omega : 2 ≤ k)).2
      have hc0' : 0 ≤ coshm1Of D P c k := hW0.trans hWc
      refine ⟨mul_nonneg hm0 hc0', ?_⟩
      have hh : modelWt k * coshm1Of D P c k ≤ Cp0 * ε := by rw [hε]; exact hpk
      exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε0))
    (fun k hk => by
      obtain ⟨hW0, hWc, hm0, hmt0, h5, h6, h7, -⟩ := hdata k (Finset.mem_Ioc.mp hk).1 (Finset.mem_Ioc.mp hk).2
      exact ⟨hW0, hWc, hm0, hmt0, h5, h6, h7⟩)
  -- the buffer sum
  have hbsum : ∑ k ∈ Finset.Ioc K0 N, Cm0 * |Cb| * ((k : ℝ) ^ (-(4 / 3) : ℝ) * bufSize c (lam c) k) ≤
      Cm0 * |Cb| * Kbuf * ε := by
    rw [← Finset.mul_sum]
    have := buf_sum_le (n0 := K0) (N := N) (c := c) (lamv := lam c) (kT := kTip ^ (-(2 / 3) : ℝ)) (ν := P.ν0)
      (by linarith only [hc3]) hlog hνpos.le P.ν0_lt_one.le (by positivity) (lam_eq hc0) hNhi
    rw [← hKbuf, ← hε] at this
    calc Cm0 * |Cb| * ∑ k ∈ Finset.Ioc K0 N, (k : ℝ) ^ (-(4 / 3) : ℝ) * bufSize c (lam c) k
        ≤ Cm0 * |Cb| * (Kbuf * ε) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hB1 : (K0 + 1) * (Mw * (Fk * (2 * |Cp0| * ε))) + (K0 + 1) * (Mw * (|Cp0| * ε)) +
      Mw * ∑ k ∈ Finset.Ioc K0 N, Cm0 * |Cb| * ((k : ℝ) ^ (-(4 / 3) : ℝ) * bufSize c (lam c) k) +
        4 * Mw * Cm * (|Cp0| * ε) ≤
      Mw * ε * ((K0 + 1) * Fk * (2 * |Cp0|) + (K0 + 1) * |Cp0| + Cm0 * |Cb| * Kbuf + 4 * Cm * |Cp0|) := by
    have := mul_le_mul_of_nonneg_left hbsum hMw0
    nlinarith only [this]
  have hMax : max Mw (600000000000000 * Mw + 2 * (600000000000000 * Mw) * Kk + Mw * Kk) ≤
      Mw * max 1 (600000000000000 * (1 + 2 * Kk) + Kk) := by
    refine max_le ?_ ?_
    · nlinarith only [hMw0, le_max_left 1 (600000000000000 * (1 + 2 * Kk) + Kk)]
    · have := mul_le_mul_of_nonneg_left (le_max_right 1 (600000000000000 * (1 + 2 * Kk) + Kk)) hMw0
      nlinarith only [this]
  have hB2 : 3 * (max Mw (600000000000000 * Mw + 2 * (600000000000000 * Mw) * Kk + Mw * Kk) *
      (Fk * (2 * |Cp0| * ε))) ≤
      Mw * ε * (3 * max 1 (600000000000000 * (1 + 2 * Kk) + Kk) * Fk * (2 * |Cp0|)) := by
    have h0 : 0 ≤ Fk * (2 * |Cp0| * ε) := by positivity
    have := mul_le_mul_of_nonneg_right hMax h0
    nlinarith only [this]
  rw [← hKk, ← hFk] at hmid
  -- assemble
  have hwin : ∀ t : ℝ, 2 ≤ t → t ≤ (N : ℝ) →
      xiStar - rs ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ∧
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c ∧
      sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) = airySite t ∧
      (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re =
        windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
          (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) := by
    intro t ht2 htN
    have hn0' : 2 ≤ P.n0 := hn0
    have hK2 : 2 ≤ K0 := by rw [hK0]; omega
    have hN2 : 2 ≤ N := by omega
    obtain ⟨hmon, -⟩ := hmo c hcmo
    obtain ⟨hx2, -⟩ := hχ 2 (Finset.mem_Icc.mpr ⟨le_rfl, hN2⟩)
    obtain ⟨hxN, -⟩ := hχ N (Finset.mem_Icc.mpr ⟨hN2, le_rfl⟩)
    have h2t : chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((2 : ℕ) : ℝ) ≤
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c t :=
      hmon (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 (by linarith only [ht2])) (by exact_mod_cast ht2)
    have htN' : chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ≤
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c (N : ℝ) :=
      hmon (Set.mem_Ici.2 (by linarith only [ht2])) (Set.mem_Ici.2 (by exact_mod_cast (by omega : 1 ≤ N))) htN
    have hlo' : xiStar - rs ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c t := le_trans hx2.1 h2t
    have hhi' : chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c :=
      le_trans htN' hxN.2
    have hsg' := hsg c hcsg t (by linarith only [ht2]) htN
    refine ⟨hlo', hhi', hsg', ?_⟩
    have h1 := hident _ hlo' hhi'
    rw [hsg'] at h1
    rw [h1, Complex.ofReal_re]
    rfl
  have hK0n : (1 : ℝ) ≤ (K0 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) K0; linarith only [this]
  have hFT : Fk * (2 * |Cp0| * ε) ≤ (C₁' + C₁ * Θ) * ε := by
    have h1 : Fk * (2 * |Cp0|) ≤ Θ := by
      rw [hΘ]
      have h2 : 0 ≤ Fk * (2 * |Cp0|) := by positivity
      have h3 : 0 ≤ (K0 + 1) * |Cp0| := by positivity
      have h4 : 0 ≤ Cm0 * |Cb| * Kbuf := by positivity
      have h5 : 0 ≤ 4 * Cm * |Cp0| := by positivity
      have h6 : 0 ≤ 3 * max 1 (600000000000000 * (1 + 2 * Kk) + Kk) * Fk * (2 * |Cp0|) := by positivity
      nlinarith only [h2, h3, h4, h5, h6, hK0n, mul_le_mul_of_nonneg_right hK0n h2]
    have h7 : Θ ≤ C₁ * Θ := by nlinarith only [hΘ0, hC₁]
    have h8 : 0 ≤ C₁' := hC₁'
    nlinarith only [h1, h7, h8, hε0]
  refine ⟨A, g1, Mw, Km, Kc, mt, W, hMw0, hMwle, hKm, hKc, hRad, hchart, hA, hAb, fun x h1 h2 => hident x h1 h2,
    hg, hjet, hmt, hW,
    fun a ha => hmtf a (le_trans (by have := le_max_left a0m a0c; linarith only [this]) ha),
    fun a ha haN => hWr a (le_trans (by have := le_max_right a0m a0c; linarith only [this]) ha) haN,
    fun t ht1 htN => (hflat t ht1 htN).trans (by rw [← hε]; exact hFT), hwin, ?_⟩
  have hI : ∫ t in (1 : ℝ)..(N : ℝ), (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re * (mt t * W t) =
      ∫ t in (1 : ℝ)..(N : ℝ), g t * (mt t * W t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    rw [Set.uIcc_of_le hN1] at ht
    show (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re * (mt t * W t) = g t * (mt t * W t)
    rw [hgeq t ht]
  rw [hI]
  have hT1 : ∑ n ∈ Finset.Ioc P.n0 N,
        windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
          (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * (modelWt n * coshm1Of D P c n) =
      ∑ n ∈ Finset.Ioc P.n0 N, g n * (modelWt n * coshm1Of D P c n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    rw [hgw n (Finset.mem_Icc.mpr ⟨by omega, hn.2⟩)]
  have hsite' : |∑ n ∈ Finset.Icc 2 N,
        windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
          (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * Pi0Of D P c n -
        ∑ n ∈ Finset.Ioc P.n0 N, g n * (modelWt n * coshm1Of D P c n)| ≤ Cs' * ε := by
    rw [← hT1, hε]; exact hsite
  have hsum2 : ∑ n ∈ Finset.Icc 2 N,
        windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
          (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * Pi0Of D P c n -
        ∫ t in (1 : ℝ)..(N : ℝ), g t * (mt t * W t) =
      (∑ n ∈ Finset.Icc 2 N,
          windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
            (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * Pi0Of D P c n -
        ∑ n ∈ Finset.Ioc P.n0 N, g n * (modelWt n * coshm1Of D P c n)) +
      ((∑ n ∈ Finset.Ioc P.n0 N, g n * (modelWt n * coshm1Of D P c n)) -
        ∑ n ∈ Finset.Icc 2 N, g n * (mt n * W n)) +
      ((∑ n ∈ Finset.Icc 2 N, g n * (mt n * W n)) - ∫ t in (1 : ℝ)..(N : ℝ), g t * (mt t * W t)) := by ring
  rw [hsum2]
  have hd2 := hdisc
  rw [abs_sub_comm] at hd2
  have hfin : Cs' * ε + ((K0 + 1) * (Mw * (Fk * (2 * |Cp0| * ε))) + (K0 + 1) * (Mw * (|Cp0| * ε)) +
      Mw * ∑ k ∈ Finset.Ioc K0 N, Cm0 * |Cb| * ((k : ℝ) ^ (-(4 / 3) : ℝ) * bufSize c (lam c) k) +
        4 * Mw * Cm * (|Cp0| * ε)) + 3 * (max Mw (600000000000000 * Mw + 2 * (600000000000000 * Mw) * Kk + Mw * Kk) *
      (Fk * (2 * |Cp0| * ε))) ≤ (C₁' + C₁ * Θ) * ε := by
    have hMΘ : Mw * ε * Θ ≤ C₁ * Θ * ε := by
      have := mul_le_mul_of_nonneg_right hMwle (mul_nonneg hε0 hΘ0)
      nlinarith only [this]
    have hΘeq : Mw * ε * Θ = Mw * ε * ((K0 + 1) * Fk * (2 * |Cp0|) + (K0 + 1) * |Cp0| + Cm0 * |Cb| * Kbuf +
        4 * Cm * |Cp0|) + Mw * ε * (3 * max 1 (600000000000000 * (1 + 2 * Kk) + Kk) * Fk * (2 * |Cp0|)) := by
      rw [hΘ]; ring
    have hCs : Cs' * ε ≤ C₁' * ε := mul_le_mul_of_nonneg_right hCs'le hε0
    nlinarith only [hB1, hB2, hMΘ, hΘeq, hCs]
  refine le_trans (abs_add_three _ _ _) ?_
  exact le_trans (le_trans (add_le_add (add_le_add hsite' hd2) hmid) hfin) (le_of_eq (by rw [hε]))

/-- Unconditional general-weight site model over `D : UpperDatum` and
`T : TipThermalDatum D.toOuterTipDatum`, discharging `UpperE10.e10Of` (`cts:upper-vac`,
`ctu:upper-transfer`). -/
theorem window_site_modelOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum) :
    ∃ τ0 : ℝ, 0 < τ0 ∧ ∃ a0 : ℝ, 1 ≤ a0 ∧ UniformEstBuf (SiteModelOutOf D T τ0 a0) :=
  window_site_model_ofOf D T (e10Of D.toOuterTipDatum T)

/-- Virasoro site model (re-derived from `window_site_model_ofOf`). -/
theorem window_site_model_of (h10 : E10) :
    ∃ τ0 : ℝ, 0 < τ0 ∧ ∃ a0 : ℝ, 1 ≤ a0 ∧ UniformEstBuf (SiteModelOut τ0 a0) := by
  obtain ⟨τ0, hτ0, a0, ha0, r0, hr0, hOf⟩ :=
    window_site_model_ofOf virasoroUpperDatum virasoroTipThermalDatum (e10Of_of_virasoro h10)
  obtain ⟨ρ, hρ, hwin⟩ := UpperE7.virasoro_tip_window_eq
  have hkt := kTip_pos
  refine ⟨τ0, hτ0, a0, ha0, min r0 (ρ / 2), lt_min hr0 (half_pos hρ), fun rs hrs hrsr => ?_⟩
  have hrsρ : rs ≤ ρ / 2 := hrsr.trans (min_le_right _ _)
  obtain ⟨R, hR, hP0⟩ := hOf rs hrs (hrsr.trans (min_le_left _ _))
  refine ⟨⟨min R.ν0max (kTip / 10), R.Kmin, R.CIlin, R.n0min⟩, lt_min hR (by positivity), fun P₀ hP₀ => ?_⟩
  have hP₀R : R.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), hP₀.2⟩
  have hν10 : P₀.ν0 ≤ kTip / 10 := hP₀.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hP0 P₀ hP₀R
  obtain ⟨c1v, hc1v, hvir⟩ := wtipOf_virasoro_eventually P₀ hν10
  refine ⟨C, hC, fun P hPe hPR => ?_⟩
  have hPR' : R.ok P := ⟨hPe ▸ hP₀R, hPR.2.1, hPR.2.2⟩
  obtain ⟨C', hC', hD⟩ := hP P hPe hPR'
  refine ⟨C', hC', fun D_ hD_ => ?_⟩
  obtain ⟨c0, hc0⟩ := hD D_ hD_
  refine ⟨max c0 (max c1v 1), fun c hc d hd => ?_⟩
  have hcv : c1v ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcpos : 0 < c := lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hc)
  obtain ⟨-, -, -, hPi0, -, -⟩ := hvir c hcv
  have hfun : chiTildeOf virasoroOuterTipDatum P.toCutoffParams c = chiTilde P.toCutoffParams c :=
    UpperE6.chiTildeOf_virasoro_fun P.toCutoffParams hcpos
  have hxsp : xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c :=
    UpperE6.xsplitOf_virasoro_pos P.toCutoffParams hcpos
  have hqfun : qsAmpOf virasoroUpperDatum P.toCutoffParams c = qsAmp P.toCutoffParams c :=
    qsAmpOf_virasoro_fun P.toCutoffParams hcpos
  have hxeq : ∀ x : ℝ, xiStar - rs ≤ x →
      sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x = sigmaHat P.toCutoffParams c x ∧
      windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c x =
        windowCombWeight P.toCutoffParams c x := by
    intro x hx
    have hxρ : xiStar - ρ < x := by linarith only [hx, hrsρ, hρ]
    obtain ⟨hτ, hF⟩ := hwin P.toCutoffParams c x hxρ
    refine ⟨?_, ?_⟩
    · unfold sigmaHatOf sigmaHat; rw [hτ]
    · unfold windowCombWeightOf windowCombWeight GgeoOf Ggeo; rw [hF]; rfl
  obtain ⟨A, g1, Mw, Km, Kw, mt, W, hMw0, hMwC, hKm, hKw, hRad, hchart, hA, hAb, hident, hg, hjet,
    hmtW, hWW, hmt, hW, hflat, hwin', hsum⟩ := hc0 c ((le_max_left _ _).trans hc) d hd
  simp only [virasoroUpperDatum_toOuterTipDatum, hxsp, hfun, hqfun] at hchart hident hW hwin' hsum
  refine ⟨A, g1, Mw, Km, Kw, mt, W, hMw0, hMwC, hKm, hKw, hRad,
    fun x hx1 hx2 => (hxeq x hx1).1 ▸ hchart x hx1 hx2,
    hA, hAb,
    fun x hx1 hx2 => by rw [← (hxeq x hx1).1, ← (hxeq x hx1).2]; exact hident x hx1 hx2,
    hg, hjet, hmtW, hWW, hmt, hW, hflat,
    fun t ht2 htN => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hwin' t ht2 htN
    rw [(hxeq _ h1).1] at h3
    rw [(hxeq _ h1).2] at h4
    exact ⟨h1, h2, h3, h4⟩
  · have hSeq : ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
          windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c
            (chiTilde P.toCutoffParams c (n : ℝ)) * Pi0Of virasoroUpperDatum P c n =
        ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
          windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c (n : ℝ)) * Pi0 P c n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hlo := (hwin' (n : ℝ) (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)).1
      rw [(hxeq _ hlo).2, hPi0 P hPe n]
    rwa [hSeq] at hsum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSiteModel.window_site_model_ofOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_site_model_ofOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSiteModel.window_site_modelOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_site_modelOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSiteModel.window_site_model_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_site_model_of

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSiteModel
