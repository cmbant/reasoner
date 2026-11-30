module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCSecant
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCPhase
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCB1E0
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCSigmaTwoSided
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubSecant
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipLink
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5

/-!
# The `C^up_sub` precision in the form the `E4` `Ẽ` assembly uses (`τ = σ_δ(a)²`, generic phase)

* `divQ_radius_eq`: the Cauchy radius of the divided difference `divQ` is immaterial (for nodes in the smaller ball): the `(r/2)²` of
  `csub_secant_close_herm` and the `secS r = 9r²/16` of the IBP branch's `secC1` give the same number;
* `psi_close_of_agree`: *any* holomorphic `ψ` on `ball 0 r` agreeing with `ψ^up_δ` on some interval `(-α, 0)` (the `AmpData` phase of `upperE4_cpre`)
  equals `ψ̃ = psiTilde K Ψ_c` there (identity theorem), hence `‖ψ - ψ_0‖ ≤ C_ψ δ` (`E0ii'`);
* `csubUp_precision_of_E0`: for `x` in the tip chart, `a = a(x)`, `σ = σ_δ(a)`, the nodes `-â = -(a + ψ(a)/c)`, `-σ²`:
  `|S₀ - C^up_sub(x)| ≤ C (δ + c⁻¹ + M² + Ψ/c)`, `S₀ = -2√(2π/(3x)) Re [-â, -σ²] Ev(ampB(·, a))`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned

/-- **The Cauchy radius of `divQ` is immaterial.**  Class: proved. -/
theorem divQ_radius_eq {h : ℂ → ℂ} {R₁ R₂ ρ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (h₁ : R₁ < ρ) (h₂ : R₂ < ρ)
    (hh : DifferentiableOn ℂ h (ball 0 ρ)) {c q : ℂ} (hc₁ : c ∈ ball (0 : ℂ) R₁) (hc₂ : c ∈ ball (0 : ℂ) R₂)
    (hq₁ : q ∈ ball (0 : ℂ) R₁) (hq₂ : q ∈ ball (0 : ℂ) R₂) : divQ h R₁ c q = divQ h R₂ c q := by
  by_cases hqc : q = c
  · rw [hqc, divQ_self hR₁ h₁ hh (mem_ball_zero_iff.mp hc₁), divQ_self hR₂ h₂ hh (mem_ball_zero_iff.mp hc₂)]
  · have e1 := divQ_eq hR₁ h₁ hh hc₁ hq₁
    have e2 := divQ_eq hR₂ h₂ hh hc₂ hq₂
    have hne : q - c ≠ 0 := sub_ne_zero.mpr hqc
    exact mul_left_cancel₀ hne (e1.symm.trans e2)

/-- A holomorphic `ψ` on `ball 0 r ⊆ ball 0 (K τ₀)` agreeing with `ψ^up_δ` on an interval `(-α, 0)` is the rescaled `Ψ_c`:
`ψ = psiTilde K Ψ_c` on `ball 0 r`.  Class: proved (identity theorem). -/
lemma eq_psiTilde_of_agree {δ τ0 r α CΨ : ℝ} {Ψc ψt : ℂ → ℂ} (hr : 0 < r) (hrK : r ≤ psiKtip * τ0)
    (hα : 0 < α) (hd : DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0)) (hb : ∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ CΨ)
    (hreal : ∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDelta δ τ : ℂ))
    (hψ : DifferentiableOn ℂ ψt (ball (0 : ℂ) r)) (hagree : ∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUp δ a : ℝ) : ℂ)) :
    ∀ a ∈ ball (0 : ℂ) r, ψt a = psiTilde psiKtip Ψc a := by
  have hK : 0 < psiKtip := by unfold psiKtip; have := betaTip_pos; positivity
  obtain ⟨a₁, ha₁, hup⟩ := psiUp_eq_psiDelta
  have hdt : DifferentiableOn ℂ (psiTilde psiKtip Ψc) (ball (0 : ℂ) r) :=
    (psiTilde_holo hK hd hb).1.mono (ball_subset_ball hrK)
  set ε : ℝ := min (min α a₁) r with hε
  have hεpos : 0 < ε := lt_min (lt_min hα ha₁) hr
  have hεα : ε ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have hεa : ε ≤ a₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hεr : ε ≤ r := min_le_right _ _
  -- agreement on `(-ε, 0)`
  have hag : ∀ a : ℝ, -ε < a → a < 0 → ψt (a : ℂ) = psiTilde psiKtip Ψc (a : ℂ) := by
    intro a ha1 ha2
    have haa : |a| < ε := by rw [abs_lt]; exact ⟨ha1, by linarith⟩
    have hup' : psiUp δ a = -psiKtip * psiDelta δ (-a / psiKtip) :=
      hup δ a (by linarith [(abs_lt.mp (haa.trans_le hεa)).1]) ha2
    rw [hagree a ha2 (haa.trans_le hεα), hup']
    have hτ : |-a / psiKtip| < τ0 := by
      rw [abs_div, abs_neg, abs_of_pos hK, div_lt_iff₀ hK]
      have : |a| < r := haa.trans_le hεr
      linarith
    unfold psiTilde
    have h1 : -(a : ℂ) / (psiKtip : ℂ) = ((-a / psiKtip : ℝ) : ℂ) := by push_cast; ring
    rw [h1, hreal _ hτ, Complex.ofReal_mul, Complex.ofReal_neg]
  have hevR : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), ψt (t : ℂ) = psiTilde psiKtip Ψc (t : ℂ) := by
    filter_upwards [Ioo_mem_nhdsLT (show -ε < 0 by linarith)] with t ht using hag t ht.1 ht.2
  have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ne_of_lt ht
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ψt z = psiTilde psiKtip Ψc z :=
    htend.frequently (hevR.frequently)
  have han1 : AnalyticOnNhd ℂ ψt (ball 0 r) := hψ.analyticOnNhd isOpen_ball
  have han2 : AnalyticOnNhd ℂ (psiTilde psiKtip Ψc) (ball 0 r) := hdt.analyticOnNhd isOpen_ball
  exact han1.eqOn_of_preconnected_of_frequently_eq han2 (convex_ball _ _).isPreconnected (mem_ball_self hr) hfreq

/-- `C^up_sub(x) = -2 √(2π/(3x)) Re [-a, 0] Ev(ampB_0(·, a))` for `a = a(x)` real, `|a| < R`, `R = (r/2)²`. -/
lemma csubUp_eq_divQ {r : ℝ} (hr : 0 < r) {rB : ℝ} (hrB : r ≤ rB)
    (hdivB : ∀ R : ℝ, 0 < R → R < rB ^ 2 → ∀ a : ℝ, |a| < R →
      divQ (evenPart (fun s => ampB0 s (a : ℂ))) R (-(a : ℂ)) 0 =
        if a = 0 then deriv (fun q : ℂ => B0ev q 0) 0 else (B0ev 0 (a : ℂ) - B0ev (-(a : ℂ)) (a : ℂ)) / (a : ℂ))
    {x : ℝ} (hx : |aOfX x| < (r / 2) ^ 2) :
    CsubUp x = -2 * Real.sqrt (2 * π / (3 * x)) *
      (divQ (evenPart (fun s => ampB0 s ((aOfX x : ℝ) : ℂ))) ((r / 2) ^ 2) (-((aOfX x : ℝ) : ℂ)) 0).re := by
  have hR : 0 < (r / 2) ^ 2 := by positivity
  have hRB : (r / 2) ^ 2 < rB ^ 2 := by nlinarith only [hr, hrB]
  rw [hdivB _ hR hRB _ hx]
  unfold CsubUp
  split_ifs <;> rfl

/-- **`C^up_sub` precision, in the form of the `E4` `Ẽ` assembly.**  For `x` in the tip chart, `a = a(x)`, `σ = σ_δ(a)`, any comb remainder `F`
(`‖F‖ ≤ M`, Hermitian, purely imaginary on the edge) and any holomorphic phase `ψ` on `ball 0 r` agreeing with `ψ^up_δ` on some `(-α, 0)`
(the `AmpData` phase of `upperE4_cpre`), `‖ψ‖ ≤ Ψ ≤ c · gammaRad r`:

`|S₀ - C^up_sub(x)| ≤ C (δ + c⁻¹ + M² + Ψ/c)`, `S₀ = -2√(2π/(3x)) Re [-â, -σ²] Ev(ampB(·, a))`, `â = a + ψ(a)/c`,

where `[q₁, q₂] = divQ · R q₁ q₂`, `R = (r/2)²` (any `R ∈ [(r/2)², r²)` gives the same number: `divQ_radius_eq`; the IBP branch's `secC1` uses
`secS r' = 9r'²/16` with `r' = r`).  `C, r_w, δ_1` depend on `r` only; the nodes are `-â` and `-σ²` with `τ = σ_δ(a)²` exactly (`‖τ‖ ≤ C_0² δ`
from `sigmaDelta_two_sided`).  With `M ≤ C_m λ`, `M² ≤ C_m² k_tip^{-4/3}/c` (`lam_sq_le`) and `Ψ` bounded this is `C'(δ + c⁻¹)`.
Class: proved from `E0`, `E0ii'`. -/
theorem csubUp_precision_of_E0 (h0 : E0) (h0' : E0ii') :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ C rw δ₁ : ℝ, 0 < C ∧ 0 < rw ∧ 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
      ∀ (c M Ψ α : ℝ) (F ψt : ℂ → ℂ), 1 ≤ c → 0 ≤ M → M ≤ 1 → 0 < α → Ψ ≤ c * gammaRad r →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        (∀ v : ℝ, |v| < 1 / 32 → (F ((v : ℂ) + Complex.I / 2)).re = 0) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
        (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUp δ a : ℝ) : ℂ)) →
        ∀ x : ℝ, |x - xiStar| < rw →
          |-2 * Real.sqrt (2 * π / (3 * x)) *
              (divQ (evenPart (fun s => ampB δ c F ψt s ((aOfX x : ℝ) : ℂ))) ((r / 2) ^ 2)
                (-(((aOfX x : ℝ) : ℂ) + ψt ((aOfX x : ℝ) : ℂ) / (c : ℂ))) (-(((sigmaDelta δ (aOfX x) : ℝ) : ℂ) ^ 2))).re -
            CsubUp x| ≤ C * (δ + 1 / c + M ^ 2 + Ψ / c) := by
  obtain ⟨τ0, C₁, hτ0, hC₁, hΨ⟩ := psiTilde_close_of_E0 h0 h0'
  obtain ⟨r₁, δ₁', hr₁, hδ₁', hherm⟩ := csub_secant_close_herm
  obtain ⟨rB, hrB, hdivB⟩ := divQ_ampB0_eq
  obtain ⟨rc, κ, a₁, hrc, hκ, ha₁, Hc⟩ := upperTip_chart
  obtain ⟨r₀', δ₀', C₀, hr₀', hδ₀', hC₀, htwo⟩ := sigmaDelta_two_sided
  have hK : 0 < psiKtip := by unfold psiKtip; have := betaTip_pos; positivity
  refine ⟨min (min r₁ (psiKtip * τ0)) rB, lt_min (lt_min hr₁ (by positivity)) hrB, fun r hr hrr => ?_⟩
  have hrr₁ : r ≤ r₁ := hrr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrK : r ≤ psiKtip * τ0 := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrB' : r ≤ rB := hrr.trans (min_le_right _ _)
  obtain ⟨C, hC, hmain⟩ := hherm r hr hrr₁
  set g : ℝ := gammaRad r with hg
  have hgpos : 0 < g := gammaRad_pos hr
  have hg2 : g < (r / 2) ^ 2 := by
    have := gammaRad_le_sq r
    nlinarith only [this, hr]
  have hξ := xiStar_pos
  set K0 : ℝ := 2 * Real.sqrt (4 * π / (3 * xiStar)) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set Cf : ℝ := K0 * C * (1 + C₁ + C₀ ^ 2) with hCf
  refine ⟨Cf + 1, min (min rc (κ * min g r₀')) (xiStar / 2),
    min (min (min δ₁' δ₀') (min (1 / 4) 1)) (min (1 / (C₁ + 1)) (g / (C₀ ^ 2 + 1))), by positivity,
    lt_min (lt_min hrc (mul_pos hκ (lt_min hgpos hr₀'))) (by positivity),
    lt_min (lt_min (lt_min hδ₁' hδ₀') (lt_min (by norm_num) one_pos)) (lt_min (by positivity) (by positivity)),
    fun δ hδ hδδ => ?_⟩
  have hδ1 : δ < δ₁' := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ2 : δ < δ₀' := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ4 : δ < 1 / 4 := hδδ.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ1' : δ < 1 := hδδ.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδC : δ < 1 / (C₁ + 1) := hδδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδg : δ < g / (C₀ ^ 2 + 1) := hδδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hCδ : C₁ * δ ≤ 1 := by
    have h1 : δ * (C₁ + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hδC
    nlinarith only [h1, hδ, hC₁]
  have hC₀δ : C₀ ^ 2 * δ < g := by
    have h1 : δ * (C₀ ^ 2 + 1) < g := by rwa [lt_div_iff₀ (by positivity)] at hδg
    nlinarith only [h1, hδ, sq_nonneg C₀]
  obtain ⟨Ψc, hd, hreal, hb, -, hcl⟩ := hΨ δ hδ hδ4
  intro c M Ψ α F ψt hc1 hM0 hM1 hα hΨc hFd hFb hFh hFre hψd hψb hψα x hx
  have hcpos : 0 < c := lt_of_lt_of_le one_pos hc1
  have heq := eq_psiTilde_of_agree (CΨ := C₁) hr hrK hα hd hb hreal hψd hψα
  have hψε : ∀ a ∈ ball (0 : ℂ) r, ‖ψt a - virPsi 0 a‖ ≤ C₁ * δ := by
    intro a ha
    rw [heq a ha]
    exact hcl a (ball_subset_ball hrK ha)
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
  -- the chart
  have hxrc : |x - xiStar| < rc := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hxκ : |x - xiStar| < κ * min g r₀' := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hxξ : |x - xiStar| < xiStar / 2 := hx.trans_le (min_le_right _ _)
  obtain ⟨-, hk, -, -, -, -, -⟩ := Hc x hxrc
  have hamin : |aOfX x| < min g r₀' := by
    by_contra hcon
    push Not at hcon
    nlinarith only [hk, hxκ, hcon, hκ]
  have hag : |aOfX x| < g := hamin.trans_le (min_le_left _ _)
  have har₀ : |aOfX x| < r₀' := hamin.trans_le (min_le_right _ _)
  have hxpos : xiStar / 2 ≤ x := by
    have := (abs_lt.mp hxξ).1
    linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨-, hσup⟩ := htwo (aOfX x) δ har₀ hδ hδ2
  set σ : ℝ := sigmaDelta δ (aOfX x) with hσ
  have hσ0 : 0 ≤ σ := Real.sInf_nonneg (fun y hy => hy.1.le)
  have hσ2 : σ ^ 2 ≤ C₀ ^ 2 * δ := by
    have h1 : σ ≤ C₀ * δ := hσup
    calc σ ^ 2 ≤ (C₀ * δ) ^ 2 := pow_le_pow_left₀ hσ0 h1 2
      _ = C₀ ^ 2 * δ ^ 2 := by ring
      _ ≤ C₀ ^ 2 * δ := by
        have : δ ^ 2 ≤ δ := by nlinarith only [hδ, hδ1']
        exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  have hnaC : ‖((aOfX x : ℝ) : ℂ)‖ < g := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hnτ : ‖((σ : ℝ) : ℂ) ^ 2‖ < g := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ0]
    exact lt_of_le_of_lt hσ2 hC₀δ
  have hnτ' : ‖((σ : ℝ) : ℂ) ^ 2‖ ≤ C₀ ^ 2 * δ := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ0]; exact hσ2
  have h := hmain δ c M (C₁ * δ) Ψ c F ψt hδ hδ1 hc1 hM0 hM1 (mul_nonneg hC₁.le hδ.le) hCδ hcpos hΨc hFd hFb hFh hFre
    hψd hψb hψε _ _ hnaC hnτ
  rw [csubUp_eq_divQ hr hrB' hdivB (hag.trans hg2)]
  have hsq : 0 ≤ Real.sqrt (2 * π / (3 * x)) := Real.sqrt_nonneg _
  have hsqle : 2 * Real.sqrt (2 * π / (3 * x)) ≤ K0 := by
    rw [hK0]
    have : Real.sqrt (2 * π / (3 * x)) ≤ Real.sqrt (4 * π / (3 * xiStar)) := by
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hxpos, Real.pi_pos, hξ]
    linarith
  set Dd : ℂ := divQ (evenPart (fun s => ampB δ c F ψt s ((aOfX x : ℝ) : ℂ))) ((r / 2) ^ 2)
    (-(((aOfX x : ℝ) : ℂ) + ψt ((aOfX x : ℝ) : ℂ) / (c : ℂ))) (-(((σ : ℝ) : ℂ) ^ 2)) with hDd
  set D0 : ℂ := divQ (evenPart (fun s => ampB0 s ((aOfX x : ℝ) : ℂ))) ((r / 2) ^ 2) (-((aOfX x : ℝ) : ℂ)) 0 with hD0
  have hdiff : |-2 * Real.sqrt (2 * π / (3 * x)) * Dd.re - -2 * Real.sqrt (2 * π / (3 * x)) * D0.re| ≤
      K0 * ‖Dd - D0‖ := by
    have e : -2 * Real.sqrt (2 * π / (3 * x)) * Dd.re - -2 * Real.sqrt (2 * π / (3 * x)) * D0.re =
        -(2 * Real.sqrt (2 * π / (3 * x))) * (Dd - D0).re := by simp only [Complex.sub_re]; ring
    rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (2 * π / (3 * x)))]
    exact mul_le_mul hsqle ((Complex.abs_re_le_norm _)) (abs_nonneg _) hK00
  refine hdiff.trans ?_
  have hterm : δ + 1 / c + C₁ * δ + M ^ 2 + Ψ / c + ‖((σ : ℝ) : ℂ) ^ 2‖ ≤
      (1 + C₁ + C₀ ^ 2) * (δ + 1 / c + M ^ 2 + Ψ / c) := by
    have hcinv : 0 ≤ 1 / c := by positivity
    have hΨc0 : 0 ≤ Ψ / c := by positivity
    have hM20 : 0 ≤ M ^ 2 := sq_nonneg _
    nlinarith only [hnτ', hδ.le, hcinv, hΨc0, hM20, hC₁.le, sq_nonneg C₀, mul_nonneg hC₁.le hδ.le,
      mul_nonneg hC₁.le hcinv, mul_nonneg hC₁.le hM20, mul_nonneg hC₁.le hΨc0,
      mul_nonneg (sq_nonneg C₀) hcinv, mul_nonneg (sq_nonneg C₀) hM20, mul_nonneg (sq_nonneg C₀) hΨc0]
  have hpos : 0 ≤ K0 * C := mul_nonneg hK00 hC.le
  calc K0 * ‖Dd - D0‖ ≤ K0 * (C * (δ + 1 / c + C₁ * δ + M ^ 2 + Ψ / c + ‖((σ : ℝ) : ℂ) ^ 2‖)) :=
        mul_le_mul_of_nonneg_left h hK00
    _ ≤ K0 * (C * ((1 + C₁ + C₀ ^ 2) * (δ + 1 / c + M ^ 2 + Ψ / c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm hC.le) hK00
    _ = Cf * (δ + 1 / c + M ^ 2 + Ψ / c) := by rw [hCf]; ring
    _ ≤ (Cf + 1) * (δ + 1 / c + M ^ 2 + Ψ / c) := by
        have : 0 ≤ δ + 1 / c + M ^ 2 + Ψ / c := by positivity
        nlinarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.csubUp_precision_of_E0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms csubUp_precision_of_E0

/-- **`B_1` of `E4`, generic phase: `|B_1| + |B_1'| ≤ C c^{-2/3}`** for `ψ` holomorphic on `ball 0 r`, `‖ψ‖ ≤ Ψ ≤ c · gammaRad r`, agreeing with `ψ^up_δ`
on some `(-α, 0)` (the `AmpData` phase), `F` with `‖F‖ ≤ M ≤ C_m c^{-2/3}`, `δ ≤ C_d c^{-2/3}` (`δ = K_δ c^{-1} log c`); `B_1 =ᶠ b1Exp δ c c F ψ` near every
`a ∈ [-A, A]`, `A < gammaRad r / 2` (`b1Exp = Re Γ₁`, `Γ₁ = secB1` of the IBP branch).  Class: proved from `E0`, `E0ii'`. -/
theorem upperB1_precision_generic (h0 : E0) (h0' : E0ii') :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ C δ₁ : ℝ, 0 < C ∧ 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
      ∀ (c M Ψ α Cd Cm : ℝ) (F ψt : ℂ → ℂ), 1 ≤ c → 0 ≤ M → M ≤ 1 → 0 ≤ Cd → 0 ≤ Cm → 0 < α →
        δ ≤ Cd * c ^ (-(2 / 3) : ℝ) → M ≤ Cm * c ^ (-(2 / 3) : ℝ) → Ψ ≤ c * gammaRad r →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
        (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUp δ a : ℝ) : ℂ)) →
        ∀ A : ℝ, 0 ≤ A → A < gammaRad r / 2 →
          ∃ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 ∧ (∀ a ∈ Icc (-A) A, B1 =ᶠ[𝓝 a] b1Exp δ c c F ψt) ∧
            ∀ a ∈ Icc (-A) A, |B1 a| + |deriv B1 a| ≤ C * (1 + Cd + Cm + Ψ) * c ^ (-(2 / 3) : ℝ) := by
  obtain ⟨τ0, C₁, hτ0, hC₁, hΨ⟩ := psiTilde_close_of_E0 h0 h0'
  obtain ⟨r₀, δ₀, C, hr₀, hδ₀, hC, hB⟩ := upperB1_small_phase
  have hK : 0 < psiKtip := by unfold psiKtip; have := betaTip_pos; positivity
  refine ⟨min r₀ (psiKtip * τ0), lt_min hr₀ (by positivity), fun r hr hrr => ?_⟩
  have hrr₀ : r ≤ r₀ := hrr.trans (min_le_left _ _)
  have hrK : r ≤ psiKtip * τ0 := hrr.trans (min_le_right _ _)
  have hra : 0 < gammaRad r / 2 := by have := gammaRad_pos hr; positivity
  set Kr : ℝ := (C / r ^ 3) * (1 + 1 / (gammaRad r / 2)) with hKr
  have hKr0 : 0 ≤ Kr := by positivity
  refine ⟨(Kr + 1) * (1 + C₁), min (min δ₀ (1 / 4)) (1 / (C₁ + 1)), by positivity,
    lt_min (lt_min hδ₀ (by norm_num)) (by positivity), fun δ hδ hδδ => ?_⟩
  have hδ0 : δ < δ₀ := hδδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ4 : δ < 1 / 4 := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδC : δ < 1 / (C₁ + 1) := hδδ.trans_le (min_le_right _ _)
  have hCδ : C₁ * δ ≤ 1 := by
    have h1 : δ * (C₁ + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hδC
    nlinarith only [h1, hδ, hC₁]
  obtain ⟨Ψc, hd, hreal, hb, -, hcl⟩ := hΨ δ hδ hδ4
  intro c M Ψ α Cd Cm F ψt hc1 hM0 hM1 hCd hCm hα hδc hMc hΨc hFd hFb hψd hψb hψα A hA hAr
  have hcpos : 0 < c := lt_of_lt_of_le one_pos hc1
  have heq := eq_psiTilde_of_agree (CΨ := C₁) hr hrK hα hd hb hreal hψd hψα
  have hψε : ∀ a ∈ ball (0 : ℂ) r, ‖ψt a - virPsi 0 a‖ ≤ C₁ * δ := by
    intro a ha
    rw [heq a ha]
    exact hcl a (ball_subset_ball hrK ha)
  obtain ⟨B1, h1, h2, h3⟩ := hB r hr hrr₀ δ c M C₁ Ψ c F ψt hδ hδ0 hc1 hM0 hM1 hC₁.le hCδ hcpos hΨc hFd hFb hψd hψb hψε A hA hAr
  refine ⟨B1, h1, h2, fun a ha => (h3 a ha).trans ?_⟩
  have hp : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hcpos.le _
  have hinv := inv_le_rpow_neg_two_thirds hc1
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
  have hΨc' : Ψ / c ≤ Ψ * c ^ (-(2 / 3) : ℝ) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv hΨ0
  have hinner : (1 + C₁) * (δ + 1 / c + M + Ψ / c) ≤ ((1 + C₁) * (1 + Cd + Cm + Ψ)) * c ^ (-(2 / 3) : ℝ) := by
    have hs : δ + 1 / c + M + Ψ / c ≤ (Cd + 1 + Cm + Ψ) * c ^ (-(2 / 3) : ℝ) := by
      nlinarith only [hδc, hinv, hMc, hΨc']
    calc (1 + C₁) * (δ + 1 / c + M + Ψ / c) ≤ (1 + C₁) * ((Cd + 1 + Cm + Ψ) * c ^ (-(2 / 3) : ℝ)) :=
          mul_le_mul_of_nonneg_left hs (by linarith)
      _ = ((1 + C₁) * (1 + Cd + Cm + Ψ)) * c ^ (-(2 / 3) : ℝ) := by ring
  have hSp : 0 ≤ ((1 + C₁) * (1 + Cd + Cm + Ψ)) * c ^ (-(2 / 3) : ℝ) := by positivity
  calc Kr * ((1 + C₁) * (δ + 1 / c + M + Ψ / c)) ≤ Kr * (((1 + C₁) * (1 + Cd + Cm + Ψ)) * c ^ (-(2 / 3) : ℝ)) :=
        mul_le_mul_of_nonneg_left hinner hKr0
    _ ≤ ((Kr + 1) * (1 + C₁)) * (1 + Cd + Cm + Ψ) * c ^ (-(2 / 3) : ℝ) := by
        nlinarith only [hSp]

/-- The chart `a(x)` is small near the tip: for every `ε > 0` there is `r_w` with `|a(x)| < ε` whenever `|x - ξ_*| < r_w`.  Class: proved. -/
lemma aOfX_abs_lt (ε : ℝ) (hε : 0 < ε) : ∃ rw : ℝ, 0 < rw ∧ ∀ x : ℝ, |x - xiStar| < rw → |aOfX x| < ε := by
  obtain ⟨rc, κ, a₁, hrc, hκ, ha₁, Hc⟩ := upperTip_chart
  refine ⟨min rc (κ * ε), lt_min hrc (mul_pos hκ hε), fun x hx => ?_⟩
  obtain ⟨-, hk, -⟩ := Hc x (hx.trans_le (min_le_left _ _))
  have hxκ : |x - xiStar| < κ * ε := hx.trans_le (min_le_right _ _)
  by_contra hcon
  push Not at hcon
  nlinarith only [hk, hxκ, hcon, hκ]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperB1_precision_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperB1_precision_generic

end FormalResearch.ModularBootstrap.FiveTerm
