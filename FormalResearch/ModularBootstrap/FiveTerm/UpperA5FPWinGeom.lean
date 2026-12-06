module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartX
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTipChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10TipWin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tau
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPSizes
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-! # A5 assembly: window geometry

* `hi_close`: `σ̂' ≥ 1/(4λ)` on `[ξ_*, hi]` and `|ψ_δ(0)| ≤ C_ψ` give `hi - ξ_* ≤ 4 (λ/κ) κσ̂(hi) + 4 C_ψ/c`.
Class: proved. -/

@[expose] public section

open Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWinGeom

open UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Comb

theorem hi_close_gen {ψ : ℝ → ℝ → ℝ} {σ : ℝ → ℝ} {δ c Cψ hi rs : ℝ} (hc : 0 < c)
    (hσ : ∀ x, σ x = (langerTau x + c⁻¹ * ψ δ (langerTau x)) / lam c) (hCψ : |ψ δ 0| ≤ Cψ)
    (hrs : 0 < rs) (hxi : xiStar < hi)
    (hσd : ∀ x ∈ Icc (xiStar - rs) hi, HasDerivAt (σ) (deriv (σ) x) x ∧
      1 / (4 * lam c) ≤ deriv (σ) x) :
    hi - xiStar ≤ 4 * (lam c / kappaComb) * (kappaComb * σ hi) + 4 * Cψ / c := by
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have hsub : Icc xiStar hi ⊆ Icc (xiStar - rs) hi := Icc_subset_Icc (by linarith only [hrs]) le_rfl
  obtain ⟨t, ht, hv⟩ := exists_hasDerivAt_eq_slope (σ) (deriv (σ)) hxi
    (fun x hx => (hσd x (hsub hx)).1.continuousAt.continuousWithinAt)
    (fun x hx => (hσd x (hsub (Ioo_subset_Icc_self hx))).1)
  have hp := (hσd t (hsub (Ioo_subset_Icc_self ht))).2
  rw [hv, le_div_iff₀ (sub_pos.mpr hxi)] at hp
  have h0 : σ xiStar = c⁻¹ * ψ δ 0 / lam c := by
    rw [hσ, langerTau_xiStar]; simp
  have h1 : -(Cψ / c) ≤ c⁻¹ * ψ δ 0 := by
    have := (abs_le.mp hCψ).1
    calc -(Cψ / c) = c⁻¹ * (-Cψ) := by ring
      _ ≤ c⁻¹ * ψ δ 0 := mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : -(Cψ / c / lam c) ≤ σ xiStar := by
    rw [h0]; have := div_le_div_of_nonneg_right h1 hl.le; rwa [neg_div] at this
  have h3 : (hi - xiStar) ≤ 4 * lam c * (σ hi + Cψ / c / lam c) := by
    have : (hi - xiStar) * (1 / (4 * lam c)) ≤ σ hi - σ xiStar := by linarith only [hp]
    have h4 : (hi - xiStar) / (4 * lam c) ≤ σ hi + Cψ / c / lam c := by
      rw [div_eq_mul_one_div]; linarith only [this, h2]
    rw [div_le_iff₀ (by positivity)] at h4
    linarith only [h4]
  have e : 4 * lam c * (σ hi + Cψ / c / lam c) =
      4 * (lam c / kappaComb) * (kappaComb * σ hi) + 4 * Cψ / c := by field_simp
  linarith only [h3, e]


theorem hi_close (P : CutoffParams) {c Cψ hi rs : ℝ} (hc : 0 < c) (hCψ : |psiDelta (delta P c) 0| ≤ Cψ)
    (hrs : 0 < rs) (hxi : xiStar < hi)
    (hσd : ∀ x ∈ Icc (xiStar - rs) hi, HasDerivAt (sigmaHat P c) (deriv (sigmaHat P c) x) x ∧
      1 / (4 * lam c) ≤ deriv (sigmaHat P c) x) :
    hi - xiStar ≤ 4 * (lam c / kappaComb) * (kappaComb * sigmaHat P c hi) + 4 * Cψ / c :=
  hi_close_gen (ψ := psiDelta) (σ := sigmaHat P c) hc (fun _ => rfl) hCψ hrs hxi hσd

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWinGeom.hi_close_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hi_close_gen

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWinGeom.hi_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hi_close

/-- The tip chart is monotone. -/
theorem G_mono {G : ℝ → ℝ} {ε : ℝ}
    (hG : ∀ t, -ε < t → 0 < G t ∧ langerTau (G t) = t ∧ 0 < deriv langerTau (G t) ∧
      HasDerivAt G (deriv langerTau (G t))⁻¹ t) {t1 t2 : ℝ} (h1 : -ε < t1) (h12 : t1 ≤ t2) : G t1 ≤ G t2 := by
  have h2 : -ε < t2 := lt_of_lt_of_le h1 h12
  obtain ⟨p1, e1, -, -⟩ := hG t1 h1
  obtain ⟨p2, e2, -, -⟩ := hG t2 h2
  by_contra hlt
  push Not at hlt
  have := langerTau_strictMonoOn (show G t2 ∈ Ioi (0 : ℝ) from p2) (show G t1 ∈ Ioi (0 : ℝ) from p1) hlt
  rw [e1, e2] at this
  linarith only [this, h12]

/-- `lo ≤ G(-s/2)` once `τ(lo) ≤ -s/2`. -/
theorem G_lo {G : ℝ → ℝ} {ε s lo : ℝ}
    (hG : ∀ t, -ε < t → 0 < G t ∧ langerTau (G t) = t ∧ 0 < deriv langerTau (G t) ∧
      HasDerivAt G (deriv langerTau (G t))⁻¹ t) (hs : s / 2 < ε) (hlo : 0 < lo)
    (hτ : langerTau lo ≤ -(s / 2)) : lo ≤ G (s * (-(1 / 2))) := by
  have hm : -ε < s * (-(1 / 2)) := by linarith only [hs]
  obtain ⟨p, e, -, -⟩ := hG _ hm
  by_contra hlt
  push Not at hlt
  have := langerTau_strictMonoOn (show G (s * (-(1 / 2))) ∈ Ioi (0 : ℝ) from p) (show lo ∈ Ioi (0 : ℝ) from hlo) hlt
  rw [e] at this
  linarith only [this, hτ]

/-- `κσ̂ ≤ 0` below `G(-s/2)`, from monotonicity of `σ̂` on `[lo, hi]`. -/
theorem hzero_gen {σ : ℝ → ℝ} {c lo hi xm : ℝ} (hlo : lo ≤ xm) (hxm : xm ≤ hi)
    (hσd : ∀ x ∈ Icc lo hi, HasDerivAt (σ) (deriv (σ) x) x ∧
      1 / (4 * lam c) ≤ deriv (σ) x) (hl : 0 < lam c)
    (hneg : kappaComb * σ xm ≤ 0) : ∀ u ∈ Icc lo xm, kappaComb * σ u ≤ 0 := by
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  intro u hu
  have hmono : MonotoneOn (σ) (Icc lo hi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc lo hi)
      (fun x hx => (hσd x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (hσd x (interior_subset hx)).1.differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    have := (hσd x (interior_subset hx)).2
    exact le_trans (by positivity) this
  have := hmono ⟨hu.1, hu.2.trans hxm⟩ ⟨hlo, hxm⟩ hu.2
  nlinarith only [this, hneg, hκ]


theorem hzero_of {P : CutoffParams} {c lo hi xm : ℝ} (hlo : lo ≤ xm) (hxm : xm ≤ hi)
    (hσd : ∀ x ∈ Icc lo hi, HasDerivAt (sigmaHat P c) (deriv (sigmaHat P c) x) x ∧
      1 / (4 * lam c) ≤ deriv (sigmaHat P c) x) (hl : 0 < lam c)
    (hneg : kappaComb * sigmaHat P c xm ≤ 0) : ∀ u ∈ Icc lo xm, kappaComb * sigmaHat P c u ≤ 0 :=
  hzero_gen hlo hxm hσd hl hneg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWinGeom.G_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms G_mono

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWinGeom.G_lo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms G_lo

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWinGeom.hzero_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hzero_gen

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWinGeom.hzero_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hzero_of

theorem abs_airy_le (N : ℕ) (hN : 2 ≤ N) : |airyZero N| ≤ 3 * ((N : ℝ) + 1) ^ (2 / 3 : ℝ) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h := UpperA5FPRange.airy_abs_le M
  refine h.trans ?_
  push_cast
  gcongr
  linarith

/-- The window-chart interface of `σ̂` and `x_split` (`UpperA5WindowChart.window_chart_bounds`, datum form
`UpperA5HatChart.window_chart_boundsOf`): fixed left-endpoint gap, exact Airy node at `x_split`, and `σ̂' ≥ 1/(4λ)`. -/
def WinChartBounds (σf : CutoffParams → ℝ → ℝ → ℝ) (xsf : CutoffParams → ℝ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < xiStar ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r → ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 →
    ∀ᶠ c : ℝ in atTop,
      0 < xiStar - rs ∧ xiStar < xsf P c ∧ 2 ≤ Nsplit P c ∧
      (P.ν0 * c / 2 ≤ (Nsplit P c : ℝ) ∧ (Nsplit P c : ℝ) ≤ P.ν0 * c) ∧
      10 ≤ |airyZero (Nsplit P c)| ∧ 10 ≤ -(kappaComb * σf P c (xiStar - rs)) ∧
      kappaComb * rs / (8 * lam c) ≤ -(kappaComb * σf P c (xiStar - rs)) ∧
      -(kappaComb * σf P c (xsf P c)) = airyZero (Nsplit P c) ∧
      (∀ x ∈ Icc (xiStar - rs) (xsf P c),
        HasDerivAt (σf P c) (deriv (σf P c) x) x ∧ 1 / (4 * lam c) ≤ deriv (σf P c) x) ∧
      ContinuousOn (deriv (σf P c)) (Icc (xiStar - rs) (xsf P c))

theorem winChartBounds_virasoro : WinChartBounds sigmaHat xsplit := by
  obtain ⟨r, hr, hrξ, h⟩ := UpperA5WindowChart.window_chart_bounds
  refine ⟨r, hr, hrξ, fun rs hrs hrsr P hν => ?_⟩
  filter_upwards [h rs hrs hrsr P hν] with c hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem chart_facts_gen {ψ : ℝ → ℝ → ℝ} {σf : CutoffParams → ℝ → ℝ → ℝ} {xsf : CutoffParams → ℝ → ℝ}
    (hσ : ∀ P c x, σf P c x = (langerTau x + c⁻¹ * ψ (delta P c) (langerTau x)) / lam c)
    (hψ0 : ∃ C0 : ℝ, 0 < C0 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → |ψ δ 0| ≤ C0)
    (hcb : WinChartBounds σf xsf)
    (hxge : ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 →
      ∃ r : ℝ, 0 < r ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → xiStar + r ≤ xsf P c)
    (τ0 τ1 : ℝ) (hτ0 : 0 < τ0) (hτ1 : 0 < τ1) {G : ℝ → ℝ} {ε τe B0 B1 B2 : ℝ}
    (hG : ∀ t, -ε < t → 0 < G t ∧ langerTau (G t) = t ∧ 0 < deriv langerTau (G t) ∧
      HasDerivAt G (deriv langerTau (G t))⁻¹ t)
    (hε : 0 < ε) (hG0 : ∀ t, 0 ≤ t → G t = langerTauInv t) (hτe : 0 < τe)
    (hchE : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ s c R0 : ℝ, 0 < s → 0 < c → 0 < R0 → s * (R0 + 1) < τe / 4 →
      ∃ e : ℝ → ℝ, ContDiff ℝ 2 e ∧ (∀ w : ℝ, |w| < R0 + 1 → e w = ψ δ (s * w) / (c * s)) ∧
        ∀ w : ℝ, |w| ≤ R0 → |e w| ≤ B0 / (c * s) ∧ |deriv e w| ≤ B1 / c ∧ |deriv (deriv e) w| ≤ B2 * s / c)
    (_hB0 : 0 < B0) (_hB1 : 0 < B1) :
    ∃ τs ν1r rc : ℝ, 0 < τs ∧ 0 < ν1r ∧ 0 < rc ∧ ∀ (P : CutoffParams), P.ν0 ≤ kTip / 10 → P.ν0 ≤ ν1r →
      ∀ rs : ℝ, 0 < rs → rs ≤ rc → rs ≤ xiStar / 2 → ∃ wr : ℝ, 0 < wr ∧ ∀ᶠ c : ℝ in Filter.atTop,
        ∃ (W : ℝ) (e : ℝ → ℝ), 3 ≤ W ∧ wr * c ^ (2 / 3 : ℝ) ≤ W ∧ W ≤ 7 * c ^ (2 / 3 : ℝ) ∧
          (lam c / kappaComb + delta P c) * W ≤ τ1 ∧ xsf P c ≤ xiStar + 1 ∧
          ContDiff ℝ 2 e ∧ B0 / (c * (lam c / kappaComb)) ≤ 1 / 4 ∧ B1 / c ≤ 1 / 4 ∧
          (∀ w : ℝ, |w| ≤ W → |e w| ≤ B0 / (c * (lam c / kappaComb)) ∧ |deriv e w| ≤ B1 / c ∧
            |deriv (deriv e) w| ≤ B2 * (lam c / kappaComb) / c) ∧
          (∀ w ∈ Icc (-(1 / 2) : ℝ) W, kappaComb * σf P c (G (lam c / kappaComb * w)) = w + e w) ∧
          G (lam c / kappaComb * W) = xsf P c ∧ kappaComb * σf P c (xsf P c) = W + e W ∧
          kappaComb * σf P c (xsf P c) ≤ kappaComb * τ0 / (2 * lam c) / 8 ∧
          xiStar - rs ≤ G (lam c / kappaComb * (-(1 / 2))) ∧
          (∀ u ∈ Icc (xiStar - rs) (G (lam c / kappaComb * (-(1 / 2)))), kappaComb * σf P c u ≤ 0) := by
  obtain ⟨Cψ, hCψ0, hψ0⟩ := hψ0
  obtain ⟨rc, hrc, hrcξ, hcb⟩ := hcb
  have hTl : 1 ≤ 1 + c1K0 := by have := c1K0_pos; linarith only [this]
  set Tl : ℝ := 1 + c1K0 with hTldef
  have hTl0 : 0 < Tl := by linarith only [hTl]
  set τs : ℝ := min (min (τ1 / (10 * Tl)) (τe / (50 * Tl))) (min (τ0 / 16) (1 / 10)) with hτs
  have hτs0 : 0 < τs := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
  have hτs1 : τs ≤ τ1 / (10 * Tl) := (min_le_left _ _).trans (min_le_left _ _)
  have hτs2 : τs ≤ τe / (50 * Tl) := (min_le_left _ _).trans (min_le_right _ _)
  have hτs3 : τs ≤ τ0 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hτs4 : τs ≤ 1 / 10 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ν1r, hν1r, hrange⟩ := UpperA5FPRange.window_range 1 τs le_rfl hτs0
  refine ⟨τs, ν1r, rc, hτs0, hν1r, hrc, fun P hν hν1 rs hrs hrsc hrsξ => ?_⟩
  obtain ⟨rxs, hrxs, cg, hcg1, hgap⟩ := hxge P hν
  have hβ := betaTip_pos
  refine ⟨4 * rxs * betaTip / 5, by positivity, ?_⟩
  have hlo0 : 0 < xiStar - rs := by have := xiStar_pos; linarith only [hrsξ, this]
  have hτlo : langerTau (xiStar - rs) < 0 := by
    have := langerTau_strictMonoOn (show xiStar - rs ∈ Ioi (0 : ℝ) from hlo0)
      (show xiStar ∈ Ioi (0 : ℝ) from xiStar_pos) (by linarith only [hrs])
    rwa [langerTau_xiStar] at this
  set s0 : ℝ := min (min (τe / 8) ε) (-2 * langerTau (xiStar - rs)) with hs0def
  have hs00 : 0 < s0 := lt_min (lt_min (by positivity) hε) (by linarith only [hτlo])
  have hKδ := P.Kδ_pos
  have hν0 := P.ν0_pos
  obtain ⟨c0d, hc0d1, hdW⟩ := UpperA5FPRange.delta_W_small P (τ := τ1 / 4) (by positivity)
  filter_upwards [hcb rs hrs hrsc P hν, eventually_ge_atTop cg, eventually_ge_atTop c0d, eventually_ge_atTop (1 / P.ν0),
    eventually_ge_atTop ((16 * P.Kδ) ^ 2 + 3), eventually_ge_atTop (4 * Cψ / τs),
    UpperA5FPSizes.rpow_ge (M := 1 / s0) hβ (by norm_num : (0 : ℝ) < 2 / 3),
    UpperA5FPSizes.rpow_ge (M := 4 * B0 * betaTip) (a := 1) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3),
    UpperA5FPSizes.rpow_ge (M := 3) (a := 4 * rxs * betaTip / 5) (by positivity) (by norm_num : (0 : ℝ) < 2 / 3),
    eventually_ge_atTop (4 * B1), UpperA5FPSizes.log_div_le (ε := min τ1 1 / P.Kδ) (by positivity)] with c hcc hcg hc0 hcν hc3 hcψ hcs hc13 hcw hcB1 hlog
  have hKδ0 : 0 ≤ (16 * P.Kδ) ^ 2 := sq_nonneg _
  have hc3' : 3 ≤ c := by linarith only [hc3, hKδ0]
  have hc0' : 0 < c := by linarith only [hc3']
  have hc1' : 1 < c := by linarith only [hc3']
  have hνc : 1 ≤ P.ν0 * c := by
    have := (div_le_iff₀ hν0).1 hcν
    linarith only [this]
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc0') _
  have hs : lam c / kappaComb = (betaTip * c ^ (2 / 3 : ℝ)) ⁻¹ := UpperA5FPRange.lam_div_kappa hc0'
  have hc23 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0' _
  have hs0 : 0 < lam c / kappaComb := div_pos hl hκ
  have hsle : lam c / kappaComb ≤ s0 := by
    rw [hs, inv_le_comm₀ (by positivity) hs00]
    simpa [one_div] using hcs
  have hδ0 := UpperE1.delta_pos P hc1'
  have hδ4 : delta P c < 1 / 4 := UpperE1.delta_lt_quarter P (by linarith only [hc3])
  have hδeq : delta P c = P.Kδ * (Real.log c / c) := by
    unfold delta; rw [Real.rpow_neg_one]; ring
  obtain ⟨hlo0', hxihi, hN2, ⟨hNlo, hNhi⟩, hS10, hL10, hLrs, hU, hσd, hσc⟩ := hcc
  set hi := xsf P c with hhidef
  set N := Nsplit P c with hNdef
  set s := lam c / kappaComb with hsdef
  have hκσ : kappaComb * σf P c hi = -airyZero N := by
    have := hU
    linarith only [this]
  have ha : -airyZero N ≤ 3 * ((N : ℝ) + 1) ^ (2 / 3 : ℝ) := by
    have := abs_airy_le N hN2
    rwa [abs_of_neg (airyZero_neg N)] at this
  have hsa : s * (-airyZero N) ≤ τs := by
    have := hrange P hc0' hνc hν1
    have h2 : s * (-airyZero N) ≤ s * (3 * ((N : ℝ) + 1) ^ (2 / 3 : ℝ)) := mul_le_mul_of_nonneg_left ha hs0.le
    linarith only [this, h2]
  have hclose := hi_close_gen (ψ := ψ) (σ := σf P c) (δ := delta P c) hc0' (hσ P c) (hψ0 _ hδ0 hδ4) hrs hxihi hσd
  rw [hκσ] at hclose
  have hcψ' : 4 * Cψ / c ≤ τs := by
    rw [div_le_iff₀ hc0']
    have := (div_le_iff₀ hτs0).1 hcψ
    linarith only [this]
  have hhi5 : hi - xiStar ≤ 5 * τs := by linarith only [hclose, hsa, hcψ']
  have hhi1 : hi - xiStar ≤ 1 := by linarith only [hhi5, hτs4]
  have hτup : langerTau hi ≤ Tl * (5 * τs) := by
    have := UpperE1.langerTau_le_lin hxihi.le hhi1
    have h2 : Tl * (hi - xiStar) ≤ Tl * (5 * τs) := mul_le_mul_of_nonneg_left hhi5 hTl0.le
    linarith only [this, h2]
  have hτlo' : 4 / 5 * rxs ≤ langerTau hi := by
    have := UpperE1.langerTau_ge_lin hxihi.le
    have h2 := hgap c hcg
    linarith only [this, h2]
  have hτhi0 : 0 < langerTau hi := by linarith only [hτlo', hrxs]
  set W : ℝ := langerTau hi / s with hWdef
  have hsW : s * W = langerTau hi := by rw [hWdef]; field_simp
  have hW0 : 0 < W := div_pos hτhi0 hs0
  have hT5 : Tl * (5 * τs) ≤ τe / 10 := by
    have := mul_le_mul_of_nonneg_left hτs2 hTl0.le
    calc Tl * (5 * τs) = 5 * (Tl * τs) := by ring
      _ ≤ 5 * (Tl * (τe / (50 * Tl))) := by nlinarith only [this]
      _ = τe / 10 := by field_simp; ring
  have hs8 : s ≤ τe / 8 := hsle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsWe : s * (W + 1) < τe / 4 := by
    have : s * (W + 1) = langerTau hi + s := by rw [mul_add, hsW]; ring
    linarith only [this, hτup, hT5, hs8, hτe]
  obtain ⟨e, he2, hed, heb⟩ := hchE (delta P c) hδ0 hδ4 s c W hs0 hc0' hW0 hsWe
  have hsε : s ≤ ε := hsle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hGpos : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, -ε < s * w := fun w hw => by nlinarith only [hw.1, hs0, hsε, hε]
  have hW3 : 3 ≤ W := by
    have h1 : 4 / 5 * rxs * (betaTip * c ^ (2 / 3 : ℝ)) ≤ W := by
      rw [hWdef, hs, div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_right hτlo' (by positivity)
    have : 4 * rxs * betaTip / 5 * c ^ (2 / 3 : ℝ) = 4 / 5 * rxs * (betaTip * c ^ (2 / 3 : ℝ)) := by ring
    linarith only [h1, hcw, this]
  have hWlo : 4 * rxs * betaTip / 5 * c ^ (2 / 3 : ℝ) ≤ W := by
    rw [hWdef, hs, div_inv_eq_mul]
    have := mul_le_mul_of_nonneg_right hτlo' (show 0 ≤ betaTip * c ^ (2 / 3 : ℝ) by positivity)
    linarith only [this]
  have hc13' : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0' _
  have hcs1 : c * s = c ^ (1 / 3 : ℝ) / betaTip := by
    rw [hs]
    have : c ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ) = c := by
      rw [← Real.rpow_add hc0']; norm_num
    calc c * (betaTip * c ^ (2 / 3 : ℝ))⁻¹ = c ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ) * (betaTip * c ^ (2 / 3 : ℝ))⁻¹ := by
          rw [this]
      _ = _ := by field_simp
  have he0 : B0 / (c * s) ≤ 1 / 4 := by
    rw [hcs1, div_div_eq_mul_div, div_le_iff₀ hc13']
    have h3 : 4 * B0 * betaTip ≤ c ^ (1 / 3 : ℝ) := by simpa using hc13
    linarith only [h3]
  have hB1c : B1 / c ≤ 1 / 4 := by
    rw [div_le_iff₀ hc0']; linarith only [hcB1]
  have hVW : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, kappaComb * σf P c (G (s * w)) = w + e w := fun w hw => by
    have hτw := (hG (s * w) (hGpos w hw)).2.1
    have := UpperA5FPChartX.v_eq_gen (ψ := ψ) (σ := σf P c) (δ := delta P c) hc0' (hσ P c) (G := G) (w := w) hτw
    rw [hed w (by rw [abs_lt]; constructor <;> linarith only [hw.1, hw.2, hW3])]
    exact this
  have hGsW : G (s * W) = hi := by
    rw [hsW, hG0 _ hτhi0.le]
    exact langerTauInv_langerTau hxihi.le
  have hWmem : W ∈ Icc (-(1 / 2) : ℝ) W := ⟨by linarith only [hW0], le_rfl⟩
  have hVhi : kappaComb * σf P c hi = W + e W := by
    have := hVW W hWmem
    rwa [hGsW] at this
  have heW : |e W| ≤ 1 / 4 := (heb W (by rw [abs_of_pos hW0])).1.trans he0
  have hWhi : W ≤ 7 * c ^ (2 / 3 : ℝ) := by
    have h1 : W ≤ -airyZero N + 1 / 4 := by
      have := (abs_le.mp heW).1
      linarith only [hVhi, hκσ, this]
    have h2 := UpperA5FPRange.nsplit_le (P := P) hc0' hνc
    have h3 : 1 ≤ c ^ (2 / 3 : ℝ) := Real.one_le_rpow hc1'.le (by norm_num)
    linarith only [h1, ha, h2, h3]
  have hδτ : delta P c ≤ τ1 := by
    have h1 : P.Kδ * (Real.log c / c) ≤ min τ1 1 := by
      have := mul_le_mul_of_nonneg_left hlog hKδ.le
      rwa [mul_div_cancel₀ _ hKδ.ne'] at this
    rw [hδeq]; exact h1.trans (min_le_left _ _)
  have hδW : delta P c * W ≤ τ1 / 2 := by
    have h1 : W ≤ -airyZero N + 1 / 4 := by
      have := (abs_le.mp heW).1
      linarith only [hVhi, hκσ, this]
    have h2 : W ≤ 3 * ((N : ℝ) + 1) ^ (2 / 3 : ℝ) + 1 / 4 := by linarith only [h1, ha]
    have h3 := hdW c hc0 hνc
    have h4 : delta P c * W ≤ delta P c * (3 * ((N : ℝ) + 1) ^ (2 / 3 : ℝ)) + delta P c * (1 / 4) := by
      nlinarith only [mul_le_mul_of_nonneg_left h2 hδ0.le]
    nlinarith only [h3, h4, hδτ]
  have hsWτ : s * W ≤ τ1 / 2 := by
    rw [hsW]
    refine hτup.trans ?_
    have := mul_le_mul_of_nonneg_left hτs1 hTl0.le
    calc Tl * (5 * τs) = 5 * (Tl * τs) := by ring
      _ ≤ 5 * (Tl * (τ1 / (10 * Tl))) := by nlinarith only [this]
      _ = τ1 / 2 := by field_simp; ring
  have hlo' : xiStar - rs ≤ G (s * (-(1 / 2))) := by
    refine G_lo hG (by linarith only [hsε, hs0, hε]) hlo0 ?_
    have : s ≤ -2 * langerTau (xiStar - rs) := hsle.trans (min_le_right _ _)
    linarith only [this]
  have hxm : G (s * (-(1 / 2))) ≤ hi := by
    rw [← hGsW]
    exact G_mono hG (by nlinarith only [hs0, hε, hsε]) (by nlinarith only [hs0, hW0])
  have hneg : kappaComb * σf P c (G (s * (-(1 / 2)))) ≤ 0 := by
    have := hVW (-(1 / 2)) ⟨le_rfl, by linarith only [hW3]⟩
    have h2 := (abs_le.mp ((heb (-(1 / 2)) (by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hW3])).1.trans he0)).2
    linarith only [this, h2]
  have hRb : kappaComb * σf P c hi ≤ kappaComb * τ0 / (2 * lam c) / 8 := by
    rw [hκσ]
    have e1 : kappaComb * τ0 / (2 * lam c) / 8 = τ0 / (16 * s) := by rw [hsdef]; field_simp; ring
    rw [e1, le_div_iff₀ (by positivity)]
    nlinarith only [hsa, hτs3]
  refine ⟨W, e, hW3, hWlo, hWhi, ?_, ?_, he2, he0, hB1c, heb, hVW, hGsW, hVhi, hRb, hlo', hzero_gen hlo' hxm hσd hl hneg⟩
  · have := add_le_add hsWτ hδW
    linarith only [this]
  · linarith only [hhi5, hτs4]


theorem chart_facts (τ0 τ1 : ℝ) (hτ0 : 0 < τ0) (hτ1 : 0 < τ1) {G : ℝ → ℝ} {ε τe B0 B1 B2 : ℝ}
    (hG : ∀ t, -ε < t → 0 < G t ∧ langerTau (G t) = t ∧ 0 < deriv langerTau (G t) ∧
      HasDerivAt G (deriv langerTau (G t))⁻¹ t)
    (hε : 0 < ε) (hG0 : ∀ t, 0 ≤ t → G t = langerTauInv t) (hτe : 0 < τe)
    (hchE : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ s c R0 : ℝ, 0 < s → 0 < c → 0 < R0 → s * (R0 + 1) < τe / 4 →
      ∃ e : ℝ → ℝ, ContDiff ℝ 2 e ∧ (∀ w : ℝ, |w| < R0 + 1 → e w = psiDelta δ (s * w) / (c * s)) ∧
        ∀ w : ℝ, |w| ≤ R0 → |e w| ≤ B0 / (c * s) ∧ |deriv e w| ≤ B1 / c ∧ |deriv (deriv e) w| ≤ B2 * s / c)
    (hB0 : 0 < B0) (hB1 : 0 < B1) :
    ∃ τs ν1r rc : ℝ, 0 < τs ∧ 0 < ν1r ∧ 0 < rc ∧ ∀ (P : CutoffParams), P.ν0 ≤ kTip / 10 → P.ν0 ≤ ν1r →
      ∀ rs : ℝ, 0 < rs → rs ≤ rc → rs ≤ xiStar / 2 → ∃ wr : ℝ, 0 < wr ∧ ∀ᶠ c : ℝ in Filter.atTop,
        ∃ (W : ℝ) (e : ℝ → ℝ), 3 ≤ W ∧ wr * c ^ (2 / 3 : ℝ) ≤ W ∧ W ≤ 7 * c ^ (2 / 3 : ℝ) ∧
          (lam c / kappaComb + delta P c) * W ≤ τ1 ∧ xsplit P c ≤ xiStar + 1 ∧
          ContDiff ℝ 2 e ∧ B0 / (c * (lam c / kappaComb)) ≤ 1 / 4 ∧ B1 / c ≤ 1 / 4 ∧
          (∀ w : ℝ, |w| ≤ W → |e w| ≤ B0 / (c * (lam c / kappaComb)) ∧ |deriv e w| ≤ B1 / c ∧
            |deriv (deriv e) w| ≤ B2 * (lam c / kappaComb) / c) ∧
          (∀ w ∈ Icc (-(1 / 2) : ℝ) W, kappaComb * sigmaHat P c (G (lam c / kappaComb * w)) = w + e w) ∧
          G (lam c / kappaComb * W) = xsplit P c ∧ kappaComb * sigmaHat P c (xsplit P c) = W + e W ∧
          kappaComb * sigmaHat P c (xsplit P c) ≤ kappaComb * τ0 / (2 * lam c) / 8 ∧
          xiStar - rs ≤ G (lam c / kappaComb * (-(1 / 2))) ∧
          (∀ u ∈ Icc (xiStar - rs) (G (lam c / kappaComb * (-(1 / 2)))), kappaComb * sigmaHat P c u ≤ 0) :=
  chart_facts_gen (ψ := psiDelta) (σf := sigmaHat) (xsf := xsplit) (fun _ _ _ => rfl)
    UpperE10Disc.psiDelta_zero_uniform winChartBounds_virasoro (fun P hν => UpperE1.xsplit_ge P hν)
    τ0 τ1 hτ0 hτ1 hG hε hG0 hτe hchE hB0 hB1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWinGeom.chart_facts_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_facts_gen

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWinGeom.chart_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_facts

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWinGeom
