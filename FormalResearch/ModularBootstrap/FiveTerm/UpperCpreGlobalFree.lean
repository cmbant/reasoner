module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreGlobal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreLinkFree

/-!
# The `C_pre` clauses of `E4`, free phase disc and bound (`cts:regI-vdC`)

`upperCpre_global` asks the holomorphic phase `ψt` to live on the disc `ball 0 r` of `ampB_smooth`, to be bounded by the constant `Ψ`
produced by the `B0ev` clause, and to equal `ψ^up_δ` on the clause's window.  The `E0 (ii)` phase
`ψt(a) = -K Ψ_c(-a/K)` lives on `ball 0 (K τ_0)`, is bounded by `K C` (independent of the clause), and equals `ψ^up_δ` on the window
of `psiUp_eq_psiDelta`.  `upperCpre_global_free` takes any disc `r ≤ r_0` (`ampB_smooth_le`), any bound `Ψ'` and any window `α`; the
constants `δ₀, C, c₀, r_x, C₀` then depend on `(r, α, Ψ')`.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- **The `C_pre` clauses of `E4` on `[u, v] ∋ ξ_*` with a global `C¹` function, free phase disc, bound and window.**  There is `r_0 > 0`
such that for every disc `r ≤ r_0`, window `α > 0` and phase bound `Ψ' ≥ 0` there are `δ₀, C, c₀, r_x, C₀ > 0` such that, for
`0 < δ < δ₀`, `k > 0`, `c ≥ c₀`, `M ≤ 1/2` with `C (δ + 1/k + M² + 1/c) ≤ 1/2`, a comb remainder `F` (`‖F‖ ≤ M`, Hermitian,
`F(i/2) = 0`, `Re F = 0` on the edge) and a holomorphic phase `ψt` on `ball 0 r` with `‖ψt‖ ≤ Ψ'`, `ψt = ψ^up_δ` on `-α < a < 0` and
`ψt 0` real: for every `[u, v] ⊆ (ξ_* - r_x, ξ_* + r_x)` there is `Cpre ∈ C¹(ℝ)`, equal near each point of `[u, v]` to `cpreExp`, with
`0 < Cpre`, `|Cpre'| ≤ C₀ e^{1/2 + Ψ' r}`, and (`x ≥ ξ_*`) `|Cpre - cpreScale·Re B_{0,ev}| ≤ C (δ + 1/k + M² + 1/c)·cpreScale·|Re B_{0,ev}|`.
Class: proved under the explicit hypotheses on `F, ψt`. -/
theorem upperCpre_global_free : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ α Ψ' : ℝ, 0 < α → 0 ≤ Ψ' →
    ∃ δ₀ C c₀ rx C₀ : ℝ, 0 < δ₀ ∧ 0 < C ∧ 0 < c₀ ∧ 0 < rx ∧ 0 < C₀ ∧
    ∀ (δ k c M : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → c₀ ≤ c → M ≤ 1 / 2 →
      C * (δ + 1 / k + M ^ 2 + 1 / c) ≤ 1 / 2 →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
      (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
      F (Complex.I / 2) = 0 → (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ') →
      (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUp δ a : ℝ) : ℂ)) → (∃ ψ₀ : ℝ, ψt 0 = (ψ₀ : ℂ)) →
      ∀ u v : ℝ, xiStar - rx < u → u ≤ v → v < xiStar + rx →
        ∃ Cpre : ℝ → ℝ, ContDiff ℝ 1 Cpre ∧ (∀ x ∈ Icc u v, Cpre =ᶠ[𝓝 x] cpreExp δ k c F ψt) ∧
          ∀ x ∈ Icc u v, 0 < Cpre x ∧ |deriv Cpre x| ≤ C₀ * Real.exp (1 / 2 + Ψ' * r) ∧
            (xiStar ≤ x → |Cpre x - cpreScale x * (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
              C * (δ + 1 / k + M ^ 2 + 1 / c) * (cpreScale x * |(B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|)) := by
  obtain ⟨r₀, δs, Cs, hr₀, hδs, hCs, hsm⟩ := ampB_smooth_le
  refine ⟨r₀, hr₀, fun r hr hrle α Ψ' hα hΨ' => ?_⟩
  have hsm' : AmpBSmoothAt r δs Cs := hsm r hr hrle
  obtain ⟨δl, a₀, Ψ, C, c₀l, hδl, ha₀, hΨ, hC, hc₀l, ha₀g, hlink⟩ := upperCfu_Cpre_clause_gamma_free hr hδs hsm'
  have hγ : GammaHoloAt r δs Cs := gammaFun_holo_of hr hsm'
  obtain ⟨rx₁, C₀, hrx₁, hC₀, hcp⟩ := upperCpre_smooth_of hr hCs hγ
  obtain ⟨rt, κ, a₁t, hrt, hκ, ha₁t, htip⟩ := upperTip_chart
  obtain ⟨L, hL, -, hB00, -⟩ := B0_zero_zero_pos
  have hξ := xiStar_pos
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  set Bmax : ℝ := Cs * Real.exp (1 / 2 + Ψ' * r) with hBmax
  have hBmax0 : 0 < Bmax := by positivity
  set a₂ : ℝ := min (min a₀ (ra / 2)) (L * ra / (8 * Bmax)) with ha₂
  have ha₂0 : 0 < a₂ := lt_min (lt_min ha₀ (by positivity)) (by positivity)
  set rx : ℝ := min (min (min rx₁ rt) (κ * min a₂ α)) (xiStar / 2) with hrxdef
  have hrx0 : 0 < rx := lt_min (lt_min (lt_min hrx₁ hrt) (mul_pos hκ (lt_min ha₂0 hα))) (by positivity)
  refine ⟨min δl δs, C, c₀l + Ψ' / ra, rx, C₀, lt_min hδl hδs, hC,
    by positivity, hrx0, by positivity, ?_⟩
  intro δ k c M F ψt hδ hδδ hk hc hM hsmall hFd hFb hFh hF0 hFre hψd hψb hψneg hψ0 u v hu huv hv
  have hδ_l : δ < δl := hδδ.trans_le (min_le_left _ _)
  have hδ_s : δ < δs := hδδ.trans_le (min_le_right _ _)
  have hcl : c₀l ≤ c := (le_add_of_nonneg_right (by positivity)).trans hc
  have hc0 : 0 < c := lt_of_lt_of_le hc₀l hcl
  have hΨc : Ψ' ≤ c * ra := by
    have : Ψ' / ra ≤ c := (le_add_of_nonneg_left hc₀l.le).trans hc
    rwa [div_le_iff₀ hra0] at this
  obtain ⟨hΓd, hΓb⟩ := hγ δ k M Ψ' c F ψt hδ hδ_s hk hc0 hΨc hFd hFb hψd hψb
  have hlink' := hlink δ k c M Ψ' α F ψt hδ hδ_l hk hcl hM hα hFd hFb hFh hF0 hFre hψd hψb hψneg hψ0
  -- value at `a = 0`
  have hΓ0 : L / 2 ≤ (gammaFun δ k c F ψt ((0 : ℝ) : ℂ)).re := by
    obtain ⟨-, -, hcl0⟩ := hlink' 0 le_rfl (by rw [abs_zero]; exact lt_min ha₀ hα)
    have hB : B0ev (-(((0 : ℝ)) : ℂ)) (((0 : ℝ)) : ℂ) = (L : ℂ) := by
      rw [Complex.ofReal_zero, neg_zero]; exact hB00
    rw [hB, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, Complex.ofReal_re] at hcl0
    have h1 := (abs_le.mp hcl0).1
    nlinarith only [h1, hsmall, hL]
  -- Lipschitz bound on `Γ`
  have hΓlip : ∀ a : ℝ, |a| < ra / 2 →
      ‖gammaFun δ k c F ψt (a : ℂ) - gammaFun δ k c F ψt ((0 : ℝ) : ℂ)‖ ≤ Bmax / (ra / 2) * |a| := by
    intro a ha
    have hexp : Real.exp (M + Ψ' * r) ≤ Real.exp (1 / 2 + Ψ' * r) := Real.exp_le_exp.mpr (by linarith)
    have hBM : ∀ z ∈ ball (0 : ℂ) ra, ‖gammaFun δ k c F ψt z‖ ≤ Bmax := fun z hz =>
      (hΓb z hz).trans (mul_le_mul_of_nonneg_left hexp hCs.le)
    have hder : ∀ z ∈ ball (0 : ℂ) (ra / 2), ‖deriv (gammaFun δ k c F ψt) z‖ ≤ Bmax / (ra / 2) := fun z hz =>
      norm_deriv_le_of_holo hra0 hΓd hBM (by simpa using mem_ball_zero_iff.mp hz)
    have hdiff : ∀ z ∈ ball (0 : ℂ) (ra / 2), DifferentiableAt ℂ (gammaFun δ k c F ψt) z := fun z hz =>
      hΓd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))
    have hm0 : ((0 : ℝ) : ℂ) ∈ ball (0 : ℂ) (ra / 2) := by rw [Complex.ofReal_zero]; exact mem_ball_self (by positivity)
    have hma : (a : ℂ) ∈ ball (0 : ℂ) (ra / 2) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact ha
    have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hder (convex_ball (0 : ℂ) (ra / 2)) hm0 hma
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_zero] at h
  have hΓpos : ∀ a : ℝ, |a| < a₂ → L / 4 ≤ (gammaFun δ k c F ψt (a : ℂ)).re := by
    intro a ha
    have ha1 : |a| < ra / 2 := ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have ha2 : |a| ≤ L * ra / (8 * Bmax) := ha.le.trans (min_le_right _ _)
    have h1 := hΓlip a ha1
    have h2 : Bmax / (ra / 2) * |a| ≤ L / 4 := by
      calc Bmax / (ra / 2) * |a| ≤ Bmax / (ra / 2) * (L * ra / (8 * Bmax)) :=
            mul_le_mul_of_nonneg_left ha2 (by positivity)
        _ = L / 4 := by field_simp; ring
    have h3 : |(gammaFun δ k c F ψt (a : ℂ)).re - (gammaFun δ k c F ψt ((0 : ℝ) : ℂ)).re| ≤
        ‖gammaFun δ k c F ψt (a : ℂ) - gammaFun δ k c F ψt ((0 : ℝ) : ℂ)‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm
        (gammaFun δ k c F ψt (a : ℂ) - gammaFun δ k c F ψt ((0 : ℝ) : ℂ))
    have h4 := (abs_le.mp (h3.trans (h1.trans h2))).1
    linarith only [h4, hΓ0]
  -- the tip chart on `|x - ξ_*| < rx`
  have hxrx : ∀ x : ℝ, |x - xiStar| < rx → |x - xiStar| < rt ∧ |x - xiStar| < xiStar / 2 ∧
      |aOfX x| < min a₂ α ∧ |x - xiStar| < rx₁ := by
    intro x hx
    refine ⟨hx.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)),
      hx.trans_le (min_le_right _ _), ?_, hx.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))⟩
    obtain ⟨-, h2, -⟩ := htip x (hx.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))
    have : |x - xiStar| < κ * min a₂ α := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    by_contra hcon
    push Not at hcon
    nlinarith only [h2, this, hcon, hκ]
  obtain ⟨g, hg, hgf⟩ := FormalResearch.Analysis.exists_contDiff_extend (n := 1) (f := cpreExp δ k c F ψt) (c := xiStar)
    (ρ := rx) hrx0 (fun x hx => (hcp δ k M Ψ' c F ψt hδ hδ_s hk hc0 hΨc hFd hFb hψd hψb x
      (hxrx x hx).2.2.2).1) hu huv hv
  refine ⟨g, hg, hgf, fun x hx => ?_⟩
  have hxd : |x - xiStar| < rx := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
  obtain ⟨hxrt, hxξ, hxa, hxrx₁⟩ := hxrx x hxd
  have hx0 : 0 < x := by rw [abs_lt] at hxξ; linarith [hxξ.1]
  have hgx : g x = cpreExp δ k c F ψt x := (hgf x hx).eq_of_nhds
  have hgd : deriv g x = deriv (cpreExp δ k c F ψt) x := (hgf x hx).deriv_eq
  have hscale : 0 < cpreScale x := by unfold cpreScale; positivity
  refine ⟨?_, ?_, fun hxx => ?_⟩
  · rw [hgx]
    unfold cpreExp
    exact mul_pos hscale (lt_of_lt_of_le (by positivity) (hΓpos _ (hxa.trans_le (min_le_left _ _))))
  · rw [hgd]
    exact ((hcp δ k M Ψ' c F ψt hδ hδ_s hk hc0 hΨc hFd hFb hψd hψb x hxrx₁).2).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC₀.le)
  · -- closeness for `ξ_* ≤ x`
    obtain ⟨-, h2, -, h4, -⟩ := htip x hxrt
    have hneg : aOfX x ≤ 0 := by
      rcases hxx.lt_or_eq with hlt | heq
      · exact (h4 hlt).le
      · have h2' := (htip x hxrt).2.1
        have h0 : |x - xiStar| = 0 := by rw [← heq, sub_self, abs_zero]
        rw [h0] at h2'
        have : |aOfX x| ≤ 0 := by nlinarith only [h2', hκ, abs_nonneg (aOfX x)]
        exact (abs_nonpos_iff.mp this).le
    have ha₀x : |aOfX x| < min a₀ α :=
      lt_min (hxa.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
        (hxa.trans_le (min_le_right _ _))
    obtain ⟨hpos, him, hclose⟩ := hlink' (aOfX x) hneg ha₀x
    have hnorm : ‖B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)‖ = |(B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| :=
      (Complex.abs_re_eq_norm.mpr him).symm
    rw [hnorm] at hclose
    rw [hgx]
    unfold cpreExp
    calc |cpreScale x * (gammaFun δ k c F ψt ((aOfX x : ℝ) : ℂ)).re - cpreScale x * (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|
        = cpreScale x * |(gammaFun δ k c F ψt ((aOfX x : ℝ) : ℂ)).re - (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| := by
          rw [← mul_sub, abs_mul, abs_of_pos hscale]
      _ ≤ cpreScale x * (C * (δ + 1 / k + M ^ 2 + 1 / c) * |(B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|) :=
          mul_le_mul_of_nonneg_left hclose hscale.le
      _ = _ := by ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCpre_global_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCpre_global_free

end FormalResearch.ModularBootstrap.FiveTerm
