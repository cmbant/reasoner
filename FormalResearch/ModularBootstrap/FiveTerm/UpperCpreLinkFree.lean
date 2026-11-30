module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreLink

/-!
# The `B0ev` clause for the explicit `Γ` with a free phase bound and a window `-α < a < 0` (C11 (2), `cts:regI-vdC`; `E4`)

`upperCfu_Cpre_clause_gamma_of` asks the holomorphic phase `ψt` to be bounded on the disc by the constant `Ψ` that the clause itself
produces, and to equal `ψ^up_δ` on the whole window `-a₀ < a < 0` of the clause.  Neither can be arranged from `E0 (ii)` (the bound
of the holomorphic extension `Ψc` of `psiDelta` and the window `-a₁ < a < 0` of `psiUp_eq_psiDelta` are independent constants).  The
version here asks only that

* `ψt` is holomorphic on `ball 0 r` and bounded there by an *arbitrary* `Ψ'` (used for `ampB_smooth` and holomorphy of `Γ` only);
* `ψt = ψ^up_δ` on an *arbitrary* window `-α < a < 0`, and the conclusion holds on `|a| < min a₀ α`.

The bound `|ψt a| ≤ Ψ` that the clause needs on the real axis then comes from `PsiUpBdd` (for `a < 0`) and continuity (for `a = 0`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit

/-- **The `B0ev` clause of `C_pre` for the explicit `Γ(a) = B_e(-â; a)`, free phase bound and window** (for any constants
`r, δ_s, C_s` of `ampB_smooth`).  For a holomorphic phase `ψt` on `ball 0 r` with `‖ψt‖ ≤ Ψ'` (any `Ψ'`), equal to `ψ^up_δ` on
`-α < a < 0` and real at `0`, and `c ≥ c₀`: for every `a ≤ 0` with `|a| < min a₀ α`,
`|Re Γ(a) - Re B_{0,ev}(-a; a)| ≤ C (δ + 1/k + M² + 1/c) ‖B_{0,ev}(-a; a)‖` and `B_{0,ev}(-a; a)` is real and nonzero.
Class: proved under these explicit hypotheses on `F, ψt`. -/
theorem upperCfu_Cpre_clause_gamma_free {r δs Cs : ℝ} (hr : 0 < r) (hδs : 0 < δs) (hsm : AmpBSmoothAt r δs Cs) :
    ∃ δ₀ a₀ Ψ C c₀ : ℝ, 0 < δ₀ ∧ 0 < a₀ ∧ 0 ≤ Ψ ∧ 0 < C ∧ 0 < c₀ ∧ a₀ ≤ gammaRad r ∧
      ∀ (δ k c M Ψ' α : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → c₀ ≤ c → M ≤ 1 / 2 → 0 < α →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        F (Complex.I / 2) = 0 → (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ') →
        (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUp δ a : ℝ) : ℂ)) → (∃ ψ₀ : ℝ, ψt 0 = (ψ₀ : ℂ)) →
        ∀ a : ℝ, a ≤ 0 → |a| < min a₀ α → 0 < ‖B0ev (-(a : ℂ)) (a : ℂ)‖ ∧ (B0ev (-(a : ℂ)) (a : ℂ)).im = 0 ∧
          |(gammaFun δ k c F ψt (a : ℂ)).re - (B0ev (-(a : ℂ)) (a : ℂ)).re| ≤
            C * (δ + 1 / k + M ^ 2 + 1 / c) * ‖B0ev (-(a : ℂ)) (a : ℂ)‖ := by
  obtain ⟨rc, mc, δc, ac, Ψ, C, hrc, hmc, hδc, hac, hΨ, ⟨a₂, ha₂, hpb⟩, hC, hclause⟩ := upperCfu_Cpre_clause
  obtain ⟨re, me, δe, hre, hme, hδe, hedge⟩ := ampB_edge
  obtain ⟨δη, hδη, hη⟩ := etaDelta_small_of_small (ε := min (mc * rc) (me * re)) (lt_min (by positivity) (by positivity))
  set ρ : ℝ := min rc (min re r) with hρdef
  have hρ : 0 < ρ := lt_min hrc (lt_min hre hr)
  have hρrc : ρ ≤ rc := min_le_left _ _
  have hρre : ρ ≤ re := (min_le_right _ _).trans (min_le_left _ _)
  have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hgr := gammaRad_pos hr
  refine ⟨min (min (min δc δe) (min δη δs)) 1, min (min (min ac re) (min (gammaRad r) (ρ ^ 2 / 4))) a₂, Ψ, C,
    4 * Ψ / ρ ^ 2 + 1, lt_min (lt_min (lt_min hδc hδe) (lt_min hδη hδs)) one_pos,
    lt_min (lt_min (lt_min hac hre) (lt_min hgr (by positivity))) ha₂, hΨ, hC,
    by positivity, ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))), ?_⟩
  intro δ k c M Ψ' α F ψt hδ hδδ hk hc hM hα hFd hFb hFh hF0 hFre hψd hψb hψneg hψ0 a ha ha0
  have ha0' : |a| < min (min (min ac re) (min (gammaRad r) (ρ ^ 2 / 4))) a₂ := ha0.trans_le (min_le_left _ _)
  have haα : |a| < α := ha0.trans_le (min_le_right _ _)
  have hδ_c : δ < δc := hδδ.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_e : δ < δe := hδδ.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_η : δ < δη := hδδ.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_s : δ < δs := hδδ.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ_1 : δ < 1 := hδδ.trans_le (min_le_right _ _)
  have ha_c : |a| < ac := ha0'.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have ha_e : |a| < re := ha0'.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have ha_g : |a| < gammaRad r := ha0'.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha_ρ : |a| < ρ ^ 2 / 4 := ha0'.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ha_2 : |a| < a₂ := ha0'.trans_le (min_le_right _ _)
  have hgr4 : gammaRad r ≤ r / 4 := gammaRad_le_quarter r
  have hη_c : etaDelta δ < mc * rc := (hη δ hδ hδ_η).trans_le (min_le_left _ _)
  have hη_e : etaDelta δ < me * re := (hη δ hδ hδ_η).trans_le (min_le_right _ _)
  have haball : (a : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hΨc : 4 * Ψ ≤ c * rc ^ 2 := by
    have h1 : 4 * Ψ / ρ ^ 2 ≤ c := (le_add_of_nonneg_right zero_le_one).trans hc
    have h2 : 4 * Ψ ≤ c * ρ ^ 2 := by rwa [div_le_iff₀ (by positivity)] at h1
    calc 4 * Ψ ≤ c * ρ ^ 2 := h2
      _ ≤ c * rc ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρrc 2) hc0.le
  -- the real phase value at `a`, bounded by `Ψ`
  obtain ⟨ψ, hψa, hψpsi, hψΨ⟩ : ∃ ψ : ℝ, ψt (a : ℂ) = (ψ : ℂ) ∧ (a < 0 → ψ = psiUp δ a) ∧ |ψ| ≤ Ψ := by
    rcases lt_or_eq_of_le ha with hneg | hzero
    · refine ⟨psiUp δ a, hψneg a hneg haα, fun _ => rfl, ?_⟩
      exact hpb δ a hδ hδ_1 (by rw [abs_lt] at ha_2; exact ha_2.1) hneg
    · obtain ⟨ψ₀, hψ₀⟩ := hψ0
      have hψ₀0 : ψt ((0 : ℝ) : ℂ) = (ψ₀ : ℂ) := by rw [Complex.ofReal_zero]; exact hψ₀
      refine ⟨ψ₀, by rw [hzero]; exact_mod_cast hψ₀, fun h => absurd h (by rw [hzero]; exact lt_irrefl _), ?_⟩
      -- `|ψ₀| ≤ Ψ` by continuity along `a = -t → 0`
      have hcont : ContinuousAt ψt 0 := (hψd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt
      have hmap : Tendsto (fun t : ℝ => (((-t : ℝ)) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc' : Continuous (fun t : ℝ => (((-t : ℝ)) : ℂ)) := by fun_prop
        have := (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      have hlim : Tendsto (fun t : ℝ => ‖ψt (((-t : ℝ)) : ℂ)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖ψt 0‖) :=
        (hcont.tendsto.comp hmap).norm
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖ψt (((-t : ℝ)) : ℂ)‖ ≤ Ψ := by
        have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < min α a₂ := by
          refine nhdsWithin_le_nhds ?_
          exact Iio_mem_nhds (lt_min hα ha₂)
        filter_upwards [hlt, self_mem_nhdsWithin] with t ht ht0
        have ht0' : 0 < t := ht0
        have hα' : t < α := ht.trans_le (min_le_left _ _)
        have ha' : t < a₂ := ht.trans_le (min_le_right _ _)
        rw [hψneg (-t) (by linarith) (by rw [abs_neg, abs_of_pos ht0']; exact hα'), Complex.norm_real, Real.norm_eq_abs]
        exact hpb δ (-t) hδ hδ_1 (by linarith) (by linarith)
      have h0 : ‖ψt 0‖ ≤ Ψ := le_of_tendsto hlim hev
      rw [← Complex.ofReal_zero, hψ₀0, Complex.norm_real, Real.norm_eq_abs] at h0
      exact h0
  obtain ⟨hσ, hB0, hB0im, B, Be, Bo, hBd, -, -, hsplit, hrel, hclose⟩ := hclause a δ k c M ψ F ha ha_c hδ hδ_c hη_c hk hc0
    hΨc hM hψpsi hψΨ hFd hFb hFh hF0 hFre
  refine ⟨hB0, hB0im, ?_⟩
  -- `Γ(a) = B_e(-â)`
  have hΓ : gammaFun δ k c F ψt (a : ℂ) = Be (-(((a + ψ / c : ℝ)) : ℂ)) := by
    have hq : ‖-((a : ℂ) + ψt (a : ℂ) / (c : ℂ))‖ < ρ ^ 2 := by
      rw [hψa, norm_neg]
      have h1 : ‖(a : ℂ) + (ψ : ℂ) / (c : ℂ)‖ ≤ |a| + Ψ / c := by
        calc ‖(a : ℂ) + (ψ : ℂ) / (c : ℂ)‖ ≤ ‖(a : ℂ)‖ + ‖(ψ : ℂ) / (c : ℂ)‖ := norm_add_le _ _
          _ = |a| + |ψ| / c := by
            rw [norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc0]
          _ ≤ |a| + Ψ / c := by gcongr
      have h2 : Ψ / c ≤ ρ ^ 2 / 4 := by
        rw [div_le_iff₀ hc0]
        have h1' : 4 * Ψ / ρ ^ 2 ≤ c := (le_add_of_nonneg_right zero_le_one).trans hc
        have : 4 * Ψ ≤ c * ρ ^ 2 := by rwa [div_le_iff₀ (by positivity)] at h1'
        nlinarith only [this]
      have : ‖(a : ℂ) + (ψ : ℂ) / (c : ℂ)‖ < ρ ^ 2 := by linarith only [h1, h2, ha_ρ, sq_nonneg ρ]
      exact this
    set q : ℂ := -((a : ℂ) + ψt (a : ℂ) / (c : ℂ)) with hqdef
    have hqb : q ∈ ball (0 : ℂ) (ρ ^ 2) := mem_ball_zero_iff.mpr hq
    have hwb : q ^ (2⁻¹ : ℂ) ∈ ball (0 : ℂ) ρ := norm_cpow_inv_two_lt hρ.le hqb
    have hnwb : -(q ^ (2⁻¹ : ℂ)) ∈ ball (0 : ℂ) ρ := by simpa using hwb
    -- `B = ampB(·, a)` on the disc of radius `ρ`
    have hgd : DifferentiableOn ℂ (fun s => ampB δ k F ψt s a) (ball (0 : ℂ) ρ) := by
      intro s hs
      have hs' : ‖s‖ < r := (mem_ball_zero_iff.mp hs).trans_le hρr
      have h := (hsm δ k M Ψ' F ψt hδ hδ_s hk hFd hFb hψd hψb s a hs' (mem_ball_zero_iff.mp haball)).2
      have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB δ k F ψt p.1 p.2) (s, a) := h.differentiableAt (by simp)
      have hi : DifferentiableAt ℂ (fun t : ℂ => (t, (a : ℂ))) s := differentiableAt_id.prodMk (differentiableAt_const _)
      exact (hd.comp s hi).differentiableWithinAt
    have hreal : ∀ t : ℝ, |t| < ρ → B (t : ℂ) = ampB δ k F ψt (t : ℂ) (a : ℂ) := by
      intro t ht
      have h1 := hrel t (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith)
      have h2 := hedge a δ k ψ F ψt (ha_e) hδ hδ_e hη_e hk hψa t (by linarith)
      have hw : ((t : ℂ) + (sigmaDelta δ a : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
        intro h0
        rw [Complex.cpow_eq_zero_iff] at h0
        have := congrArg Complex.im h0.1
        simp at this
        exact hσ.ne' this
      exact mul_right_cancel₀ hw (h1.trans h2.symm)
    have heq := eqOn_ball_of_real_eq hρ (hBd.mono (ball_subset_ball hρrc)) hgd hreal
    have hE : evenPart B q = Be q := evenPart_eq_of_split hsplit q
    have hE2 : evenPart (fun s => ampB δ k F ψt s a) q = evenPart B q := by
      unfold evenPart evenKernel
      rw [heq hwb, heq hnwb]
    have hqc : q = -(((a + ψ / c : ℝ)) : ℂ) := by rw [hqdef, hψa]; push_cast; ring
    unfold gammaFun
    rw [hE2, hE, hqc]
  rw [hΓ]
  exact hclose

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_Cpre_clause_gamma_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_Cpre_clause_gamma_free

end FormalResearch.ModularBootstrap.FiveTerm
