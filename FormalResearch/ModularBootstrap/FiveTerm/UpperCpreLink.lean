module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreRel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreSmooth

/-!
# The explicit `Γ(a) = B_e(-â; a)` is the `B_e` of the `B0ev` clause (C11 (2), `cts:regI-vdC`; `E4`)

`upperCfu_Cpre_clause` produces, for each real `a ≤ 0`, an existential split `B(s) = B_e(s²) + i s B_o(s²)` of a holomorphic `B`
whose real-edge restriction is the Hankel amplitude.  `ampB` (`UpperAmpExplicit`) is an explicit family with the same real-edge
restriction (`ampB_edge`) and is holomorphic in `s`.  By the identity theorem `B = ampB(·, a)` on a disc, and the even part is
determined by `B` (`evenPart_eq_of_split`), so `B_e(q) = evenPart (ampB(·, a)) q`; in particular
`Γ(a) = gammaFun a = B_e(-â)` and the clause of `upperCfu_Cpre_clause` holds for `gammaFun` (`upperCfu_Cpre_clause_gamma_of`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit

/-- The even part is determined by any even/odd split.  Class: proved. -/
lemma evenPart_eq_of_split {B Be Bo : ℂ → ℂ} (h : ∀ s : ℂ, B s = Be (s ^ 2) + Complex.I * s * Bo (s ^ 2))
    (q : ℂ) : evenPart B q = Be q := by
  have hs : (q ^ (2⁻¹ : ℂ)) ^ 2 = q := sq_cpow_inv_two q
  set s : ℂ := q ^ (2⁻¹ : ℂ) with hsdef
  have h1 := h s
  have h2 := h (-s)
  rw [neg_sq] at h2
  have : evenPart B q = evenKernel B s := by rw [← hs]; exact evenPart_sq B s
  rw [this]
  unfold evenKernel
  rw [h1, h2, hs]
  ring

/-- Identity theorem on a disc from agreement on the real diameter.  Class: proved. -/
lemma eqOn_ball_of_real_eq {f g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) ρ))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) ρ)) (h : ∀ t : ℝ, |t| < ρ → f (t : ℂ) = g (t : ℂ)) :
    EqOn f g (ball (0 : ℂ) ρ) := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    set t : ℝ := min (r / 2) (ρ / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos hr) (half_pos hρ)
    refine ⟨(t : ℂ), hrU ?_, h t ?_, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    · rw [abs_of_pos ht0]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ)
    · simp only [mem_compl_iff, mem_singleton_iff]
      exact Complex.ofReal_ne_zero.mpr ht0.ne'
  exact (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd isOpen_ball)
    (convex_ball _ _).isPreconnected (mem_ball_self hρ) hfreq

/-- `η_δ → 0` as `δ → 0⁺`.  Class: proved. -/
lemma etaDelta_small_of_small {ε : ℝ} (hε : 0 < ε) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ → etaDelta δ < ε := by
  have hc : ContinuousAt etaDelta 0 := by
    unfold etaDelta
    refine ContinuousAt.div_const (Real.continuous_arcsin.continuousAt.comp (f := fun δ : ℝ =>
      √2 * (2 * δ - δ ^ 2) / (2 - 2 * δ + δ ^ 2)) ?_) _
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h0 : etaDelta 0 = 0 := by simp [etaDelta]
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), etaDelta δ < ε := hc.eventually_lt continuousAt_const (by rw [h0]; exact hε)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ₁, hδ₁, fun δ hδ hδδ => hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; exact hδδ


/-- **The `B0ev` clause of `C_pre` for the explicit `Γ(a) = B_e(-â; a)`**, for any constants `r, δ_s, C_s` of `ampB_smooth`.
For `a ≤ 0` small, a holomorphic phase `ψt` on `ball 0 r` with `‖ψt‖ ≤ Ψ` that equals `ψ^up_δ(a)` on `-a₀ < a < 0` (and is real at
`0`), and `c ≥ c₀`:
`|Re Γ(a) - Re B_{0,ev}(-a; a)| ≤ C (δ + 1/k + M² + 1/c) ‖B_{0,ev}(-a; a)‖` with `‖B_{0,ev}(-a;a)‖ > 0`.  The `ψt`
hypotheses (holomorphic extension of `ψ^up_δ` to a disc, uniformly bounded) are inputs of `E0 (ii)`.  Class: proved under these
explicit hypotheses. -/
theorem upperCfu_Cpre_clause_gamma_of {r δs Cs : ℝ} (hr : 0 < r) (hδs : 0 < δs) (hsm : AmpBSmoothAt r δs Cs) :
    ∃ δ₀ a₀ Ψ C c₀ : ℝ, 0 < δ₀ ∧ 0 < a₀ ∧ 0 ≤ Ψ ∧ 0 < C ∧ 0 < c₀ ∧ a₀ ≤ gammaRad r ∧
      ∀ (δ k c M : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → c₀ ≤ c → M ≤ 1 / 2 →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        F (Complex.I / 2) = 0 → (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
        (∀ a : ℝ, a < 0 → |a| < a₀ → ψt (a : ℂ) = ((psiUp δ a : ℝ) : ℂ)) → (∃ ψ₀ : ℝ, ψt 0 = (ψ₀ : ℂ)) →
        ∀ a : ℝ, a ≤ 0 → |a| < a₀ → 0 < ‖B0ev (-(a : ℂ)) (a : ℂ)‖ ∧ (B0ev (-(a : ℂ)) (a : ℂ)).im = 0 ∧
          |(gammaFun δ k c F ψt (a : ℂ)).re - (B0ev (-(a : ℂ)) (a : ℂ)).re| ≤
            C * (δ + 1 / k + M ^ 2 + 1 / c) * ‖B0ev (-(a : ℂ)) (a : ℂ)‖ := by
  obtain ⟨rc, mc, δc, ac, Ψ, C, hrc, hmc, hδc, hac, hΨ, -, hC, hclause⟩ := upperCfu_Cpre_clause
  obtain ⟨re, me, δe, hre, hme, hδe, hedge⟩ := ampB_edge
  obtain ⟨δη, hδη, hη⟩ := etaDelta_small_of_small (ε := min (mc * rc) (me * re)) (lt_min (by positivity) (by positivity))
  set ρ : ℝ := min rc (min re r) with hρdef
  have hρ : 0 < ρ := lt_min hrc (lt_min hre hr)
  have hρrc : ρ ≤ rc := min_le_left _ _
  have hρre : ρ ≤ re := (min_le_right _ _).trans (min_le_left _ _)
  have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hgr := gammaRad_pos hr
  refine ⟨min (min δc δe) (min δη δs), min (min ac re) (min (gammaRad r) (ρ ^ 2 / 4)), Ψ, C,
    4 * Ψ / ρ ^ 2 + 1, lt_min (lt_min hδc hδe) (lt_min hδη hδs), lt_min (lt_min hac hre) (lt_min hgr (by positivity)), hΨ, hC,
    by positivity, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro δ k c M F ψt hδ hδδ hk hc hM hFd hFb hFh hF0 hFre hψd hψb hψneg hψ0 a ha ha0
  have hδ_c : δ < δc := hδδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_e : δ < δe := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_η : δ < δη := hδδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_s : δ < δs := hδδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ha_c : |a| < ac := ha0.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ha_e : |a| < re := ha0.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ha_g : |a| < gammaRad r := ha0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ha_ρ : |a| < ρ ^ 2 / 4 := ha0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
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
  -- the real phase value at `a`
  obtain ⟨ψ, hψa, hψpsi, hψΨ⟩ : ∃ ψ : ℝ, ψt (a : ℂ) = (ψ : ℂ) ∧ (a < 0 → ψ = psiUp δ a) ∧ |ψ| ≤ Ψ := by
    have hb := hψb (a : ℂ) haball
    rcases lt_or_eq_of_le ha with hneg | hzero
    · refine ⟨psiUp δ a, hψneg a hneg ha0, fun _ => rfl, ?_⟩
      rw [hψneg a hneg ha0, Complex.norm_real, Real.norm_eq_abs] at hb; exact hb
    · obtain ⟨ψ₀, hψ₀⟩ := hψ0
      refine ⟨ψ₀, by rw [hzero]; exact_mod_cast hψ₀, fun h => absurd h (by rw [hzero]; exact lt_irrefl _), ?_⟩
      rw [hzero] at hb
      have : ψt ((0 : ℝ) : ℂ) = (ψ₀ : ℂ) := by rw [Complex.ofReal_zero]; exact hψ₀
      rw [this, Complex.norm_real, Real.norm_eq_abs] at hb; exact hb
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
      have h := (hsm δ k M Ψ F ψt hδ hδ_s hk hFd hFb hψd hψb s a hs' (mem_ball_zero_iff.mp haball)).2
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

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_Cpre_clause_gamma_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_Cpre_clause_gamma_of

end FormalResearch.ModularBootstrap.FiveTerm
