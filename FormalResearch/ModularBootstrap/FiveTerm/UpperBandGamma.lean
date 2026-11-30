module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandCpre
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreLink

/-!
# The band clause for the explicit `Γ(a) = B_e(-â; a)` (`E4`, `chi1 ≤ x`; `cts:regI-vdC`)

Link of `upperCfu_band_Cpre_neg` to the explicit, holomorphic-in-`a` family `gammaFun` (`UpperGamma`), exactly as
`upperCfu_Cpre_clause_gamma_of` links the `B0ev` clause: for `a < 0` and a holomorphic phase `ψt = ψ^up_δ` on `-a₀ < a < 0`,
`Γ(a) = B_e(-(a + ψ^up_δ(a)/c))` (identity theorem + `ampB_edge`), so
`|Re Γ(a) - N m| ≤ N m (σ²/(2(-a)) + 1/(2k) + (C_q δ + 1/k + M)²/2) + K e^M/c`
with `N = B0raw(s_*; a)`, `m = ‖m_δ(e^{-iψ})‖` and the identity `2√(2π/(3x'))N/s_* = A_0(y(x'))` (`band_identity`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit

/-- **The band clause for `Γ`** (modulus form), for any constants `r, δ_s, C_s` of `ampB_smooth`.  Class: proved under the
explicit hypotheses on `F, ψt` (the `E0 (ii)` inputs as in `upperCfu_Cpre_clause_gamma_of`). -/
theorem upperCfu_band_gamma_of {r δs Cs : ℝ} (hr : 0 < r) (hδs : 0 < δs) (hsm : AmpBSmoothAt r δs Cs) :
    ∃ δ₀ a₀ Ψ₀ Cq mσ b₀ C₁ ρ rc : ℝ, 0 < δ₀ ∧ 0 < a₀ ∧ 0 ≤ Ψ₀ ∧ 0 < Cq ∧ 0 < mσ ∧ 0 < b₀ ∧ 0 < C₁ ∧ 0 < ρ ∧ 0 < rc ∧
      a₀ ≤ gammaRad r ∧
      ∀ (δ k c M Ψ α : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 4 ≤ k → 0 < c → Ψ₀ ≤ Ψ → 4 * Ψ ≤ c * ρ ^ 2 → M ≤ 1 / 8 →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
        (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUp δ a : ℝ) : ℂ)) →
        ∀ a : ℝ, a < 0 → |a| < min a₀ α →
          0 < sigmaDelta δ a ∧ sigmaDelta δ a ≤ δ / mσ ∧ 0 < (virXPrime (a : ℂ)).re ∧ b₀ ≤ (B0raw (√(-a) : ℂ) (a : ℂ)).re ∧
          1 / 2 ≤ ‖mEps δ (starRingEnd ℂ (wPt (yOfX (virXPrime (a : ℂ)).re)))‖ * (1 + sigmaDelta δ a ^ 2 / (2 * (-a))) ∧
          2 * √(2 * π / (3 * (virXPrime (a : ℂ)).re)) * (B0raw (√(-a) : ℂ) (a : ℂ)).re / √(-a) =
            8 * (1 - yOfX (virXPrime (a : ℂ)).re ^ 2) / (yOfX (virXPrime (a : ℂ)).re *
              (1 + yOfX (virXPrime (a : ℂ)).re ^ 2) ^ 2 * Wslit (yOfX (virXPrime (a : ℂ)).re)) ∧
          |(gammaFun δ k c F ψt (a : ℂ)).re - (B0raw (√(-a) : ℂ) (a : ℂ)).re *
              ‖mEps δ (starRingEnd ℂ (wPt (yOfX (virXPrime (a : ℂ)).re)))‖| ≤
            (B0raw (√(-a) : ℂ) (a : ℂ)).re * ‖mEps δ (starRingEnd ℂ (wPt (yOfX (virXPrime (a : ℂ)).re)))‖ *
              (sigmaDelta δ a ^ 2 / (2 * (-a)) + 1 / (2 * k) + (Cq * δ + 1 / k + M) ^ 2 / 2) +
              4 * (C₁ * Real.exp (Ψ * rc)) * Ψ / rc ^ 2 * Real.exp M / c := by
  obtain ⟨rc, mc, δc, ac, Ψ₀, Cq, mσ, b₀, C₁, hrc, hmc, hδc, hac, hΨ₀, hCq, hmσ, hb₀, hC₁, hclause⟩ := upperCfu_band_Cpre_neg
  obtain ⟨re, me, δe, hre, hme, hδe, hedge⟩ := ampB_edge
  obtain ⟨δη, hδη, hη⟩ := etaDelta_small_of_small (ε := min (mc * rc) (me * re)) (lt_min (by positivity) (by positivity))
  set ρ : ℝ := min rc (min re r) with hρdef
  have hρ : 0 < ρ := lt_min hrc (lt_min hre hr)
  have hρrc : ρ ≤ rc := min_le_left _ _
  have hρre : ρ ≤ re := (min_le_right _ _).trans (min_le_left _ _)
  have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hgr := gammaRad_pos hr
  refine ⟨min (min δc δe) (min δη δs), min (min ac re) (min (gammaRad r) (ρ ^ 2 / 4)), Ψ₀, Cq, mσ, b₀, C₁, ρ, rc,
    lt_min (lt_min hδc hδe) (lt_min hδη hδs), lt_min (lt_min hac hre) (lt_min hgr (by positivity)), hΨ₀, hCq, hmσ,
    hb₀, hC₁, hρ, hrc, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro δ k c M Ψ α F ψt hδ hδδ hk4 hc0 hΨ₀Ψ hΨρ hM hFd hFb hFh hFre hψd hψb hψneg a ha ha0'
  have ha0 : |a| < min (min ac re) (min (gammaRad r) (ρ ^ 2 / 4)) := ha0'.trans_le (min_le_left _ _)
  have haα : |a| < α := ha0'.trans_le (min_le_right _ _)
  have hk : 0 < k := by linarith
  have hδ_c : δ < δc := hδδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_e : δ < δe := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_η : δ < δη := hδδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_s : δ < δs := hδδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ha_c : |a| < ac := ha0.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ha_e : |a| < re := ha0.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ha_ρ : |a| < ρ ^ 2 / 4 := ha0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ha_g : |a| < gammaRad r := ha0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hgr4 : gammaRad r ≤ r / 4 := gammaRad_le_quarter r
  have hη_c : etaDelta δ < mc * rc := (hη δ hδ hδ_η).trans_le (min_le_left _ _)
  have hη_e : etaDelta δ < me * re := (hη δ hδ hδ_η).trans_le (min_le_right _ _)
  have haball : (a : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith only [ha_g, hgr4, hr]
  have hΨc : 4 * Ψ ≤ c * rc ^ 2 := by
    calc 4 * Ψ ≤ c * ρ ^ 2 := hΨρ
      _ ≤ c * rc ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρrc 2) hc0.le
  have hψa : ψt (a : ℂ) = ((psiUp δ a : ℝ) : ℂ) := hψneg a ha haα
  have hψΨ : |psiUp δ a| ≤ Ψ := by
    have hb := hψb (a : ℂ) haball
    rw [hψa, Complex.norm_real, Real.norm_eq_abs] at hb; exact hb
  obtain ⟨hσ, hσδ, B, Be, Bo, hBd, hBed, hBod, hsplit, hrel, hBeb, hxpos, hbN, hhalf, hB3, hclose⟩ :=
    hclause a δ k c M Ψ F ha ha_c hδ hδ_c hη_c hk4 hc0 hΨ₀Ψ hΨc hM hFd hFb hFh hFre
  refine ⟨hσ, hσδ, hxpos, hbN, hhalf, hB3, ?_⟩
  -- `Γ(a) = B_e(-â)`
  have hΓ : gammaFun δ k c F ψt (a : ℂ) = Be (-(((a + psiUp δ a / c : ℝ)) : ℂ)) := by
    have hq : ‖-((a : ℂ) + ψt (a : ℂ) / (c : ℂ))‖ < ρ ^ 2 := by
      rw [hψa, norm_neg]
      have h1 : ‖(a : ℂ) + ((psiUp δ a : ℝ) : ℂ) / (c : ℂ)‖ ≤ |a| + Ψ / c := by
        calc ‖(a : ℂ) + ((psiUp δ a : ℝ) : ℂ) / (c : ℂ)‖ ≤ ‖(a : ℂ)‖ + ‖((psiUp δ a : ℝ) : ℂ) / (c : ℂ)‖ :=
              norm_add_le _ _
          _ = |a| + |psiUp δ a| / c := by
            rw [norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc0]
          _ ≤ |a| + Ψ / c := by gcongr
      have h2 : Ψ / c ≤ ρ ^ 2 / 4 := by
        rw [div_le_iff₀ hc0]
        linarith only [hΨρ]
      have : ‖(a : ℂ) + ((psiUp δ a : ℝ) : ℂ) / (c : ℂ)‖ < ρ ^ 2 := by
        linarith only [h1, h2, ha_ρ, sq_nonneg ρ]
      exact this
    set q : ℂ := -((a : ℂ) + ψt (a : ℂ) / (c : ℂ)) with hqdef
    have hqb : q ∈ ball (0 : ℂ) (ρ ^ 2) := mem_ball_zero_iff.mpr hq
    have hwb : q ^ (2⁻¹ : ℂ) ∈ ball (0 : ℂ) ρ := norm_cpow_inv_two_lt hρ.le hqb
    have hnwb : -(q ^ (2⁻¹ : ℂ)) ∈ ball (0 : ℂ) ρ := by simpa using hwb
    have hgd : DifferentiableOn ℂ (fun s => ampB δ k F ψt s a) (ball (0 : ℂ) ρ) := by
      intro s hs
      have hs' : ‖s‖ < r := (mem_ball_zero_iff.mp hs).trans_le hρr
      have h := (hsm δ k M Ψ F ψt hδ hδ_s hk hFd hFb hψd hψb s a hs'
        (mem_ball_zero_iff.mp haball)).2
      have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB δ k F ψt p.1 p.2) (s, a) := h.differentiableAt (by simp)
      have hi : DifferentiableAt ℂ (fun t : ℂ => (t, (a : ℂ))) s := differentiableAt_id.prodMk (differentiableAt_const _)
      exact (hd.comp s hi).differentiableWithinAt
    have hreal : ∀ t : ℝ, |t| < ρ → B (t : ℂ) = ampB δ k F ψt (t : ℂ) (a : ℂ) := by
      intro t ht
      have h1 := hrel t (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith only [ht, hρr, hρrc, hρ])
      have h2 := hedge a δ k (psiUp δ a) F ψt ha_e hδ hδ_e hη_e hk hψa t (by linarith only [ht, hρre])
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
    have hqc : q = -(((a + psiUp δ a / c : ℝ)) : ℂ) := by rw [hqdef, hψa]; push_cast; ring
    unfold gammaFun
    rw [hE2, hE, hqc]
  rw [hΓ]
  exact hclose

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_band_gamma_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_band_gamma_of

end FormalResearch.ModularBootstrap.FiveTerm
