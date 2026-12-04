module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Split

/-!
# FIVE-U package E0 (ii): the holomorphic extension of `Ψ_δ` across `τ = 0`

`Ψ_c = psiHol δ` is holomorphic on `ball 0 τ_0`, has real trace `psiDelta δ` on both signs of `τ` and at `0`, is bounded uniformly in
`δ`, and `‖Ψ_c'(0) - γ_0‖ ≤ C δ`.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-! ### Parametrised `E0 (ii)` over `D : OuterTipDatum` -/

/-- Radius data for `D : OuterTipDatum` combining `RadOf D` and the negative-side `neg_data`. -/
lemma good_radiusOf (D : OuterTipDatum) : ∃ ρ0 MY ρ1 : ℝ, RadOf D ρ0 MY ∧ 0 < ρ1 ∧ ρ0 ≤ ρ1 ∧
    ∀ τ : ℝ, -ρ1 < τ → τ < 0 →
      ∃ x : ℝ, 0 < x ∧ x < xiStar ∧ langerTau x = τ ∧
        (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) = τ * Yr τ := by
  obtain ⟨ρ1, hρ1, hneg⟩ := neg_data
  obtain ⟨ρ0, MY, hρ0, hmax, hY, hMY, hbd, hw, hw16⟩ := radius_existsOf D ρ1 hρ1
  exact ⟨ρ0, MY, ρ1, ⟨hρ0, hY, hbd, hMY, hw, hw16⟩, hρ1, hmax, hneg⟩

/-- **The real trace of `psiHolOf D` is `psiDeltaOf D` on `|τ| < ρ₀`.** -/
lemma psiHolOf_trace (D : OuterTipDatum) {δ ρ0 MY ρ1 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : RadOf D ρ0 MY) (hρ : ρ0 ≤ ρ1)
    (hneg : ∀ τ : ℝ, -ρ1 < τ → τ < 0 →
      ∃ x : ℝ, 0 < x ∧ x < xiStar ∧ langerTau x = τ ∧
        (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) = τ * Yr τ)
    {τ : ℝ} (hτ : |τ| < ρ0) : psiHolOf D δ (τ : ℂ) = ((psiDeltaOf D δ τ : ℝ) : ℂ) := by
  rw [psiHolOf_real D h hτ.le]
  congr 1
  symm
  rcases lt_trichotomy τ 0 with hlt | heq | hgt
  · have h1 : -ρ1 < τ := by
      have := (abs_lt.mp hτ).1; linarith
    exact psiDeltaOf_neg D hδ0.le hδ1.le h hneg h1 hlt hτ.le
  · subst heq; exact psiDeltaOf_zero D hδ0 hδ1
  · exact psiDeltaOf_pos D h hgt (by rw [abs_of_pos hgt] at hτ; exact hτ)

/-- `‖(psiHolOf D δ)'(0) - D.gamma0‖ ≤ C δ`. -/
lemma psiHolOf_deriv_close (D : OuterTipDatum) {δ ρ0 MY : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : RadOf D ρ0 MY) :
    ‖deriv (psiHolOf D δ) 0 - (D.gamma0 : ℂ)‖ ≤ MY ^ (1 / 2 : ℝ) / tipC / (ρ0 / 2) * δ := by
  have hψ : HasDerivAt (fun τ : ℂ => -D.psi0 (-τ)) (D.gamma0 : ℂ) 0 := by
    have h1 : HasDerivAt D.psi0 (D.gamma0 : ℂ) (-(0 : ℂ)) := by simpa using D.psi0_hasDerivAt
    have h2 := h1.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    have h3 : HasDerivAt (fun τ : ℂ => -D.psi0 (-τ)) (-((D.gamma0 : ℂ) * -1)) 0 := h2.neg
    exact h3.congr_deriv (by ring)
  have hE : HasDerivAt (Edel δ) (deriv (Edel δ) 0) 0 :=
    ((Edel_differentiableOnOf hδ0 hδ1 h).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self h.pos))).hasDerivAt
  have hsum := hψ.add hE
  have hev : (fun τ : ℂ => -D.psi0 (-τ) + Edel δ τ) =ᶠ[𝓝 (0 : ℂ)] psiHolOf D δ :=
    Filter.Eventually.of_forall fun τ => (psiHolOf_split D δ τ).symm
  have hfin := hsum.congr_of_eventuallyEq hev.symm
  rw [hfin.deriv, add_sub_cancel_left]
  calc _ ≤ MY ^ (1 / 2 : ℝ) / tipC * δ / (ρ0 / 2) := Edel_deriv_boundOf hδ0 hδ1 h
    _ = _ := by ring

/-- **`E0 (ii)` for any `D : OuterTipDatum`** (`cts:cutoffs`, `ctu:jets`, `ctu:tip-window`). -/
theorem e0_extensionOf (D : OuterTipDatum) :
    ∃ τ0 C : ℝ, 0 < τ0 ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∃ Ψc : ℂ → ℂ, DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) ∧
        (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDeltaOf D δ τ : ℂ)) ∧ (∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ C) ∧
        ‖deriv Ψc 0 - (D.gamma0 : ℂ)‖ ≤ C * δ := by
  obtain ⟨ρ0, MY, ρ1, h, _, hρ, hneg⟩ := good_radiusOf D
  have hMY := h.hMY
  have hC := tipC_pos
  set B : ℝ := MY ^ (1 / 2 : ℝ) * (D.Mout + 1) / tipC with hB
  set D' : ℝ := MY ^ (1 / 2 : ℝ) / tipC / (ρ0 / 2) with hD
  have hD0 : 0 ≤ D' := div_nonneg (div_nonneg (Real.rpow_nonneg hMY.le _) hC.le) (half_pos h.pos).le
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg (Real.rpow_nonneg hMY.le _) (by linarith [D.toutPack.hMout_nn])) hC.le
  refine ⟨ρ0, max B D' + 1, h.pos, by positivity, fun δ hδ0 hδ4 => ?_⟩
  have hδ1 : δ < 1 := by linarith
  refine ⟨psiHolOf D δ, psiHolOf_differentiableOn D hδ0.le hδ1.le h,
    fun τ hτ => psiHolOf_trace D hδ0 hδ1 h hρ hneg hτ, fun z hz => ?_, ?_⟩
  · exact (psiHolOf_bound D hδ0.le hδ1.le h (mem_ball_zero_iff.mp hz).le).trans
      ((le_max_left B D').trans (by linarith))
  · calc ‖deriv (psiHolOf D δ) 0 - (D.gamma0 : ℂ)‖ ≤ D' * δ := psiHolOf_deriv_close D hδ0.le hδ1.le h
      _ ≤ (max B D' + 1) * δ := mul_le_mul_of_nonneg_right ((le_max_right B D').trans (by linarith)) hδ0.le

/-- Near `0`, `psiDeltaOf virasoroOuterTipDatum` agrees with `psiDelta` on both sides and at `0`. -/
lemma psiDeltaOf_virasoro_eq_near :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ τ : ℝ, |τ| < ρ → psiDeltaOf virasoroOuterTipDatum δ τ = psiDelta δ τ := by
  obtain ⟨ρ0, MY, ρ1, h, _, hρ, hneg⟩ := good_radiusOf virasoroOuterTipDatum
  set rT : ℝ := min virasoroOuterTipDatum.rTout psiBase.rTout
  have hrT : 0 < rT := lt_min virasoroOuterTipDatum.toutPack.hrTout_pos psiBase.hrTout_pos
  set ρ : ℝ := min ρ0 (rT / (2 * MY))
  have hρ_pos : 0 < ρ := lt_min h.pos (div_pos hrT (mul_pos two_pos h.hMY))
  refine ⟨ρ, hρ_pos, fun δ τ hτ => ?_⟩
  rcases lt_trichotomy τ 0 with hlt | rfl | hgt
  · have hτ0 : |τ| ≤ ρ0 := hτ.le.trans (min_le_left _ _)
    have hτ1 : -ρ1 < τ := by
      have := (abs_lt.mp (hτ.trans_le (min_le_left _ _))).1; linarith
    obtain ⟨x, hx0, hxξ, hlt', hrat⟩ := hneg τ hτ1 hlt
    have hxN := xOfTauNeg_eq hx0 hxξ hlt'
    have hτr : |τ| < psiBase.rY := hτ0.trans_lt h.ltY
    have hYp := Yr_pos hτr
    set w : ℝ := τ * Yr τ with hw
    have hwneg : w < 0 := mul_neg_of_neg_of_pos hlt hYp
    have hc : 0 < Real.cosh (π * x) + √2 := by have := Real.cosh_pos (π * x); positivity
    have hq : (√2 - Real.cosh (π * x)) / (√2 + Real.cosh (π * x)) = -w := by
      rw [← hrat]
      have : √2 + Real.cosh (π * x) = Real.cosh (π * x) + √2 := by ring
      rw [this]
      have : Real.cosh (π * x) + √2 ≠ 0 := hc.ne'
      field_simp; ring
    have hzeta : (zetaD (xOfTauNeg τ : ℂ)).re = √(-w) := by
      rw [hxN, zetaD_re (by rw [hq]; linarith), hq]
    set u : ℝ := √(-w) with hu
    have hwu : -u ^ 2 = w := by rw [hu, Real.sq_sqrt (by linarith)]; ring
    have hw_lt : |w| < rT := by
      have h1 : |w| = |τ| * Yr τ := by rw [hw, abs_mul, abs_of_pos hYp]
      have h2 : Yr τ ≤ MY := Yr_leOf h hτ0
      have h3 : |τ| < rT / (2 * MY) := hτ.trans_le (min_le_right _ _)
      have h4 : |τ| * Yr τ < (rT / (2 * MY)) * MY := by
        calc |τ| * Yr τ ≤ |τ| * MY := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ < (rT / (2 * MY)) * MY := mul_lt_mul_of_pos_right h3 h.hMY
      have h5 : (rT / (2 * MY)) * MY = rT / 2 := by field_simp [h.hMY.ne']
      linarith
    have hmem : ((-u ^ 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) rT := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, hwu]
      exact hw_lt
    have hTout := virasoroOuterTipDatum_Tout_eq hmem
    unfold psiDeltaOf psiDelta
    simp only [not_lt.mpr hlt.le, hlt, ↓reduceIte, hzeta]
    unfold OuterTipDatum.oddLogF oddLogF
    rw [hTout]
  · unfold psiDeltaOf psiDelta
    simp only [lt_irrefl, ↓reduceIte]
    rfl
  · unfold psiDeltaOf psiDelta
    simp only [hgt, ↓reduceIte]
    rfl

/-- A radius with all the properties needed: the `Rad` data and the negative-side data of `neg_data` on the whole disc. -/
lemma good_radius : ∃ ρ0 MY ρ1 : ℝ, Rad ρ0 MY ∧ 0 < ρ1 ∧ ρ0 ≤ ρ1 ∧
    ∀ τ : ℝ, -ρ1 < τ → τ < 0 →
      ∃ x : ℝ, 0 < x ∧ x < xiStar ∧ langerTau x = τ ∧
        (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) = τ * Yr τ := by
  obtain ⟨ρ1, hρ1, hneg⟩ := neg_data
  obtain ⟨ρ0, MY, hρ0, hmax, hY, hMY, hbd, hw, hw16⟩ := radius_exists ρ1 hρ1
  exact ⟨ρ0, MY, ρ1, ⟨hρ0, hY, hbd, hMY, hw, hw16⟩, hρ1, hmax, hneg⟩

/-- **The real trace of `psiHol` is `psiDelta`.** -/
lemma psiHol_trace {δ ρ0 MY ρ1 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (h : Rad ρ0 MY) (hρ : ρ0 ≤ ρ1)
    (hneg : ∀ τ : ℝ, -ρ1 < τ → τ < 0 →
      ∃ x : ℝ, 0 < x ∧ x < xiStar ∧ langerTau x = τ ∧
        (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) = τ * Yr τ)
    {τ : ℝ} (hτ : |τ| < ρ0) : psiHol δ (τ : ℂ) = ((psiDelta δ τ : ℝ) : ℂ) := by
  rw [psiHol_real h hτ.le]
  congr 1
  symm
  rcases lt_trichotomy τ 0 with hlt | heq | hgt
  · have h1 : -ρ1 < τ := by
      have := (abs_lt.mp hτ).1; linarith
    exact psiDelta_neg hδ0.le hδ1.le h hneg h1 hlt hτ.le
  · subst heq; exact psiDelta_zero hδ0 hδ1
  · exact psiDelta_pos h hgt (by rw [abs_of_pos hgt] at hτ; exact hτ)

/-- `‖Ψ_hol'(0) - γ_0‖ ≤ D δ`. -/
lemma psiHol_deriv_close {δ ρ0 MY : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : Rad ρ0 MY) :
    ‖deriv (psiHol δ) 0 - (gamma0 : ℂ)‖ ≤ MY ^ (1 / 2 : ℝ) / tipC / (ρ0 / 2) * δ := by
  have hψ : HasDerivAt (fun τ : ℂ => -virasoroPsiEps 0 (-τ)) (gamma0 : ℂ) 0 := by
    have h1 : HasDerivAt (virasoroPsiEps 0) (gamma0 : ℂ) (-(0 : ℂ)) := by simpa using psi0_hasDerivAt
    have h2 := h1.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    have h3 : HasDerivAt (fun τ : ℂ => -virasoroPsiEps 0 (-τ)) (-((gamma0 : ℂ) * -1)) 0 := h2.neg
    exact h3.congr_deriv (by ring)
  have hE : HasDerivAt (Edel δ) (deriv (Edel δ) 0) 0 :=
    ((Edel_differentiableOn hδ0 hδ1 h).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self h.pos))).hasDerivAt
  have hsum := hψ.add hE
  have hev : (fun τ : ℂ => -virasoroPsiEps 0 (-τ) + Edel δ τ) =ᶠ[𝓝 (0 : ℂ)] psiHol δ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self h.pos)] with τ hτ
    exact (psiHol_split h (mem_ball_zero_iff.mp hτ).le).symm
  have hfin := hsum.congr_of_eventuallyEq hev.symm
  rw [hfin.deriv, add_sub_cancel_left]
  calc _ ≤ MY ^ (1 / 2 : ℝ) / tipC * δ / (ρ0 / 2) := Edel_deriv_bound hδ0 hδ1 h
    _ = _ := by ring

/-- **`E0 (ii)`.** -/
theorem e0_extension : ∃ τ0 C : ℝ, 0 < τ0 ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ∃ Ψc : ℂ → ℂ, DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) ∧
      (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDelta δ τ : ℂ)) ∧ (∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ C) ∧
      ‖deriv Ψc 0 - (gamma0 : ℂ)‖ ≤ C * δ := by
  obtain ⟨τ0, C, hτ0, hC, H⟩ := e0_extensionOf virasoroOuterTipDatum
  obtain ⟨ρ, hρ, heq⟩ := psiDeltaOf_virasoro_eq_near
  refine ⟨min τ0 ρ, C, lt_min hτ0 hρ, hC, fun δ hδ0 hδ4 => ?_⟩
  obtain ⟨Ψc, hdiff, htr, hbd, hder⟩ := H δ hδ0 hδ4
  refine ⟨Ψc, hdiff.mono (ball_subset_ball (min_le_left _ _)), fun τ hτ => ?_,
    fun z hz => hbd z (ball_subset_ball (min_le_left _ _) hz), ?_⟩
  · rw [htr τ (hτ.trans_le (min_le_left _ _)), heq δ τ (hτ.trans_le (min_le_right _ _))]
  · rwa [virasoroOuterTipDatum_gamma0] at hder

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
