module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartPsi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tred
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tau
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Window

/-!
# FIVE-U assembly A4: the slope of `v = κ σ̂(x)` above the first site

`τ̂' ≥ 1/4` on `[ξ_* - r_1, ξ_* + 1]` (`tauHatOf_deriv_quarter`) and `σ̂ = τ̂/λ` give, for `χ'_1(d) ≤ x ≤ ξ_* + 1`,
`κ σ̂(x) - (|a_1| + d) ≥ κ (x - χ'_1)/(4λ)`, `1/λ = (k_tip c')^{2/3}`.  This is the passage from "`u_1 - û ≥ C c'^{-1/3} δ`" to
"`x ≥ χ'_1 + C c'^{-2} log c'`" of the TeX proof of C13 (3), cell 1.  The proof is over the tip datum `D : OuterTipDatum`
(`sigma_slopeOf`); the Virasoro `sigma_slope` is its instance at `virasoroOuterTipDatum`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Slope

open UpperDesign FormalResearch.Special
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip (OuterTipDatum virasoroOuterTipDatum)
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1 (tauHatOf sigmaHatOf chi1Of chi1Of_virasoro sigmaHatOf_virasoro)

/-- **Slope over `D`**: `κ σ̂^{(D)}(x) - (|a_1| + d) ≥ κ (x - χ'_1(d))/(4λ)` on `[χ'_1(d), ξ_* + 1]`. -/
theorem sigma_slopeOf (D : OuterTipDatum) (P0 : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ,
    |d| ≤ 1 / 100 → ∀ x : ℝ, chi1Of D P0 c d ≤ x → x ≤ xiStar + 1 →
      kappaComb * (x - chi1Of D P0 c d) / (4 * lam c) ≤
        kappaComb * sigmaHatOf D P0 c x - (|airyZero 1| + d) := by
  obtain ⟨r1, hr1, hr1ξ, c1a, hc1a, h⟩ := UpperE7.tauHatOf_deriv_quarter D P0
  obtain ⟨c1s, hc1s, hs⟩ := UpperE1.chi1Of_spec D P0
  refine ⟨max c1a c1s, le_trans hc1a (le_max_left _ _), fun c hc d hd x hx1 hx2 => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1a]
  obtain ⟨hξ1, hτ1⟩ := hs c hcs d hd
  have hl : 0 < lam c := UpperE7.lam_pos' hc0
  have hk := kappaComb_pos
  set x1 := chi1Of D P0 c d with hx1def
  have hD : ∀ y ∈ Icc x1 x, ∃ q : ℝ, HasDerivAt (tauHatOf D P0 c) q y ∧ 1 / 4 ≤ q := fun y hy =>
    h c hca y (by linarith [hy.1]) (by linarith [hy.2])
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc x1 x) (f := tauHatOf D P0 c)
    (fun y hy => (hD y hy).choose_spec.1.continuousAt.continuousWithinAt)
    (fun y hy => by
      rw [interior_Icc] at hy
      exact (hD y (Ioo_subset_Icc_self hy)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (C := 1 / 4) (fun y hy => by
      rw [interior_Icc] at hy
      obtain ⟨q, hq, hq4⟩ := hD y (Ioo_subset_Icc_self hy)
      rw [hq.deriv]; exact hq4) x1 ⟨le_rfl, hx1⟩ x ⟨hx1, le_rfl⟩ hx1
  have e1 : kappaComb * sigmaHatOf D P0 c x - (|airyZero 1| + d) =
      kappaComb * (tauHatOf D P0 c x - tauHatOf D P0 c x1) / lam c := by
    unfold sigmaHatOf
    rw [hτ1]
    field_simp
  rw [e1]
  have : kappaComb * (1 / 4 * (x - x1)) / lam c ≤ kappaComb * (tauHatOf D P0 c x - tauHatOf D P0 c x1) / lam c := by
    apply div_le_div_of_nonneg_right _ hl.le
    exact mul_le_mul_of_nonneg_left hmvt hk.le
  calc kappaComb * (x - x1) / (4 * lam c) = kappaComb * (1 / 4 * (x - x1)) / lam c := by
        field_simp
    _ ≤ _ := this

/-- **Slope** (Virasoro instance of `sigma_slopeOf` at `virasoroOuterTipDatum`, through `chi1Of_virasoro`, `sigmaHatOf_virasoro`). -/
theorem sigma_slope (P0 : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
    ∀ x : ℝ, chi1 P0 c d ≤ x → x ≤ xiStar + 1 →
      kappaComb * (x - chi1 P0 c d) / (4 * lam c) ≤ kappaComb * sigmaHat P0 c x - (|airyZero 1| + d) := by
  obtain ⟨c1, hc1, h⟩ := sigma_slopeOf virasoroOuterTipDatum P0
  obtain ⟨c1s, hc1s, hs⟩ := UpperE1.chi1_spec P0
  refine ⟨max c1 c1s, le_trans hc1 (le_max_left _ _), fun c hc d hd x hx1 hx2 => ?_⟩
  have hξ := (hs c ((le_max_right _ _).trans hc) d hd).1
  have hxξ : xiStar ≤ x := by linarith
  have := h c ((le_max_left _ _).trans hc) d hd x (by rwa [chi1Of_virasoro]) hx2
  rwa [chi1Of_virasoro, sigmaHatOf_virasoro P0 c hxξ] at this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Slope.sigma_slopeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigma_slopeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Slope.sigma_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigma_slope

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Slope
