module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6S7
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6S7Mc

/-!
# FIVE-U package E6, step S8 (N4): the phase of the two-sided clause

`phase_mc`: for `a ≥ N_split` and `x = χ̃(a)`: `|cos(2π(a - ⌊a⌋)) - cos(2π M_c(x) + π/2)| ≤ K/c`
(`cos_frac_sub` and `mc_chiTilde`).  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open UpperDesign UpperE1 UpperE2

theorem phase_mcOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, (Nsplit P c : ℝ) ≤ a →
      |Real.cos (2 * π * (a - ⌊a⌋)) - Real.cos (2 * π * McOf D.toOuterStripDatum P c (chiTildeOf D P c a) + π / 2)| ≤ K / c := by
  obtain ⟨C, c1, hC, hc1, hmc⟩ := mc_chiTildeOf D P hν
  refine ⟨2 * π * C, c1, by positivity, hc1, fun c hc a ha => ?_⟩
  have h1 := cos_frac_sub a (McOf D.toOuterStripDatum P c (chiTildeOf D P c a))
  have h2 : |a - 1 / 4 - McOf D.toOuterStripDatum P c (chiTildeOf D P c a)| ≤ C * c⁻¹ := by
    rw [show a - 1 / 4 - McOf D.toOuterStripDatum P c (chiTildeOf D P c a) = -(McOf D.toOuterStripDatum P c (chiTildeOf D P c a) - (a - 1 / 4)) by ring,
      abs_neg]
    exact hmc c hc a ha
  refine h1.trans ?_
  calc 2 * π * |a - 1 / 4 - McOf D.toOuterStripDatum P c (chiTildeOf D P c a)| ≤ 2 * π * (C * c⁻¹) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * π * C / c := by field_simp

theorem phase_mc (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, (Nsplit P c : ℝ) ≤ a →
      |Real.cos (2 * π * (a - ⌊a⌋)) - Real.cos (2 * π * Mc P c (chiTilde P c a) + π / 2)| ≤ K / c := by
  obtain ⟨K, c1, hK, hc1, h⟩ := phase_mcOf OuterStrip.virasoroOuterTipDatum P hν
  refine ⟨K, c1, hK, hc1, fun c hc a ha => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  have h1 := h c hc a ha
  rw [hfun] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.phase_mc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phase_mc

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
