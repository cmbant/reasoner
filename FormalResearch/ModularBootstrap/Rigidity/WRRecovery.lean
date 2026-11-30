module

public import FormalResearch.ModularBootstrap.Rigidity.WRTests

/-!
# Abstract weight recovery (PM-3A, deliverable 4)

`paper: positive_mixtures.tex`, proof of Theorem PM.12 (`pmix:rigidity`) (c), Step 4 (via `recalled_paper1.tex`
Lemma WR, `sr:WR`).

`abstract_recovery`: let `D : ShellHBData` be a Hermite-Biehler level with prescribed sites `S` and top site `t_m`
(`hbSupport D = S ∪ (-∞, t_m]`), and `ν` a locally finite measure with `ν (Ioi B) = 0` satisfying the ideal
inequality for every admissible two-zero datum, and carried by `hbSupport D`.  Then `ν = Σ_n ω_n δ_{z_n}`
(`hbQuadMeasure D`), the Hermite-Biehler quadrature measure.  No physical sequence enters: the hypothesis on `ν`
is exactly that of `cardinal_series_pairing`, together with the support condition.

Proof: the Lemma WR test functions (`G_N`, the simple tests, the paired tests) satisfy
`∫ T dν = ∫ T du` (`hb_G_exact`, `hb_simple_exact`, `hb_paired_exact`: each is `ℓ f g` with `f², g²` in the Airy class
and `ν` pairs such products exactly, `product_exactness[_weighted]`), hence the inequalities `∫ T dν ≤ ∫ T du` of
`lemma_WR`.
-/

@[expose] public section

open MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.FoldTip

/-- **Abstract weight recovery** (PM.12(c), Step 4): see the module docstring. -/
theorem abstract_recovery (D : ShellHBData) {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B : ℝ}
    (hB : ν (Ioi B) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B δ.win δ.q (∫ u, δ.win u))
    (hsupp : ν (hbSupport D)ᶜ = 0) : ν = hbQuadMeasure D := by
  refine lemma_WR D hsupp ?_ ?_ ?_
  · have h := hb_G_exact hB hI D
    exact ⟨h.1, h.2.le⟩
  · intro z hz
    refine ⟨1, one_pos, fun p _ _ _ => ?_⟩
    have h := hb_simple_exact hB hI D hz p
    exact ⟨h.1, h.2.le⟩
  · intro k hk b q _ _ _ _ _ _
    have h := hb_paired_exact hB hI D hk b q
    exact ⟨h.1, h.2.le⟩

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.abstract_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abstract_recovery

/-- The canonical Airy level: a measure of this kind carried by `{a_1} ∪ (-∞, a_1]` is the Airy quadrature measure. -/
theorem abstract_recovery_airy {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B : ℝ}
    (hB : ν (Ioi B) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B δ.win δ.q (∫ u, δ.win u))
    (hsupp : ν (hbSupport ShellHBData.airy)ᶜ = 0) : ν = airyMeasure := by
  rw [← hbQuadMeasure_airy_eq]
  exact abstract_recovery ShellHBData.airy hB hI hsupp

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.abstract_recovery_airy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abstract_recovery_airy

end FormalResearch.ModularBootstrap.Rigidity
