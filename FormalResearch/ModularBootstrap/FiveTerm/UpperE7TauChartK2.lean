module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartKernel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartDslopeJoint
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartD4

/-!
# FIVE-U package E7, part 99 (K2): joint `C^3` regularity of the chart kernel on a window

For an open convex set `U ⊆ (0, ∞)` whose `τ`-image lies in a window `(-τ0, τ0)` where `Ψ_δ` is smooth
(`psiDelta_smooth`), and on which both divided slopes are positive, the chart kernel
`chartKer P c x y = log dslope τ y x - log dslope τ̂ y x` is `C^3` jointly on `U ×ˢ U`.

Route: `τ` is `C^4` on `U` (`contDiffOn_langerTau`); `τ̂ = τ + c⁻¹ Ψ_δ ∘ τ` is `C^4` on `U`
(composition with `psiDelta` on the window); `contDiffOn_dslope_joint` with `m = 3` makes both
`(x, y) ↦ dslope · y x` `C^3` on `U × U`; `ContDiffOn.log` applies to the positive slopes.

Hypotheses: the window `τ0` and smoothness of `Ψ_δ` are taken as the conclusion of `psiDelta_smooth`
(`exists_psiDelta_window` below packages it); `0 < δ < 1/4` is the range of `psiDelta_smooth`
(`delta P c` is in it for `c` large, to be discharged by the E7 agent); positivity of both slopes is a hypothesis.
Class: proved (no new inputs beyond the listed hypotheses).
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Ramped

/-- The window packaged from `psiDelta_smooth`: a `τ0 > 0` such that every `δ ∈ (0, 1/4)` gives
`Ψ_δ` smooth on `(-τ0, τ0)`. -/
theorem exists_psiDelta_window : ∃ τ0 : ℝ, 0 < τ0 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ContDiffOn ℝ ⊤ (psiDelta δ) (Ioo (-τ0) τ0) := by
  obtain ⟨τ0, C, hτ0, hC, hall⟩ := psiDelta_smooth
  exact ⟨τ0, hτ0, fun δ h0 h1 => (hall δ h0 h1).1⟩

/-- `τ̂ = langerTau + c⁻¹ Ψ_δ ∘ langerTau` is `C^4` on an open set `U ⊆ (0, ∞)` whose `τ`-image lies in
the window `(-τ0, τ0)`. -/
theorem tauHat_contDiffOn_four (P : CutoffParams) (c : ℝ) {U : Set ℝ} (hUpos : U ⊆ Ioi 0) (τ0 : ℝ)
    (hψ : ContDiffOn ℝ ⊤ (psiDelta (delta P c)) (Ioo (-τ0) τ0))
    (hτU : ∀ x ∈ U, langerTau x ∈ Ioo (-τ0) τ0) :
    ContDiffOn ℝ 4 (tauHat P c) U := by
  have hτ4 : ContDiffOn ℝ 4 langerTau U := (contDiffOn_langerTau 4).mono hUpos
  have hψ4 : ContDiffOn ℝ 4 (psiDelta (delta P c)) (Ioo (-τ0) τ0) := hψ.of_le le_top
  have hcomp : ContDiffOn ℝ 4 (fun x => psiDelta (delta P c) (langerTau x)) U :=
    hψ4.comp hτ4 (fun x hx => hτU x hx)
  exact hτ4.add (contDiffOn_const.mul hcomp)

/-- **K2: joint `C^3` regularity of the chart kernel on a window.** Hypotheses: `U` open convex in `(0, ∞)`,
`τ(U) ⊆ (-τ0, τ0)` with `Ψ_δ` smooth there (`hψ`), `0 < δ < 1/4` for `δ = delta P c`, and both divided
slopes positive on `U × U`. -/
theorem chartKer_contDiffOn_three (P : CutoffParams) (c : ℝ) {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hUpos : U ⊆ Ioi 0) (τ0 : ℝ)
    (hψ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ContDiffOn ℝ ⊤ (psiDelta δ) (Ioo (-τ0) τ0))
    (hτU : ∀ x ∈ U, langerTau x ∈ Ioo (-τ0) τ0)
    (hδ : 0 < delta P c ∧ delta P c < 1 / 4)
    (hpos : ∀ x ∈ U, ∀ y ∈ U, 0 < dslope langerTau y x ∧ 0 < dslope (tauHat P c) y x) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ => chartKer P c p.1 p.2) (U ×ˢ U) := by
  have hτ4 : ContDiffOn ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) langerTau U :=
    (contDiffOn_langerTau 4).mono hUpos |>.of_le (by norm_num)
  have hH4 : ContDiffOn ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) (tauHat P c) U :=
    (tauHat_contDiffOn_four P c hUpos τ0 (hψ _ hδ.1 hδ.2) hτU).of_le (by norm_num)
  have hDτ : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => dslope langerTau p.2 p.1) (U ×ˢ U) :=
    contDiffOn_dslope_joint hU hconv 3 hτ4
  have hDH : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => dslope (tauHat P c) p.2 p.1) (U ×ˢ U) :=
    contDiffOn_dslope_joint hU hconv 3 hH4
  have hne1 : ∀ p ∈ U ×ˢ U, dslope langerTau p.2 p.1 ≠ 0 := fun p hp =>
    (hpos p.1 hp.1 p.2 hp.2).1.ne'
  have hne2 : ∀ p ∈ U ×ˢ U, dslope (tauHat P c) p.2 p.1 ≠ 0 := fun p hp =>
    (hpos p.1 hp.1 p.2 hp.2).2.ne'
  exact (hDτ.log hne1).sub (hDH.log hne2)

/-- The `C^2` version of K2 (the regularity `pieceL_hasDerivAt` needs), by restriction. -/
theorem chartKer_contDiffOn_two (P : CutoffParams) (c : ℝ) {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hUpos : U ⊆ Ioi 0) (τ0 : ℝ)
    (hψ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ContDiffOn ℝ ⊤ (psiDelta δ) (Ioo (-τ0) τ0))
    (hτU : ∀ x ∈ U, langerTau x ∈ Ioo (-τ0) τ0)
    (hδ : 0 < delta P c ∧ delta P c < 1 / 4)
    (hpos : ∀ x ∈ U, ∀ y ∈ U, 0 < dslope langerTau y x ∧ 0 < dslope (tauHat P c) y x) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => chartKer P c p.1 p.2) (U ×ˢ U) :=
  (chartKer_contDiffOn_three P c hU hconv hUpos τ0 hψ hτU hδ hpos).of_le (by norm_num)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.exists_psiDelta_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_psiDelta_window

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartKer_contDiffOn_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartKer_contDiffOn_three

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartKer_contDiffOn_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartKer_contDiffOn_two

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The window packaged from `psiDelta_smooth`: a `τ0 > 0` such that every `δ ∈ (0, 1/4)` gives
`Ψ_δ` smooth on `(-τ0, τ0)`. -/
theorem exists_psiDelta_windowOf (D : OuterTipDatum) : ∃ τ0 : ℝ, 0 < τ0 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ContDiffOn ℝ ⊤ (UpperE0.psiDeltaOf D δ) (Ioo (-τ0) τ0) := by
  obtain ⟨τ0, C, hτ0, hC, hall⟩ := psiDeltaOf_smooth D
  exact ⟨τ0, hτ0, fun δ h0 h1 => (hall δ h0 h1).1⟩


/-- `τ̂ = langerTau + c⁻¹ Ψ_δ ∘ langerTau` is `C^4` on an open set `U ⊆ (0, ∞)` whose `τ`-image lies in
the window `(-τ0, τ0)`. -/
theorem tauHat_contDiffOn_fourOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {U : Set ℝ} (hUpos : U ⊆ Ioi 0) (τ0 : ℝ)
    (hψ : ContDiffOn ℝ ⊤ (UpperE0.psiDeltaOf D (delta P c)) (Ioo (-τ0) τ0))
    (hτU : ∀ x ∈ U, langerTau x ∈ Ioo (-τ0) τ0) :
    ContDiffOn ℝ 4 (tauHatOf D P c) U := by
  have hτ4 : ContDiffOn ℝ 4 langerTau U := (contDiffOn_langerTau 4).mono hUpos
  have hψ4 : ContDiffOn ℝ 4 (UpperE0.psiDeltaOf D (delta P c)) (Ioo (-τ0) τ0) := hψ.of_le le_top
  have hcomp : ContDiffOn ℝ 4 (fun x => UpperE0.psiDeltaOf D (delta P c) (langerTau x)) U :=
    hψ4.comp hτ4 (fun x hx => hτU x hx)
  exact hτ4.add (contDiffOn_const.mul hcomp)


/-- **K2: joint `C^3` regularity of the chart kernel on a window.** Hypotheses: `U` open convex in `(0, ∞)`,
`τ(U) ⊆ (-τ0, τ0)` with `Ψ_δ` smooth there (`hψ`), `0 < δ < 1/4` for `δ = delta P c`, and both divided
slopes positive on `U × U`. -/
theorem chartKer_contDiffOn_threeOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hUpos : U ⊆ Ioi 0) (τ0 : ℝ)
    (hψ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ContDiffOn ℝ ⊤ (UpperE0.psiDeltaOf D δ) (Ioo (-τ0) τ0))
    (hτU : ∀ x ∈ U, langerTau x ∈ Ioo (-τ0) τ0)
    (hδ : 0 < delta P c ∧ delta P c < 1 / 4)
    (hpos : ∀ x ∈ U, ∀ y ∈ U, 0 < dslope langerTau y x ∧ 0 < dslope (tauHatOf D P c) y x) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ => chartKerOf D P c p.1 p.2) (U ×ˢ U) := by
  have hτ4 : ContDiffOn ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) langerTau U :=
    (contDiffOn_langerTau 4).mono hUpos |>.of_le (by norm_num)
  have hH4 : ContDiffOn ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) (tauHatOf D P c) U :=
    (tauHat_contDiffOn_fourOf D P c hUpos τ0 (hψ _ hδ.1 hδ.2) hτU).of_le (by norm_num)
  have hDτ : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => dslope langerTau p.2 p.1) (U ×ˢ U) :=
    contDiffOn_dslope_joint hU hconv 3 hτ4
  have hDH : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => dslope (tauHatOf D P c) p.2 p.1) (U ×ˢ U) :=
    contDiffOn_dslope_joint hU hconv 3 hH4
  have hne1 : ∀ p ∈ U ×ˢ U, dslope langerTau p.2 p.1 ≠ 0 := fun p hp =>
    (hpos p.1 hp.1 p.2 hp.2).1.ne'
  have hne2 : ∀ p ∈ U ×ˢ U, dslope (tauHatOf D P c) p.2 p.1 ≠ 0 := fun p hp =>
    (hpos p.1 hp.1 p.2 hp.2).2.ne'
  exact (hDτ.log hne1).sub (hDH.log hne2)


/-- The `C^2` version of K2 (the regularity `pieceL_hasDerivAt` needs), by restriction. -/
theorem chartKer_contDiffOn_twoOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hUpos : U ⊆ Ioi 0) (τ0 : ℝ)
    (hψ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ContDiffOn ℝ ⊤ (UpperE0.psiDeltaOf D δ) (Ioo (-τ0) τ0))
    (hτU : ∀ x ∈ U, langerTau x ∈ Ioo (-τ0) τ0)
    (hδ : 0 < delta P c ∧ delta P c < 1 / 4)
    (hpos : ∀ x ∈ U, ∀ y ∈ U, 0 < dslope langerTau y x ∧ 0 < dslope (tauHatOf D P c) y x) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => chartKerOf D P c p.1 p.2) (U ×ˢ U) :=
  (chartKer_contDiffOn_threeOf D P c hU hconv hUpos τ0 hψ hτU hδ hpos).of_le (by norm_num)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.exists_psiDelta_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_psiDelta_windowOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_contDiffOn_fourOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_contDiffOn_fourOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartKer_contDiffOn_threeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartKer_contDiffOn_threeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartKer_contDiffOn_twoOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartKer_contDiffOn_twoOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
