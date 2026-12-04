module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7BodyEsm
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7C1Ext

/-!
# FIVE-U package E7, part 73: `Esm6` from the window-only statement `Esm2Win`

`Esm2Win ρ₂ P Ce` is E7.6 with no extension: on the window `[lo, x_split]`, a function `G` equal to `Esm2` off the junk set `Bad7` has a
one-sided derivative `D` that is continuous on the window, and `|G| + |D| ≤ C₂/c`.  `esm6_of_win` supplies the `C¹` extension (`exists_contDiff_one_of_hasDerivWithinAt_Icc`) and
`e7Body_of_win` is `e7Body_of_esm` with `Esm6` replaced by `Esm2Win`.  Class: proved (modulo `Esm2Win`, `hdisp`, `hWenv`).
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.Special

/-- **E7.6, window form** (radius `ρ₂` fixed before `P`): a function `G` (the continuous extension of `Esm2` over the junk set `Bad7`) with a
one-sided derivative `D` continuous on the window, equal to `Esm2` off `Bad7`, and `|G| + |D| ≤ C₂/c`. -/
def Esm2Win (ρ₂ : ℝ) (P : UpperParams) (Ce Cs : ℝ) : Prop :=
  ∃ C₂ c₂ : ℝ, 0 ≤ C₂ ∧ 1 ≤ c₂ ∧ ∀ c d : ℝ, c₂ ≤ c → HeightHyps P Ce c →
    (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
    (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
    |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
    ∀ lo : ℝ, xiStar - ρ₂ ≤ lo → lo ≤ xiStar → ∃ G D : ℝ → ℝ,
      (∀ x ∈ Icc lo (xsplit P.toCutoffParams c), HasDerivWithinAt G (D x) (Icc lo (xsplit P.toCutoffParams c)) x) ∧
      ContinuousOn D (Icc lo (xsplit P.toCutoffParams c)) ∧
      (∀ x ∈ Icc lo (xsplit P.toCutoffParams c), ¬ Bad7 P c x → G x = Esm2 P c d x) ∧
      ∀ x ∈ Icc lo (xsplit P.toCutoffParams c), |G x| + |D x| ≤ C₂ / c

theorem esm6_of_win {ρ₂ : ℝ} {P : UpperParams} {Ce Cs : ℝ} (h : Esm2Win ρ₂ P Ce Cs) : Esm6 ρ₂ P Ce Cs := by
  obtain ⟨C₂, c₂, hC, hc₂, h⟩ := h
  refine ⟨C₂, c₂, hC, hc₂, fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  obtain ⟨G, D, hD, hDc, hGe, hB⟩ := h c d hc hH hdisp heps hd hd3 lo hlo1 hlo2
  by_cases hle : lo ≤ xsplit P.toCutoffParams c
  · obtain ⟨g, hg, hgf, hgd⟩ := exists_contDiff_one_of_hasDerivWithinAt_Icc hle hD hDc
    refine ⟨g, hg, fun x h1 h2 hb => ?_, fun x h1 h2 => ?_⟩
    · rw [hgf x ⟨h1, h2⟩]; exact hGe x ⟨h1, h2⟩ hb
    · rw [hgf x ⟨h1, h2⟩, hgd x ⟨h1, h2⟩]
      exact hB x ⟨h1, h2⟩
  · exact ⟨fun _ => 0, contDiff_const, fun x h1 h2 _ => absurd (h1.trans h2) hle,
      fun x h1 h2 => absurd (h1.trans h2) hle⟩

/-- **`e7Body_of_esm` with the window form of E7.6.** -/
theorem e7Body_of_win : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ ρ₂ Ce Cs Cwe : ℝ, 0 < ρ₂ → 0 ≤ Cs → 0 ≤ Cwe → Esm2Win ρ₂ P Ce Cs →
    ∃ rs C c0 : ℝ, 0 < rs ∧ rs < xiStar ∧ 0 ≤ C ∧ 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → HeightHyps P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
      ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      (∀ u : ℂ, ‖Wtip P c d u‖ ≤ Cwe * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) → E7Body rs C P c d := by
  obtain ⟨νs, hνs, hν10, Km, h⟩ := e7Body_of_esm
  exact ⟨νs, hνs, hν10, Km, fun P hP hK hCI ρ₂ Ce Cs Cwe hρ hCs hCwe hW =>
    h P hP hK hCI ρ₂ Ce Cs Cwe hρ hCs hCwe (esm6_of_win hW)⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.esm6_of_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms esm6_of_win

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7Body_of_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7Body_of_win

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **E7.6, window form** (radius `ρ₂` fixed before `P`): a function `G` (the continuous extension of `Esm2` over the junk set `Bad7`) with a
one-sided derivative `D` continuous on the window, equal to `Esm2` off `Bad7`, and `|G| + |D| ≤ C₂/c`. -/
def Esm2WinOf (D : UpperDatum) (ρ₂ : ℝ) (P : UpperParams) (Ce Cs : ℝ) : Prop :=
  ∃ C₂ c₂ : ℝ, 0 ≤ C₂ ∧ 1 ≤ c₂ ∧ ∀ c d : ℝ, c₂ ≤ c → HeightHypsOf D P Ce c →
    (∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
    (∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ Cs * lam c) →
    |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
    ∀ lo : ℝ, xiStar - ρ₂ ≤ lo → lo ≤ xiStar → ∃ G Dd : ℝ → ℝ,
      (∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), HasDerivWithinAt G (Dd x) (Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) x) ∧
      ContinuousOn Dd (Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) ∧
      (∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), ¬ Bad7Of D.toOuterTipDatum P c x → G x = Esm2Of D P c d x) ∧
      ∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), |G x| + |Dd x| ≤ C₂ / c


theorem esm6_of_winOf (D : UpperDatum) {ρ₂ : ℝ} {P : UpperParams} {Ce Cs : ℝ} (h : Esm2WinOf D ρ₂ P Ce Cs) : Esm6Of D ρ₂ P Ce Cs := by
  obtain ⟨C₂, c₂, hC, hc₂, h⟩ := h
  refine ⟨C₂, c₂, hC, hc₂, fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  obtain ⟨G, Dd, hD, hDc, hGe, hB⟩ := h c d hc hH hdisp heps hd hd3 lo hlo1 hlo2
  by_cases hle : lo ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c
  · obtain ⟨g, hg, hgf, hgd⟩ := exists_contDiff_one_of_hasDerivWithinAt_Icc hle hD hDc
    refine ⟨g, hg, fun x h1 h2 hb => ?_, fun x h1 h2 => ?_⟩
    · rw [hgf x ⟨h1, h2⟩]; exact hGe x ⟨h1, h2⟩ hb
    · rw [hgf x ⟨h1, h2⟩, hgd x ⟨h1, h2⟩]
      exact hB x ⟨h1, h2⟩
  · exact ⟨fun _ => 0, contDiff_const, fun x h1 h2 _ => absurd (h1.trans h2) hle,
      fun x h1 h2 => absurd (h1.trans h2) hle⟩


/-- **`e7Body_of_esm` with the window form of E7.6.** -/
theorem e7Body_of_winOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ ρ₂ Ce Cs Cwe : ℝ, 0 < ρ₂ → 0 ≤ Cs → 0 ≤ Cwe → Esm2WinOf D ρ₂ P Ce Cs →
    ∃ rs C c0 : ℝ, 0 < rs ∧ rs < xiStar ∧ 0 ≤ C ∧ 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → HeightHypsOf D P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ Cs * lam c) →
      ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      (∀ u : ℂ, ‖UpperE8.WtipOf D P c d u‖ ≤ Cwe * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) → E7BodyOf D rs C P c d := by
  obtain ⟨νs, hνs, hν10, Km, h⟩ := e7Body_of_esmOf D
  exact ⟨νs, hνs, hν10, Km, fun P hP hK hCI ρ₂ Ce Cs Cwe hρ hCs hCwe hW =>
    h P hP hK hCI ρ₂ Ce Cs Cwe hρ hCs hCwe (esm6_of_winOf D hW)⟩


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.esm6_of_winOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms esm6_of_winOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7Body_of_winOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7Body_of_winOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
