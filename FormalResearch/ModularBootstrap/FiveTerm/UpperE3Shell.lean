module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates

/-!
# Combinators for the `UniformEst` shell

`UniformEst.imp` (weakening the statement) and `UniformEst.and` (conjunction of two estimates; the two constants are merged by
`max`, so each statement must be monotone in `C`, for `c ≥ 1`, `C ≥ 1`).  Used to assemble the three clauses of `E3`.
-/

@[expose] public section

open Filter Topology Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- Weakening: an estimate implies any statement it implies pointwise for `c` large. -/
theorem UniformEst.imp {S T : ℝ → ℝ → UpperParams → ℝ → ℝ → Prop} (h : UniformEst S)
    (hST : ∃ c₁ : ℝ, ∀ rs C P c d, c₁ ≤ c → S rs C P c d → T rs C P c d) : UniformEst T := by
  obtain ⟨c₁, hST⟩ := hST
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h⟩ := h rs hrs hsr
  refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
  obtain ⟨C, hC, h⟩ := h P₀ hP₀
  refine ⟨C, hC, fun P hP hPR D hD => ?_⟩
  obtain ⟨c₀, h⟩ := h P hP hPR D hD
  exact ⟨max c₀ c₁, fun c hc d hd => hST _ _ _ _ _ ((le_max_right _ _).trans hc)
    (h c ((le_max_left _ _).trans hc) d hd)⟩

/-- Conjunction of two estimates whose statements are monotone in the constant. -/
theorem UniformEst.and {S T : ℝ → ℝ → UpperParams → ℝ → ℝ → Prop} (h₁ : UniformEst S) (h₂ : UniformEst T)
    (hS : ∀ rs C C' P c d, 1 ≤ c → 1 ≤ C → C ≤ C' → S rs C P c d → S rs C' P c d)
    (hT : ∀ rs C C' P c d, 1 ≤ c → 1 ≤ C → C ≤ C' → T rs C P c d → T rs C' P c d) :
    UniformEst fun rs C P c d => S rs C P c d ∧ T rs C P c d := by
  obtain ⟨r₁, hr₁, h₁⟩ := h₁
  obtain ⟨r₂, hr₂, h₂⟩ := h₂
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun rs hrs hsr => ?_⟩
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ rs hrs (hsr.trans (min_le_left _ _))
  obtain ⟨R₂, hR₂, h₂⟩ := h₂ rs hrs (hsr.trans (min_le_right _ _))
  let R : ParamRange :=
    ⟨min R₁.ν0max R₂.ν0max, fun ν => max (R₁.Kmin ν) (R₂.Kmin ν),
      max R₁.CIlin R₂.CIlin, max R₁.n0min R₂.n0min⟩
  refine ⟨R, lt_min hR₁ hR₂, fun P₀ hP₀ => ?_⟩
  have hP₁ : R₁.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), (le_max_left _ _).trans hP₀.2⟩
  have hP₂ : R₂.ok0 P₀ := ⟨hP₀.1.trans (min_le_right _ _), (le_max_right _ _).trans hP₀.2⟩
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ P₀ hP₁
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ P₀ hP₂
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun P hP hPR D hD => ?_⟩
  have hPR₁ : R₁.ok P :=
    ⟨hP ▸ hP₁, (add_le_add le_rfl (le_max_left _ _)).trans hPR.2.1, (le_max_left _ _).trans hPR.2.2⟩
  have hPR₂ : R₂.ok P :=
    ⟨hP ▸ hP₂, (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1, (le_max_right _ _).trans hPR.2.2⟩
  obtain ⟨c₁, h₁⟩ := h₁ P hP hPR₁ D hD
  obtain ⟨c₂, h₂⟩ := h₂ P hP hPR₂ D hD
  refine ⟨max (max c₁ c₂) 1, fun c hc d hd => ?_⟩
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc12 : max c₁ c₂ ≤ c := (le_max_left _ _).trans hc
  refine ⟨?_, ?_⟩
  · exact hS _ _ _ _ _ _ hc1 hC₁ (le_max_left _ _) (h₁ c ((le_max_left _ _).trans hc12) d hd)
  · exact hT _ _ _ _ _ _ hc1 hC₂ (le_max_right _ _) (h₂ c ((le_max_right _ _).trans hc12) d hd)

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
