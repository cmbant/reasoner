module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Shell

/-!
# Shell combinator with a parameter-dependent threshold (`E5`, `A3`)

`UniformEst.imp'` weakens a `UniformEst` statement like `UniformEst.imp`, but the threshold `c₁` above which the
implication holds may depend on the parameters `P` (the shell fixes `P` before `c'`): this is what a statement needs when
it uses `δ = K_δ c'^{-1} log c' < 1/10`, whose threshold depends on `K_δ`.
-/

@[expose] public section

open Filter Topology Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- Weakening with a threshold depending on `P` (but not on `D`, `c'`, `d`, `C`, `r_*`). -/
theorem UniformEst.imp' {S T : ℝ → ℝ → UpperParams → ℝ → ℝ → Prop} (h : UniformEst S)
    (hST : ∀ P : UpperParams, ∃ c₁ : ℝ, ∀ rs C c d, c₁ ≤ c → S rs C P c d → T rs C P c d) : UniformEst T := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h⟩ := h rs hrs hsr
  refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
  obtain ⟨C, hC, h⟩ := h P₀ hP₀
  refine ⟨C, hC, fun P hP hPR D hD => ?_⟩
  obtain ⟨c₀, h⟩ := h P hP hPR D hD
  obtain ⟨c₁, hST⟩ := hST P
  exact ⟨max c₀ c₁, fun c hc d hd => hST _ _ _ _ ((le_max_right _ _).trans hc)
    (h c ((le_max_left _ _).trans hc) d hd)⟩

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
