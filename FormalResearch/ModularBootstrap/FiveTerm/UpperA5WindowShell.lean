module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl7

/-! Shell combinators for merging several `UniformEstBuf` estimates into one whose second
constant (the buffer-dependent one) is chosen from the sources' constants. -/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowShell

open UpperDesign UpperE8

/-- Monotone envelope of a statement: constants `C₀ ≤ C`, `C₀' ≤ C'`. -/
def Plus (S : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop) (rs C C' : ℝ) (P : UpperParams) (c d : ℝ) :
    Prop :=
  ∃ C₀ C₀' : ℝ, 0 ≤ C₀ ∧ C₀ ≤ C ∧ 0 ≤ C₀' ∧ C₀' ≤ C' ∧ S rs C₀ C₀' P c d

theorem UniformEstBuf.plus {S : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop} (h : UniformEstBuf S) :
    UniformEstBuf (Plus S) := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h⟩ := h rs hrs hsr
  refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
  obtain ⟨C, hC, h⟩ := h P₀ hP₀
  refine ⟨C, hC, fun P hP hPR => ?_⟩
  obtain ⟨C', hC', h⟩ := h P hP hPR
  refine ⟨C', hC', fun D hD => ?_⟩
  obtain ⟨c₀, h⟩ := h D hD
  exact ⟨c₀, fun c hc d hd => ⟨C, C', zero_le_one.trans hC, le_rfl, hC', le_rfl, h c hc d hd⟩⟩

theorem Plus.mono {S : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop} :
    ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
      Plus S rs C C' P c d → Plus S rs D D' P c d := by
  rintro rs C C' D D' P c d - - hCD - hCD' ⟨C₀, C₀', h0, h1, h2, h3, h⟩
  exact ⟨C₀, C₀', h0, h1.trans hCD, h2, h3.trans hCD', h⟩

/-- Conjunction of two enveloped estimates. -/
theorem UniformEstBuf.and_plus {S T : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop}
    (h₁ : UniformEstBuf (Plus S)) (h₂ : UniformEstBuf (Plus T)) :
    UniformEstBuf fun rs C C' P c d => Plus S rs C C' P c d ∧ Plus T rs C C' P c d :=
  UniformEstBuf.and h₁ h₂ Plus.mono Plus.mono

/-- Using a `UniformEstBuf` estimate as the hypothesis of another one, whose second constant may
depend on the first estimate's two constants. -/
theorem UniformEstBuf.bind' {S T : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop} (h : UniformEstBuf S)
    (hT : ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r₂ → ∃ R : ParamRange, 0 < R.ν0max ∧
      ∀ P₀ : CutoffParams, R.ok0 P₀ → ∀ C₁ : ℝ, 1 ≤ C₁ → ∃ C : ℝ, 1 ≤ C ∧
        ∀ P : UpperParams, P.toCutoffParams = P₀ → R.ok P → ∀ C₁' : ℝ, 0 ≤ C₁' →
          ∃ C' : ℝ, 0 ≤ C' ∧ ∀ D : ℝ, 0 < D → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → ∀ d : ℝ,
            |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c → S rs C₁ C₁' P c d → T rs C C' P c d) :
    UniformEstBuf T := by
  obtain ⟨r₁, hr₁, h₁⟩ := h
  obtain ⟨r₂, hr₂, h₂⟩ := hT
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
  obtain ⟨C, hC, h₂⟩ := h₂ P₀ hP₂ C₁ hC₁
  refine ⟨C, hC, fun P hP hPR => ?_⟩
  have hPR₁ : R₁.ok P :=
    ⟨hP ▸ hP₁, (add_le_add le_rfl (le_max_left _ _)).trans hPR.2.1, (le_max_left _ _).trans hPR.2.2⟩
  have hPR₂ : R₂.ok P :=
    ⟨hP ▸ hP₂, (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1, (le_max_right _ _).trans hPR.2.2⟩
  obtain ⟨C₁', hC₁', h₁⟩ := h₁ P hP hPR₁
  obtain ⟨C', hC', h₂⟩ := h₂ P hP hPR₂ C₁' hC₁'
  refine ⟨C', hC', fun D hD => ?_⟩
  obtain ⟨c₁, h₁⟩ := h₁ D hD
  obtain ⟨c₂, h₂⟩ := h₂ D hD
  exact ⟨max c₁ c₂, fun c hc d hd =>
    h₂ c ((le_max_right _ _).trans hc) d hd (h₁ c ((le_max_left _ _).trans hc) d hd)⟩

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowShell
