module

public import FormalResearch.SignUncertainty.Headlines
public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkTwoLevel
public import FormalResearch.ModularBootstrap.TwoLevel.WindowOptimumLimit

/-!
# `thm:hankel-one-two` (`u1cl:main`, Corollary L.1), two-level Clark clause

Source: `CFT/sign_uncertainty/paper/u1c_o1_lower.tex`, Corollary L.1: "At two levels, fix `A_1 < |a_1|/β_1` and let `α` be
the Clark angle with `z_1(α) = -β_1 A_1`. For prescribed first level `c/π² + A_1 c^{1/3} + O(1)` the optimal terminal
threshold is `c/π² + |z_2(α)| c^{1/3}/β_1 + O(1)` for either sign." The paper's proof is "take `N = ψ_α` in
`thm:hb-thresholds`": here `thm_intro_hb` at `ShellHBData.clark hα`, whose top set is `{z_1(α), z_2(α)}` with terminal node
`z_2(α)` (`shellClark_S_eq`, `shellClark_tm_eq`), so that `hbModel = c/π² - z_2(α) c^{1/3}/β_1 = c/π² + |z_2(α)| c^{1/3}/β_1`
(`z_2(α) < a_1 < 0`) and the prescribed sites are the single level `c/π² - z_1(α) c^{1/3}/β_1 + r = c/π² + A_1 c^{1/3} + r`.

The file lives in `ModularBootstrap` because `shellClark_S_eq` does (the `SignUncertainty` package does not import it).
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap.TwoLevel

/-- **`thm:hankel-one-two`, two levels** (Corollary L.1 of `u1c_o1_lower.tex`; proved). Let `α` have `sin α ≠ 0` and
`z_1(α) = -β_1 A_1`. For every `R_off ≥ 0` there are `C, c₀` such that for every `c ≥ c₀`, both signs `ε = ±1`, and
offsets `|r| ≤ R_off`, the prescribed sites are the single first level `c/π² + A_1 c^{1/3} + r_{1,c}`, and the optimal
terminal threshold `T^{opt,ε}_{2,c}` satisfies `|T^{opt,ε}_{2,c} - (c/π² + |z_2(α)| c^{1/3}/β_1)| ≤ C`. The optimum is
attained (also with `f(0) = 0`), as in `thm_intro_hb`. -/
theorem hankel_one_two_clark {α A₁ : ℝ} (hα : Real.sin α ≠ 0) (hz : clarkNode α 1 = -hankelBeta1 * A₁) :
    ∀ R_off : ℝ, 0 ≤ R_off → ∃ C c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      ∀ r : ℝ → ℝ → ℝ, (∀ t c', |r t c'| ≤ R_off) →
        hankelSites (ShellHBData.clark hα) r c =
          {c / π ^ 2 + A₁ * c ^ (1 / 3 : ℝ) + r (clarkNode α 1) c} ∧
        |hankelTOpt (ShellHBData.clark hα) r ε c -
            (c / π ^ 2 + |clarkNode α 2| / hankelBeta1 * c ^ (1 / 3 : ℝ))| ≤ C ∧
        (∃ f : ℝ → ℝ, IsHankelPrescribed (ShellHBData.clark hα) r c ε
          (hankelTOpt (ShellHBData.clark hα) r ε c) f) ∧
        (∃ f : ℝ → ℝ, IsHankelPrescribed (ShellHBData.clark hα) r c ε
          (hankelTOpt (ShellHBData.clark hα) r ε c) f ∧ f 0 = 0) ∧
        hankelTOpt0 (ShellHBData.clark hα) r ε c = hankelTOpt (ShellHBData.clark hα) r ε c := by
  intro R_off hR
  obtain ⟨C, c₀, h⟩ := thm_intro_hb (ShellHBData.clark hα) R_off hR
  have hS := shellClark_S_eq hα
  have htm := shellClark_tm_eq hα
  have hlt : clarkNode α 2 < 0 := clarkNode_two_lt_zero α
  have hne : clarkNode α 2 ≠ clarkNode α 1 := (clarkNode_one_gt_two α).ne
  have hb : ∀ c : ℝ, hbModel (ShellHBData.clark hα) c =
      c / π ^ 2 + |clarkNode α 2| / hankelBeta1 * c ^ (1 / 3 : ℝ) := by
    intro c
    unfold hbModel
    rw [htm, abs_of_neg hlt]; ring
  refine ⟨C, c₀, fun c hc ε hε r hr => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h c hc ε hε r hr
  refine ⟨?_, ?_, h2, h3, h4⟩
  · unfold hankelSites hankelLevel
    rw [hS, htm, Finset.erase_insert_of_ne hne.symm, Finset.erase_singleton]
    simp only [Finset.image_insert, Finset.image_empty]
    have hβ : hankelBeta1 ≠ 0 := by unfold hankelBeta1; positivity
    have e : clarkNode α 1 / hankelBeta1 = -A₁ := by rw [hz]; field_simp
    rw [e]
    simp
  · rw [← hb c]; exact h1
