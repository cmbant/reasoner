module

public import FormalResearch.ModularBootstrap.Mixtures.Duality
public import FormalResearch.ModularBootstrap.Duality.Primal.StripAnalytic

/-!
# `dsl:strip-fixed` for common sources and rebased mixtures

Lemma E'-S (`dual_spectrum_limit.tex`, `dsl:strip-fixed`), (a) and (b), for every `CommonSource`
`C` (a source of the standing class `(H_{w,λ})` with a common floor; a positive finite mixture is
the rebased `CommonSource` `M.rebase.commonSource`, `n' = 12a'` the rebased charge) at every charge
`12 a₀ ≤ c̃`.  The strip bound, holomorphy and continuity are `dsl_strip_fixed_a_of_floorAt`; evenness
of `G` and the real-analytic extension of `g` to `(-c̃/12, ∞)` follow from the abstract
`exists_analytic_extension_of_strip` and the real-line identity `G(b) = g(c̃ b²/3)`; part (b) is
`pmix_duality_common`.  The fixed-weight case is `FixedWeight.dsl_strip_fixed`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.WeightAxioms

/-- **Lemma E'-S** (`dsl:strip-fixed`), (a) and (b), for a `CommonSource` at every charge
`12 a₀ ≤ c̃`.  (a): `‖g‖_∞ ≤ C₀ M[g]` with `C₀` independent of `c̃`; for each `c̃` a constant `C`
with `∫ |g| K ≤ C M[g]`, `G(b) = g(c̃ b²/3)` continuous on `|Im b| ≤ 1/2`, holomorphic on
`|Im b| < 1/2`, even, `sup |G| ≤ 2π C M[g]`, and `g|_{[0,∞)}` the restriction of a real-analytic
function on `(-c̃/12, ∞)`.  (b): `0 < T_weak ≤ T_V < ∞` and `0 < T_V ≤ T_F < ∞` for every compact
`F ⊂ (0, ∞)`. -/
theorem dsl_strip_fixed_common (C : CommonSource) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {cTilde : ℝ} {g : ℝ → ℝ}, 12 * C.a₀ ≤ cTilde →
      TestClass C.src (cTilde / 12) g → ∀ {t : ℝ}, 0 ≤ t →
        |g t| ≤ C₀ * C.src.cardyNorm (cTilde / 12) g) ∧
    ∀ {cTilde : ℝ}, 12 * C.a₀ ≤ cTilde →
      (∃ K : ℝ, 0 < K ∧ ∀ {g : ℝ → ℝ}, TestClass C.src (cTilde / 12) g →
        (∫ t in Ioi (0 : ℝ), |g t| * kernelK C.src.w (cTilde / 12) t ≤
          K * C.src.cardyNorm (cTilde / 12) g) ∧
        ContinuousOn (hankelContinuationW C.src.w cTilde g) {b : ℂ | |b.im| ≤ 1 / 2} ∧
        DifferentiableOn ℂ (hankelContinuationW C.src.w cTilde g) {b : ℂ | |b.im| < 1 / 2} ∧
        (∀ {b : ℂ}, |b.im| ≤ 1 / 2 →
          ‖hankelContinuationW C.src.w cTilde g b‖ ≤ 2 * π * K * C.src.cardyNorm (cTilde / 12) g) ∧
        (∀ b : ℂ, hankelContinuationW C.src.w cTilde g (-b) =
          hankelContinuationW C.src.w cTilde g b) ∧
        ∃ ĝ : ℝ → ℝ, AnalyticOnNhd ℝ ĝ (Ioi (-(cTilde / 12))) ∧ ∀ t : ℝ, 0 ≤ t → ĝ t = g t) ∧
      (0 < C.src.T_weak cTilde ∧ C.src.T_weak cTilde ≤ C.src.T_V cTilde ∧
        (∃ T : ℝ, 0 < T ∧ ∃ g, C.src.IsFeasible (cTilde / 12) T g) ∧
        ∀ {F : Set ℝ}, IsCompact F → F ⊆ Ioi 0 →
          0 < C.src.T_V cTilde ∧ C.src.T_V cTilde ≤ constrainedThresholdS C.src cTilde F ∧
          (constrainedGapsS C.src cTilde F).Nonempty) := by
  refine ⟨(dsl_strip_fixed_a_of_floorAt C.F).1.imp fun C₀ h => ⟨h.1, fun {cTilde g} hc hg {t} ht =>
    h.2 (C.at_ (by linarith)) hg ht⟩, fun {cTilde} hc => ?_⟩
  obtain ⟨B⟩ := pmix_duality_common C hc
  have hc_pos : 0 < cTilde := by linarith [B.at_.pos]
  obtain ⟨K, hK, hKg⟩ := B.strip_bound
  refine ⟨⟨K, hK, fun {g} hg => ?_⟩, B.T_weak_pos, B.T_weak_le_T_V, B.feasible_nonempty,
    fun {F} hFc hF => ⟨B.T_V_pos, (B.duality_E_b hFc hF).1⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := hKg hg
  have he : ∀ b : ℂ, hankelContinuationW C.src.w cTilde g (-b) =
      hankelContinuationW C.src.w cTilde g b := hankelContinuationW_neg _ _ _
  refine ⟨h1, h2, h3, h4, he, ?_⟩
  refine exists_analytic_extension_of_strip hc_pos h3 (fun b _ => he b) (fun t ht => ?_)
  rw [hankelContinuationW_ofReal C.src.hw hc_pos hg.cont hg.int_lift hg.fourier_odd,
    stripCoord_sq hc_pos ht]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.dsl_strip_fixed_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.dsl_strip_fixed_common

end FormalResearch.ModularBootstrap.Mixtures
