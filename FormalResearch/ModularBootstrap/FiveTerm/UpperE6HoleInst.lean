module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Weight
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Scale

/-!
# FIVE-U package E6, step S8 (D3): the common hypotheses of `hole_glue`

`scaleHyp_enlarge`, `weightHyp_enlarge`: the constant `C₀` may be enlarged.  `hole_hyps`: for cutoff parameters with
`ν₀ ≤ k_tip/10` there are `C₀`, `c₁` such that for every `UpperParams` over them and every `c ≥ c₁`, the taper
`s = χ̃` satisfies `ScaleHyp s s' s'' s''' C₀` and the comparison weight `w = (η♯ (χ^sh)')²` satisfies `WeightHyp w w₁ w₂ C₀`
(the two hypotheses of `hole_glue` with the same `C₀`).  Class: proved.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open UpperDesign UpperE1 FormalResearch.ModularBootstrap.Upper.Comb

lemma scaleHyp_enlarge {s s1 s2 s3 : ℝ → ℝ} {C0 C0' : ℝ} (h : ScaleHyp s s1 s2 s3 C0) (hC : C0 ≤ C0') :
    ScaleHyp s s1 s2 s3 C0' where
  c0 := h.c0.trans hC
  d0 := h.d0
  d1 := h.d1
  d2 := h.d2
  pos := h.pos
  b2 a ha := (h.b2 a ha).trans (by
    have := h.pos a ha; have : 0 < a := by linarith
    gcongr)
  b3 a ha := (h.b3 a ha).trans (by
    have := h.pos a ha; have : 0 < a := by linarith
    gcongr)

lemma weightHyp_enlarge {w w1 w2 : ℝ → ℝ} {C0 C0' : ℝ} (h : WeightHyp w w1 w2 C0) (hC : C0 ≤ C0') :
    WeightHyp w w1 w2 C0' where
  c0 := h.c0.trans hC
  d0 := h.d0
  d1 := h.d1
  pos := h.pos
  b1 a ha := (h.b1 a ha).trans (by
    have : 0 < a := by linarith
    gcongr; exact (h.pos a ha).le)
  b2 a ha := (h.b2 a ha).trans (by
    have : 0 < a := by linarith
    gcongr; exact (h.pos a ha).le)

theorem hole_hypsOf (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ C0 c1 : ℝ, 0 ≤ C0 ∧ 1 ≤ c1 ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∀ c : ℝ, c1 ≤ c →
      ScaleHyp (chiTildeOf D P0 c) (deriv (chiTildeOf D P0 c)) (deriv (deriv (chiTildeOf D P0 c)))
        (deriv (deriv (deriv (chiTildeOf D P0 c)))) C0 ∧
      ∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧ ∀ a : ℝ, 1 ≤ a → w a = (etaSharpOf D P c a * xj1Of D.toOuterStripDatum P0 c a) ^ 2 := by
  obtain ⟨Cs, c1s, hc1s, hs⟩ := chiTildeOf_scaleHyp D P0 hν
  obtain ⟨Cw, c1w, hc1w, hw⟩ := weightHyp_wSharpOf D P0 hν
  have hCs : 0 ≤ Cs := (hs c1s le_rfl).c0
  refine ⟨max Cs Cw, max c1s c1w, hCs.trans (le_max_left _ _), hc1s.trans (le_max_left _ _), fun P hP c hc => ?_⟩
  obtain ⟨w, w1, w2, hwh, hweq⟩ := hw P hP c ((le_max_right _ _).trans hc)
  exact ⟨scaleHyp_enlarge (hs c ((le_max_left _ _).trans hc)) (le_max_left _ _), w, w1, w2,
    weightHyp_enlarge hwh (le_max_right _ _), hweq⟩

theorem hole_hyps (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ C0 c1 : ℝ, 0 ≤ C0 ∧ 1 ≤ c1 ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∀ c : ℝ, c1 ≤ c →
      ScaleHyp (chiTilde P0 c) (deriv (chiTilde P0 c)) (deriv (deriv (chiTilde P0 c)))
        (deriv (deriv (deriv (chiTilde P0 c)))) C0 ∧
      ∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧ ∀ a : ℝ, 1 ≤ a → w a = (etaSharp P c a * xj1 P0 c a) ^ 2 := by
  obtain ⟨C0, c1, hC0, hc1, h⟩ := hole_hypsOf OuterStrip.virasoroOuterTipDatum P0 hν
  refine ⟨C0, c1, hC0, hc1, fun P hP c hc => ?_⟩
  have hc0 : 0 < c := by linarith
  have hfun := chiTildeOf_virasoro_fun P0 hc0
  obtain ⟨hS, w, w1, w2, hw, heq⟩ := h P hP c hc
  rw [hfun] at hS
  refine ⟨hS, w, w1, w2, hw, fun a ha => ?_⟩
  have h1 := heq a ha
  rw [etaSharpOf_virasoro P hc0] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.hole_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hole_hyps

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
