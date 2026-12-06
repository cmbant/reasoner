module

public import FormalResearch.SignUncertainty.CeFiniteThreshold

/-!
# `prop:ce-finite-attainment`: the terminal zeros of a minimising pair (Paper I)

Source: `CFT/sign_uncertainty/paper/ce_radius.tex`, `prop:ce-finite-attainment`, last two sentences: "Every minimizing pair has
`h(T) = 0` at its terminal threshold `T`.  If the infimal threshold equals the negative Hankel threshold with the same
prescribed nonnegative signs at `S`, then every minimizing pair also satisfies `g(T) = 0`."

* `hankelTCESites c S`: the infimal threshold of the class `IsHankelCEFeasible c T h g` with `h ≤ 0` on `S`.
* `hankelTSites ε c S`: the infimal threshold of `IsHankelFeasible c ε T f` with `f ≥ 0` on `S`.
* `ce_minimizer_terminal_zero`: a feasible pair at `T = hankelTCESites c S` has `h(T) = 0`, and `g(T) = 0` if also
  `T = hankelTSites (-1) c S`.  The proof is the paper's continuity argument; positivity of `T` is `hankelTCE_finite_pos`.

Existence of a minimising pair is `ce_finite_attainment` (`CeFiniteAttainment`); the statement here is about any pair that attains the infimum,
for an arbitrary set `S` of sites.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace FormalResearch.SignUncertainty

/-- Infimal threshold of the Cohn-Elkies Hankel class with `h ≤ 0` on the sites `S`. -/
noncomputable def hankelTCESites (c : ℝ) (S : Set ℝ) : ℝ :=
  sInf {T : ℝ | ∃ h g : ℝ → ℝ, IsHankelCEFeasible c T h g ∧ ∀ s ∈ S, h s ≤ 0}

/-- Infimal threshold of the eigenvalue-`ε` Hankel class with `f ≥ 0` on the sites `S`. -/
noncomputable def hankelTSites (ε c : ℝ) (S : Set ℝ) : ℝ :=
  sInf {T : ℝ | ∃ f : ℝ → ℝ, IsHankelFeasible c ε T f ∧ ∀ s ∈ S, 0 ≤ f s}

/-- A function continuous on `[0, ∞)` and strictly negative at `T > 0` is strictly negative on `[T', T]` for some
`0 < T' < T`. -/
lemma exists_lt_of_neg_continuousOn {F : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hF : ContinuousOn F (Ici 0))
    (hneg : F T < 0) : ∃ T' : ℝ, 0 < T' ∧ T' < T ∧ ∀ Δ : ℝ, T' ≤ Δ → Δ ≤ T → F Δ < 0 := by
  have hev : ∀ᶠ x in 𝓝[Ici 0] T, F x < 0 := (hF T (mem_Ici.mpr hT.le)).eventually (gt_mem_nhds hneg)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨T - min (ε / 2) (T / 2), ?_, ?_, fun Δ h1 h2 => hball ⟨?_, ?_⟩⟩
  · have : min (ε / 2) (T / 2) ≤ T / 2 := min_le_right _ _
    linarith
  · have : 0 < min (ε / 2) (T / 2) := lt_min (by positivity) (by positivity)
    linarith
  · have : min (ε / 2) (T / 2) ≤ ε / 2 := min_le_left _ _
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have : min (ε / 2) (T / 2) ≤ T / 2 := min_le_right _ _
    exact mem_Ici.mpr (by linarith)

/-- **`prop:ce-finite-attainment`, terminal zeros** (real `c > 1/2`, a set `S ⊆ (0, ∞)` of sites): a feasible pair
`(h, g)` with `h ≤ 0` on `S` at the infimal threshold `T = hankelTCESites c S` has `h(T) = 0`; if moreover `T` equals the
infimal threshold `hankelTSites (-1) c S` of the negative Hankel problem with `f ≥ 0` on `S`, then `g(T) = 0` as well.
Proved (unconditional; the pair is any one that attains the infimum). -/
theorem ce_minimizer_terminal_zero {c T : ℝ} (hc : 1 / 2 < c) {S : Set ℝ} (hSpos : S ⊆ Ioi 0) {h g : ℝ → ℝ}
    (H : IsHankelCEFeasible c T h g) (hS : ∀ s ∈ S, h s ≤ 0) (hT : T = hankelTCESites c S) :
    h T = 0 ∧ (T = hankelTSites (-1) c S → g T = 0) := by
  obtain ⟨hpos, hlt, -, hleast⟩ := hankelT_thresholds hc
  have hnz := ce_nonzero_neg hc H
  have hfeas := ceFeasible_negProj_feasible hc H hnz
  have hTpos : 0 < T := lt_of_lt_of_le (by linarith) (hleast.2 ⟨_, hfeas⟩)
  have hbdd : BddBelow {T : ℝ | ∃ h g : ℝ → ℝ, IsHankelCEFeasible c T h g ∧ ∀ s ∈ S, h s ≤ 0} :=
    ⟨0, fun T' ⟨_, _, H', _⟩ => H'.T_nonneg⟩
  have hhT : h T = 0 := by
    refine le_antisymm (H.h_tail T le_rfl) (not_lt.mp fun hlt' => ?_)
    obtain ⟨T', hT'0, hT'T, hneg⟩ := exists_lt_of_neg_continuousOn hTpos H.h_cont hlt'
    have H' : IsHankelCEFeasible c T' h g :=
      { H with
        h_tail := fun Δ hΔ => by
          by_cases hΔT : Δ ≤ T
          · exact (hneg Δ hΔ hΔT).le
          · exact H.h_tail Δ (not_le.mp hΔT).le
        T_nonneg := hT'0.le }
    have : T ≤ T' := by
      rw [hT]; exact csInf_le hbdd ⟨h, g, H', hS⟩
    linarith
  refine ⟨hhT, fun hT2 => ?_⟩
  set f : ℝ → ℝ := fun s => (g s + -h s) / 2 with hf
  have hfS : ∀ s ∈ S, 0 ≤ f s := fun s hs => by
    have := H.g_nonneg s (hSpos hs).le
    have := hS s hs
    simp only [hf]; linarith
  have hbdd2 : BddBelow {T : ℝ | ∃ f : ℝ → ℝ, IsHankelFeasible c (-1) T f ∧ ∀ s ∈ S, 0 ≤ f s} :=
    ⟨hankelT (-1) c, fun T'' ⟨f', hf', _⟩ => hleast.2 ⟨f', hf'⟩⟩
  have hfT : f T = 0 := by
    refine le_antisymm (not_lt.mp fun hpos' => ?_) (hfeas.tail_nonneg T le_rfl)
    obtain ⟨T', hT'0, hT'T, hneg⟩ :=
      exists_lt_of_neg_continuousOn hTpos hfeas.cont.neg (by simpa using hpos')
    have hf' : IsHankelFeasible c (-1) T' f :=
      { hfeas with
        tail_nonneg := fun Δ hΔ => by
          by_cases hΔT : Δ ≤ T
          · have := hneg Δ hΔ hΔT
            simp only [Pi.neg_apply] at this
            linarith
          · exact hfeas.tail_nonneg Δ (not_le.mp hΔT).le }
    have : T ≤ T' := by
      rw [hT2]; exact csInf_le hbdd2 ⟨f, hf', hfS⟩
    linarith
  simp only [hf] at hfT
  linarith

/-- info: 'FormalResearch.SignUncertainty.ce_minimizer_terminal_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ce_minimizer_terminal_zero

end FormalResearch.SignUncertainty
