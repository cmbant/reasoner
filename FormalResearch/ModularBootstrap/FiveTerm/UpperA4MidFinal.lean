module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Core
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarCell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearCell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidShell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tred

/-!
# FIVE-U assembly A4: the Voronoi cell selection `cell_exists_ge`

`cell_exists_ge` selects the Voronoi cell `n_0 < n ≤ N_split` of `v = κ σ̂(x)` (`AiryCell n v`) between the two cell
boundaries. It is used by the datum Mid-cell assembly `UpperA4MidCoreOf.midCoreOf`. The Virasoro `mid_core` and
`a4_regionI'` were retired in FIVE-W U10-B5; the Virasoro `A4` headlines are `UpperFinalA4.a4N` and `UpperFinalA4.a4`.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFinal

open UpperDesign FormalResearch.Special UpperA4Cell1Shell UpperA4Core UpperA4MidFarGeo UpperA4MidNearCell UpperA4MidFarCell

/-- The Voronoi cells of `a_{n_0 + 1}, …, a_N` cover `[(|a_{n_0}| + |a_{n_0+1}|)/2, (|a_N| + |a_{N+1}|)/2]`. -/
theorem cell_exists_ge {n0 N : ℕ} (hN : n0 + 1 ≤ N) {v : ℝ} (h1 : (|airyZero n0| + |airyZero (n0 + 1)|) / 2 ≤ v)
    (h2 : v ≤ (|airyZero N| + |airyZero (N + 1)|) / 2) :
    ∃ n : ℕ, n0 < n ∧ n ≤ N ∧ AiryCell n v := by
  classical
  set Q : ℕ → Prop := fun k => n0 + 1 ≤ k ∧ (|airyZero (k - 1)| + |airyZero k|) / 2 ≤ v with hQ
  have hQ2 : Q (n0 + 1) := ⟨le_rfl, by simpa using h1⟩
  have hspec := Nat.findGreatest_spec (P := Q) hN hQ2
  have hle := Nat.findGreatest_le (P := Q) N
  set n := Nat.findGreatest Q N with hn
  refine ⟨n, by have := hspec.1; omega, hle, hspec.2, ?_⟩
  rcases hle.lt_or_eq with hlt | heq
  · by_contra hcon
    have hnQ : ¬ Q (n + 1) := Nat.findGreatest_is_greatest (P := Q) (Nat.lt_succ_self n) hlt
    exact hnQ ⟨by have := hspec.1; omega, by simpa using not_le.mp hcon |>.le⟩
  · rw [heq]; exact h2


end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFinal
