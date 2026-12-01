module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA4
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidPoint
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tred

/-!
# FIVE-U assembly A4, step (δ): the cell assignment `v ↦ n(v)`

* `kappa_sigmaHat_xsplit`: `κ σ̂(x_split) = |a_{N_split}|` (the site relation `τ̂(χ̃_N) = λ s_Ai(N)` of `E1`, `s_Ai(N) = |a_N|/κ`).
* `cell_exists`: every `v ∈ [(|a_1| + |a_2|)/2, (|a_N| + |a_{N+1}|)/2]` lies in `AiryCell n` for some `2 ≤ n ≤ N`
  (the Voronoi cells of the zeros partition the half line; cell 1 is `[.., (|a_1| + |a_2|)/2]`, handled by `E8cellFirst`).
* `window_cell`: for `c` large, every `v ∈ [(|a_1| + |a_2|)/2, κ σ̂(x_split)]` lies in `AiryCell n` for some `2 ≤ n ≤ N_split`.

Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell

open UpperDesign FormalResearch.Special

/-- The Voronoi cells of `a_2, …, a_N` cover `[(|a_1| + |a_2|)/2, (|a_N| + |a_{N+1}|)/2]`. -/
theorem cell_exists {N : ℕ} (hN : 2 ≤ N) {v : ℝ} (h1 : (|airyZero 1| + |airyZero 2|) / 2 ≤ v)
    (h2 : v ≤ (|airyZero N| + |airyZero (N + 1)|) / 2) :
    ∃ n : ℕ, 2 ≤ n ∧ n ≤ N ∧ AiryCell n v := by
  classical
  set Q : ℕ → Prop := fun k => 2 ≤ k ∧ (|airyZero (k - 1)| + |airyZero k|) / 2 ≤ v with hQ
  have hQ2 : Q 2 := ⟨le_rfl, by simpa using h1⟩
  have hspec := Nat.findGreatest_spec (P := Q) hN hQ2
  have hle := Nat.findGreatest_le (P := Q) N
  set n := Nat.findGreatest Q N with hn
  refine ⟨n, hspec.1, hle, hspec.2, ?_⟩
  rcases hle.lt_or_eq with hlt | heq
  · by_contra hcon
    have hnQ : ¬ Q (n + 1) := Nat.findGreatest_is_greatest (P := Q) (Nat.lt_succ_self n) hlt
    exact hnQ ⟨by omega, by simpa using not_le.mp hcon |>.le⟩
  · rw [heq]; exact h2

/-- `κ σ̂(x_split) = |a_{N_split}|` (`E1`, `mid_point` at `k = N_split`). -/
theorem kappa_sigmaHat_xsplit (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → 2 ≤ Nsplit P0 c →
      kappaComb * sigmaHat P0 c (xsplit P0 c) = |airyZero (Nsplit P0 c)| := by
  obtain ⟨c1, hc1, h⟩ := UpperE1.mid_point P0 hν
  refine ⟨c1, hc1, fun c hc hN => ?_⟩
  have ht := (h c hc (Nsplit P0 c) hN le_rfl).2.1
  have hc0 : 0 < c := by linarith only [hc1, hc]
  have hl : 0 < lam c := UpperE7.lam_pos' hc0
  have hk : 0 < kappaComb := kappaComb_pos
  unfold sigmaHat xsplit
  rw [ht, airySite_nodes (by omega)]
  field_simp

/-- **(δ)**: every `v` between the end of cell 1 and `κ σ̂(x_split)` lies in the cell of some `a_n`, `2 ≤ n ≤ N_split`. -/
theorem window_cell (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → 2 ≤ Nsplit P0 c → ∀ v : ℝ,
      (|airyZero 1| + |airyZero 2|) / 2 ≤ v → v ≤ kappaComb * sigmaHat P0 c (xsplit P0 c) →
      ∃ n : ℕ, 2 ≤ n ∧ n ≤ Nsplit P0 c ∧ AiryCell n v := by
  obtain ⟨c1, hc1, h⟩ := kappa_sigmaHat_xsplit P0 hν
  refine ⟨c1, hc1, fun c hc hN v hv1 hv2 => ?_⟩
  rw [h c hc hN] at hv2
  refine cell_exists hN hv1 (hv2.trans ?_)
  have : |airyZero (Nsplit P0 c)| ≤ |airyZero (Nsplit P0 c + 1)| := by
    rw [abs_of_neg (airyZero_neg _), abs_of_neg (airyZero_neg _)]
    have := airyZero_lt_of_lt (n := Nsplit P0 c) (m := Nsplit P0 c + 1) (by omega) (by omega)
    linarith only [this]
  linarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell.cell_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_exists

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell.window_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_cell

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell
