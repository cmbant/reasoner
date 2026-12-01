module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7NearSite

/-!
# FIVE-U package E7, part 68: `x`-cells versus Airy cells (E7.9, bookkeeping)

`xcell_exists`: every `x ≤ χ̃_N` lies in the `x`-cell `[χ̃_{n'-1/2}, χ̃_{n'+1/2}]` of some `2 ≤ n' ≤ N` (with the left condition
void for `n' = 2`).  `cell_relation`: if `κσ̂(x)` lies in the Airy cell of `a_n` (`n = 1`: below its right end) and `x` in the
`x`-cell of `n'`, then `n' ∈ {n-1, n, n+1}`; the inputs are the monotonicity implications `hlo`, `hhi`
(`κσ̂(x) ≥ |a_{n'-1}|` from `x ≥ χ̃_{n'-1/2}`, and `κσ̂(x) ≤ |a_{n'+1}|` from `x ≤ χ̃_{n'+1/2}`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special

lemma xcell_exists {N : ℕ} (hN : 2 ≤ N) (χ : ℝ → ℝ) (hχ : ∀ a b : ℝ, 1 ≤ a → a ≤ b → χ a ≤ χ b) {x : ℝ}
    (hx : x ≤ χ (N : ℝ)) :
    ∃ n' : ℕ, 2 ≤ n' ∧ n' ≤ N ∧ (2 < n' → χ ((n' : ℝ) - 1 / 2) ≤ x) ∧ x ≤ χ ((n' : ℝ) + 1 / 2) := by
  classical
  set Q : ℕ → Prop := fun k => 2 ≤ k ∧ (2 < k → χ ((k : ℝ) - 1 / 2) ≤ x) with hQ
  have hQ2 : Q 2 := ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
  have hspec := Nat.findGreatest_spec (P := Q) hN hQ2
  have hle := Nat.findGreatest_le (P := Q) N
  set n := Nat.findGreatest Q N with hn
  refine ⟨n, hspec.1, hle, hspec.2, ?_⟩
  rcases hle.lt_or_eq with hlt | heq
  · by_contra hcon
    push Not at hcon
    have hnQ : ¬ Q (n + 1) := Nat.findGreatest_is_greatest (P := Q) (Nat.lt_succ_self n) hlt
    apply hnQ
    refine ⟨by omega, fun _ => ?_⟩
    have : ((n + 1 : ℕ) : ℝ) - 1 / 2 = (n : ℝ) + 1 / 2 := by push_cast; ring
    rw [this]; exact hcon.le
  · have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    rw [heq]
    exact hx.trans (hχ _ _ h1 (by linarith))

theorem cell_relation {N n n' : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (hn' : 2 ≤ n') (hn'N : n' ≤ N) {v : ℝ}
    (hlo : 3 ≤ n' → |airyZero (n' - 1)| ≤ v) (hhi : n' + 1 ≤ N → v ≤ |airyZero (n' + 1)|)
    (hv : (2 ≤ n → (|airyZero (n - 1)| + |airyZero n|) / 2 ≤ v) ∧ v ≤ (|airyZero n| + |airyZero (n + 1)|) / 2) :
    n' = n ∨ n' + 1 = n ∨ n' = n + 1 := by
  have hA : ∀ i j : ℕ, 1 ≤ i → i < j → |airyZero i| < |airyZero j| := fun i j hi hij => by
    have := airyZero_lt_of_lt hi hij
    rw [abs_of_neg (airyZero_neg i), abs_of_neg (airyZero_neg j)]; linarith
  have hAle : ∀ i j : ℕ, 1 ≤ i → i ≤ j → |airyZero i| ≤ |airyZero j| := fun i j hi hij => by
    rcases hij.eq_or_lt with h | h
    · rw [h]
    · exact (hA i j hi h).le
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2, c3⟩ := hcon
  obtain ⟨hvl, hvh⟩ := hv
  have hn1' := hA n (n + 1) hn1 (by omega)
  rcases (show n + 2 ≤ n' ∨ n' + 2 ≤ n by omega) with h | h
  · have h1 := hlo (by omega)
    have h2 := hAle (n + 1) (n' - 1) (by omega) (by omega)
    linarith
  · have h1 := hhi (by omega)
    have h2 := hAle (n' + 1) (n - 1) (by omega) (by omega)
    have h3 := hvl (by omega)
    have h4 := hA (n - 1) n (by omega) (by omega)
    linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.cell_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_relation

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xcell_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xcell_exists

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
