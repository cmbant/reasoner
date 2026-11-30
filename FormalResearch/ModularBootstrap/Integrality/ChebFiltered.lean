module

public import FormalResearch.ModularBootstrap.Integrality.ChebMatching
public import FormalResearch.ModularBootstrap.Integrality.CorrFiltered

/-!
# `int:cheb`: exact `1d` midpoint-cosine integer-weight moment matching at the floor `640 N²`

`CFT/modular_bootstrap/paper/integrality.tex`, Lemma INT-M (`int:cheb`).  A finite measure `μ`
carried by `[-1, 1]`, of integer total mass `N_tot` and with density floor `μ ≥ W_0 dx`,
`W_0 ≥ 640 (M+1)²`, has an integer-weighted atomic measure (`IntegerMomentMatching`) with the same
polynomial moments through degree `M`.

The proof is the paper's: the assembly `ChebMatching.exists_integer_atomic_of_corr` (Fejér
quadrature on the midpoint grid of size `n = 2(M+1)`, Carathéodory for the remainder, cumulative
rounding) applied with the filtered correction `CorrFiltered.corr_filtered` (`R = 320` units per
site, from `⌊2W_0/n²⌋ ≥ 320`).  The constant is the paper's `C_filt = 640`.  **Proved.**
-/

@[expose] public section

open Real Finset MeasureTheory
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

/-- **`int:cheb`** (Lemma INT-M, filtered right inverse): the conclusion of the exact `1d`
midpoint-cosine moment matching under the floor `W_0 ≥ 640 N²`, `N = M + 1`.  Here `μ` is a finite
measure carried by `[-1,1]` of integer total mass `N_tot` with `μ ≥ W_0 dx`
(`IntegerMomentMatching μ M` is the existence of a finitely supported integer-weighted atomic measure
on `[-1,1]` with the same polynomial moments through degree `M`).  The grid has `n = 2(M+1)` sites
with `R = 320 ≤ ⌊2 W_0/n²⌋` units each, repaired by `corr_filtered`. -/
theorem cheb_filtered {M : ℕ} (hM : 1 ≤ M) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {Ntot : ℕ} (hN : μ Set.univ = Ntot) {W0 : ℝ}
    (hW0 : 640 * ((M : ℝ) + 1) ^ 2 ≤ W0)
    (hμ : ENNReal.ofReal W0 • volume.restrict (Set.Icc (-1 : ℝ) 1) ≤ μ) :
    IntegerMomentMatching μ M := by
  have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hW0pos : 0 ≤ W0 := le_trans (by positivity) hW0
  have hcorr : Corr (2 * (M + 1)) M ((320 : ℕ) : ℝ) := by
    refine corr_filtered hM ?_
    norm_num
  refine exists_integer_atomic_of_corr (n := 2 * (M + 1)) (R := 320) (by norm_num)
    (by omega) hcorr hsupp hN hW0pos ?_ hμ
  have hN2 : (0 : ℝ) < ((2 * (M + 1) : ℕ) : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hN2]
  push_cast
  nlinarith [hW0]

/-- info: 'FormalResearch.ModularBootstrap.Integrality.cheb_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cheb_filtered

end FormalResearch.ModularBootstrap.Integrality
