module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceL2

/-!
# `ctu:tip-kernel` (2): the linear moment of the tip sum rule in the variable `y - ξ_*`

`(χ_1' - ξ_*) + 2 ∑_{k=2}^{K} (χ_k' - ξ_*) - 2 ∫_{ξ_*}^{y_K} (y - ξ_*) dM_c = -(|a_1|/κ) λ + O(1/c)` with the equal-count cut
`M_c(y_K) = K + 1/4` (`y_K = χ^sh_{K+1/2}`), at `K = 2 N_split`.  It is the functional `L` of `UpperE7PieceFKL` applied to the
`C²` function `g(y) = y - ξ_*` (`g(ξ_*) = 0`, `g'(ξ_*) = 1`, `g'' = 0`), whose bound `|L g| ≤ C/c` is `UpperE7.pieceL_boundOf`
(the second-order Euler-Maclaurin bound `pieceL2BoundOf` and the chart moment `L(τ̂) = O(1/c)`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelMoment

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.FiveTerm.UpperE7
  FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.Special

/-- **The linear moment `L(y - ξ_*) = O(1/c)`** in the form of `ctu:tip-kernel` (2), cut at `K = 2 N_split`. -/
theorem linear_moment_cut (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      |((chi1Of D P c d - xiStar) +
          2 * ∑ k ∈ Finset.Icc 2 (2 * Nsplit P c), (chiTildeOf D P c k - xiStar) -
          ∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c (2 * (Nsplit P c : ℝ) + 1 / 2)),
            2 * deriv (McOf D.toOuterStripDatum P c) y * (y - xiStar)) -
        (-(|airyZero 1| * lam c / kappaComb))| ≤ C / c := by
  let Pu : UpperParams :=
    { toCutoffParams := P, Cbuf := 1, CI := 1, n0 := 2, one_le_Cbuf := le_rfl, one_le_CI := le_rfl,
      two_le_n0 := le_rfl }
  obtain ⟨C, c1, hC, hc1, hbd⟩ := pieceL_boundOf D Pu hν (pieceL2BoundOf D Pu hν)
  obtain ⟨c1w, hc1w, hwin⟩ := chiSh_windowOf D P hν
  have hKd := P.Kδ_pos
  refine ⟨C, max c1 c1w, hC, le_trans hc1 (le_max_left _ _), fun c hc d hd hd3 => ?_⟩
  have hcc : c1 ≤ c := (le_max_left _ _).trans hc
  have hcw : c1w ≤ c := (le_max_right _ _).trans hc
  have hg2 : ContDiffOn ℝ 2 (fun y : ℝ => y - xiStar) kerWin := by fun_prop
  have hder : ∀ y : ℝ, deriv (fun y : ℝ => y - xiStar) y = 1 := fun y => by simp
  have hder2 : ∀ y : ℝ, deriv (deriv (fun y : ℝ => y - xiStar)) y = 0 := fun y => by
    have : deriv (fun y : ℝ => y - xiStar) = fun _ => 1 := funext hder
    rw [this]; simp
  have hbound := hbd c hcc d hd hd3 (fun y => y - xiStar) 1 zero_le_one hg2
    (fun y _ => by rw [hder, hder2]; simp)
  obtain ⟨hN1', -⟩ := hwin c hcw
  have hsum : ∑ j ∈ Finset.range (2 * Nsplit P c - 1), (chiTildeOf D P c ((j + 2 : ℕ) : ℝ) - xiStar) =
      ∑ k ∈ Finset.Icc 2 (2 * Nsplit P c), (chiTildeOf D P c k - xiStar) := by
    have : Finset.Icc 2 (2 * Nsplit P c) = Finset.Ico 2 (2 * Nsplit P c + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [this, Finset.sum_Ico_eq_sum_range]
    have h1 : 2 * Nsplit P c + 1 - 2 = 2 * Nsplit P c - 1 := by omega
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm 2 j]
  unfold pieceLOf at hbound
  simp only [hder, mul_one, sub_self, mul_zero, add_zero] at hbound
  have e : ((chi1Of D P c d - xiStar) +
        2 * ∑ k ∈ Finset.Icc 2 (2 * Nsplit P c), (chiTildeOf D P c k - xiStar) -
        ∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c (2 * (Nsplit P c : ℝ) + 1 / 2)),
          2 * deriv (McOf D.toOuterStripDatum P c) y * (y - xiStar)) -
      (-(|airyZero 1| * lam c / kappaComb)) =
      -(∫ y in Ioc xiStar (pieceYcOf D P c), 2 * deriv (McOf D.toOuterStripDatum P c) y * (y - xiStar)) +
        2 * ∑ j ∈ Finset.range (2 * Nsplit P c - 1), (chiTildeOf D P c ((j + 2 : ℕ) : ℝ) - xiStar) +
        (chi1Of D P c d - xiStar) + |airyZero 1| * lam c / kappaComb := by
    rw [hsum]
    unfold pieceYcOf
    ring
  rw [e]
  simpa [mul_one] using hbound

end FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelMoment
