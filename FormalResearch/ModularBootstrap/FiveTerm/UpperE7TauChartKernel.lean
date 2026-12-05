module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartFirst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceFKL
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7GPairExt

/-!
# FIVE-U package E7, part 95: `TauChartSiteOf + TauChartFirstOf` as a smooth-kernel functional `pieceLOf`

With the chart kernel `g_x(y) = log (dslope τ y x) - log (dslope τ̂ y x) = log|(τ(x) - τ(y)) / (τ̂(x) - τ̂(y))|`,

* every site term is `GPair_k - 2 log λ = 2 g_x(χ̃_k)` and `tauChartFirstOf = g_x(χ'_1)` (`tauChartFirst_eq_log_dslopeOf`),
* hence, with the functional `pieceLOf` of `PieceFK` (`-∫_{ξ_*}^{Y_c} 2 M_c' g + 2 Σ_{k=2}^{2N} g(χ̃_k) + g(χ'_1) + (3/2) g(ξ_*) + (|a_1| λ/κ) g'(ξ_*)`),
  `Site + First = pieceLOf g_x + (∫_{ξ_*}^{Y_c} 2 M_c' g_x - (3/2) g_x(ξ_*) - (|a_1| λ/κ) g_x'(ξ_*))` exactly (`site_first_eq_pieceLOf`),
* and therefore `pieceTauCoreOf - airyCoreEOf = pieceLOf g_x + tauChartContOf` (`core_sub_airy_eq_pieceL_add_contOf`), where `tauChartContOf` is `tauChartPotOf` plus the
  continuum part of that bracket.

`pieceL_boundOf` (proved, any `C²` kernel with bounded `g', g''`) is the Euler-Maclaurin estimate for the first summand; `tauChartContOf` is the chart-defect
potential `∫ 2 dM_c log|τ̂(x) - λ M_c^{2/3}| - ∫ 2 dM_c log|τ̂(x) - τ̂(y)|` + lobe, i.e. `PV ∫ E(T)/(τ̂(x) - T) dT` for `E = M_c ∘ τ̂^{-1} - λ^{-3/2} T_+^{3/2}`.
Class: proved (algebra); `TauChartKernelOf`, `TauChartContOf` are the two remaining named inputs.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Ramped

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The chart kernel `g_x(y) = log (dslope τ y x) - log (dslope τ̂ y x)`. -/
noncomputable def chartKerOf (D : OuterTipDatum) (P : CutoffParams) (c x y : ℝ) : ℝ :=
  Real.log (dslope langerTau y x) - Real.log (dslope (tauHatOf D P c) y x)

/-- The continuum part of the chart-defect functional: `tauChartPotOf` plus `∫_{ξ_*}^{Y_c} 2 M_c' g_x - (3/2) g_x(ξ_*) - (|a_1| λ/κ) g_x'(ξ_*)`. -/
noncomputable def tauChartContOf (D : OuterTipDatum) (P : UpperParams) (c d x : ℝ) : ℝ :=
  tauChartPotOf D P c d x +
    ((∫ y in Ioc xiStar (pieceYcOf D P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * chartKerOf D P.toCutoffParams c x y) -
      3 / 2 * chartKerOf D P.toCutoffParams c x xiStar -
      |airyZero 1| * lam c / kappaComb * deriv (chartKerOf D P.toCutoffParams c x) xiStar)

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Exact algebra**: at a point `x > 0` off the sites `χ̃_2, …, χ̃_{2N}`, where all the chart slopes are positive,
`tauChartSiteOf + tauChartFirstOf = pieceLOf g_x + (∫ 2 M_c' g_x - (3/2) g_x(ξ_*) - (|a_1| λ/κ) g_x'(ξ_*))`. -/
theorem site_first_eq_pieceLOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) {x : ℝ} (hx : 0 < x)
    (hne : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ) : ℝ)))
    (hA : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      0 < dslope langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) x)
    (hB : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      0 < dslope (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) x)
    (hy1 : 0 < chi1Of D.toOuterTipDatum P.toCutoffParams c d) (hA1 : 0 < dslope langerTau (chi1Of D.toOuterTipDatum P.toCutoffParams c d) x)
    (hB1 : 0 < dslope (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chi1Of D.toOuterTipDatum P.toCutoffParams c d) x)
    (hdτ : DifferentiableAt ℝ (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chi1Of D.toOuterTipDatum P.toCutoffParams c d)) :
    tauChartSiteOf D P c d x + tauChartFirstOf D.toOuterTipDatum P c d x =
      pieceLOf D.toOuterTipDatum P c d (chartKerOf D.toOuterTipDatum P.toCutoffParams c x) +
        ((∫ y in Ioc xiStar (pieceYcOf D.toOuterTipDatum P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * chartKerOf D.toOuterTipDatum P.toCutoffParams c x y) -
          3 / 2 * chartKerOf D.toOuterTipDatum P.toCutoffParams c x xiStar -
          |airyZero 1| * lam c / kappaComb * deriv (chartKerOf D.toOuterTipDatum P.toCutoffParams c x) xiStar) := by
  have hsite : tauChartSiteOf D P c d x =
      ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
        2 * chartKerOf D.toOuterTipDatum P.toCutoffParams c x (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) := by
    unfold tauChartSiteOf
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [gpair_eq_extOf D P c (j + 2) (hne j hj)]
    unfold GPairExtOf chartKerOf
    have hAj := hA j hj
    have hBj := hB j hj
    rw [Real.log_div (pow_pos hBj 2).ne' (pow_pos hAj 2).ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hfirst : tauChartFirstOf D.toOuterTipDatum P c d x = chartKerOf D.toOuterTipDatum P.toCutoffParams c x (chi1Of D.toOuterTipDatum P.toCutoffParams c d) := by
    rw [tauChartFirst_eq_log_dslopeOf D.toOuterTipDatum P hc d hx hy1 hA1 hB1 hdτ]
    rfl
  rw [hsite, hfirst]
  unfold pieceLOf
  rw [← Finset.mul_sum]
  generalize (∫ y in Ioc xiStar (pieceYcOf D.toOuterTipDatum P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y *
    chartKerOf D.toOuterTipDatum P.toCutoffParams c x y) = I
  ring

/-- **The exact decomposition**: `pieceTauCoreOf - airyCoreEOf = pieceLOf g_x + tauChartContOf` (under the hypotheses of `site_first_eq_pieceLOf`). -/
theorem core_sub_airy_eq_pieceL_add_contOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (hN : 1 ≤ Nsplit P.toCutoffParams c) (d : ℝ)
    {x : ℝ} (hx : 0 < x)
    (hne : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ) : ℝ)))
    (hA : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      0 < dslope langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) x)
    (hB : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      0 < dslope (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) x)
    (hy1 : 0 < chi1Of D.toOuterTipDatum P.toCutoffParams c d) (hA1 : 0 < dslope langerTau (chi1Of D.toOuterTipDatum P.toCutoffParams c d) x)
    (hB1 : 0 < dslope (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chi1Of D.toOuterTipDatum P.toCutoffParams c d) x)
    (hdτ : DifferentiableAt ℝ (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chi1Of D.toOuterTipDatum P.toCutoffParams c d)) :
    pieceTauCoreOf D P c d x - airyCoreEOf D.toOuterTipDatum P c d x =
      pieceLOf D.toOuterTipDatum P c d (chartKerOf D.toOuterTipDatum P.toCutoffParams c x) + tauChartContOf D.toOuterTipDatum P c d x := by
  rw [pieceTauCore_sub_airyOf D P hc hN d x]
  have := site_first_eq_pieceLOf D P hc d hx hne hA hB hy1 hA1 hB1 hdτ
  unfold tauChartContOf
  linarith

/-- Named input (a'): the smooth-kernel Euler-Maclaurin remainder `x ↦ pieceLOf g_x` is a `PieceRegOf`.  Content: `pieceL_boundOf` (value, for `C²` kernels with bounded
`g', g''`) and `pieceL_hasDerivAtOf` (the `x`-derivative is `pieceLOf (∂_x g_x)`) applied to the kernel `g_x`, which needs `τ̂` to be `C³` jointly. -/
def TauChartKernelOf (D : UpperDatum) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (fun c d x => pieceLOf D.toOuterTipDatum P c d (chartKerOf D.toOuterTipDatum P.toCutoffParams c x))

/-- Named input (b'): the chart-defect potential `x ↦ tauChartContOf` (the continuum comparison of the potentials of `dM_c` and of the Airy density `dν` in the chart `τ̂`,
plus the lobe) is a `PieceRegOf`.  TeX `ctu:tip-kernel (1)` Step 3: `PV ∫ E(T)/(τ̂(x) - T) dT`, `E = M_c ∘ τ̂^{-1} - λ^{-3/2} T_+^{3/2}`; the leading power
`E ∼ (3k/8) Ψ²/(c T^{1/2})` has vanishing Hilbert transform on `T > 0`, and the tip layer `|τ| ≲ 1/c` cancels `lobeTermOf + (4/3) u_+^{3/2}`. -/
def TauChartContOf (D : UpperDatum) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (tauChartContOf D.toOuterTipDatum P)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.site_first_eq_pieceLOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_first_eq_pieceLOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.core_sub_airy_eq_pieceL_add_contOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms core_sub_airy_eq_pieceL_add_contOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
