module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartFirst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceFKL
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7GPairExt

/-!
# FIVE-U package E7, part 95: `TauChartSite + TauChartFirst` as a smooth-kernel functional `pieceL`

With the chart kernel `g_x(y) = log (dslope τ y x) - log (dslope τ̂ y x) = log|(τ(x) - τ(y)) / (τ̂(x) - τ̂(y))|`,

* every site term is `GPair_k - 2 log λ = 2 g_x(χ̃_k)` and `tauChartFirst = g_x(χ'_1)` (`tauChartFirst_eq_log_dslope`),
* hence, with the functional `pieceL` of `PieceFK` (`-∫_{ξ_*}^{Y_c} 2 M_c' g + 2 Σ_{k=2}^{2N} g(χ̃_k) + g(χ'_1) + (3/2) g(ξ_*) + (|a_1| λ/κ) g'(ξ_*)`),
  `Site + First = pieceL g_x + (∫_{ξ_*}^{Y_c} 2 M_c' g_x - (3/2) g_x(ξ_*) - (|a_1| λ/κ) g_x'(ξ_*))` exactly (`site_first_eq_pieceL`),
* and therefore `pieceTauCore - airyCoreE = pieceL g_x + tauChartCont` (`core_sub_airy_eq_pieceL_add_cont`), where `tauChartCont` is `tauChartPot` plus the
  continuum part of that bracket.

`pieceL_bound` (proved, any `C²` kernel with bounded `g', g''`) is the Euler-Maclaurin estimate for the first summand; `tauChartCont` is the chart-defect
potential `∫ 2 dM_c log|τ̂(x) - λ M_c^{2/3}| - ∫ 2 dM_c log|τ̂(x) - τ̂(y)|` + lobe, i.e. `PV ∫ E(T)/(τ̂(x) - T) dT` for `E = M_c ∘ τ̂^{-1} - λ^{-3/2} T_+^{3/2}`.
Class: proved (algebra); `TauChartKernel`, `TauChartCont` are the two remaining named inputs.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Ramped

/-- The chart kernel `g_x(y) = log (dslope τ y x) - log (dslope τ̂ y x)`. -/
noncomputable def chartKer (P : CutoffParams) (c x y : ℝ) : ℝ :=
  Real.log (dslope langerTau y x) - Real.log (dslope (tauHat P c) y x)

/-- The continuum part of the chart-defect functional: `tauChartPot` plus `∫_{ξ_*}^{Y_c} 2 M_c' g_x - (3/2) g_x(ξ_*) - (|a_1| λ/κ) g_x'(ξ_*)`. -/
noncomputable def tauChartCont (P : UpperParams) (c d x : ℝ) : ℝ :=
  tauChartPot P c d x +
    ((∫ y in Ioc xiStar (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * chartKer P.toCutoffParams c x y) -
      3 / 2 * chartKer P.toCutoffParams c x xiStar -
      |airyZero 1| * lam c / kappaComb * deriv (chartKer P.toCutoffParams c x) xiStar)

/-- **Exact algebra**: at a point `x > 0` off the sites `χ̃_2, …, χ̃_{2N}`, where all the chart slopes are positive,
`tauChartSite + tauChartFirst = pieceL g_x + (∫ 2 M_c' g_x - (3/2) g_x(ξ_*) - (|a_1| λ/κ) g_x'(ξ_*))`. -/
theorem site_first_eq_pieceL (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) {x : ℝ} (hx : 0 < x)
    (hne : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      x ≠ chiTilde P.toCutoffParams c (((j + 2 : ℕ) : ℝ)))
    (hA : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      0 < dslope langerTau (chiTilde P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) x)
    (hB : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      0 < dslope (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) x)
    (hy1 : 0 < chi1 P.toCutoffParams c d) (hA1 : 0 < dslope langerTau (chi1 P.toCutoffParams c d) x)
    (hB1 : 0 < dslope (tauHat P.toCutoffParams c) (chi1 P.toCutoffParams c d) x)
    (hdτ : DifferentiableAt ℝ (tauHat P.toCutoffParams c) (chi1 P.toCutoffParams c d)) :
    tauChartSite P c d x + tauChartFirst P c d x =
      pieceL P c d (chartKer P.toCutoffParams c x) +
        ((∫ y in Ioc xiStar (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * chartKer P.toCutoffParams c x y) -
          3 / 2 * chartKer P.toCutoffParams c x xiStar -
          |airyZero 1| * lam c / kappaComb * deriv (chartKer P.toCutoffParams c x) xiStar) := by
  have hsite : tauChartSite P c d x =
      ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
        2 * chartKer P.toCutoffParams c x (chiTilde P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) := by
    unfold tauChartSite
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [gpair_eq_ext P c (j + 2) (hne j hj)]
    unfold GPairExt chartKer
    have hAj := hA j hj
    have hBj := hB j hj
    rw [Real.log_div (pow_pos hBj 2).ne' (pow_pos hAj 2).ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hfirst : tauChartFirst P c d x = chartKer P.toCutoffParams c x (chi1 P.toCutoffParams c d) := by
    rw [tauChartFirst_eq_log_dslope P hc d hx hy1 hA1 hB1 hdτ]
    rfl
  rw [hsite, hfirst]
  unfold pieceL
  rw [← Finset.mul_sum]
  generalize (∫ y in Ioc xiStar (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y *
    chartKer P.toCutoffParams c x y) = I
  ring

/-- **The exact decomposition**: `pieceTauCore - airyCoreE = pieceL g_x + tauChartCont` (under the hypotheses of `site_first_eq_pieceL`). -/
theorem core_sub_airy_eq_pieceL_add_cont (P : UpperParams) {c : ℝ} (hc : 0 < c) (hN : 1 ≤ Nsplit P.toCutoffParams c) (d : ℝ)
    {x : ℝ} (hx : 0 < x)
    (hne : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      x ≠ chiTilde P.toCutoffParams c (((j + 2 : ℕ) : ℝ)))
    (hA : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      0 < dslope langerTau (chiTilde P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) x)
    (hB : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      0 < dslope (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) x)
    (hy1 : 0 < chi1 P.toCutoffParams c d) (hA1 : 0 < dslope langerTau (chi1 P.toCutoffParams c d) x)
    (hB1 : 0 < dslope (tauHat P.toCutoffParams c) (chi1 P.toCutoffParams c d) x)
    (hdτ : DifferentiableAt ℝ (tauHat P.toCutoffParams c) (chi1 P.toCutoffParams c d)) :
    pieceTauCore P c d x - airyCoreE P c d x =
      pieceL P c d (chartKer P.toCutoffParams c x) + tauChartCont P c d x := by
  rw [pieceTauCore_sub_airy P hc hN d x]
  have := site_first_eq_pieceL P hc d hx hne hA hB hy1 hA1 hB1 hdτ
  unfold tauChartCont
  linarith

/-- Named input (a'): the smooth-kernel Euler-Maclaurin remainder `x ↦ pieceL g_x` is a `PieceReg`.  Content: `pieceL_bound` (value, for `C²` kernels with bounded
`g', g''`) and `pieceL_hasDerivAt` (the `x`-derivative is `pieceL (∂_x g_x)`) applied to the kernel `g_x`, which needs `τ̂` to be `C³` jointly. -/
def TauChartKernel : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (fun c d x => pieceL P c d (chartKer P.toCutoffParams c x))

/-- Named input (b'): the chart-defect potential `x ↦ tauChartCont` (the continuum comparison of the potentials of `dM_c` and of the Airy density `dν` in the chart `τ̂`,
plus the lobe) is a `PieceReg`.  TeX `ctu:tip-kernel (1)` Step 3: `PV ∫ E(T)/(τ̂(x) - T) dT`, `E = M_c ∘ τ̂^{-1} - λ^{-3/2} T_+^{3/2}`; the leading power
`E ∼ (3k/8) Ψ²/(c T^{1/2})` has vanishing Hilbert transform on `T > 0`, and the tip layer `|τ| ≲ 1/c` cancels `lobeTerm + (4/3) u_+^{3/2}`. -/
def TauChartCont : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (tauChartCont P)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.site_first_eq_pieceL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_first_eq_pieceL

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.core_sub_airy_eq_pieceL_add_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms core_sub_airy_eq_pieceL_add_cont

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The chart kernel `g_x(y) = log (dslope τ y x) - log (dslope τ̂ y x)`. -/
noncomputable def chartKerOf (D : OuterTipDatum) (P : CutoffParams) (c x y : ℝ) : ℝ :=
  Real.log (dslope langerTau y x) - Real.log (dslope (tauHatOf D P c) y x)


/-- The continuum part of the chart-defect functional: `tauChartPot` plus `∫_{ξ_*}^{Y_c} 2 M_c' g_x - (3/2) g_x(ξ_*) - (|a_1| λ/κ) g_x'(ξ_*)`. -/
noncomputable def tauChartContOf (D : OuterTipDatum) (P : UpperParams) (c d x : ℝ) : ℝ :=
  tauChartPotOf D P c d x +
    ((∫ y in Ioc xiStar (pieceYcOf D P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * chartKerOf D P.toCutoffParams c x y) -
      3 / 2 * chartKerOf D P.toCutoffParams c x xiStar -
      |airyZero 1| * lam c / kappaComb * deriv (chartKerOf D P.toCutoffParams c x) xiStar)




/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Exact algebra**: at a point `x > 0` off the sites `χ̃_2, …, χ̃_{2N}`, where all the chart slopes are positive,
`tauChartSite + tauChartFirst = pieceL g_x + (∫ 2 M_c' g_x - (3/2) g_x(ξ_*) - (|a_1| λ/κ) g_x'(ξ_*))`. -/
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


/-- **The exact decomposition**: `pieceTauCore - airyCoreE = pieceL g_x + tauChartCont` (under the hypotheses of `site_first_eq_pieceL`). -/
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


/-- Named input (a'): the smooth-kernel Euler-Maclaurin remainder `x ↦ pieceL g_x` is a `PieceReg`.  Content: `pieceL_bound` (value, for `C²` kernels with bounded
`g', g''`) and `pieceL_hasDerivAt` (the `x`-derivative is `pieceL (∂_x g_x)`) applied to the kernel `g_x`, which needs `τ̂` to be `C³` jointly. -/
def TauChartKernelOf (D : UpperDatum) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (fun c d x => pieceLOf D.toOuterTipDatum P c d (chartKerOf D.toOuterTipDatum P.toCutoffParams c x))


/-- Named input (b'): the chart-defect potential `x ↦ tauChartCont` (the continuum comparison of the potentials of `dM_c` and of the Airy density `dν` in the chart `τ̂`,
plus the lobe) is a `PieceReg`.  TeX `ctu:tip-kernel (1)` Step 3: `PV ∫ E(T)/(τ̂(x) - T) dT`, `E = M_c ∘ τ̂^{-1} - λ^{-3/2} T_+^{3/2}`; the leading power
`E ∼ (3k/8) Ψ²/(c T^{1/2})` has vanishing Hilbert transform on `T > 0`, and the tip layer `|τ| ≲ 1/c` cancels `lobeTerm + (4/3) u_+^{3/2}`. -/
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
