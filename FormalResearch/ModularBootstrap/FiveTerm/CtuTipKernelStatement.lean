module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFinitePart
public import FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelMoment
public import FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelMomentK1

/-!
# `ctu:tip-kernel` (Lemma ctu.4b) as a standalone statement

Clauses (1), (2) in the form `UpperE7.E7Of (gwUpperDatum prob)` (lobe and continuum, smooth kernel), the linear moment of (2)
(`CtuTipKernelMoment.linear_moment_cut`) and the Airy-kernel finite-part core of (3),
`UpperA5WindowFinitePart.weighted_window_finite_part`.
-/

@[expose] public section

open Set
open scoped Real
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowAiry
  FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFinitePart FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelStatement

/-- **`ctu:tip-kernel` (Lemma ctu.4b)**, partial form, for every `prob : FixedWeightProblem`.

* (1)+(2), `UpperE7.E7Of (gwUpperDatum prob)`: uniformly in the design parameters, for `x ∈ [ξ_* - r_s, x_split]`
  `|h_0| e^{c L}` equals `(2√2/(π λ))^{3/2} e^{-3Ks/2} (4π√κ) κ Re W_tip(-κ σ̂) F_even^exact(x)
  exp(-(|a_1|λ/κ) ∂_y K(x, ξ_*) + E_sm(x) + Ξ(x))`, `Ξ = ∑_{k≥2} Ξ̂_k` the pair terms, with
  `|E_sm| + |E_sm'| ≤ C/c`, `|Ξ| ≤ C(λ (1+|σ̂|)^{-1/2} + c⁻¹)`, `|Ξ(ξ_*)| ≤ C/c`, and the `W|Ξ - Ξ(ξ_*)|` integral
  `≤ C c^{-4/3} log c`.  This is the lobe/continuum identity with the smooth kernel `Sm = -(3/2) K(x,ξ_*) - (|a_1|λ/κ) ∂_yK(x,ξ_*) + O_{C¹}(1/c)`
  and the sign of `c_1` entering only through the bounds on `Ξ`.
* (3), core: the finite part of the Airy kernel `μ` against an amplitude `A` with Taylor jet `(A₀, A₁)` at `0` and quadratic
  remainder `B v²` (variable `v = κσ`, lobe cut at `a ≤ 0`):
  `|∫_a^S A μ + A₀ mass(a) + A₁ moment(a) - FP_S(A)| ≤ K (B(1 + log S) + |A₀| S^{-2} + |A₁|/S)`, with
  `FP_S` containing `F_as(S) = -S^{-1/2}/π - |a_1| S^{-3/2}/(3π)`, `G_as(S) = S^{1/2}/π - |a_1| S^{-1/2}/π`.

* (2), linear moment: for cutoff parameters with `ν_0 ≤ k_tip/10`, `c` large and `|d| ≤ min(1/100, c^{-1/3})`,
  `(χ_1' - ξ_*) + 2∑_{k=2}^{K}(χ̃_k - ξ_*) - ∫_{(ξ_*, y_K]} 2 M_c'(y)(y - ξ_*) dy = -(|a_1|/κ)λ + O(1/c)` with `K = 2 N_split` and
  `y_K = χ^sh_{K+1/2}` (`M_c(y_K) = K + 1/4`); here `χ_k' = χ̃_k` (`chiTildeOf`) for `k ≥ 2`.

Missing relative to the paper: (a) the linear moment is proved at the cut `K = 2 N_split`, not at `K_1 = ⌊N_split/2⌋` (the difference of
two cuts is a tail of cell defects, `piece_sitesOf` for `g₂` together with the `τ̂` moments at both cuts); (b) the change of variables of
(3) to the `t`-chart: `T = τ_0/(2λ)`, `S = σ(x_split)`, `A(σ) = 𝒜(λσ)`, `σ̂ = σ + s₀(σ)` on `[-T, S]` (signed `Ψ_δ`), its inverse
`σ(t)`, the polynomial part with the exact `F, G` of the Airy kernel and `S_t → S`, and the finite-part shift
`∫_0^S μ^♯ r = ∫_0^S μ̄ r + O(c^{-4/3} log c)` by integrating `F_reg' = μ^♯ - μ̄` by parts.  Only the abstract `v`-variable estimate with
the jet at the shifted origin is stated.  Class: proved (for what is stated). -/
theorem ctu_tip_kernel (prob : FixedWeightProblem) :
    UpperE7.E7Of (gwUpperDatum prob) ∧
    (∀ P : CutoffParams, P.ν0 ≤ kTip / 10 → ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ,
      |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      |((chi1Of (gwUpperDatum prob).toOuterTipDatum P c d - xiStar) +
          2 * ∑ k ∈ Finset.Icc 2 (2 * Nsplit P c),
            (chiTildeOf (gwUpperDatum prob).toOuterTipDatum P c k - xiStar) -
          ∫ y in Ioc xiStar (chiShOf (gwUpperDatum prob).toOuterStripDatum P c (2 * (Nsplit P c : ℝ) + 1 / 2)),
            2 * deriv (McOf (gwUpperDatum prob).toOuterStripDatum P c) y * (y - xiStar)) -
        (-(|airyZero 1| * lam c / kappaComb))| ≤ C / c) ∧
    (∀ P : CutoffParams, P.ν0 ≤ kTip / 10 → ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ,
      |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      |((chi1Of (gwUpperDatum prob).toOuterTipDatum P c d - xiStar) +
          2 * ∑ k ∈ Finset.Icc 2 (Nsplit P c / 2),
            (chiTildeOf (gwUpperDatum prob).toOuterTipDatum P c k - xiStar) -
          ∫ y in Ioc xiStar (chiShOf (gwUpperDatum prob).toOuterStripDatum P c (((Nsplit P c / 2 : ℕ) : ℝ) + 1 / 2)),
            2 * deriv (McOf (gwUpperDatum prob).toOuterStripDatum P c) y * (y - xiStar)) -
        (-(|airyZero 1| * lam c / kappaComb))| ≤ C / c) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ {a S B A₀ A₁ : ℝ} {A A' : ℝ → ℝ}, a ≤ 0 → 10 ≤ S → 0 ≤ B →
      (∀ v ∈ Icc a S, HasDerivAt A (A' v) v) → ContinuousOn A' (Icc 0 S) →
      (∀ v ∈ Icc a S, |A v - A₀ - A₁ * v| ≤ B * v ^ 2) →
      (∀ v ∈ Icc 0 S, |A' v - A₁| ≤ B * v) →
      |(∫ v in a..S, A v * airyWindowKernel v) + A₀ * airyWindowMass a +
        A₁ * airyWindowFirstMoment a - airyWindowFinitePart A A₀ A₁ S| ≤
        K * (B * (1 + Real.log S) + |A₀| * S ^ (-2 : ℝ) + |A₁| / S) :=
  ⟨UpperE7GW.gw_e7 prob, fun P hν => CtuTipKernelMoment.linear_moment_cut _ P hν,
    fun P hν => CtuTipKernelMomentK1.linear_moment_cut_K1 _ P hν, weighted_window_finite_part⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelStatement.ctu_tip_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_tip_kernel

end FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelStatement
