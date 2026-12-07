module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFinitePart
public import FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelMoment
public import FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelMomentK1
public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Final

/-!
# `ctu:tip-kernel` (Lemma ctu.4b) as a standalone statement

Clauses (1), (2) in the form `UpperE7.E7Of (gwUpperDatum prob)` (lobe and continuum, smooth kernel), the linear moment of (2)
at both cuts (`CtuTipKernelMoment.linear_moment_cut`, `CtuTipKernelMomentK1.linear_moment_cut_K1`), the `t`-chart finite part of (3)
(`CtuT3Final.t_chart_finite_part`) and its Airy-kernel core, `UpperA5WindowFinitePart.weighted_window_finite_part`.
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

/-- **`ctu:tip-kernel` (Lemma ctu.4b)**, all clauses, for every `prob : FixedWeightProblem`.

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

* (2), linear moment at the paper's cut `K_1 = ⌊N_split/2⌋`: the same statement with `K = N_split / 2` and `y_K = χ^sh_{K+1/2}`
  (`CtuTipKernelMomentK1.linear_moment_cut_K1`, a difference of cuts).
* (3), `t`-chart: for `Ψ, 𝒜` holomorphic on `|τ| ≤ τ_0`, `‖Ψ‖ ≤ M_Ψ`, `‖𝒜‖ ≤ 1` (reality of `𝒜`, `Ψ` on `ℝ` is not needed: real parts are
  taken), `λ = lam c`, `T = τ_0/(2λ)`, `s₁ c^{2/3} ≤ S ≤ T`, `s_0(σ) = Re Ψ(λσ)/(λ c)` and `ω` an inverse of `σ ↦ σ + s_0(σ)` on `[-T, S]`:
  `∫_{-T+s_0(-T)}^{S+s_0(S)} κ k(κ t) Re 𝒜(λ ω(t)) dt = Re 𝒜(0) 𝓕_as(S) + λ Re 𝒜'(0) 𝓖_as(S) + ∫_0^S μ̄ r dσ + O(c^{-4/3} log c)`,
  `r = Re 𝒜(λσ) - Re 𝒜(0) - λ Re 𝒜'(0) σ`, the constant depending on `(τ_0, M_Ψ, s₁)` only (`CtuT3Final.t_chart_finite_part`; the finite-part
  shift `∫_0^S μ^♯ r → ∫_0^S μ̄ r` and the Airy polynomial part are inside `CtuT3Tchart.tchart_explicit`).

Class: proved. -/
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
    (∀ τ₀ MΨ s₁ : ℝ, 0 < τ₀ → 0 ≤ MΨ → 0 < s₁ →
      ∃ K c₁ : ℝ, 0 ≤ K ∧ 1 ≤ c₁ ∧ ∀ {c S T : ℝ} {Ψ 𝒜 : ℂ → ℂ} {ω : ℝ → ℝ},
        c₁ ≤ c → T = τ₀ / (2 * lam c) → s₁ * c ^ (2 / 3 : ℝ) ≤ S → S ≤ T →
        DifferentiableOn ℂ Ψ (Metric.closedBall 0 τ₀) → (∀ z ∈ Metric.closedBall 0 τ₀, ‖Ψ z‖ ≤ MΨ) →
        DifferentiableOn ℂ 𝒜 (Metric.closedBall 0 τ₀) → (∀ z ∈ Metric.closedBall 0 τ₀, ‖𝒜 z‖ ≤ 1) →
        (∀ σ ∈ Icc (-T) S, ω (σ + CtuT3Scaling.s0 Ψ (lam c) c σ) = σ) →
        |(∫ t in (-T + CtuT3Scaling.s0 Ψ (lam c) c (-T))..(S + CtuT3Scaling.s0 Ψ (lam c) c S),
              kappaComb * airyWindowKernel (kappaComb * t) * (𝒜 ((lam c * ω t : ℝ) : ℂ)).re) -
            ((𝒜 0).re * CtuT3Scaling.Fas S + lam c * (deriv 𝒜 0).re * CtuT3Scaling.Gas S +
              ∫ σ in (0 : ℝ)..S, CtuT3Scaling.muBar σ * ((𝒜 ((lam c * σ : ℝ) : ℂ)).re - (𝒜 0).re -
                lam c * (deriv 𝒜 0).re * σ))| ≤
          K * (c ^ (-(4 / 3) : ℝ) * Real.log c)) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ {a S B A₀ A₁ : ℝ} {A A' : ℝ → ℝ}, a ≤ 0 → 10 ≤ S → 0 ≤ B →
      (∀ v ∈ Icc a S, HasDerivAt A (A' v) v) → ContinuousOn A' (Icc 0 S) →
      (∀ v ∈ Icc a S, |A v - A₀ - A₁ * v| ≤ B * v ^ 2) →
      (∀ v ∈ Icc 0 S, |A' v - A₁| ≤ B * v) →
      |(∫ v in a..S, A v * airyWindowKernel v) + A₀ * airyWindowMass a +
        A₁ * airyWindowFirstMoment a - airyWindowFinitePart A A₀ A₁ S| ≤
        K * (B * (1 + Real.log S) + |A₀| * S ^ (-2 : ℝ) + |A₁| / S) :=
  ⟨UpperE7GW.gw_e7 prob, fun P hν => CtuTipKernelMoment.linear_moment_cut _ P hν,
    fun P hν => CtuTipKernelMomentK1.linear_moment_cut_K1 _ P hν,
    fun τ₀ MΨ s₁ hτ hM hs => CtuT3Final.t_chart_finite_part τ₀ MΨ s₁ hτ hM hs, weighted_window_finite_part⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelStatement.ctu_tip_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_tip_kernel

end FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelStatement
