module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceFKL

/-!
# FIVE-U package E7, part 82: linearity of `L` and the first-order Taylor reduction

`pieceL_lin`: `L(g + b h) = L(g) + b L(h)` for `g, h` differentiable at `ξ_*` with `2 M_c' g`, `2 M_c' h` integrable on `(ξ_*, Y_c]`.
`pieceL_taylor`: for a chart function `ψ` (in the application `τ̂`) with `ψ'(ξ_*) = t` (division by `t = 0` is the junk value `0`; the reduction is only used for `t ≠ 0`),
`L(g) = L(g₂) + (g'(ξ_*)/t) L(ψ)`, where `g₂ = g - g(ξ_*) - (g'(ξ_*)/t)(ψ - ψ(ξ_*))` vanishes to second order in `ψ`, by `L(1) = 0`.
So `|L g| ≤ |L g₂| + |g'(ξ_*)/t| |L ψ|`: the two inputs left for `F_K` are the chart moment `L(τ̂) = O(1/c)` (extension of `tip_linear_moment`
from `K ≤ N_split` to `K = 2N_split - 1` sites) and the Euler-Maclaurin bound for `L g₂`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE2

/-- Linearity of `L`. -/
theorem pieceL_lin (P : UpperParams) (c d : ℝ) {g h : ℝ → ℝ} (b : ℝ)
    (hg : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y * g y) (Ioc xiStar (pieceYc P.toCutoffParams c)))
    (hh : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y * h y) (Ioc xiStar (pieceYc P.toCutoffParams c)))
    (hgd : DifferentiableAt ℝ g xiStar) (hhd : DifferentiableAt ℝ h xiStar) :
    pieceL P c d (fun y => g y + b * h y) = pieceL P c d g + b * pieceL P c d h := by
  have hder : deriv (fun y => g y + b * h y) xiStar = deriv g xiStar + b * deriv h xiStar := by
    exact (hgd.hasDerivAt.add (hhd.hasDerivAt.const_mul b)).deriv
  have hint : ∫ y in Ioc xiStar (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * (g y + b * h y) =
      (∫ y in Ioc xiStar (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * g y) +
        b * ∫ y in Ioc xiStar (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * h y := by
    rw [← integral_const_mul, ← integral_add hg (hh.const_mul b)]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    ring
  unfold pieceL
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hint, hder]
  ring

/-- **First-order Taylor reduction** along a chart function `ψ` with `ψ'(ξ_*) = t ≠ 0`. -/
theorem pieceL_taylor (P : UpperParams) (d : ℝ) {c : ℝ} (hc : 1 < c) (hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c)
    (hN : 1 ≤ Nsplit P.toCutoffParams c) {g ψ : ℝ → ℝ} {t : ℝ}
    (hψt : HasDerivAt ψ t xiStar) (hgd : DifferentiableAt ℝ g xiStar)
    (hg : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y * g y) (Ioc xiStar (pieceYc P.toCutoffParams c)))
    (hψ : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y * ψ y) (Ioc xiStar (pieceYc P.toCutoffParams c)))
    (hm : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y) (Ioc xiStar (pieceYc P.toCutoffParams c))) :
    pieceL P c d g = pieceL P c d (fun y => g y - g xiStar - deriv g xiStar / t * (ψ y - ψ xiStar)) +
      deriv g xiStar / t * pieceL P c d ψ := by
  set g₂ : ℝ → ℝ := fun y => g y - deriv g xiStar / t * ψ y with hg₂
  have hg₂d : DifferentiableAt ℝ g₂ xiStar := hgd.sub (hψt.differentiableAt.const_mul _)
  have hint₂ : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y * g₂ y) (Ioc xiStar (pieceYc P.toCutoffParams c)) := by
    refine (hg.sub (hψ.const_mul (deriv g xiStar / t))).congr_fun (fun y _ => ?_) measurableSet_Ioc
    simp only [hg₂, Pi.sub_apply]; ring
  have h1 : pieceL P c d g = pieceL P c d (fun y => g₂ y + deriv g xiStar / t * ψ y) := by
    congr 1; ext y; simp only [hg₂]; ring
  have h2 := pieceL_lin P c d (deriv g xiStar / t) hint₂ hψ hg₂d hψt.differentiableAt
  have h3 := pieceL_add_const P d hc hcK hN (-(g xiStar) + deriv g xiStar / t * ψ xiStar) hint₂ hm
  have h4 : (fun y => g y - g xiStar - deriv g xiStar / t * (ψ y - ψ xiStar)) =
      fun y => g₂ y + (-(g xiStar) + deriv g xiStar / t * ψ xiStar) := by
    ext y; simp only [hg₂]; ring
  rw [h1, h2, h4, h3]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_lin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_lin

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_taylor

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- Linearity of `L`. -/
theorem pieceL_linOf (D : OuterTipDatum) (P : UpperParams) (c d : ℝ) {g h : ℝ → ℝ} (b : ℝ)
    (hg : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y) (Ioc xiStar (pieceYcOf D P.toCutoffParams c)))
    (hh : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * h y) (Ioc xiStar (pieceYcOf D P.toCutoffParams c)))
    (hgd : DifferentiableAt ℝ g xiStar) (hhd : DifferentiableAt ℝ h xiStar) :
    pieceLOf D P c d (fun y => g y + b * h y) = pieceLOf D P c d g + b * pieceLOf D P c d h := by
  have hder : deriv (fun y => g y + b * h y) xiStar = deriv g xiStar + b * deriv h xiStar := by
    exact (hgd.hasDerivAt.add (hhd.hasDerivAt.const_mul b)).deriv
  have hint : ∫ y in Ioc xiStar (pieceYcOf D P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * (g y + b * h y) =
      (∫ y in Ioc xiStar (pieceYcOf D P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y) +
        b * ∫ y in Ioc xiStar (pieceYcOf D P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * h y := by
    rw [← integral_const_mul, ← integral_add hg (hh.const_mul b)]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    ring
  unfold pieceLOf
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hint, hder]
  ring


/-- **First-order Taylor reduction** along a chart function `ψ` with `ψ'(ξ_*) = t ≠ 0`. -/
theorem pieceL_taylorOf (D : OuterTipDatum) (P : UpperParams) (d : ℝ) {c : ℝ} (hc : 1 < c) (hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c)
    (hN : 1 ≤ Nsplit P.toCutoffParams c) {g ψ : ℝ → ℝ} {t : ℝ}
    (hψt : HasDerivAt ψ t xiStar) (hgd : DifferentiableAt ℝ g xiStar)
    (hg : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y) (Ioc xiStar (pieceYcOf D P.toCutoffParams c)))
    (hψ : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * ψ y) (Ioc xiStar (pieceYcOf D P.toCutoffParams c)))
    (hm : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y) (Ioc xiStar (pieceYcOf D P.toCutoffParams c))) :
    pieceLOf D P c d g = pieceLOf D P c d (fun y => g y - g xiStar - deriv g xiStar / t * (ψ y - ψ xiStar)) +
      deriv g xiStar / t * pieceLOf D P c d ψ := by
  set g₂ : ℝ → ℝ := fun y => g y - deriv g xiStar / t * ψ y with hg₂
  have hg₂d : DifferentiableAt ℝ g₂ xiStar := hgd.sub (hψt.differentiableAt.const_mul _)
  have hint₂ : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g₂ y) (Ioc xiStar (pieceYcOf D P.toCutoffParams c)) := by
    refine (hg.sub (hψ.const_mul (deriv g xiStar / t))).congr_fun (fun y _ => ?_) measurableSet_Ioc
    simp only [hg₂, Pi.sub_apply]; ring
  have h1 : pieceLOf D P c d g = pieceLOf D P c d (fun y => g₂ y + deriv g xiStar / t * ψ y) := by
    congr 1; ext y; simp only [hg₂]; ring
  have h2 := pieceL_linOf D P c d (deriv g xiStar / t) hint₂ hψ hg₂d hψt.differentiableAt
  have h3 := pieceL_add_constOf D P d hc hcK hN (-(g xiStar) + deriv g xiStar / t * ψ xiStar) hint₂ hm
  have h4 : (fun y => g y - g xiStar - deriv g xiStar / t * (ψ y - ψ xiStar)) =
      fun y => g₂ y + (-(g xiStar) + deriv g xiStar / t * ψ xiStar) := by
    ext y; simp only [hg₂]; ring
  rw [h1, h2, h4, h3]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_linOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_linOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_taylorOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_taylorOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
