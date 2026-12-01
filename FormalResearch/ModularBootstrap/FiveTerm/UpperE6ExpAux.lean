module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Pot
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Height

/-!
# FIVE-U package E6, step S8 (N4): small analytic facts for the exponentiation

* `TXi_pos_exp`: for `x > ξ_*`, `T_{ξ_*}(x) > 0` and `exp(-(3/2) realLogT x ξ_*) = T_{ξ_*}(x)^{-3/2}`;
* `exp_div_one_add_le`: `1 ≤ e^ε/(1+ε) ≤ 1 + 2ε²` for `0 ≤ ε ≤ 1/2`;
* `abs_cosh_sub_cosh_le`: `|cosh u - cosh v| ≤ sinh B |u - v|` for `0 ≤ u, v ≤ B`.

Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design
open FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE2

theorem TXi_pos_exp {x : ℝ} (hx : xiStar < x) :
    0 < TXi x ∧ Real.exp (-(3 / 2) * realLogT x xiStar) = TXi x ^ (-(3 / 2) : ℝ) := by
  have hpi := Real.pi_pos
  have h1 : 0 < Real.tanh (π * (x - xiStar) / 2) := tanh_pos_of_pos (by nlinarith only [hpi, hx])
  have h2 : 0 < Real.tanh (π * (x + xiStar) / 2) :=
    tanh_pos_of_pos (by nlinarith only [hpi, hx, xiStar_pos])
  have hT : TXi x = Real.tanh (π * (x - xiStar) / 2) * Real.tanh (π * (x + xiStar) / 2) := by
    unfold TXi
    rw [blaschkeT_ofReal_eq, Complex.ofReal_re]
  have hTp : 0 < TXi x := by rw [hT]; positivity
  refine ⟨hTp, ?_⟩
  have hl : realLogT x xiStar = Real.log (TXi x) := by
    rw [realLogT_eq, hT, abs_of_pos (by positivity)]
  rw [hl, Real.rpow_def_of_pos hTp]
  congr 1; ring

theorem exp_div_one_add_le {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) :
    1 ≤ Real.exp e / (1 + e) ∧ Real.exp e / (1 + e) ≤ 1 + 2 * e ^ 2 := by
  have hp : 0 < 1 + e := by linarith
  have hexp := Real.add_one_le_exp e
  have hneg := Real.add_one_le_exp (-e)
  have hmul : Real.exp e * Real.exp (-e) = 1 := by rw [← Real.exp_add]; simp
  have hez := Real.exp_pos e
  refine ⟨by rw [le_div_iff₀ hp]; linarith, ?_⟩
  rw [div_le_iff₀ hp]
  have h2 : Real.exp e * (1 - e) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show 1 - e ≤ Real.exp (-e) by linarith) hez.le
    linarith
  -- exp e ≤ 1/(1-e) ≤ (1 + 2e²)(1+e)
  have h3 : Real.exp e ≤ (1 + 2 * e ^ 2) * (1 + e) := by
    have hq : 0 < 1 - e := by linarith
    have : Real.exp e ≤ 1 / (1 - e) := by rw [le_div_iff₀ hq]; linarith
    refine this.trans ?_
    rw [div_le_iff₀ hq]
    nlinarith only [h0, h1, mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
  exact h3

lemma abs_cosh_sub_cosh_le {u v B : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huB : u ≤ B) (hvB : v ≤ B) :
    |Real.cosh u - Real.cosh v| ≤ Real.sinh B * |u - v| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.cosh) (s := Set.Icc 0 B) (C := Real.sinh B)
    (fun x _ => Real.differentiableAt_cosh)
    (fun x hx => by
      rw [Real.deriv_cosh, Real.norm_eq_abs, abs_of_nonneg (Real.sinh_nonneg_iff.2 hx.1)]
      exact Real.sinh_le_sinh.2 hx.2)
    (convex_Icc 0 B) (show v ∈ Set.Icc 0 B from ⟨hv, hvB⟩) (show u ∈ Set.Icc 0 B from ⟨hu, huB⟩)
  simpa only [Real.norm_eq_abs] using h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.TXi_pos_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TXi_pos_exp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.exp_div_one_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exp_div_one_add_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.abs_cosh_sub_cosh_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_cosh_sub_cosh_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
