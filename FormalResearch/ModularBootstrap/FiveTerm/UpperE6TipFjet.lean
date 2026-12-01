module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Smooth
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton

/-!
# FIVE-U package E6, step S2 (jets of `f_x = realLogT x` at the tip, and the tip factor)

For `x ≥ W + r_0` (`r_0 > 0`) and `y ∈ [ξ_*, W]`: `f_x` has the jets `f_x' = realLogTDeriv x`,
`f_x'' = realLogTSecond x` with `|f_x''| ≤ F_2(r_0)`, `|f_x'(ξ_*)| ≤ F_1(r_0)` (`fjet_bounds`), and
`f_x'(ξ_*) · (-(|a_1| λ/κ)) = ε_tip(x)` (`tip_f1_eps`, from `sinh_tip_identity`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

/-- **Jets of `f_x` and their bounds** on `[ξ_*, W]` when `x ≥ W + r_0`. -/
theorem fjet_bounds (r0 : ℝ) (hr0 : 0 < r0) : ∃ F1 F2 : ℝ, 0 ≤ F1 ∧ 0 ≤ F2 ∧ ∀ x W : ℝ, xiStar ≤ W → W + r0 ≤ x →
    (∀ y ∈ Icc xiStar W, HasDerivAt (fun t => realLogT x t) (realLogTDeriv x y) y ∧
      HasDerivAt (fun t => realLogTDeriv x t) (realLogTSecond x y) y ∧ |realLogTSecond x y| ≤ F2) ∧
    |realLogTDeriv x xiStar| ≤ F1 := by
  obtain ⟨CH, hCH, hsec⟩ := combHt_second_bound
  have hxi := xiStar_pos
  refine ⟨2 * π + 1 / r0 + 1 / xiStar, 2 * CH + 1 / r0 ^ 2 + 1 / xiStar ^ 2, by positivity, by positivity,
    fun x W hξW hW => ⟨fun y hy => ?_, ?_⟩⟩
  · have hy0 : 0 ≤ y := by linarith [hy.1]
    have hyx : y < x := by linarith [hy.2]
    have hx0 : 0 ≤ x := by linarith
    obtain ⟨h1, h2⟩ := realLogT_hasDerivAt hx0 hy0 hyx.ne
    refine ⟨h1, h2, ?_⟩
    have hz1 : r0 ≤ |x - y| := by rw [abs_of_pos (sub_pos.2 hyx)]; linarith [hy.2]
    have hz2 : 0 < x + y := by linarith [hy.1]
    have b1 := hsec (lt_of_lt_of_le hr0 hz1)
    have b2 := hsec hz2
    have c1 : |combHSecond (|x - y|)| ≤ CH + 1 / r0 ^ 2 := by
      have e1 : |combHSecond (|x - y|) + 1 / |x - y| ^ 2| ≤ CH := b1
      have e2 : 1 / |x - y| ^ 2 ≤ 1 / r0 ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr0.le hz1 2)
      have := abs_le.1 e1
      rw [abs_le]; constructor <;> linarith [this.1, this.2, e2, (by positivity : 0 ≤ 1 / |x - y| ^ 2)]
    have c2 : |combHSecond (x + y)| ≤ CH + 1 / xiStar ^ 2 := by
      have e1 : |combHSecond (x + y) + 1 / (x + y) ^ 2| ≤ CH := b2
      have e2 : 1 / (x + y) ^ 2 ≤ 1 / xiStar ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hxi.le (by linarith [hy.1, hy.2]) 2)
      have := abs_le.1 e1
      rw [abs_le]; constructor <;> linarith [this.1, this.2, e2, (by positivity : 0 ≤ 1 / (x + y) ^ 2)]
    unfold realLogTSecond
    refine (abs_add_le _ _).trans ?_
    linarith
  · have hxx : xiStar + r0 ≤ x := by linarith
    have hz1 : 0 < x - xiStar := by linarith
    have hz2 : 0 < x + xiStar := by linarith
    have b1 := abs_le.1 (combHt_deriv_bound hz1)
    have b2 := abs_le.1 (combHt_deriv_bound hz2)
    have e1 : 1 / (x - xiStar) ≤ 1 / r0 := one_div_le_one_div_of_le hr0 (by linarith)
    have e2 : 1 / (x + xiStar) ≤ 1 / xiStar := one_div_le_one_div_of_le hxi (by linarith)
    have e3 : 0 ≤ 1 / (x - xiStar) := by positivity
    have e4 : 0 ≤ 1 / (x + xiStar) := by positivity
    have hlt : xiStar < x := by linarith
    simp only [realLogTDeriv, hlt, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- **The tip factor**: `f_x'(ξ_*) · (-(|a_1| λ/κ)) = ε_tip(x)` for `x > ξ_*`, `c > 0`. -/
theorem tip_f1_eps {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    realLogTDeriv x xiStar * (-(|airyZero 1| * lam c / kappaComb)) = epsTip c x := by
  have hκ : 0 < kappaComb := kappaComb_pos
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have hb := betaTip_mul_rpow hc
  have e : realLogTDeriv x xiStar =
      -π / Real.sinh (π * (x - xiStar)) + π / Real.sinh (π * (x + xiStar)) := by
    simp only [realLogTDeriv, hx, ↓reduceIte, combHDeriv]
    ring
  rw [e, sinh_tip_identity hx]
  unfold epsTip
  rw [hb]
  field_simp


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.fjet_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fjet_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tip_f1_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_f1_eps

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
