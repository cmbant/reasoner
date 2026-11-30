module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Sig
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Gf

/-!
# FIVE-U package E6, step F2d: the jet of `T = log R_δ + log F(v(x))` in the slit coordinate

`Tf δ A κ x = log R_δ(x) + log F(y(x)²)` is `log coshm1II` in the variable `x` (for `A = |a_1|(π/2√2)/(β c^{2/3})`,
`κ = C_buf c^{-1} log c`).  `T_jets`: for `ξ_* < x`, `0 < δ ≤ 1/4`, `0 ≤ A ≤ 1`, `κ ≥ 0`, `T` is twice differentiable with
`|T'| ≤ 9/ρ`, `|T''| ≤ 99/ρ²`, `ρ = x - ξ_*`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open OuterStrip UpperDesign

/-- `z'(x) = 2√2π σ(x)`, the logarithmic derivative of `v = y²`. -/
noncomputable def z1 (x : ℝ) : ℝ := 2 * √2 * π * sigX x

/-- `z''(x) = 2√2π σ'(x)`. -/
noncomputable def z2 (x : ℝ) : ℝ := 2 * √2 * π * (-(π * Real.cosh (π * x) ^ 3 / (Real.sinh (π * x) ^ 2 - 1) ^ 2))

/-- `v'(x)`. -/
noncomputable def V1 (x : ℝ) : ℝ := vx x * z1 x

/-- `v''(x)`. -/
noncomputable def V2 (x : ℝ) : ℝ := vx x * (z1 x ^ 2 + z2 x)

noncomputable def Tf (δ A κ x : ℝ) : ℝ := Real.log (Rdel δ x) + Real.log (Fv A κ (vx x))

noncomputable def T1 (δ A κ x : ℝ) : ℝ := Dlog δ x + g1 A κ (vx x) * V1 x

noncomputable def T2 (δ A κ x : ℝ) : ℝ :=
  Dlog2 δ x + g2 A κ (vx x) * V1 x ^ 2 + g1 A κ (vx x) * V2 x

lemma hasDerivAt_vx' {x : ℝ} (hx : xiStar < x) : HasDerivAt vx (V1 x) x := by
  have h := hasDerivAt_vx x
  have hv := vx_mul_sigX hx
  refine h.congr_deriv ?_
  unfold V1 z1
  have : 2 * √2 * π * Real.sinh (π * x) / (Real.cosh (π * x) + √2) ^ 2 =
      2 * √2 * π * (Real.sinh (π * x) / (Real.cosh (π * x) + √2) ^ 2) := by ring
  rw [this, ← hv]; ring

lemma hasDerivAt_V1 {x : ℝ} (hx : xiStar < x) : HasDerivAt V1 (V2 x) x := by
  have h := (hasDerivAt_vx' hx).mul (((hasDerivAt_sigX hx).const_mul (2 * √2 * π)) : HasDerivAt z1 _ x)
  refine h.congr_deriv ?_
  unfold V2 z2 V1 z1
  ring

lemma z1_bound {x : ℝ} (hx : xiStar < x) : 0 ≤ z1 x ∧ z1 x ≤ 2 / (x - xiStar) := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hr : 0 < x - xiStar := sub_pos.mpr hx
  have h0 := sigX_pos hx
  have h1 := sigX_le hx
  unfold z1
  refine ⟨by positivity, ?_⟩
  calc 2 * √2 * π * sigX x ≤ 2 * √2 * π * (1 / (π * √2 * (x - xiStar))) := by gcongr
    _ = 2 / (x - xiStar) := by field_simp

lemma z2_bound {x : ℝ} (hx : xiStar < x) : |z2 x| ≤ 9 / (x - xiStar) ^ 2 := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr : 0 < x - xiStar := sub_pos.mpr hx
  have h := sigX_deriv_le hx
  unfold z2
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ π * Real.cosh (π * x) ^ 3 / (Real.sinh (π * x) ^ 2 - 1) ^ 2),
    abs_of_pos (by positivity : 0 < 2 * √2 * π)]
  have hsq : √2 ≤ 1.42 := by nlinarith [hss, hs2]
  calc 2 * √2 * π * (π * Real.cosh (π * x) ^ 3 / (Real.sinh (π * x) ^ 2 - 1) ^ 2)
      ≤ 2 * √2 * π * (3 / (π * (x - xiStar) ^ 2)) := by gcongr
    _ = 6 * √2 / (x - xiStar) ^ 2 := by field_simp; norm_num
    _ ≤ 9 / (x - xiStar) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith

/-- The jet of `T`. -/
theorem T_jets {δ A κ x : ℝ} (hx : xiStar < x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hκ : 0 ≤ κ) :
    HasDerivAt (Tf δ A κ) (T1 δ A κ x) x ∧ HasDerivAt (T1 δ A κ) (T2 δ A κ x) x ∧
      |T1 δ A κ x| ≤ 9 / (x - xiStar) ∧ |T2 δ A κ x| ≤ 99 / (x - xiStar) ^ 2 := by
  have hv0 := vx_pos hx
  have hv1 : vx x ≤ 1 := (vx_lt_one x).le
  have hr : 0 < x - xiStar := sub_pos.mpr hx
  have hvd := hasDerivAt_vx' hx
  have hG := (hasDerivAt_Gf hA0 hκ hv0 hv1).comp x hvd
  have hg1 := (hasDerivAt_g1 hA0 hκ hv0 hv1).comp x hvd
  have hz1 := z1_bound hx
  have hz2 := z2_bound hx
  have hg := g1_mul_bounds hA0 hA1 hκ hv0 hv1
  have hg2 := g2_mul_sq_le hA0 hA1 hκ hv0 hv1
  have hD1 := abs_Dlog_le hx hδ0 hδ1
  have hD2 := abs_Dlog2_le_sq hx hδ0 hδ1
  have hr2 : 0 < (x - xiStar) ^ 2 := by positivity
  refine ⟨(hasDerivAt_logRdel hx hδ0 hδ1).add hG, ?_, ?_, ?_⟩
  · have h := (hasDerivAt_Dlog hx hδ0).add (hg1.mul (hasDerivAt_V1 hx))
    refine h.congr_deriv ?_
    unfold T2
    simp only [Function.comp]
    ring
  · have e : g1 A κ (vx x) * V1 x = (g1 A κ (vx x) * vx x) * z1 x := by unfold V1; ring
    have h1 : |g1 A κ (vx x) * V1 x| ≤ 6 / (x - xiStar) := by
      rw [e, abs_mul, abs_of_nonneg hg.1, abs_of_nonneg hz1.1]
      calc (g1 A κ (vx x) * vx x) * z1 x ≤ 3 * (2 / (x - xiStar)) :=
            mul_le_mul hg.2 hz1.2 hz1.1 (by norm_num)
        _ = 6 / (x - xiStar) := by ring
    unfold T1
    calc |Dlog δ x + g1 A κ (vx x) * V1 x| ≤ |Dlog δ x| + |g1 A κ (vx x) * V1 x| := abs_add_le _ _
      _ ≤ 3 / (x - xiStar) + 6 / (x - xiStar) := add_le_add hD1 h1
      _ = 9 / (x - xiStar) := by ring
  · have e2 : g2 A κ (vx x) * V1 x ^ 2 = (g2 A κ (vx x) * vx x ^ 2) * z1 x ^ 2 := by unfold V1; ring
    have h2 : |g2 A κ (vx x) * V1 x ^ 2| ≤ 44 / (x - xiStar) ^ 2 := by
      rw [e2, abs_mul, abs_pow, abs_of_nonneg hz1.1]
      calc |g2 A κ (vx x) * vx x ^ 2| * z1 x ^ 2 ≤ 11 * (2 / (x - xiStar)) ^ 2 :=
            mul_le_mul hg2 (pow_le_pow_left₀ hz1.1 hz1.2 2) (by positivity) (by norm_num)
        _ = 44 / (x - xiStar) ^ 2 := by field_simp; norm_num
    have e3 : g1 A κ (vx x) * V2 x = (g1 A κ (vx x) * vx x) * (z1 x ^ 2 + z2 x) := by unfold V2; ring
    have hzz : |z1 x ^ 2 + z2 x| ≤ 13 / (x - xiStar) ^ 2 := by
      have : z1 x ^ 2 ≤ 4 / (x - xiStar) ^ 2 := by
        calc z1 x ^ 2 ≤ (2 / (x - xiStar)) ^ 2 := pow_le_pow_left₀ hz1.1 hz1.2 2
          _ = 4 / (x - xiStar) ^ 2 := by field_simp; norm_num
      calc |z1 x ^ 2 + z2 x| ≤ |z1 x ^ 2| + |z2 x| := abs_add_le _ _
        _ ≤ 4 / (x - xiStar) ^ 2 + 9 / (x - xiStar) ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _)]; exact add_le_add this hz2
        _ = 13 / (x - xiStar) ^ 2 := by ring
    have h3 : |g1 A κ (vx x) * V2 x| ≤ 39 / (x - xiStar) ^ 2 := by
      rw [e3, abs_mul, abs_of_nonneg hg.1]
      calc (g1 A κ (vx x) * vx x) * |z1 x ^ 2 + z2 x| ≤ 3 * (13 / (x - xiStar) ^ 2) :=
            mul_le_mul hg.2 hzz (abs_nonneg _) (by norm_num)
        _ = 39 / (x - xiStar) ^ 2 := by ring
    unfold T2
    calc |Dlog2 δ x + g2 A κ (vx x) * V1 x ^ 2 + g1 A κ (vx x) * V2 x|
        ≤ |Dlog2 δ x| + |g2 A κ (vx x) * V1 x ^ 2| + |g1 A κ (vx x) * V2 x| := abs_add_three _ _ _
      _ ≤ 16 / (x - xiStar) ^ 2 + 44 / (x - xiStar) ^ 2 + 39 / (x - xiStar) ^ 2 := add_le_add (add_le_add hD2 h2) h3
      _ = 99 / (x - xiStar) ^ 2 := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.T_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms T_jets

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
