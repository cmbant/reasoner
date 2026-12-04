module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Ray
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Dphi3
public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasFreezeCoord

/-!
# FIVE-U package E1, the third derivative of `M_c` on the ray `x ≥ ξ_* + r_0` (Lemma C11 (1), proof of C12 (1))

`M_c''' = c ρ_U''/2 + δφ'''/(2π)`.  The first term is `O(c/(1+x))` by `|ρ_U''| r² ≤ C_ρ ρ_U` and `ρ_U ≲ 1 + r`, the second is
`O(1/(1+x))` by `dphi_third` and `(1+x) e^{-πx} ≤ 1`.  Together with `ray_bounds` this is the whole `x_split`-clause of `E1`
(`xsplit ≥ ξ_* + r_ν`, `xsplit_ge`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

lemma hasDerivAt_deriv_deriv_McOf (D : OuterStripDatum) (P : CutoffParams) {c δ : ℝ}
    (hδ : δ = delta P c) {x : ℝ} (hx : xiStar < x)
    (hd : DifferentiableAt ℝ (deriv (deriv (D.dphi δ))) x) :
    HasDerivAt (deriv (deriv (McOf D P c)))
      (c * rhoUDeriv2 x / 2 + deriv (deriv (deriv (D.dphi δ))) x / (2 * π)) x := by
  subst hδ
  have heq : deriv (deriv (McOf D P c)) =ᶠ[𝓝 x]
      fun y => c * rhoUDeriv y / 2 + deriv (deriv (D.dphi (delta P c))) y / (2 * π) :=
    (show ∀ᶠ y in 𝓝 x, xiStar < y from Ioi_mem_nhds hx).mono fun y hy => deriv_deriv_McOf D P c hy
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have h1 := ((hasDerivAt_rhoUDeriv hx).const_mul c).div_const 2
  have h2 := hd.hasDerivAt.div_const (2 * π)
  refine (h1.add h2).congr_deriv ?_
  ring

lemma hasDerivAt_deriv_deriv_Mc (P : CutoffParams) {c δ : ℝ} (hδ : δ = delta P c) {x : ℝ} (hx : xiStar < x)
    (hd : DifferentiableAt ℝ (deriv (deriv (dphi δ))) x) :
    HasDerivAt (deriv (deriv (Mc P c)))
      (c * rhoUDeriv2 x / 2 + deriv (deriv (deriv (dphi δ))) x / (2 * π)) x :=
  hasDerivAt_deriv_deriv_McOf virasoroOuterStripDatum P hδ hx hd

/-- `(1 + x) e^{-α x} ≤ 1 + 1 / α` for any rate `α > 0` and `x ≥ 0` (`ctu:piece4-decay`). -/
lemma one_add_mul_exp_neg_le_of_rate {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) * Real.exp (-(α * x)) ≤ 1 + 1 / α := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h1 : α * x + 1 ≤ Real.exp (α * x) := Real.add_one_le_exp (α * x)
  have h2 : 0 ≤ 1 + 1 / α := by positivity
  have h3 : (1 + 1 / α) * (α * x + 1) = 1 + x + 1 / α + α * x := by field_simp; ring
  have h4 : 0 ≤ 1 / α := by positivity
  have h5 : 0 ≤ α * x := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

/-- `(1 + x) e^{-πx} ≤ 1` for `x ≥ 0`. -/
lemma one_add_mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : (1 + x) * Real.exp (-(π * x)) ≤ 1 := by
  have hpi := Real.pi_gt_three
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  nlinarith only [Real.add_one_le_exp (π * x), hx, hpi]

/-- **The third derivative of `M_c` on the ray** over an `OuterStripDatum` (Lemma C11 (1), `cts:upper-design`,
`ctu:strip`): for `x ≥ ξ_* + r_0` and `c` large, `M_c''` is differentiable at `x` and `|M_c'''(x)| ≤ C c/(1+x)`.
Works for any positive rate `D.decayRateX > 0` (including fractional-power rates `< 1`).  Class: proved. -/
theorem ray_thirdOf (D : OuterStripDatum) (P : CutoffParams) {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar + r0 ≤ x →
        DifferentiableAt ℝ (deriv (deriv (McOf D P c))) x ∧
        |deriv (deriv (deriv (McOf D P c))) x| ≤ C * c / (1 + x) := by
  obtain ⟨C3, hC3, h3⟩ := dphiOf_third D
  obtain ⟨Cρ, hCρ, hρ⟩ := rhoU_deriv_ratio_bounds
  have hk := kTip_pos
  have hpi := Real.pi_pos
  have hxi := xiStar_pos
  have hKd := P.Kδ_pos
  have hα := D.hDecayRateX_pos
  set m : ℝ := min r0 1 with hm
  have hm0 : 0 < m := lt_min hr0 one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  set Kl : ℝ := 3 * kTip / 2 + 4 / 3 with hKl
  have hKl0 : 0 < Kl := by positivity
  set Q : ℝ := (1 + xiStar) * ((1 + r0) / r0) ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  set Kα : ℝ := 1 + 1 / D.decayRateX with hKα
  have hKα0 : 0 < Kα := by positivity
  set A1 : ℝ := Cρ * Kl * Q / 2 with hA1
  set A2 : ℝ := C3 * m ^ (-(5 : ℝ) / 2) * Kα / (2 * π) with hA2
  have hA10 : 0 < A1 := by positivity
  have hA20 : 0 < A2 := by positivity
  refine ⟨A1 + A2 + 1, by linarith, (16 * P.Kδ) ^ 2 + 1, by nlinarith [sq_nonneg (16 * P.Kδ)], ?_⟩
  intro c hc x hx
  have hc1 : 1 ≤ c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hxs : xiStar < x := by linarith
  have hδ0 : 0 ≤ delta P c := delta_nonneg P hc1
  have hδ1 : delta P c ≤ 1 := (delta_lt_quarter P hc).le.trans (by norm_num)
  obtain ⟨hdiff, hb3⟩ := h3 (delta P c) hδ0 hδ1 x hxs
  have hD := hasDerivAt_deriv_deriv_McOf D P (c := c) (δ := delta P c) rfl hxs hdiff
  refine ⟨hD.differentiableAt, ?_⟩
  rw [hD.deriv]
  set r := x - xiStar with hr
  have hrr0 : r0 ≤ r := by rw [hr]; linarith
  have hrpos : 0 < r := lt_of_lt_of_le hr0 hrr0
  have hx0 : 0 < x := by linarith
  have h1x : 0 < 1 + x := by linarith
  -- the ρ_U'' term
  have hρb := (hρ hxs).2
  have hρup : rhoU x ≤ Kl * (1 + r) := by
    have := rhoU_le_linear (r := r) hrpos.le
    rw [show xiStar + r = x by rw [hr]; ring] at this
    exact this
  have hQb : (1 + r) * (1 + x) ≤ Q * r ^ 2 := by
    have e2 : 1 + x ≤ (1 + xiStar) * (1 + r) := by rw [hr]; nlinarith
    have e3 : 1 + r ≤ r * ((1 + r0) / r0) := by
      rw [mul_div_assoc', le_div_iff₀ hr0]; nlinarith
    calc (1 + r) * (1 + x) ≤ (1 + r) * ((1 + xiStar) * (1 + r)) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = (1 + xiStar) * (1 + r) ^ 2 := by ring
      _ ≤ (1 + xiStar) * (r * ((1 + r0) / r0)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e3 2) (by positivity)
      _ = Q * r ^ 2 := by rw [hQ]; ring
  have hρ2 : |rhoUDeriv2 x| * (1 + x) ≤ Cρ * Kl * Q := by
    have hr2 : 0 < r ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hr2
    have h1 : |rhoUDeriv2 x| * r ^ 2 ≤ Cρ * (Kl * (1 + r)) :=
      hρb.trans (mul_le_mul_of_nonneg_left hρup hCρ.le)
    calc |rhoUDeriv2 x| * (1 + x) * r ^ 2 = (|rhoUDeriv2 x| * r ^ 2) * (1 + x) := by ring
      _ ≤ (Cρ * (Kl * (1 + r))) * (1 + x) := mul_le_mul_of_nonneg_right h1 h1x.le
      _ = Cρ * Kl * ((1 + r) * (1 + x)) := by ring
      _ ≤ Cρ * Kl * (Q * r ^ 2) := mul_le_mul_of_nonneg_left hQb (by positivity)
      _ = Cρ * Kl * Q * r ^ 2 := by ring
  -- the δφ''' term
  have hmin : m ≤ min (x - xiStar) 1 := le_min (by rw [hm]; exact (min_le_left _ _).trans hrr0) hm1
  have hEx : (1 + x) * Real.exp (-(D.decayRateX * x)) ≤ Kα :=
    one_add_mul_exp_neg_le_of_rate hα hx0.le
  have hpw : (min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) ≤ m ^ (-(5 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hm0 hmin (by norm_num)
  have hd3 : |deriv (deriv (deriv (D.dphi (delta P c)))) x| * (1 + x) ≤ C3 * m ^ (-(5 : ℝ) / 2) * Kα := by
    have hp0 : 0 < (min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (lt_min hrpos one_pos) _
    calc |deriv (deriv (deriv (D.dphi (delta P c)))) x| * (1 + x)
        ≤ (C3 * ((min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) * Real.exp (-(D.decayRateX * x)))) * (1 + x) :=
          mul_le_mul_of_nonneg_right hb3 h1x.le
      _ = C3 * (min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) * ((1 + x) * Real.exp (-(D.decayRateX * x))) := by ring
      _ ≤ C3 * (min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) * Kα :=
          mul_le_mul_of_nonneg_left hEx (by positivity)
      _ ≤ C3 * m ^ (-(5 : ℝ) / 2) * Kα :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw hC3.le) hKα0.le
  -- assemble
  rw [le_div_iff₀ h1x]
  have t1 : |c * rhoUDeriv2 x / 2| * (1 + x) ≤ c * A1 := by
    rw [abs_div, abs_mul, abs_of_pos hc0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc c * |rhoUDeriv2 x| / 2 * (1 + x) = c * (|rhoUDeriv2 x| * (1 + x)) / 2 := by ring
      _ ≤ c * (Cρ * Kl * Q) / 2 := by
          have := mul_le_mul_of_nonneg_left hρ2 hc0.le
          linarith only [this]
      _ = c * A1 := by rw [hA1]; ring
  have t2 : |deriv (deriv (deriv (D.dphi (delta P c)))) x / (2 * π)| * (1 + x) ≤ c * A2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    calc |deriv (deriv (deriv (D.dphi (delta P c)))) x| / (2 * π) * (1 + x)
        = (|deriv (deriv (deriv (D.dphi (delta P c)))) x| * (1 + x)) / (2 * π) := by ring
      _ ≤ (C3 * m ^ (-(5 : ℝ) / 2) * Kα) / (2 * π) :=
          div_le_div_of_nonneg_right hd3 (by positivity)
      _ = A2 := by rw [hA2]
      _ ≤ c * A2 := le_mul_of_one_le_left hA20.le hc1
  have t3 := mul_le_mul_of_nonneg_right (abs_add_le (c * rhoUDeriv2 x / 2)
    (deriv (deriv (deriv (D.dphi (delta P c)))) x / (2 * π))) h1x.le
  have t4 : 0 ≤ c := hc0.le
  nlinarith only [t1, t2, t3, t4, hA10, hA20, hc0]

/-- **The third derivative of `M_c` on the ray**: for `x ≥ ξ_* + r_0` and `c` large, `M_c''` is differentiable at `x`
and `|M_c'''(x)| ≤ C c/(1+x)`.  Class: proved. -/
theorem ray_third (P : CutoffParams) {r0 : ℝ} (hr0 : 0 < r0) : ∃ C : ℝ, 1 ≤ C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar + r0 ≤ x →
      DifferentiableAt ℝ (deriv (deriv (Mc P c))) x ∧
      |deriv (deriv (deriv (Mc P c))) x| ≤ C * c / (1 + x) :=
  ray_thirdOf virasoroOuterStripDatum P hr0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.ray_thirdOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ray_thirdOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.ray_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ray_third

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
