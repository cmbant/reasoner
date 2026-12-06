/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacBId1

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: geometry of `s` against `τ₀(u)`

* `ratio_lip`: log-Lipschitz bound `|g(x)/g(y) - 1| ≤ 2 K |x - y|` for `|g'| ≤ K g`;
* `uctM_sub_u`: `|m(s) - u| ≤ C₀/c` at the saddle (`R(s) = L`, `u = L - θ₁/c`), from the sharp error of `R`;
* `s_tau_close`: `τ₀(u) ∈ (s/2, 2s)` and `|s - τ₀(u)| ≤ K (1 + s)² |m(s) - u|`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- Log-Lipschitz bound for a positive function with `|g'| ≤ K g`. -/
lemma ratio_lip {g g' : ℝ → ℝ} {K a b x y : ℝ} (_hK : 0 ≤ K) (hg : ∀ t ∈ Icc a b, 0 < g t ∧ HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Icc a b, |g' t| ≤ K * g t) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hKd : K * |x - y| ≤ 1) :
    |g x / g y - 1| ≤ 2 * (K * |x - y|) := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun t => Real.log (g t)) (g' t / g t) t := fun t ht =>
    (hg t ht).2.log (hg t ht).1.ne'
  have hder : ∀ t ∈ Icc a b, ‖g' t / g t‖ ≤ K := by
    intro t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hg t ht).1, div_le_iff₀ (hg t ht).1]
    exact hb t ht
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => Real.log (g t))
    (f' := fun t => g' t / g t) (fun t ht => (hd t ht).hasDerivWithinAt) hder (convex_Icc a b) hy hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  have hgx := (hg x hx).1
  have hgy := (hg y hy).1
  have e : g x / g y = Real.exp (Real.log (g x) - Real.log (g y)) := by
    rw [Real.exp_sub, Real.exp_log hgx, Real.exp_log hgy]
  rw [e]
  have h1 : |Real.log (g x) - Real.log (g y)| ≤ K * |x - y| := hlip
  have := Real.abs_exp_sub_one_le (x := Real.log (g x) - Real.log (g y)) (h1.trans hKd)
  linarith only [this, h1]

/-- `|m(s) - u| ≤ C₀/c` at the saddle. -/
lemma uctM_sub_u (kind : StripKernelChoice) {K4 τa : ℝ} (hK4 : 1 ≤ K4) (hτa : 0 < τa) :
    ∃ C0 c₀ : ℝ, 0 ≤ C0 ∧ 16 ≤ c₀ ∧ ∀ {ε c α L s : ℝ}, Zp kind K4 ε c α → c₀ ≤ c → τa ≤ s → farRK kind K4 ε c α s = L →
      |uctM s - (L - ctTheta1 ε / c)| ≤ C0 / c := by
  obtain ⟨D, hD0, hD⟩ := farR_err_sharp kind
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  refine ⟨D 0 * (1 + K4) * (1 + 1 / τa) + |Kθ|, 16, by have := hD0 0; positivity, le_rfl, ?_⟩
  intro ε c α L s hZ hc hs hsL
  have hc0 : 0 < c := by linarith only [hZ.hc]
  have hs0 : 0 < s := lt_of_lt_of_le hτa hs
  have h := hD hZ.hK4 hZ.hε hZ.hc hZ.hτD hZ.hK4τ hZ.hα 0 s hs0
  rw [iteratedDeriv_zero, iteratedDeriv_zero, hsL] at h
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hZ.hc]) (by norm_num)
  have hc4 : τ₁ ^ 4 = c⁻¹ := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
  have h6 : τ₁ ^ 6 ≤ τ₁ ^ 4 := pow_le_pow_of_le_one hτ₁0.le hτ₁1 (by norm_num)
  have hsi : (s ^ (0 + 1))⁻¹ ≤ 1 / τa := by
    simp only [zero_add, pow_one]; rw [one_div]; exact inv_anti₀ hτa hs
  have hθ : |ctTheta1 ε / c| ≤ |Kθ| / c := by
    rw [abs_div, abs_of_pos hc0]
    exact div_le_div_of_nonneg_right ((hKθ ε).trans (le_abs_self _)) hc0.le
  have hb : D 0 * (1 + K4) * (τ₁ ^ 4 + τ₁ ^ 6 * (s ^ (0 + 1))⁻¹) ≤ D 0 * (1 + K4) * (1 + 1 / τa) * c⁻¹ := by
    have : τ₁ ^ 4 + τ₁ ^ 6 * (s ^ (0 + 1))⁻¹ ≤ (1 + 1 / τa) * c⁻¹ := by
      rw [← hc4]
      nlinarith only [mul_le_mul h6 hsi (by positivity) (by positivity), pow_pos hτ₁0 4]
    have h0 : 0 ≤ D 0 * (1 + K4) := by have := hD0 0; positivity
    nlinarith only [mul_le_mul_of_nonneg_left this h0]
  have e : uctM s - (L - ctTheta1 ε / c) = (uctM s - L) + ctTheta1 ε / c := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm]
  have := h.trans hb
  calc _ ≤ D 0 * (1 + K4) * (1 + 1 / τa) * c⁻¹ + |Kθ| / c := add_le_add this hθ
    _ = _ := by ring


/-- Lower slope of `m` on `[a, b]`: `m' ≥ a/(1 + b²)`. -/
lemma uctM_lower_slope {a b x y : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    a / (1 + b ^ 2) * (y - x) ≤ uctM y - uctM x := by
  have hx0 : 0 < x := lt_of_lt_of_le ha hax
  have hder : ∀ z ∈ Icc x y, HasDerivAt uctM (deriv uctM z) z := fun z hz =>
    (deriv_uctM_eq (lt_of_lt_of_le hx0 hz.1) ▸ FctSym.hasDerivAt_uctM' (lt_of_lt_of_le hx0 hz.1))
  have hcont : ContinuousOn uctM (Icc x y) := fun z hz => (hder z hz).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ uctM (interior (Icc x y)) := fun z hz =>
    (hder z (interior_subset hz)).differentiableAt.differentiableWithinAt
  have hlo : ∀ z ∈ interior (Icc x y), a / (1 + b ^ 2) ≤ deriv uctM z := by
    intro z hz
    have hz' := interior_subset hz
    have hz0 : 0 < z := lt_of_lt_of_le hx0 hz'.1
    refine le_trans ?_ (deriv_uctM_ge hz0)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : a ≤ z := hax.trans hz'.1
    have h2 : z ≤ b := hz'.2.trans hyb
    nlinarith only [h1, h2, ha, hz0, mul_pos ha hz0, mul_nonneg ha.le (sq_nonneg z), mul_nonneg hz0.le (sq_nonneg b),
      sq_nonneg (b - z), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg b), mul_nonneg (sub_nonneg.2 h2) hz0.le,
      mul_nonneg ha.le (sub_nonneg.2 (pow_le_pow_left₀ hz0.le h2 2)), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg z)]
  exact (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv hcont hdiff hlo x (left_mem_Icc.2 hxy) y
    (right_mem_Icc.2 hxy) hxy

/-- `τ₀(u)` is within `O((1+s)² δ)` of `s` when `|m(s) - u| ≤ δ`. -/
lemma s_tau_close (_kind : StripKernelChoice) {τa : ℝ} (hτa : 0 < τa) :
    ∃ K1 δ0 : ℝ, 0 < K1 ∧ 0 < δ0 ∧ ∀ {s u δ : ℝ}, τa ≤ s → 0 < u → |uctM s - u| ≤ δ → δ ≤ δ0 →
      s / 2 < tau0 u ∧ tau0 u < 2 * s ∧ |s - tau0 u| ≤ K1 * (1 + s) ^ 2 * δ := by
  refine ⟨8 / τa, τa ^ 2 / (8 * (1 + 4 * τa ^ 2)), by positivity, by positivity, ?_⟩
  intro s u δ hs hu hδ hδ0
  have hs0 : 0 < s := lt_of_lt_of_le hτa hs
  have hτ := tau0_pos hu
  have hmτ : uctM (tau0 u) = u := ceEll_tau0 hu
  have hmono := uctM_strictMonoOn.monotoneOn
  -- the gaps
  have g1 : s / (1 + (2 * s) ^ 2) * (2 * s - s) ≤ uctM (2 * s) - uctM s :=
    uctM_lower_slope hs0 le_rfl (by linarith only [hs0]) le_rfl
  have g2 : s / 2 / (1 + s ^ 2) * (s - s / 2) ≤ uctM s - uctM (s / 2) :=
    uctM_lower_slope (by positivity) le_rfl (by linarith only [hs0]) le_rfl
  have hm1 : τa ^ 2 / (4 * (1 + 4 * τa ^ 2)) ≤ s ^ 2 / (4 * (1 + 4 * s ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [sq_nonneg τa, sq_nonneg s, pow_le_pow_left₀ hτa.le hs 2, mul_nonneg (sq_nonneg τa) (sq_nonneg s)]
  have hg1 : s ^ 2 / (4 * (1 + 4 * s ^ 2)) ≤ uctM (2 * s) - uctM s := by
    refine le_trans ?_ g1
    rw [show s / (1 + (2 * s) ^ 2) * (2 * s - s) = s ^ 2 / (1 + 4 * s ^ 2) by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [sq_nonneg s, pow_pos hs0 4]
  have hg2 : s ^ 2 / (4 * (1 + 4 * s ^ 2)) ≤ uctM s - uctM (s / 2) := by
    refine le_trans ?_ g2
    rw [show s / 2 / (1 + s ^ 2) * (s - s / 2) = s ^ 2 / (4 * (1 + s ^ 2)) by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [sq_nonneg s, pow_pos hs0 4]
  have hδ1 : δ < τa ^ 2 / (4 * (1 + 4 * τa ^ 2)) := by
    have : τa ^ 2 / (8 * (1 + 4 * τa ^ 2)) < τa ^ 2 / (4 * (1 + 4 * τa ^ 2)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [sq_nonneg τa, pow_pos hτa 4]
    linarith only [hδ0, this]
  have hab := abs_le.mp hδ
  have hlow : s / 2 < tau0 u := by
    by_contra hcon
    have := hmono (show tau0 u ∈ Ioi (0 : ℝ) from hτ) (show s / 2 ∈ Ioi (0 : ℝ) from by simp; positivity) (not_lt.mp hcon)
    rw [hmτ] at this
    linarith only [this, hg2, hm1, hδ1, hab.2]
  have hupp : tau0 u < 2 * s := by
    by_contra hcon
    have := hmono (show 2 * s ∈ Ioi (0 : ℝ) from by simp; positivity) (show tau0 u ∈ Ioi (0 : ℝ) from hτ) (not_lt.mp hcon)
    rw [hmτ] at this
    linarith only [this, hg1, hm1, hδ1, hab.1]
  refine ⟨hlow, hupp, ?_⟩
  -- the slope
  have hC : 0 < s / 2 / (1 + (2 * s) ^ 2) := by positivity
  have hsl : s / 2 / (1 + (2 * s) ^ 2) * |s - tau0 u| ≤ |uctM s - u| := by
    rcases le_total (tau0 u) s with h | h
    · have := uctM_lower_slope (a := s / 2) (b := 2 * s) (x := tau0 u) (y := s) (by positivity) hlow.le h
        (by linarith only [hs0])
      rw [hmτ] at this
      rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact this.trans (le_abs_self _)
    · have := uctM_lower_slope (a := s / 2) (b := 2 * s) (x := s) (y := tau0 u) (by positivity) (by linarith only [hs0])
        h hupp.le
      rw [hmτ] at this
      rw [abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
      exact this.trans (le_abs_self _)
  have h1 : |s - tau0 u| ≤ δ / (s / 2 / (1 + (2 * s) ^ 2)) := by
    rw [le_div_iff₀ hC]; nlinarith only [hsl, hδ, hC]
  refine h1.trans ?_
  rw [div_le_iff₀ hC]
  have e : δ = (s / 2 / (1 + (2 * s) ^ 2)) * (δ * (2 * (1 + (2 * s) ^ 2) / s)) := by field_simp
  have hK : 2 * (1 + (2 * s) ^ 2) / s ≤ 8 / τa * (1 + s) ^ 2 := by
    rw [show 8 / τa * (1 + s) ^ 2 = 8 * (1 + s) ^ 2 / τa by ring, div_le_div_iff₀ hs0 hτa]
    nlinarith only [hτa, hs, hs0, mul_nonneg hs0.le (sq_nonneg s), mul_nonneg (sub_nonneg.2 hs) (sq_nonneg s),
      mul_nonneg (sub_nonneg.2 hs) hs0.le, mul_nonneg (sub_nonneg.2 hs) (sq_nonneg (1 + s))]
  have hδ0' : 0 ≤ δ := (abs_nonneg _).trans hδ
  calc δ = (s / 2 / (1 + (2 * s) ^ 2)) * (δ * (2 * (1 + (2 * s) ^ 2) / s)) := e
    _ ≤ (s / 2 / (1 + (2 * s) ^ 2)) * (8 / τa * (1 + s) ^ 2 * δ) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        nlinarith only [mul_le_mul_of_nonneg_left hK hδ0']
    _ = _ := by ring

/-- info: 'FormalResearch.SignUncertainty.s_tau_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s_tau_close

/-- info: 'FormalResearch.SignUncertainty.uctM_sub_u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uctM_sub_u

end FormalResearch.SignUncertainty
