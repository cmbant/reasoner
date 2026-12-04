module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Quantile

/-!
# FIVE-U package E1, the weighted `M_c` bounds on the ray `x ≥ ξ_* + r_0` (Lemma C11 (1), proof of C12 (1))

For `x ≥ ξ_* + r_0` (`r_0 > 0` fixed) and `c` large: `C⁻¹ c (1 + x) ≤ M_c'(x) ≤ C c (1 + x)` and `|M_c''(x)| ≤ C c`.
(`ρ_U ≍ 1 + x` there, `ρ_U'` is decreasing, and `|δφ'|, |δφ''|` are bounded by `OuterS4a`.)  The third derivative bound
`|M_c'''| ≤ C c/(1 + x)` of `E1` needs `δφ'''`, which is not in the library (see the notes).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

set_option maxHeartbeats 1000000 in
/-- Weighted `M_c` bounds on the ray over an `OuterStripDatum` (`cts:upper-design`, `ctu:strip`);
`T_l = 3 k_tip/2 + 4/3` bounds `ρ_U(ξ_* + r) ≤ T_l (1 + r)`. -/
theorem ray_boundsOf (D : OuterStripDatum) (P : CutoffParams) {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar + r0 ≤ x →
        C⁻¹ * (c * (1 + x)) ≤ deriv (McOf D P c) x ∧ deriv (McOf D P c) x ≤ C * (c * (1 + x)) ∧
          |deriv (deriv (McOf D P c)) x| ≤ C * c := by
  obtain ⟨C4, hC4, h4⟩ := outerS4aOf D
  have hk := kTip_pos
  have hpi := Real.pi_pos
  have hxi := xiStar_pos
  set m : ℝ := min r0 1 with hm
  have hm0 : 0 < m := lt_min hr0 one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  set q0 : ℝ := 4 / 3 * (r0 / (1 + r0)) with hq0
  have hq00 : 0 < q0 := by positivity
  set Kl : ℝ := 3 * kTip / 2 + 4 / 3 with hKl
  have hKl0 : 0 < Kl := by positivity
  set Pd : ℝ := rhoUDeriv (xiStar + r0) with hPd
  have hPd0 : 0 < Pd := by have := rhoUDeriv_ge (y := xiStar + r0) (by linarith); linarith
  set C : ℝ := max (max (4 * (1 + xiStar) / q0) (3 * Kl / 4)) (max (Pd / 2 + 1) 1) with hC
  have hC1 : 1 ≤ C := (le_max_right _ _).trans' (le_max_right _ _)
  set c1 : ℝ := max (max (max (2 * C4 * m ^ (-(1 : ℝ) / 2) / (π * q0)) (C4 * m ^ (-(3 : ℝ) / 2) / (2 * π))) ((16 * P.Kδ) ^ 2 + 1)) 1 with hc1
  refine ⟨C, hC1, c1, le_max_right _ _, fun c hc x hx => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hc)
  have hcA : 2 * C4 * m ^ (-(1 : ℝ) / 2) / (π * q0) ≤ c :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hcB : C4 * m ^ (-(3 : ℝ) / 2) / (2 * π) ≤ c :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hKd := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hxs : xiStar < x := by linarith
  set r := x - xiStar with hr
  have hrr0 : r0 ≤ r := by rw [hr]; linarith
  have hrpos : 0 < r := lt_of_lt_of_le hr0 hrr0
  -- ρ_U
  have hρlo : q0 * (1 + r) ≤ rhoU x := by
    have h1 := rhoU_ge_lin hxs.le
    have h2 : q0 * (1 + r) ≤ 4 / 3 * r := by
      rw [hq0]
      have : r0 / (1 + r0) * (1 + r) ≤ r := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    linarith
  have hρup : rhoU x ≤ Kl * (1 + r) := by
    have := rhoU_le_linear (r := r) hrpos.le
    rw [show xiStar + r = x by rw [hr]; ring] at this
    exact this
  -- phase bounds
  have hmin : m ≤ min (x - xiStar) 1 := le_min (by rw [hm]; exact (min_le_left _ _).trans hrr0) hm1
  have hmin0 : 0 < min (x - xiStar) 1 := lt_min hrpos one_pos
  obtain ⟨h41, h42⟩ := h4 (delta P c) (delta_pos P hc1') (delta_lt_quarter P hcK) x hxs
  have hE : Real.exp (-(D.decayRateX * x)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 < x := hxi.trans hxs
    have := D.hDecayRateX_pos
    nlinarith
  have hE0 := Real.exp_pos (-(D.decayRateX * x))
  have hd1 : |deriv (D.dphi (delta P c)) x| ≤ C4 * m ^ (-(1 : ℝ) / 2) := by
    have h1 : (min (x - xiStar) 1) ^ (-(1 : ℝ) / 2) ≤ m ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hm0 hmin (by norm_num)
    calc |deriv (D.dphi (delta P c)) x| ≤ C4 * (min (x - xiStar) 1) ^ (-(1 : ℝ) / 2) * Real.exp (-(D.decayRateX * x)) := h41
      _ ≤ C4 * (min (x - xiStar) 1) ^ (-(1 : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ C4 * m ^ (-(1 : ℝ) / 2) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 hC4.le
  have hd2 : |deriv (deriv (D.dphi (delta P c))) x| ≤ C4 * m ^ (-(3 : ℝ) / 2) := by
    have h1 : (min (x - xiStar) 1) ^ (-(3 : ℝ) / 2) ≤ m ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hm0 hmin (by norm_num)
    calc |deriv (deriv (D.dphi (delta P c))) x|
        ≤ C4 * (min (x - xiStar) 1) ^ (-(3 : ℝ) / 2) * Real.exp (-(D.decayRateX * x)) := h42
      _ ≤ C4 * (min (x - xiStar) 1) ^ (-(3 : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ C4 * m ^ (-(3 : ℝ) / 2) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 hC4.le
  have hρ0 : 0 < rhoU x := rhoU_pos hxs
  have hq1 : |deriv (D.dphi (delta P c)) x / (2 * π)| ≤ c * rhoU x / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_le_iff₀ (by positivity)]
    have h1 : 2 * C4 * m ^ (-(1 : ℝ) / 2) ≤ c * (π * q0) := by
      rw [div_le_iff₀ (by positivity)] at hcA; exact hcA
    have h2 : q0 ≤ rhoU x := by
      have := le_mul_of_one_le_right hq00.le (by linarith : (1 : ℝ) ≤ 1 + r)
      linarith only [this, hρlo]
    have h3 : c * (π * q0) ≤ c * (π * rhoU x) := by
      apply mul_le_mul_of_nonneg_left _ hc0.le
      exact mul_le_mul_of_nonneg_left h2 hpi.le
    linarith only [hd1, h1, h3]
  have hq2 : |deriv (deriv (D.dphi (delta P c))) x / (2 * π)| ≤ c := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hcB
    linarith only [hcB, hd2]
  have hρ' : rhoUDeriv x ≤ Pd := by
    rcases hrr0.eq_or_lt with h | h
    · have : x = xiStar + r0 := by linarith
      rw [this]
    · have := rhoUDeriv_strictAntiOn (show xiStar < xiStar + r0 by linarith)
        (show xiStar < x by linarith) (by linarith : xiStar + r0 < x)
      exact this.le
  have hρ'0 : 0 < rhoUDeriv x := by have := rhoUDeriv_ge hxs; linarith
  have a1 := abs_le.mp hq1
  have a2 := abs_le.mp hq2
  rw [deriv_McOf D P c hxs, deriv_deriv_McOf D P c hxs]
  have h1x : 0 < 1 + x := by linarith only [hxi, hxs]
  have e1 : 1 + r ≤ 1 + x := by rw [hr]; linarith
  have e2 : 1 + x ≤ (1 + xiStar) * (1 + r) := by rw [hr]; nlinarith
  have hCq : 4 * (1 + xiStar) / q0 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCl : 3 * Kl / 4 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCp : Pd / 2 + 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · have hC' : C⁻¹ ≤ q0 / (4 * (1 + xiStar)) := by
      have := inv_anti₀ (by positivity) hCq
      rwa [inv_div] at this
    have h1 : q0 / (4 * (1 + xiStar)) * (c * (1 + x)) ≤ c * q0 * (1 + r) / 4 := by
      have h2 : (1 + x) / (1 + xiStar) ≤ 1 + r := by
        rw [div_le_iff₀ (by positivity)]; linarith only [e2]
      calc q0 / (4 * (1 + xiStar)) * (c * (1 + x)) = (c * q0 / 4) * ((1 + x) / (1 + xiStar)) := by
            field_simp
        _ ≤ (c * q0 / 4) * (1 + r) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = c * q0 * (1 + r) / 4 := by ring
    have h3 : c * q0 * (1 + r) / 4 ≤ c * rhoU x / 4 := by
      have := mul_le_mul_of_nonneg_left hρlo hc0.le
      linarith only [this]
    calc C⁻¹ * (c * (1 + x)) ≤ q0 / (4 * (1 + xiStar)) * (c * (1 + x)) :=
          mul_le_mul_of_nonneg_right hC' (mul_pos hc0 h1x).le
      _ ≤ c * rhoU x / 4 := h1.trans h3
      _ ≤ c * rhoU x / 2 + deriv (D.dphi (delta P c)) x / (2 * π) := by linarith only [a1.1]
  · have h1 : c * rhoU x ≤ c * (Kl * (1 + x)) := by
      apply mul_le_mul_of_nonneg_left _ hc0.le
      calc rhoU x ≤ Kl * (1 + r) := hρup
        _ ≤ Kl * (1 + x) := mul_le_mul_of_nonneg_left e1 hKl0.le
    have h2 : 3 * Kl / 4 * (c * (1 + x)) ≤ C * (c * (1 + x)) :=
      mul_le_mul_of_nonneg_right hCl (mul_pos hc0 h1x).le
    calc c * rhoU x / 2 + deriv (D.dphi (delta P c)) x / (2 * π) ≤ 3 / 4 * (c * rhoU x) := by
          linarith only [a1.2]
      _ ≤ 3 / 4 * (c * (Kl * (1 + x))) := by linarith only [h1]
      _ = 3 * Kl / 4 * (c * (1 + x)) := by ring
      _ ≤ C * (c * (1 + x)) := h2
  · have h1 : c * rhoUDeriv x ≤ c * Pd := mul_le_mul_of_nonneg_left hρ' hc0.le
    have h2 : (Pd / 2 + 1) * c ≤ C * c := mul_le_mul_of_nonneg_right hCp hc0.le
    have h3 : 0 ≤ c * rhoUDeriv x := by positivity
    rw [abs_le]
    constructor
    · linarith only [a2.1, h1, h2, h3, hPd0, hc0, mul_pos hc0 hPd0]
    · linarith only [a2.2, h1, h2, h3]

/-- Weighted `M_c` bounds on the ray (see the module docstring); `T_l = 3 k_tip/2 + 4/3` bounds `ρ_U(ξ_* + r) ≤ T_l (1 + r)`. -/
theorem ray_bounds (P : CutoffParams) {r0 : ℝ} (hr0 : 0 < r0) : ∃ C : ℝ, 1 ≤ C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar + r0 ≤ x →
      C⁻¹ * (c * (1 + x)) ≤ deriv (Mc P c) x ∧ deriv (Mc P c) x ≤ C * (c * (1 + x)) ∧
        |deriv (deriv (Mc P c)) x| ≤ C * c :=
  ray_boundsOf virasoroOuterStripDatum P hr0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.ray_boundsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ray_boundsOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.ray_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ray_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
