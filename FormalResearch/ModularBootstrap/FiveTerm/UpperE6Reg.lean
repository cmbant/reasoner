module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Scale

/-!
# FIVE-U package E6, step F2e: the radius of the taper grows with its index

`tilde_log_deriv`: for `ν_0 ≤ k_tip/10` and `c` large, every `a ≥ 1` has `χ̃_a > ξ_*` and
`χ̃'(a) ≤ C_x (χ̃_a - ξ_*)/a` (the logarithmic derivative of `χ̃ - ξ_*` is `O(1/a)`).

* `a ≤ 2N_split`: `χ̃' ≤ (1 + 2C) (χ^sh)'` (`taper_deriv`), `a (χ^sh)' ≤ K ε(a)` (`chiSh_sizes`) and
  `ε(a) ≤ K_r (χ̃_a - ξ_*)` (`rtilde_lower`, applied with `τ̂(χ̃_a) = S(a) ≥ ε/100`);
* `a > 2N_split`: `χ̃ = χ^sh` and `quantile_clauses` give `(χ^sh)' ≤ 16 (χ^sh - ξ_*)/a`.

Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 OuterStrip FormalResearch.ModularBootstrap.Upper.Comb

theorem tilde_log_deriv (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Cx c1 : ℝ, 0 ≤ Cx ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → xiStar < chiTilde P c a ∧
      deriv (chiTilde P c) a ≤ Cx * (chiTilde P c a - xiStar) / a := by
  obtain ⟨Cd, hCd, c1d, hc1d, hd⟩ := taper_deriv P hν
  obtain ⟨B, Kw, hB, hKw, c1T, hc1T, hT⟩ := tilde_derivs P hν
  obtain ⟨c1R, hc1R, hR⟩ := S_range P
  obtain ⟨Kr, hKr, c1r, hc1r, hrl⟩ := rtilde_lower P
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiSh_sizes P
  obtain ⟨c1q, hc1q, hq⟩ := quantile_clauses P
  obtain ⟨c1j, hc1j, hjet⟩ := chiSh_jet P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  set Cx : ℝ := 16 + (1 + 2 * Cd) * K * Kr with hCx
  have hCx0' : 0 ≤ Cx := by
    have : 0 ≤ (1 + 2 * Cd) * K * Kr := by
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * Cd) (by linarith : (0 : ℝ) ≤ K)) (by linarith : (0 : ℝ) ≤ Kr)
      exact this
    rw [hCx]; linarith
  refine ⟨Cx, max (max (max c1d c1T) (max c1R c1r)) (max (max c1x c1q) (max c1j (2 / P.ν0))), hCx0', ?_, fun c hc a ha => ?_⟩
  · exact le_trans hc1d (le_trans ((le_max_left _ _).trans (le_max_left _ _)) (le_max_left _ _))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcd, hcT⟩, hcR, hcr⟩, ⟨hcx, hcq⟩, hcj, hcN⟩ := hc
  have hc0 : 0 < c := by linarith [hc1d]
  have hc1 : 1 ≤ c := by linarith [hc1d]
  have hNge := nsplit_ge P hcN
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  set N : ℝ := (Nsplit P c : ℝ) with hN
  have h2N : 2 * N ≤ kTip / 5 * c := by nlinarith only [hNle, hν, hc0]
  have ha0 : 0 < a := by linarith
  have hK0' : 0 ≤ K := by linarith
  have hCx0 : 0 ≤ Cx := by rw [hCx]; positivity
  have hCx16 : 16 ≤ Cx := by
    have : 0 ≤ (1 + 2 * Cd) * K * Kr := by positivity
    rw [hCx]; linarith
  by_cases h : a ≤ 2 * N
  · obtain ⟨t1, t2, t3, -, -, hav⟩ := hT c hcT
    obtain ⟨hlo, hhi, hτ, -⟩ := hav a ha h
    have hxi : xiStar < chiTilde P c a := by
      have : 0 < Kw / c := by positivity
      linarith
    refine ⟨hxi, ?_⟩
    obtain ⟨-, hratio, -, -⟩ := hd c hcd a ha h
    have hjet' := hjet c hcj a (by linarith)
    have hders : deriv (chiSh P c) a = xj1 P c a := hjet'.1.deriv
    have hx0 : 0 < xj1 P c a := by
      have := (hsz c hcx a ha (by nlinarith only [h, h2N, hk, hc0])).2.2.2.2.2.1
      exact this
    obtain ⟨-, -, -, -, -, -, -, hxa, -, -⟩ := hsz c hcx a ha (by nlinarith only [h, h2N, hk, hc0])
    have hS := (hR c hcR a ha (by nlinarith only [h, h2N, hk, hc0])).2.2.1
    have hε : epsA c a ≤ Kr * (chiTilde P c a - xiStar) := by
      refine hrl c hcr a _ ha hxi hhi ?_
      rw [hτ]; exact hS
    -- the ratio bound
    have hp1 : a ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
    have hp2 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have hp3 : a ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
    have hp4 : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
    have hp5 : 0 ≤ a ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg ha0.le _
    have hbd : |deriv (chiTilde P c) a / deriv (chiSh P c) a - 1| ≤ 2 * Cd := by
      refine hratio.trans ?_
      have : a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ 2 := by
        nlinarith only [hp1, hp2, hp3, hp4, hp5, mul_le_mul hp2 hp3 hp5 zero_le_one]
      nlinarith only [mul_le_mul_of_nonneg_left this hCd.le]
    rw [hders] at hbd
    have hup : deriv (chiTilde P c) a ≤ (1 + 2 * Cd) * xj1 P c a := by
      have := (abs_le.mp hbd).2
      rw [div_sub_one hx0.ne', div_le_iff₀ hx0] at this
      · have h1 : deriv (chiTilde P c) a - xj1 P c a ≤ 2 * Cd * xj1 P c a := this
        linarith
    rw [le_div_iff₀ ha0]
    have h3 : a * xj1 P c a ≤ K * epsA c a := hxa
    have h4 : deriv (chiTilde P c) a * a ≤ (1 + 2 * Cd) * (a * xj1 P c a) := by
      nlinarith only [mul_le_mul_of_nonneg_right hup ha0.le]
    have h5 : (1 + 2 * Cd) * (a * xj1 P c a) ≤ (1 + 2 * Cd) * (K * epsA c a) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : (1 + 2 * Cd) * (K * epsA c a) ≤ (1 + 2 * Cd) * (K * (Kr * (chiTilde P c a - xiStar))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε hK0') (by positivity)
    have h7 : 0 ≤ chiTilde P c a - xiStar := by linarith
    have : (1 + 2 * Cd) * (K * (Kr * (chiTilde P c a - xiStar))) ≤ Cx * (chiTilde P c a - xiStar) := by
      rw [hCx]
      nlinarith only [h7, mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1 + 2 * Cd) (by linarith : 0 ≤ K)) (by linarith : 0 ≤ Kr)]
    linarith only [h4, h5, h6, this]
  · have h2 := not_le.mp h
    have heq : chiTilde P c =ᶠ[𝓝 a] chiSh P c := by
      filter_upwards [Ioi_mem_nhds h2] with x hx
      unfold chiTilde
      rw [if_neg (not_le.mpr hx)]
    have hca : chiTilde P c a = chiSh P c a := heq.eq_of_nhds
    have hdd : deriv (chiTilde P c) a = xj1 P c a := by
      rw [heq.deriv_eq]; exact (hjet c hcj a (by linarith)).1.deriv
    obtain ⟨hlt, -⟩ := chiSh_spec P hc0 ha
    obtain ⟨-, -, -, -, h5, -⟩ := hq c hcq a ha
    refine ⟨by rw [hca]; exact hlt, ?_⟩
    rw [hdd, hca]
    have hρ : 0 < chiSh P c a - xiStar := sub_pos.mpr hlt
    have e : 1 / (deriv (Mc P c) (chiSh P c a) * (chiSh P c a - xiStar)) = xj1 P c a / (chiSh P c a - xiStar) := by
      unfold xj1; rw [one_div, mul_inv, div_eq_mul_inv]
    rw [e, div_le_div_iff₀ hρ ha0] at h5
    rw [le_div_iff₀ ha0]
    nlinarith only [h5, hCx16, hρ]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tilde_log_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tilde_log_deriv

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
