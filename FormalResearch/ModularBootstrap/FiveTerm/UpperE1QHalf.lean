module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Ray3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Cut

/-!
# FIVE-U package E1, the shifted quantiles slightly below `a = 1` (Lemma C11 (1), taper derivative clauses)

The derivative clauses of the taper are two-sided derivatives at `a = 1`, so the quantile curve must be smooth on a
neighbourhood of `[1, ∞)`.  `rc_quantile`: for `c` large and every `a ≥ 3/4`, `c (χ^sh_a - ξ_*) ≥ R_0`;
`Mc_pos_quantile`: then `M_c'(χ^sh_a) ≥ c ρ_U(χ^sh_a)/4 > 0`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- For an arbitrary `OuterStripDatum`, every `a ≥ 3/4` and `c` large: `c (χ^sh_a - ξ_*) ≥ R_0`
(`cts:upper-design`, `ctu:strip`). -/
lemma rc_quantileOf (D : OuterStripDatum) (P : CutoffParams) (R0 : ℝ) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 3 / 4 ≤ a →
      xiStar < chiShOf D P c a ∧ McOf D P c (chiShOf D P c a) = a - 1 / 4 ∧
        R0 ≤ c * (chiShOf D P c a - xiStar) := by
  obtain ⟨C1, hC1, hs⟩ := dphiOf_abs_le_sqrt D
  obtain ⟨c2, hc2, hrc⟩ := rc_large R0
  have hpi := Real.pi_pos
  set s1 : ℝ := π / (4 * C1) with hs1
  have hs10 : 0 < s1 := by positivity
  refine ⟨max (max c2 ((8 * P.Kδ) ^ 2 + 1)) (max R0 1 / s1 ^ 2 + 1), ?_, fun c hc a ha => ?_⟩
  · have := P.Kδ_pos
    refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    nlinarith [sq_nonneg (8 * P.Kδ)]
  have hcc2 : c2 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcK : (8 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcR : max R0 1 / s1 ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hK := P.Kδ_pos
  have hc1 : 1 ≤ c := by nlinarith [sq_nonneg (8 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_nonneg P hc1
  have hδ1 : delta P c ≤ 1 := (delta_le_quarter P hcK).trans (by norm_num)
  obtain ⟨hlt, hM, -⟩ := chiShOf_spec_half D P (a := a) hc0 (by linarith)
  refine ⟨hlt, hM, ?_⟩
  set x := chiShOf D P c a with hx
  set r := x - xiStar with hr
  have hr0 : 0 < r := sub_pos.mpr hlt
  by_cases hbig : s1 ≤ √r
  · have h1 : s1 ^ 2 ≤ r := by
      have := pow_le_pow_left₀ hs10.le hbig 2
      rwa [Real.sq_sqrt hr0.le] at this
    have h2 : max R0 1 / s1 ^ 2 ≤ c := by linarith
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : c * s1 ^ 2 ≤ c * r := mul_le_mul_of_nonneg_left h1 hc0.le
    linarith [le_max_left R0 1]
  · push Not at hbig
    have h5 := hs (delta P c) x hδ0 hδ1 hlt
    have h6 : |D.dphi (delta P c) x| < π / 4 := by
      calc |D.dphi (delta P c) x| ≤ C1 * √r := h5
        _ < C1 * s1 := mul_lt_mul_of_pos_left hbig hC1
        _ = π / 4 := by rw [hs1]; field_simp
    have h7 : D.dphi (delta P c) x / (2 * π) < 1 / 8 := by
      have := (abs_lt.mp h6).2
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hMc : c * cumulN x + D.dphi (delta P c) x / (2 * π) = a - 1 / 4 := hM
    exact hrc c hcc2 x hlt (by linarith)

/-- For every `a ≥ 3/4` and `c` large, `c (χ^sh_a - ξ_*) ≥ R_0`. -/
lemma rc_quantile (P : CutoffParams) (R0 : ℝ) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 3 / 4 ≤ a →
    xiStar < chiSh P c a ∧ Mc P c (chiSh P c a) = a - 1 / 4 ∧ R0 ≤ c * (chiSh P c a - xiStar) :=
  rc_quantileOf virasoroOuterStripDatum P R0

/-- For an arbitrary `OuterStripDatum`, `c` large and `a ≥ 3/4`: `M_c'(χ^sh_a) ≥ c ρ_U(χ^sh_a)/4 > 0`
(`cts:upper-design`, `ctu:strip`). -/
lemma McOf_pos_quantile (D : OuterStripDatum) (P : CutoffParams) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 3 / 4 ≤ a →
      xiStar < chiShOf D P c a ∧ McOf D P c (chiShOf D P c a) = a - 1 / 4 ∧
        c * rhoU (chiShOf D P c a) / 4 ≤ deriv (McOf D P c) (chiShOf D P c a) ∧
        0 < deriv (McOf D P c) (chiShOf D P c a) := by
  obtain ⟨C4, hC4, h4⟩ := outerS4aOf D
  have hk := kTip_pos
  have hpi := Real.pi_pos
  set R0 : ℝ := max (2 * C4 / (3 * π * kTip)) (max (3 * C4 / (2 * π))
        (4 * (3 * kTip + 4 / 3) * C4 / (9 * π * kTip ^ 2))) with hR0
  obtain ⟨c1, hc1, hq⟩ := rc_quantileOf D P R0
  refine ⟨max (max c1 ((16 * P.Kδ) ^ 2 + 1)) R0, ?_, fun c hc a ha => ?_⟩
  · exact le_trans hc1 ((le_max_left _ _).trans (le_max_left _ _))
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcR : R0 ≤ c := (le_max_right _ _).trans hc
  have hK := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  obtain ⟨hlt, hM, hrc⟩ := hq c hcc1 a ha
  obtain ⟨b1, -, -, -⟩ := McOf_derivs_compare D P hc0 hlt (delta_pos P hc1') (delta_lt_quarter P hcK) hC4 h4 hrc hcR
  have hρ := rhoU_pos hlt
  exact ⟨hlt, hM, b1, lt_of_lt_of_le (by positivity) b1⟩

/-- For `c` large and `a ≥ 3/4`: `M_c'(χ^sh_a) ≥ c ρ_U(χ^sh_a)/4 > 0`. -/
lemma Mc_pos_quantile (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 3 / 4 ≤ a →
    xiStar < chiSh P c a ∧ Mc P c (chiSh P c a) = a - 1 / 4 ∧
      c * rhoU (chiSh P c a) / 4 ≤ deriv (Mc P c) (chiSh P c a) ∧ 0 < deriv (Mc P c) (chiSh P c a) :=
  McOf_pos_quantile virasoroOuterStripDatum P

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
