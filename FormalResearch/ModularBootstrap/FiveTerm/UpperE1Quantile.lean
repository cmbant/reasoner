module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Rho

/-!
# FIVE-U package E1, the shifted quantiles `χ^sh_a` (Lemma C11 (1), first block of `E1`)

For `a ≥ 1` and `c'` large, at `x = χ^sh_a`: `M_c(x) = a - 1/4`, `M_c'' (x) > 0`, `M_c'(x)/(c' ρ_U(x)) ∈ [1/4, 3/4]`,
`1/(M_c'(x) (x - ξ_*)) ≤ 16/a` and `|M_c''|/(M_c')² ≤ 16/a` (`quantile_clauses`; TeX: "Since `|δφ'|/(c'ρ_U) ≤ C/(c' r_a)
= o(1)` ... so `M_c'' > 0`", `cts:upper-design` (1)), and `1/M_c'(χ^sh_1) ≤ C λ` (`first_site_slope`).
Class: proved.  The constants are absolute (they do not depend on `ν_0, K_δ`); only the threshold depends on `K_δ`.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

lemma delta_pos (P : CutoffParams) {c : ℝ} (hc : 1 < c) : 0 < delta P c := by
  unfold delta
  have := P.Kδ_pos
  have h1 : 0 < Real.log c := Real.log_pos hc
  have h2 : 0 < c ^ (-1 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  positivity

lemma delta_lt_quarter (P : CutoffParams) {c : ℝ} (hc : (16 * P.Kδ) ^ 2 + 1 ≤ c) : delta P c < 1 / 4 := by
  have hK := P.Kδ_pos
  have hc1 : 1 ≤ c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have := delta_le P hc1
  refine lt_of_le_of_lt this ?_
  have hc0 : 0 < c := by linarith
  have hs : 16 * P.Kδ ≤ √c := by
    apply Real.le_sqrt_of_sq_le; linarith
  have hsq : 0 < √c := Real.sqrt_pos.mpr hc0
  rw [div_lt_iff₀ hsq]; nlinarith

/-- The `M_c'`, `M_c''` comparison with `c ρ_U`, `c ρ_U'` over an `OuterStripDatum` at a point `x > ξ_*` with
`c (x - ξ_*) ≥ R_0` (`R_0` explicit in `C_4`, `k_tip`) and `c ≥ R_0` (`cts:upper-design`, `ctu:strip`). -/
lemma McOf_derivs_compare (D : OuterStripDatum) (P : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x)
    (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1 / 4) {C4 : ℝ} (hC4 : 0 < C4)
    (h4 : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x : ℝ, xiStar < x →
      |deriv (D.dphi δ) x| ≤ C4 * (min (x - xiStar) 1) ^ (-(1 : ℝ) / 2) * Real.exp (-(D.decayRateX * x)) ∧
      |deriv (deriv (D.dphi δ)) x| ≤ C4 * (min (x - xiStar) 1) ^ (-(3 : ℝ) / 2) * Real.exp (-(D.decayRateX * x)))
    (hR : max (2 * C4 / (3 * π * kTip)) (max (3 * C4 / (2 * π))
        (4 * (3 * kTip + 4 / 3) * C4 / (9 * π * kTip ^ 2))) ≤ c * (x - xiStar))
    (hRc : max (2 * C4 / (3 * π * kTip)) (max (3 * C4 / (2 * π))
        (4 * (3 * kTip + 4 / 3) * C4 / (9 * π * kTip ^ 2))) ≤ c) :
    c * rhoU x / 4 ≤ deriv (McOf D P c) x ∧ deriv (McOf D P c) x ≤ 3 * (c * rhoU x) / 4 ∧
      c * rhoUDeriv x / 4 ≤ deriv (deriv (McOf D P c)) x ∧
      deriv (deriv (McOf D P c)) x ≤ 3 * (c * rhoUDeriv x) / 4 := by
  have hk := kTip_pos
  have hpi := Real.pi_pos
  set r := x - xiStar with hr
  have hr0 : 0 < r := sub_pos.mpr hx
  have hρ := rhoU_pos hx
  have hρ' := rhoUDeriv_ge hx
  obtain ⟨h41, h42⟩ := h4 (delta P c) hδ0 hδ1 x hx
  have hE : Real.exp (-(D.decayRateX * x)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 < x := xiStar_pos.trans hx
    have := D.hDecayRateX_pos
    nlinarith
  have hE0 := Real.exp_pos (-(D.decayRateX * x))
  set Kρ := 3 * kTip + 4 / 3 with hKρ
  have hKρ0 : 0 < Kρ := by positivity
  have hRa : 2 * C4 / (3 * π * kTip) ≤ c * r := (le_max_left _ _).trans hR
  have hRb : 3 * C4 / (2 * π) ≤ c := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hRc
  have hRd : 4 * Kρ * C4 / (9 * π * kTip ^ 2) ≤ c * r :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hR
  -- the two smallness bounds
  have hd1 : |deriv (D.dphi (delta P c)) x| ≤ π / 2 * c * rhoU x := by
    by_cases h1 : r ≤ 1
    · rw [min_eq_left h1] at h41
      rw [rpow_neg_half r hr0] at h41
      have hs := Real.sqrt_pos.mpr hr0
      have hρs : 3 * kTip * √r ≤ rhoU x := rhoU_ge_sqrt hx.le
      have hss : √r * √r = r := Real.mul_self_sqrt hr0.le
      have step1 : |deriv (D.dphi (delta P c)) x| ≤ C4 / √r := by
        calc _ ≤ C4 * (1 / √r) * Real.exp (-(D.decayRateX * x)) := h41
          _ ≤ C4 * (1 / √r) * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
          _ = C4 / √r := by ring
      refine step1.trans ?_
      rw [div_le_iff₀ hs]
      have h5 : C4 ≤ 3 * π * kTip / 2 * (c * r) := by
        rw [div_le_iff₀ (by positivity)] at hRa
        nlinarith [hRa]
      have h6 : π / 2 * c * (3 * kTip * √r) * √r = 3 * π * kTip / 2 * (c * r) := by
        calc π / 2 * c * (3 * kTip * √r) * √r = 3 * π * kTip / 2 * c * (√r * √r) := by ring
          _ = _ := by rw [hss]; ring
      have h7 : π / 2 * c * (3 * kTip * √r) ≤ π / 2 * c * rhoU x :=
        mul_le_mul_of_nonneg_left hρs (by positivity)
      calc C4 ≤ 3 * π * kTip / 2 * (c * r) := h5
        _ = π / 2 * c * (3 * kTip * √r) * √r := h6.symm
        _ ≤ π / 2 * c * rhoU x * √r := mul_le_mul_of_nonneg_right h7 hs.le
    · push Not at h1
      rw [min_eq_right h1.le, Real.one_rpow] at h41
      have hl := rhoU_ge_lin hx.le
      have : 4 / 3 ≤ rhoU x := by nlinarith
      have h5 : C4 ≤ 2 * π / 3 * c := by
        rw [div_le_iff₀ (by positivity)] at hRb; nlinarith
      calc |deriv (D.dphi (delta P c)) x| ≤ C4 * 1 * Real.exp (-(D.decayRateX * x)) := h41
        _ ≤ C4 * 1 * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
        _ = C4 := by ring
        _ ≤ 2 * π / 3 * c := h5
        _ ≤ π / 2 * c * rhoU x := by nlinarith [mul_pos hpi hc]
  have hd2 : |deriv (deriv (D.dphi (delta P c))) x| ≤ π / 2 * c * rhoUDeriv x := by
    by_cases h1 : r ≤ 1
    · rw [min_eq_left h1] at h42
      rw [rpow_neg_three_half r hr0] at h42
      have hs := Real.sqrt_pos.mpr hr0
      have hss : √r * √r = r := Real.mul_self_sqrt hr0.le
      have step1 : |deriv (deriv (D.dphi (delta P c))) x| ≤ C4 / (r * √r) := by
        calc _ ≤ C4 * (1 / (r * √r)) * Real.exp (-(D.decayRateX * x)) := h42
          _ ≤ C4 * (1 / (r * √r)) * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
          _ = C4 / (r * √r) := by ring
      refine step1.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have hlow := rhoUDeriv_ge_tip hx h1
      have hup : rhoU x ≤ Kρ * √r := rhoU_le_sqrt hx.le h1
      have hKs : 0 < Kρ * √r := by positivity
      -- ρ' · (Kρ √r) ≥ 9 kTip² / 2
      have h8 : 9 * kTip ^ 2 / 2 ≤ rhoUDeriv x * (Kρ * √r) := by
        have := (div_le_iff₀ (by positivity : 0 < 2 * (Kρ * √r))).mp hlow
        nlinarith [this]
      have hA : 4 * Kρ * C4 ≤ 9 * π * kTip ^ 2 * (c * r) := by
        rw [div_le_iff₀ (by positivity)] at hRd; linarith
      have hB : π / 2 * c * r * (9 * kTip ^ 2 / 2) ≤ π / 2 * c * r * (rhoUDeriv x * (Kρ * √r)) :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
      have hC : π / 2 * c * r * (rhoUDeriv x * (Kρ * √r)) = (π / 2 * c * rhoUDeriv x * (r * √r)) * Kρ := by
        ring
      have hD : C4 * Kρ ≤ (π / 2 * c * rhoUDeriv x * (r * √r)) * Kρ := by
        rw [← hC]; linarith
      exact le_of_mul_le_mul_right hD hKρ0
    · push Not at h1
      rw [min_eq_right h1.le, Real.one_rpow] at h42
      have hρ'4 : 4 / 3 < rhoUDeriv x := hρ'
      have h5 : C4 ≤ 2 * π / 3 * c := by
        rw [div_le_iff₀ (by positivity)] at hRb; nlinarith
      calc |deriv (deriv (D.dphi (delta P c))) x| ≤ C4 * 1 * Real.exp (-(D.decayRateX * x)) := h42
        _ ≤ C4 * 1 * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
        _ = C4 := by ring
        _ ≤ 2 * π / 3 * c := h5
        _ ≤ π / 2 * c * rhoUDeriv x := by nlinarith [mul_pos hpi hc]
  have hq1 : |deriv (D.dphi (delta P c)) x / (2 * π)| ≤ c * rhoU x / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_le_iff₀ (by positivity)]
    nlinarith [hd1]
  have hq2 : |deriv (deriv (D.dphi (delta P c))) x / (2 * π)| ≤ c * rhoUDeriv x / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_le_iff₀ (by positivity)]
    nlinarith [hd2]
  rw [deriv_McOf D P c hx, deriv_deriv_McOf D P c hx]
  have a1 := abs_le.mp hq1
  have a2 := abs_le.mp hq2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The `M_c'`, `M_c''` comparison with `c ρ_U`, `c ρ_U'` at a point `x > ξ_*` with `c (x - ξ_*) ≥ R_0` (`R_0`
explicit in `C_4`, `k_tip`) and `c ≥ R_0`. -/
lemma Mc_derivs_compare (P : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x)
    (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1 / 4) {C4 : ℝ} (hC4 : 0 < C4)
    (h4 : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x : ℝ, xiStar < x →
      |deriv (dphi δ) x| ≤ C4 * (min (x - xiStar) 1) ^ (-(1 : ℝ) / 2) * Real.exp (-(π * x)) ∧
      |deriv (deriv (dphi δ)) x| ≤ C4 * (min (x - xiStar) 1) ^ (-(3 : ℝ) / 2) * Real.exp (-(π * x)))
    (hR : max (2 * C4 / (3 * π * kTip)) (max (3 * C4 / (2 * π))
        (4 * (3 * kTip + 4 / 3) * C4 / (9 * π * kTip ^ 2))) ≤ c * (x - xiStar))
    (hRc : max (2 * C4 / (3 * π * kTip)) (max (3 * C4 / (2 * π))
        (4 * (3 * kTip + 4 / 3) * C4 / (9 * π * kTip ^ 2))) ≤ c) :
    c * rhoU x / 4 ≤ deriv (Mc P c) x ∧ deriv (Mc P c) x ≤ 3 * (c * rhoU x) / 4 ∧
      c * rhoUDeriv x / 4 ≤ deriv (deriv (Mc P c)) x ∧
      deriv (deriv (Mc P c)) x ≤ 3 * (c * rhoUDeriv x) / 4 :=
  McOf_derivs_compare virasoroOuterStripDatum P hc hx hδ0 hδ1 hC4 h4 hR hRc

/-- **`E1`, first block** over an `OuterStripDatum` (Lemma C11 (1), `cts:upper-design`, `ctu:strip`): for `c` large
and every `a ≥ 1`, at `x = χ^sh_a`: `M_c(x) = a - 1/4`, `M_c''(x) > 0`, `M_c'/(c ρ_U) ∈ [1/16, 16]`,
`1/(M_c' (x - ξ_*)) ≤ 16/a`, `|M_c''|/M_c'² ≤ 16/a`.  Class: proved. -/
theorem quantile_clausesOf (D : OuterStripDatum) (P : CutoffParams) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
      McOf D P c (chiShOf D P c a) = a - 1 / 4 ∧
      0 < deriv (deriv (McOf D P c)) (chiShOf D P c a) ∧
      (16 : ℝ)⁻¹ ≤ deriv (McOf D P c) (chiShOf D P c a) / (c * rhoU (chiShOf D P c a)) ∧
      deriv (McOf D P c) (chiShOf D P c a) / (c * rhoU (chiShOf D P c a)) ≤ 16 ∧
      1 / (deriv (McOf D P c) (chiShOf D P c a) * (chiShOf D P c a - xiStar)) ≤ 16 / a ∧
      |deriv (deriv (McOf D P c)) (chiShOf D P c a)| / deriv (McOf D P c) (chiShOf D P c a) ^ 2 ≤ 16 / a := by
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_boundsOf D P
  obtain ⟨C4, hC4, h4⟩ := outerS4aOf D
  have hk := kTip_pos
  have hpi := Real.pi_pos
  set R0 : ℝ := max (2 * C4 / (3 * π * kTip)) (max (3 * C4 / (2 * π))
        (4 * (3 * kTip + 4 / 3) * C4 / (9 * π * kTip ^ 2))) with hR0
  obtain ⟨c2, hc2, hrc⟩ := rc_large R0
  refine ⟨max (max c1q ((16 * P.Kδ) ^ 2 + 1)) (max c2 R0), ?_, fun c hc a ha => ?_⟩
  · exact le_trans hc1q ((le_max_left _ _).trans (le_max_left _ _))
  have hc1 : c1q ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcc2 : c2 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcR0 : R0 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hK := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  obtain ⟨hlt, hM, hNlo, hNhi⟩ := hq c hc1 a ha
  set x := chiShOf D P c a with hx
  set r := x - xiStar with hr
  have hr0 : 0 < r := sub_pos.mpr hlt
  have hA : (3 : ℝ) / 4 * a ≤ a - 1 / 4 := by linarith
  have hcr : R0 ≤ c * r := hrc c hcc2 x hlt (by linarith)
  obtain ⟨b1, b2, b3, b4⟩ := McOf_derivs_compare D P hc0 hlt (delta_pos P hc1') (delta_lt_quarter P hcK) hC4 h4
    hcr hcR0
  have hρ := rhoU_pos hlt
  have hcρ : 0 < c * rhoU x := mul_pos hc0 hρ
  have hρ'pos : 0 < rhoUDeriv x := by have := rhoUDeriv_ge hlt; linarith
  have hd1 : 0 < deriv (McOf D P c) x := by linarith
  -- c ρ r ≥ a - 1/4
  have hcρr : a - 1 / 4 ≤ c * rhoU x * r := by
    have := cumulN_le_half_mul hlt.le
    have h2 : c * cumulN x ≤ c * ((x - xiStar) * rhoU x / 2) := mul_le_mul_of_nonneg_left this hc0.le
    nlinarith [h2, hNlo]
  have hcρ' : 0 < c * rhoUDeriv x := mul_pos hc0 hρ'pos
  refine ⟨hM, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hcρ]; linarith
  · rw [div_le_iff₀ hcρ]; linarith
  · rw [div_le_div_iff₀ (mul_pos hd1 hr0) (by linarith)]
    have h1 : (c * rhoU x / 4) * r ≤ deriv (McOf D P c) x * r := mul_le_mul_of_nonneg_right b1 hr0.le
    have h2 : (a - 1 / 4) ≤ 4 * ((c * rhoU x / 4) * r) := by linarith
    have h3 : 3 * (a / 4) ≤ a - 1 / 4 := by linarith
    nlinarith [h1, h2, h3]
  · have hpos : 0 < deriv (deriv (McOf D P c)) x := by linarith
    rw [abs_of_pos hpos, div_le_div_iff₀ (by positivity) (by linarith)]
    have hdr := rhoUDeriv_le_div hlt
    rw [← hr] at hdr
    have h5 : rhoUDeriv x * r ≤ rhoU x := by rwa [le_div_iff₀ hr0] at hdr
    have h6 : (c * rhoU x / 4) ^ 2 ≤ deriv (McOf D P c) x ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) b1
    have ha0 : 0 ≤ a := by linarith
    have cρ'0 : 0 ≤ c * rhoUDeriv x := by positivity
    have s1 : deriv (deriv (McOf D P c)) x * a ≤ (3 * (c * rhoUDeriv x) / 4) * a :=
      mul_le_mul_of_nonneg_right b4 ha0
    have s2 : (3 * (c * rhoUDeriv x) / 4) * a ≤ (c * rhoUDeriv x) * (a - 1 / 4) := by
      have := mul_le_mul_of_nonneg_left hA cρ'0
      linarith [this]
    have s3 : (c * rhoUDeriv x) * (a - 1 / 4) ≤ (c * rhoUDeriv x) * (c * rhoU x * r) :=
      mul_le_mul_of_nonneg_left hcρr cρ'0
    have s4 : (c * rhoUDeriv x) * (c * rhoU x * r) ≤ (c * rhoU x) * (c * rhoU x) := by
      have e : (c * rhoUDeriv x) * (c * rhoU x * r) = (c * rhoU x) * (c * (rhoUDeriv x * r)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left h5 hc0.le]) hcρ.le
    have s5 : (c * rhoU x) * (c * rhoU x) ≤ 16 * deriv (McOf D P c) x ^ 2 := by
      have : (c * rhoU x / 4) ^ 2 = (c * rhoU x) * (c * rhoU x) / 16 := by ring
      linarith [h6, this]
    linarith [s1, s2, s3, s4, s5]

/-- **`E1`, first block** (Lemma C11 (1), `cts:upper-design`): for `c` large and every `a ≥ 1`, at `x = χ^sh_a`
`M_c(x) = a - 1/4`, `M_c''(x) > 0`, `M_c'/(c ρ_U) ∈ [1/4, 3/4]`, `1/(M_c' (x - ξ_*)) ≤ 16/a`, `|M_c''|/M_c'² ≤ 16/a`.
The threshold depends on `K_δ`; the constant `16` is absolute.  Class: proved. -/
theorem quantile_clauses (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    Mc P c (chiSh P c a) = a - 1 / 4 ∧
    0 < deriv (deriv (Mc P c)) (chiSh P c a) ∧
    (16 : ℝ)⁻¹ ≤ deriv (Mc P c) (chiSh P c a) / (c * rhoU (chiSh P c a)) ∧
    deriv (Mc P c) (chiSh P c a) / (c * rhoU (chiSh P c a)) ≤ 16 ∧
    1 / (deriv (Mc P c) (chiSh P c a) * (chiSh P c a - xiStar)) ≤ 16 / a ∧
    |deriv (deriv (Mc P c)) (chiSh P c a)| / deriv (Mc P c) (chiSh P c a) ^ 2 ≤ 16 / a :=
  quantile_clausesOf virasoroOuterStripDatum P

lemma lambdaComb_cube {c : ℝ} (hc : 0 < c) : lambdaComb c ^ 3 = 1 / (kTip * c) ^ 2 := by
  have hk := kTip_pos
  have h0 : 0 < kTip * c := by positivity
  unfold lambdaComb
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
  have : (-(2 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -2 := by norm_num
  rw [this, Real.rpow_neg h0.le]
  norm_num

/-- **`E1`, first site slope** over an `OuterStripDatum` (`cts:upper-design`, `ctu:strip`):
`1/M_c'(χ^sh_1) ≤ C λ` (`λ = (k_tip c)^{-2/3}`).  Class: proved. -/
theorem first_site_slopeOf (D : OuterStripDatum) (P : CutoffParams) :
    ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      1 / deriv (McOf D P c) (chiShOf D P c 1) ≤ C * lam c := by
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_boundsOf D P
  obtain ⟨C4, hC4, h4⟩ := outerS4aOf D
  have hk := kTip_pos
  have hpi := Real.pi_pos
  have hC1 := c1K0_pos
  set R0 : ℝ := max (2 * C4 / (3 * π * kTip)) (max (3 * C4 / (2 * π))
        (4 * (3 * kTip + 4 / 3) * C4 / (9 * π * kTip ^ 2))) with hR0
  obtain ⟨c2, hc2, hrc⟩ := rc_large R0
  set q : ℝ := 3 / (8 * kTip * (1 + c1K0)) with hqdef
  have hq0 : 0 < q := by positivity
  set B : ℝ := max 1 (kTip ^ 2 / q) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBq : kTip ^ 2 / q ≤ B := le_max_right _ _
  refine ⟨4 / (3 * kTip) * B, by positivity,
    max (max c1q ((16 * P.Kδ) ^ 2 + 1)) (max (max c2 R0) 4), ?_, fun c hc => ?_⟩
  · exact le_trans hc1q ((le_max_left _ _).trans (le_max_left _ _))
  have hc1 : c1q ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcc2 : c2 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hc))
  have hcR0 : R0 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hc))
  have hc4 : 4 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hK := P.Kδ_pos
  have hc1' : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨hlt, hM, hNlo, hNhi⟩ := hq c hc1 1 le_rfl
  set x := chiShOf D P c 1 with hx
  set r := x - xiStar with hr
  have hr0 : 0 < r := sub_pos.mpr hlt
  have hcr : R0 ≤ c * r := hrc c hcc2 x hlt (by linarith)
  obtain ⟨b1, -, -, -⟩ := McOf_derivs_compare D P hc0 hlt (delta_pos P hc1') (delta_lt_quarter P hcK) hC4 h4
    hcr hcR0
  have hρ := rhoU_pos hlt
  have hρs : 3 * kTip * √r ≤ rhoU x := rhoU_ge_sqrt hlt.le
  -- r ≤ 1
  have hN2 : r ^ 2 / 3 ≤ cumulN x := by
    have := cumulN_ge_sq_div_three (r := r) hr0.le
    rwa [hr, add_sub_cancel] at this
  have hr1 : r ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : 1 / 3 ≤ r ^ 2 / 3 := by nlinarith
    have h2 : c * (1 / 3) ≤ c * cumulN x := mul_le_mul_of_nonneg_left (h1.trans hN2) hc0.le
    linarith
  have hs0 := Real.sqrt_pos.mpr hr0
  set s := √r with hs
  have hss : s * s = r := Real.mul_self_sqrt hr0.le
  -- lower bound on s
  have hb := (cumulN_bounds (r := r) hr0.le).2
  rw [hr, add_sub_cancel, rpow_three_halves' (by linarith)] at hb
  have hbb : cumulN x ≤ kTip * (1 + c1K0) * (r * s) := by
    have : (1 + c1K0 * r) ≤ 1 + c1K0 := by nlinarith
    calc cumulN x ≤ kTip * (r * s) * (1 + c1K0 * r) := hb
      _ ≤ kTip * (r * s) * (1 + c1K0) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have h2 : 3 / 8 ≤ kTip * (1 + c1K0) * (c * (s * s * s)) := by
    have := mul_le_mul_of_nonneg_left hbb hc0.le
    have e : r * s = s * s * s := by rw [← hss]
    rw [e] at this
    have e2 : c * (kTip * (1 + c1K0) * (s * s * s)) = kTip * (1 + c1K0) * (c * (s * s * s)) := by ring
    rw [e2] at this
    norm_num at hNlo
    linarith only [this, hNlo]
  have hcs3 : c ^ 2 * q ≤ (c * s) ^ 3 := by
    have h3 : 3 / (8 * kTip * (1 + c1K0)) ≤ c * (s * s * s) := by
      rw [div_le_iff₀ (by positivity)]; linarith only [h2]
    have h4' : c ^ 2 * (c * (s * s * s)) ≥ c ^ 2 * q := mul_le_mul_of_nonneg_left h3 (by positivity)
    have e : (c * s) ^ 3 = c ^ 2 * (c * (s * s * s)) := by ring
    rw [e]; exact h4'
  -- 1/(c s) ≤ B λ
  have hcs : 0 < c * s := by positivity
  have hlam0 : 0 < lam c := by
    unfold lam lambdaComb; positivity
  have hcube : (1 / (c * s)) ^ 3 ≤ (B * lam c) ^ 3 := by
    rw [mul_pow, show lam c = lambdaComb c from rfl, lambdaComb_cube hc0, div_pow, one_pow]
    have h5 : 1 / (c * s) ^ 3 ≤ 1 / (c ^ 2 * q) := by
      apply one_div_le_one_div_of_le (by positivity) hcs3
    refine h5.trans ?_
    have h6 : B ≤ B ^ 3 := le_self_pow₀ hB1 (by norm_num)
    have h7 : kTip ^ 2 / q ≤ B ^ 3 := hBq.trans h6
    rw [div_le_iff₀ hq0] at h7
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 := mul_le_mul_of_nonneg_right h7 (sq_nonneg c)
    linarith only [h8]
  have hle : 1 / (c * s) ≤ B * lam c :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube
  have hd : c * rhoU x / 4 ≤ deriv (McOf D P c) x := b1
  have hd0 : 0 < deriv (McOf D P c) x := by
    have : 0 < c * rhoU x := by positivity
    linarith
  calc 1 / deriv (McOf D P c) x ≤ 1 / (c * rhoU x / 4) :=
        one_div_le_one_div_of_le (by positivity) hd
    _ ≤ 1 / (c * (3 * kTip * s) / 4) := by
        apply one_div_le_one_div_of_le (by positivity)
        have := mul_le_mul_of_nonneg_left hρs hc0.le
        linarith
    _ = 4 / (3 * kTip) * (1 / (c * s)) := by field_simp
    _ ≤ 4 / (3 * kTip) * (B * lam c) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by ring

/-- **`E1`, first site slope**: `1/M_c'(χ^sh_1) ≤ C λ` (`λ = (k_tip c)^{-2/3}`).  Class: proved. -/
theorem first_site_slope (P : CutoffParams) : ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    1 / deriv (Mc P c) (chiSh P c 1) ≤ C * lam c :=
  first_site_slopeOf virasoroOuterStripDatum P

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.quantile_clausesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quantile_clausesOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.first_site_slopeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_site_slopeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.quantile_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quantile_clauses

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.first_site_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_site_slope

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
