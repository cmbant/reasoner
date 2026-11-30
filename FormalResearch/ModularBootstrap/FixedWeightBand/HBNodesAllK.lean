module

public import FormalResearch.ModularBootstrap.FixedWeightBand.HBNodes
public import FormalResearch.ModularBootstrap.Mixtures.PowLowerBound

/-!
# Hermite--Biehler node bounds for every `k` (the `P_theta_bound` of the vacuum-slack weak instance)

`hb_nodes_theta` (`HBNodes`) gives the single-`θ` node bound at the level `k₀ = 5`, with the terminal power
`(1 + t_{m₀}/R)^{k₀+1} ≥ 1/2` from `R ≥ 2(k₀+1)|t_{m₀}|`.  The weak (vacuum-slack) instance needs the bound for every
`k ≤ R/5`, where that Bernoulli bound fails for `|t_{m₀}| > 5/2`.  Here the terminal power is bounded below by an
explicit constant `exp(-(7/30)|t_{m₀}| - 7/72)` (valid for `12|t_{m₀}| ≤ R`, `k ≤ R/5`), and the rest of the argument
(the other nodes, with powers in `[0, M_pow]`) is unchanged.

* `hb_pow_tm_allk`: the terminal power bound for every `k ≤ R/5`.
* `hb_nodes_theta_allk`: `P_theta_bound` at every `k ≤ R/5` with the constant `c_{t} κ w_{m₀} - 2 M_pow C₁ W θ`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set Metric Polynomial
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FixedWeightBand

open FormalResearch.Special FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.Mixtures

/-- **Terminal power for every `k ≤ R/5`** (`12|t| ≤ R`, `t < 0`): `exp(-(7/30)|t| - 7/72) ≤ (1 + t/R)^{k+1}`. -/
lemma hb_pow_tm_allk {R t : ℝ} {k : ℕ} (ht : t < 0) (hR : 12 * (-t) ≤ R) (hk : (k : ℝ) ≤ R / 5) :
    Real.exp (-(7 / 30 : ℝ) * (-t) - 7 / 72) ≤ (1 + t / R) ^ (k + 1) := by
  have hR_pos : 0 < R := by linarith
  have hRne : R ≠ 0 := hR_pos.ne'
  set s : ℝ := -t / R with hs_def
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hR_pos.le
  have hs1 : s ≤ 1 / 12 := by rw [hs_def, div_le_iff₀ hR_pos]; linarith
  have hy : t / R = -s := by rw [hs_def]; ring
  have hRs : R * s = -t := by rw [hs_def]; field_simp
  rw [hy]
  have h1 := pow_one_add_ge_exp (y := -s) (by linarith) (k + 1)
  have hq : -s - 2 * (-s) ^ 2 ≤ 0 := by nlinarith [sq_nonneg s]
  have hn : ((k + 1 : ℕ) : ℝ) ≤ R / 5 + 1 := by push_cast; linarith
  have hmul : (R / 5 + 1) * (-s - 2 * (-s) ^ 2) ≤ ((k + 1 : ℕ) : ℝ) * (-s - 2 * (-s) ^ 2) :=
    mul_le_mul_of_nonpos_right hn hq
  have hexp : -(7 / 30 : ℝ) * (-t) - 7 / 72 ≤ (R / 5 + 1) * (-s - 2 * (-s) ^ 2) := by
    have e : (R / 5 + 1) * (-s - 2 * (-s) ^ 2) = -(R * s) / 5 - s - (2 / 5) * (R * s) * s - 2 * s ^ 2 := by
      ring
    rw [e, hRs]
    nlinarith [mul_le_mul_of_nonneg_left hs1 (show (0 : ℝ) ≤ -t by linarith),
      mul_le_mul hs1 hs1 hs0 (by norm_num : (0 : ℝ) ≤ 1 / 12)]
  exact (Real.exp_le_exp.mpr (hexp.trans hmul)).trans h1

/-- **`P_theta_bound` at every Hermite--Biehler level `k ≤ R/5`** (`hb_nodes_theta` with the terminal power
`exp(-(7/30)|t_{m₀}| - 7/72)` in place of `1/2`): for `12|t_{m₀}| ≤ R`, the node sum at `ℓ = θ (u_T - t_{m₀})`
is at least `(c_t κ_* w_{m₀} - 2 e^{M_S+1} C₁ W_top θ)(u_T - t_{m₀})`, with `c_t = exp(-(7/30)|t_{m₀}| - 7/72)`. -/
theorem hb_nodes_theta_allk (D : ShellHBData) {Ψ : ℂ → ℂ} {R_dom u_T R d θ : ℝ}
    {u_site : ℝ → ℝ}
    (hAn : AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) R_dom))
    (hsign : ∀ x ∈ Icc (-R_dom) u_T, 0 ≤ (Ψ (x : ℂ)).re)
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4)
    (htm_uT : D.tm < u_T)
    (hB2 : QuantC1MultilevelB2Holds D (shellHBQuantData D).1.1 (shellHBQuantData D).1.2.1
      (shellHBQuantData D).1.2.2 (hbZeroGapBelow D) Ψ u_T)
    (hR_S : max (D.S.sup' D.S_nonempty (fun s => |s|) + 1) 10 ≤ R)
    (hRA : R + 1 ≤ R_dom)
    (hsites : ∀ t ∈ D.S.erase D.tm, |u_site t - t| ≤ d ∧ |u_site t| ≤ R_dom ∧
      0 ≤ (Ψ (u_site t : ℂ)).re)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hℓ_lb : d ≤ θ * (u_T - D.tm))
    (hℓ_ub : θ * (u_T - D.tm) ≤ min (shellHBQuantData D).1.1 (min (hbZeroGapBelow D) 1))
    {k : ℕ} (hk0R : (k : ℝ) ≤ R / 5) (hR_tm : 12 * (-D.tm) ≤ R) :
    let M_S := D.S.sup' D.S_nonempty (fun s => |s|)
    let C1_q := (shellHBQuantData D).1.2.2
    let κ_q := (shellHBQuantData D).1.2.1
    let M_pow := Real.exp (M_S + 1);
    (Real.exp (-(7 / 30 : ℝ) * (-D.tm) - 7 / 72) * (κ_q * hbWeight D (D.tm : ℂ)) -
        2 * (M_pow * C1_q) * hbTopWeights D * θ) * (u_T - D.tm) ≤
      hbNodeSum D Ψ R (θ * (u_T - D.tm)) k := by
  intro M_S C1_q κ_q M_pow
  set ℓ := θ * (u_T - D.tm) with hℓ_def
  have hδ_le_q : (shellHBQuantData D).1.1 ≤ 1 / 4 := (shellHBQuantData D).2.2.1
  have hκ_pos : 0 < κ_q := (shellHBQuantData D).2.2.2.1
  have hC1_pos : 0 < C1_q := (shellHBQuantData D).2.2.2.2.1
  have hM_S_nn : 0 ≤ M_S := le_trans (abs_nonneg D.tm) (Finset.le_sup' (fun s => |s|) D.tm_mem)
  have hMpow_ge1 : 1 ≤ M_pow := Real.one_le_exp (by linarith)
  have hR10 : 10 ≤ R := (le_max_right _ _).trans hR_S
  have hR_pos : 0 < R := by linarith
  have hR5 : max M_S 5 ≤ R :=
    (max_le_max (by linarith : M_S ≤ M_S + 1) (by norm_num : (5 : ℝ) ≤ 10)).trans hR_S
  have hMS1R : M_S + 1 ≤ R := (le_max_left _ _).trans hR_S
  have hux : 0 ≤ u_T - D.tm := (sub_pos.mpr htm_uT).le
  have hℓ0 : 0 ≤ ℓ := mul_nonneg hθ0.le hux
  have hℓ_delta : ℓ ≤ (shellHBQuantData D).1.1 := hℓ_ub.trans (min_le_left _ _)
  have hℓ_gap : ℓ ≤ hbZeroGapBelow D := hℓ_ub.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hℓ_q : ℓ ≤ 1 / 4 := hℓ_delta.trans hδ_le_q
  have hS_sub : D.S.image (fun t : ℝ => (t : ℂ)) ⊆ hbZerosInDisc D R := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨t, htS, rfl⟩ := hz
    refine (mem_hbZerosInDisc D).mpr ⟨D.S_zero htS, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : |t| ≤ M_S := Finset.le_sup' (fun s => |s|) htS
    linarith
  have hS_dom : ∀ s ∈ D.S, |s| + 1 / 2 ≤ R_dom := fun s hs => by
    have h1 : |s| ≤ M_S := Finset.le_sup' (fun s => |s|) hs
    linarith
  have htm_neg : D.tm < 0 := lt_of_le_of_lt D.tm_le_airyZero_one (airyZero_neg 1)
  obtain ⟨huT_neg, huT_abs⟩ := hb_uT_range D htm_uT hB2
  have htm_M : |D.tm| ≤ M_S := Finset.le_sup' (fun s => |s|) D.tm_mem
  -- terminal node
  have htm_term_lb : (Real.exp (-(7 / 30 : ℝ) * (-D.tm) - 7 / 72) * (κ_q * hbWeight D (D.tm : ℂ))) *
      (u_T - D.tm) ≤
      ((Ψ ((D.tm : ℂ) + (ℓ : ℂ)) * (1 + (D.tm : ℂ) / (R : ℂ)) ^ (k + 1)) *
        (airyPQD D.P D.Q (D.tm : ℂ) / airyPQN' D.P D.Q (D.tm : ℂ) ^ 2)).re := by
    have hwt_pos : 0 < hbWeight D (D.tm : ℂ) := (hbWeight_eq_real D (D.S_zero D.tm_mem)).2
    have huT_sub_δ : u_T - D.tm ≤ (shellHBQuantData D).1.1 := hB2.uT_sub_le.trans (min_le_left _ _)
    have hdom : ∀ x ∈ Icc (D.tm + ℓ) u_T, |x| ≤ R_dom := fun x hx => by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, (abs_le.mp huT_abs).1, neg_abs_le D.tm,
        hMS1R, hRA, abs_nonneg D.tm, le_abs_self D.tm, htm_M, hℓ0]
    have hsl : ∀ x ∈ Icc (D.tm + ℓ) u_T, (deriv Ψ (x : ℂ)).re ≤ -2 * κ_q := fun x hx =>
      hB2.deriv_re_le x ⟨by linarith [hx.1, hℓ0], by linarith [hx.2]⟩
    have htmℓ_le_uT : D.tm + ℓ ≤ u_T := by
      have : ℓ ≤ u_T - D.tm := by nlinarith [hθ1, htm_uT]
      linarith
    have h_sec := re_secant_lower hAn hdom htmℓ_le_uT hsl
    have h_uT_sign : 0 ≤ (Ψ (u_T : ℂ)).re := hsign u_T
      ⟨by linarith [(abs_le.mp huT_abs).1, neg_abs_le D.tm, htm_M, hMS1R, hRA], le_rfl⟩
    have h_psi_tm : κ_q * (u_T - D.tm) ≤ (Ψ ((D.tm + ℓ : ℝ) : ℂ)).re := by
      have hlen : (1 / 2 : ℝ) * (u_T - D.tm) ≤ u_T - (D.tm + ℓ) := by
        have : u_T - (D.tm + ℓ) = (1 - θ) * (u_T - D.tm) := by rw [hℓ_def]; ring
        rw [this]; nlinarith [htm_uT]
      have h1 : 2 * κ_q * ((1 / 2 : ℝ) * (u_T - D.tm)) ≤ 2 * κ_q * (u_T - (D.tm + ℓ)) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      linarith
    have hpowc : Real.exp (-(7 / 30 : ℝ) * (-D.tm) - 7 / 72) ≤ (1 + D.tm / R) ^ (k + 1) :=
      hb_pow_tm_allk htm_neg hR_tm hk0R
    have h_prod_lb : Real.exp (-(7 / 30 : ℝ) * (-D.tm) - 7 / 72) * (κ_q * (u_T - D.tm)) ≤
        (1 + D.tm / R) ^ (k + 1) * (Ψ ((D.tm + ℓ : ℝ) : ℂ)).re :=
      mul_le_mul hpowc h_psi_tm (mul_nonneg hκ_pos.le hux) ((Real.exp_pos _).le.trans hpowc)
    rw [hb_node_term_eq' D Ψ k (D.S_zero D.tm_mem)]
    simp only [Complex.ofReal_re]
    have h_mul := mul_le_mul_of_nonneg_right h_prod_lb hwt_pos.le
    linarith only [h_mul]
  have hother_lb : ∀ z ∈ (hbZerosInDisc D R).erase (D.tm : ℂ),
      -(if z.re ∈ D.S.erase D.tm then 2 * (M_pow * C1_q) * hbWeight D z * ℓ else 0) ≤
      ((Ψ (z + (ℓ : ℂ)) * (1 + z / (R : ℂ)) ^ (k + 1)) *
        (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)).re := by
    intro z hz
    rw [Finset.mem_erase] at hz
    obtain ⟨hz_ne_tm, hz_in⟩ := hz
    obtain ⟨hz0, hzR⟩ := (mem_hbZerosInDisc D).mp hz_in
    have hzr := airyPQ_zero_eq_ofReal D.hHB hz0
    have hzw : 0 ≤ hbWeight D z := hbWeight_nonneg_of_zero D hz0
    have hz_abs : |z.re| ≤ R := hb_zeros_re_abs_le' D hz0 hzR
    have hz_re_ne : z.re ≠ D.tm := fun h => hz_ne_tm (by rw [hzr, h])
    have hz_M : z.re ≤ M_S := by
      by_cases hzS : z.re ∈ D.S
      · exact (abs_le.mp (Finset.le_sup' (fun s => |s|) hzS)).2
      · have hlt := D.S_top z.re (hzr ▸ hz0) hzS D.tm D.tm_mem
        linarith only [hlt, le_abs_self D.tm, Finset.le_sup' (fun s => |s|) D.tm_mem]
    have hpow_bd := hb_node_pow_upper hM_S_nn hR5 (abs_le.mp hz_abs).1 hz_M hk0R
    rw [hb_node_term_eq' D Ψ k hz0]
    by_cases hzS : z.re ∈ D.S.erase D.tm
    · simp only [hzS, reduceIte]
      have hzS' : z.re ∈ D.S := (Finset.mem_erase.mp hzS).2
      obtain ⟨hu_diff, hu_A, hu_sign⟩ := hsites z.re hzS
      have hre_psi := hb_site_re_lb hAn hd hℓ0 (hℓ_lb) hℓ_q (hS_dom z.re hzS') hu_diff hu_sign
        (fun x hx => hB2.deriv_norm_le z.re hzS' x hx)
      have h_mul1 : -(M_pow * (2 * C1_q * ℓ)) ≤
          (1 + z.re / R) ^ (k + 1) * (Ψ ((z.re + ℓ : ℝ) : ℂ)).re := by
        have hpos_b : 0 ≤ 2 * C1_q * ℓ := by positivity
        have h1 : -(M_pow * (2 * C1_q * ℓ)) ≤ -((1 + z.re / R) ^ (k + 1) * (2 * C1_q * ℓ)) := by
          have := mul_le_mul_of_nonneg_right hpow_bd.2 hpos_b
          linarith only [this]
        have h2 : -((1 + z.re / R) ^ (k + 1) * (2 * C1_q * ℓ)) ≤
            (1 + z.re / R) ^ (k + 1) * (Ψ ((z.re + ℓ : ℝ) : ℂ)).re := by
          rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hre_psi hpow_bd.1
        linarith only [h1, h2]
      have h_fin := mul_le_mul_of_nonneg_right h_mul1 hzw
      linarith only [h_fin]
    · simp only [hzS, reduceIte, neg_zero]
      have hz_not_S : z.re ∉ D.S := fun h => hzS (Finset.mem_erase.mpr ⟨hz_re_ne, h⟩)
      have hz_lt : z.re < D.tm := D.S_top z.re (hzr ▸ hz0) hz_not_S D.tm D.tm_mem
      have hgap := hbZeroGapBelow_spec D (hzr ▸ hz0) hz_lt
      have hzℓ_le : z.re + ℓ ≤ u_T := by linarith only [hgap, hℓ_gap, htm_uT]
      have hsg : 0 ≤ (Ψ ((z.re + ℓ : ℝ) : ℂ)).re :=
        hsign _ ⟨by linarith only [(abs_le.mp hz_abs).1, hℓ0, hRA], hzℓ_le⟩
      exact mul_nonneg (mul_nonneg hpow_bd.1 hsg) hzw
  have htm_mem_disc : (D.tm : ℂ) ∈ hbZerosInDisc D R :=
    hS_sub (Finset.mem_image.mpr ⟨D.tm, D.tm_mem, rfl⟩)
  have hsplit : hbNodeSum D Ψ R ℓ k =
      ((Ψ ((D.tm : ℂ) + (ℓ : ℂ)) * (1 + (D.tm : ℂ) / (R : ℂ)) ^ (k + 1)) *
        (airyPQD D.P D.Q (D.tm : ℂ) / airyPQN' D.P D.Q (D.tm : ℂ) ^ 2)).re +
      ∑ z ∈ (hbZerosInDisc D R).erase (D.tm : ℂ),
        ((Ψ (z + (ℓ : ℂ)) * (1 + z / (R : ℂ)) ^ (k + 1)) *
          (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)).re := by
    unfold hbNodeSum
    exact (Finset.add_sum_erase (hbZerosInDisc D R) _ htm_mem_disc).symm
  have hsum_other := Finset.sum_le_sum hother_lb
  have h_top_sum : ∑ z ∈ (hbZerosInDisc D R).erase (D.tm : ℂ),
      (if z.re ∈ D.S.erase D.tm then 2 * (M_pow * C1_q) * hbWeight D z * ℓ else 0) =
      2 * (M_pow * C1_q) * hbTopWeights D * ℓ := by
    have hinj : ∀ a ∈ D.S.erase D.tm, ∀ b ∈ D.S.erase D.tm, (a : ℂ) = (b : ℂ) → a = b :=
      fun _ _ _ _ h => Complex.ofReal_injective h
    have hsub : ∀ z ∈ (hbZerosInDisc D R).erase (D.tm : ℂ),
        (if z.re ∈ D.S.erase D.tm then 2 * (M_pow * C1_q) * hbWeight D z * ℓ else 0) =
        (if z ∈ (D.S.erase D.tm).image (fun t : ℝ => (t : ℂ)) then
          2 * (M_pow * C1_q) * hbWeight D z * ℓ else 0) := by
      intro z hz
      obtain ⟨_, hz_in⟩ := Finset.mem_erase.mp hz
      obtain ⟨hz0, _⟩ := (mem_hbZerosInDisc D).mp hz_in
      have hzr := airyPQ_zero_eq_ofReal D.hHB hz0
      have hiff : z.re ∈ D.S.erase D.tm ↔ z ∈ (D.S.erase D.tm).image (fun t : ℝ => (t : ℂ)) := by
        constructor
        · intro ht; rw [Finset.mem_image]; exact ⟨z.re, ht, hzr.symm⟩
        · intro ht; rw [Finset.mem_image] at ht; obtain ⟨t, htS, htz⟩ := ht
          have heq : t = z.re := by simpa using congrArg Complex.re htz
          rwa [← heq]
      exact if_congr hiff rfl rfl
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
    have hfilt : ((hbZerosInDisc D R).erase (D.tm : ℂ)).filter
          (fun z => z ∈ (D.S.erase D.tm).image (fun t : ℝ => (t : ℂ))) =
        (D.S.erase D.tm).image (fun t : ℝ => (t : ℂ)) := by
      ext z; simp only [Finset.mem_filter, and_iff_right_iff_imp, Finset.mem_erase, Finset.mem_image]
      rintro ⟨t, ht, rfl⟩
      exact ⟨fun h => ht.1 (Complex.ofReal_injective h),
        hS_sub (Finset.mem_image.mpr ⟨t, ht.2, rfl⟩)⟩
    rw [hfilt, Finset.sum_image hinj]
    unfold hbTopWeights
    rw [Finset.mul_sum, Finset.sum_mul]
  have h_ell_mul : 2 * (M_pow * C1_q) * hbTopWeights D * ℓ =
      (2 * (M_pow * C1_q) * hbTopWeights D * θ) * (u_T - D.tm) := by
    rw [hℓ_def]; ring
  rw [Finset.sum_neg_distrib, h_top_sum] at hsum_other
  have hshift_tm : (D.tm : ℂ) + (ℓ : ℂ) = ((D.tm + ℓ : ℝ) : ℂ) := by push_cast; ring
  linarith only [hsplit, htm_term_lb, hsum_other, h_ell_mul]

/-- info: 'FormalResearch.ModularBootstrap.FixedWeightBand.hb_pow_tm_allk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_pow_tm_allk

/-- info: 'FormalResearch.ModularBootstrap.FixedWeightBand.hb_nodes_theta_allk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_nodes_theta_allk

end FormalResearch.ModularBootstrap.FixedWeightBand
