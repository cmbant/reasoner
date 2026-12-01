module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Exc
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Pos

/-!
# FIVE-U package E8, part 11: the vacuum integral of the tapered Airy product (exact decomposition)

For fixed `(P, c, d)` (Lemma V of Paper I for the tapered sites; no estimates yet):

* `wtip_at_zero`: for `n ≥ 2`, `W(a_n; d)/Ai'(a_n)² = Π_n(0) (1 - d/(a_1 - a_n))` with
  `Π_n(0) = ((a_n - u_n)² + ε_n²) T_n/(a_1 - a_n)`, `T_n ≥ 0` the tail omitting `n`;
* `wtip_quadrature`: `W` is integrable on `ℝ` (real part) and `∫ Re W = ∑_{n ≥ 1} Re W(a_n; d)/Ai'(a_n)²`
  (`airy_quadrature` with `ν = -3/2`);
* `vac_decomp`: `∫ Re W + d - ∑_{2 ≤ n ≤ 2N} Π_n(0) = (x_1 + d) + ∑_{n > 2N} Π_n(0) - d ∑_{n ≥ 2} Π_n(0)/(a_1 - a_n)`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special

/-- The value of the window at `a_n`, `n ≥ 2`, for every shift `d`. -/
lemma wtip_at_zero (P : UpperParams) (c : ℝ) {n : ℕ} (hn : 2 ≤ n) : ∃ T : ℝ, 0 ≤ T ∧
    airyProdTailExcept 1 n (uSite P.toCutoffParams c) (epsU P c) (airyZero n : ℂ) = (T : ℂ) ∧
    (∀ d : ℝ, (Wtip P c d (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 =
      ((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2) * T / (airyZero 1 - airyZero n) *
        (1 - d / (airyZero 1 - airyZero n))) ∧
    Pi0 P c n = ((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2) * T / (airyZero 1 - airyZero n) := by
  have hn1 : 1 ≤ n := by omega
  have hH := wtip_tail_hyp P c
  obtain ⟨T, hT0, hT⟩ := airyProdTailExcept_real_nonneg (f := 1) (n := n) hH (u := airyZero n)
    (fun k hk hkn h => airyZero_ne_of_ne hn1 (by omega) (Ne.symm hkn) h)
  have hlt : airyZero n - airyZero 1 < 0 := by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega)
    linarith
  have hderiv : airyAi' (airyZero n) ≠ 0 := fun h0 =>
    airyAi_ne_zero_of_deriv_zero h0 (airyAi_airyZero n)
  have hW : ∀ d : ℝ, Wtip P c d (airyZero n : ℂ) = ((-(airyAi' (airyZero n)) ^ 2 *
      (airyZero n - (airyZero 1 - d)) / ((airyZero n - airyZero 1) ^ 2) *
      (((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2)) * T : ℝ) : ℂ) := by
    intro d
    unfold Wtip
    have := airyWindowProd_at_airyZero_gt 1 (airyZero 1 - d) (uSite P.toCutoffParams c) (epsU P c)
      (n := n) (by omega)
    rw [this, hT, deriv_airyAiC_ofReal]
    simp only [Finset.Icc_self, Finset.prod_singleton]
    push_cast
    ring
  have hform : ∀ d : ℝ, (Wtip P c d (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 =
      ((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2) * T / (airyZero 1 - airyZero n) *
        (1 - d / (airyZero 1 - airyZero n)) := by
    intro d
    rw [hW d, Complex.ofReal_re]
    have hg : airyZero 1 - airyZero n ≠ 0 := by linarith
    have hg' : airyZero n - airyZero 1 ≠ 0 := by linarith
    have : (airyZero n - airyZero 1) = -(airyZero 1 - airyZero n) := by ring
    field_simp
    rw [this]
    ring
  refine ⟨T, hT0, hT, hform, ?_⟩
  have := hform 0
  unfold Pi0
  rw [this]
  simp

/-- **Lemma V for the tapered sites**: integrability and the quadrature `∫ Re W = ∑ Re W(a_n)/Ai'(a_n)²`. -/
theorem wtip_quadrature (P : UpperParams) (c d : ℝ) :
    Integrable (fun u : ℝ => (Wtip P c d (u : ℂ)).re) ∧
    HasSum (fun n : ℕ => (Wtip P c d (airyZero (n + 1) : ℂ)).re / airyAi' (airyZero (n + 1)) ^ 2)
      (∫ u : ℝ, (Wtip P c d (u : ℂ)).re) := by
  have hH := wtip_tail_hyp P c
  obtain ⟨C, hC, hb⟩ := airyWindowProd_bound 1 le_rfl (airyZero 1 - d) (uSite P.toCutoffParams c) (epsU P c) hH
  have hb' : ∀ u : ℂ, ‖Wtip P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2 : ℝ)) * airyEnv u := fun u => by
    have := hb u
    rw [show -((2 * ((1 : ℕ) : ℝ) - 1 / 2)) = -(3 / 2 : ℝ) by norm_num] at this
    exact this
  have hdiff : Differentiable ℂ (Wtip P c d) :=
    airyWindowProd_differentiable 1 le_rfl (airyZero 1 - d) _ _ hH
  have hint := airy_integrable_real hdiff hC.le (by norm_num : (-(3 / 2 : ℝ)) < -1) hb'
  refine ⟨hint.re, ?_⟩
  have hq := airy_quadrature hdiff hC.le (by norm_num : (-(3 / 2 : ℝ)) < -1) hb'
  have h1 := Complex.reCLM.hasSum hq
  have e : ∫ u : ℝ, (Wtip P c d (u : ℂ)).re = (∫ u : ℝ, Wtip P c d (u : ℂ)).re := integral_re hint
  rw [e]
  have h2 : HasSum (fun n : ℕ => (Wtip P c d (airyZero (n + 1) : ℂ)).re / airyAi' (airyZero (n + 1)) ^ 2)
      (Complex.reCLM (∫ u : ℝ, Wtip P c d (u : ℂ))) := by
    convert h1 using 2 with n
    simp only [Complex.reCLM_apply, deriv_airyAiC_ofReal]
    rw [show ((airyAi' (airyZero (n + 1)) : ℂ)) ^ 2 = ((airyAi' (airyZero (n + 1)) ^ 2 : ℝ) : ℂ) by
      push_cast; rfl, Complex.div_ofReal_re]
  simpa only [Complex.reCLM_apply] using h2

/-- **Exact decomposition of the vacuum integral** (Lemma V for the tapered sites). -/
theorem vac_decomp (P : UpperParams) (c d : ℝ) (hN : 1 ≤ Nsplit P.toCutoffParams c) :
    Integrable (fun u : ℝ => (Wtip P c d (u : ℂ)).re) ∧
    Summable (fun m : ℕ => Pi0 P c (m + 2)) ∧
    Summable (fun m : ℕ => Pi0 P c (m + 2) / (airyZero 1 - airyZero (m + 2))) ∧
    (∫ u : ℝ, (Wtip P c d (u : ℂ)).re) + d - ∑ n ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), Pi0 P c n =
      ((Wtip P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d) +
        ∑' m : ℕ, Pi0 P c (2 * Nsplit P.toCutoffParams c + 1 + m) -
        d * ∑' m : ℕ, Pi0 P c (m + 2) / (airyZero 1 - airyZero (m + 2)) := by
  obtain ⟨hint, hq⟩ := wtip_quadrature P c d
  obtain ⟨-, hq0⟩ := wtip_quadrature P c 0
  have hq1 := (hasSum_nat_add_iff' 1).mpr hq
  have hq01 := (hasSum_nat_add_iff' 1).mpr hq0
  have hg : ∀ m : ℕ, 0 < airyZero 1 - airyZero (m + 2) := fun m => by
    have := airyZero_lt_of_lt (n := 1) (m := m + 2) le_rfl (by omega)
    linarith
  have hg0 : ∀ m : ℕ, airyZero 1 - airyZero 2 ≤ airyZero 1 - airyZero (m + 2) := fun m => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact le_rfl
    · have := airyZero_lt_of_lt (n := 2) (m := m + 2) (by omega) (by omega)
      linarith
  have hform : ∀ (d' : ℝ) (m : ℕ), (Wtip P c d' (airyZero (m + 1 + 1) : ℂ)).re / airyAi' (airyZero (m + 1 + 1)) ^ 2 =
      Pi0 P c (m + 2) * (1 - d' / (airyZero 1 - airyZero (m + 2))) := fun d' m => by
    obtain ⟨T, -, -, h1, h2⟩ := wtip_at_zero P c (n := m + 2) (by omega)
    rw [show m + 1 + 1 = m + 2 from rfl, h1 d', h2]
  have hform0 : ∀ m : ℕ, (Wtip P c 0 (airyZero (m + 1 + 1) : ℂ)).re / airyAi' (airyZero (m + 1 + 1)) ^ 2 =
      Pi0 P c (m + 2) := fun m => by
    rw [hform 0 m]; simp
  have hsq : Summable (fun m : ℕ => Pi0 P c (m + 2)) := by
    refine hq01.summable.congr fun m => ?_
    simp only [Finset.range_one, Finset.sum_singleton] at *
    exact hform0 m
  have hsqg : Summable (fun m : ℕ => Pi0 P c (m + 2) / (airyZero 1 - airyZero (m + 2))) := by
    refine Summable.of_nonneg_of_le (fun m => div_nonneg (pi0_nonneg P c (m + 2) (by omega)) (hg m).le)
      (fun m => ?_) (hsq.div_const (airyZero 1 - airyZero 2))
    exact div_le_div_of_nonneg_left (pi0_nonneg P c (m + 2) (by omega)) (by linarith [hg0 0, hg 0]) (hg0 m)
  have hdsum : HasSum (fun m : ℕ => Pi0 P c (m + 2) * (1 - d / (airyZero 1 - airyZero (m + 2))))
      ((∑' m : ℕ, Pi0 P c (m + 2)) - d * ∑' m : ℕ, Pi0 P c (m + 2) / (airyZero 1 - airyZero (m + 2))) := by
    have := hsq.hasSum.sub (hsqg.hasSum.mul_left d)
    convert this using 2 with m
    ring
  have hL : (∫ u : ℝ, (Wtip P c d (u : ℂ)).re) - (Wtip P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 =
      (∑' m : ℕ, Pi0 P c (m + 2)) - d * ∑' m : ℕ, Pi0 P c (m + 2) / (airyZero 1 - airyZero (m + 2)) := by
    have hq1' : HasSum (fun m : ℕ => (Wtip P c d (airyZero (m + 1 + 1) : ℂ)).re / airyAi' (airyZero (m + 1 + 1)) ^ 2)
        ((∫ u : ℝ, (Wtip P c d (u : ℂ)).re) - (Wtip P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2) := by
      simpa using hq1
    refine hq1'.unique ?_
    convert hdsum using 2 with m
    exact hform d m
  refine ⟨hint, hsq, hsqg, ?_⟩
  have hsplit := Summable.sum_add_tsum_nat_add (2 * Nsplit P.toCutoffParams c - 1) hsq
  have hfin : ∑ n ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), Pi0 P c n =
      ∑ i ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1), Pi0 P c (i + 2) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by congr 1) fun i _ => ?_
    rw [add_comm 2 i]
  have htail : ∑' m : ℕ, Pi0 P c (m + (2 * Nsplit P.toCutoffParams c - 1) + 2) =
      ∑' m : ℕ, Pi0 P c (2 * Nsplit P.toCutoffParams c + 1 + m) := by
    refine tsum_congr fun m => ?_
    congr 1; omega
  rw [← htail, hfin]
  have : ∑' m : ℕ, Pi0 P c (m + 2) = ∑ i ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1), Pi0 P c (i + 2) +
      ∑' m : ℕ, Pi0 P c (m + (2 * Nsplit P.toCutoffParams c - 1) + 2) := by
    rw [← hsplit]
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.vac_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vac_decomp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
