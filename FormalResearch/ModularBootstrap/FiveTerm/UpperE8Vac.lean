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

/-- Generic value of the window product at `a_n`, `n ≥ 2`, for any tail-admissible `(u, e)`. -/
lemma wtip_at_zero_of_tail {u e : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u e) {n : ℕ} (hn : 2 ≤ n) :
    ∃ T : ℝ, 0 ≤ T ∧
      airyProdTailExcept 1 n u e (airyZero n : ℂ) = (T : ℂ) ∧
      (∀ d : ℝ, (airyWindowProd 1 (airyZero 1 - d) u e (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 =
        ((airyZero n - u n) ^ 2 + e n ^ 2) * T / (airyZero 1 - airyZero n) *
          (1 - d / (airyZero 1 - airyZero n))) ∧
      (airyWindowProd 1 (airyZero 1 - 0) u e (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 =
        ((airyZero n - u n) ^ 2 + e n ^ 2) * T / (airyZero 1 - airyZero n) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨T, hT0, hT⟩ := airyProdTailExcept_real_nonneg (f := 1) (n := n) hH (u := airyZero n)
    (fun k hk hkn h => airyZero_ne_of_ne hn1 (by omega) (Ne.symm hkn) h)
  have hlt : airyZero n - airyZero 1 < 0 := by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega)
    linarith
  have hderiv : airyAi' (airyZero n) ≠ 0 := fun h0 =>
    airyAi_ne_zero_of_deriv_zero h0 (airyAi_airyZero n)
  have hW : ∀ d : ℝ, airyWindowProd 1 (airyZero 1 - d) u e (airyZero n : ℂ) = ((-(airyAi' (airyZero n)) ^ 2 *
      (airyZero n - (airyZero 1 - d)) / ((airyZero n - airyZero 1) ^ 2) *
      (((airyZero n - u n) ^ 2 + e n ^ 2)) * T : ℝ) : ℂ) := by
    intro d
    have := airyWindowProd_at_airyZero_gt 1 (airyZero 1 - d) u e (n := n) (by omega)
    rw [this, hT, deriv_airyAiC_ofReal]
    simp only [Finset.Icc_self, Finset.prod_singleton]
    push_cast
    ring
  have hform : ∀ d : ℝ, (airyWindowProd 1 (airyZero 1 - d) u e (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 =
      ((airyZero n - u n) ^ 2 + e n ^ 2) * T / (airyZero 1 - airyZero n) *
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
  simpa using this

/-- The value of the window at `a_n`, `n ≥ 2`, over `D : UpperDatum`. -/
lemma wtip_at_zeroOf (D : OuterStrip.UpperDatum) (P : UpperParams) (c : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ T : ℝ, 0 ≤ T ∧
      airyProdTailExcept 1 n (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c) (airyZero n : ℂ) = (T : ℂ) ∧
      (∀ d : ℝ, (WtipOf D P c d (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 =
        ((airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 + epsUOf D P c n ^ 2) * T /
          (airyZero 1 - airyZero n) * (1 - d / (airyZero 1 - airyZero n))) ∧
      Pi0Of D P c n = ((airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 + epsUOf D P c n ^ 2) * T /
        (airyZero 1 - airyZero n) :=
  wtip_at_zero_of_tail (wtip_tail_hypOf D P c) hn

/-- The value of the window at `a_n`, `n ≥ 2`, for every shift `d`. -/
lemma wtip_at_zero (P : UpperParams) (c : ℝ) {n : ℕ} (hn : 2 ≤ n) : ∃ T : ℝ, 0 ≤ T ∧
    airyProdTailExcept 1 n (uSite P.toCutoffParams c) (epsU P c) (airyZero n : ℂ) = (T : ℂ) ∧
    (∀ d : ℝ, (Wtip P c d (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 =
      ((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2) * T / (airyZero 1 - airyZero n) *
        (1 - d / (airyZero 1 - airyZero n))) ∧
    Pi0 P c n = ((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2) * T / (airyZero 1 - airyZero n) :=
  wtip_at_zero_of_tail (wtip_tail_hyp P c) hn

/-- **Generic Lemma V quadrature** for any tail-admissible `(u, e)`. -/
theorem wtip_quadrature_of_tail {u e : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u e) (d : ℝ) :
    Integrable (fun x : ℝ => (airyWindowProd 1 (airyZero 1 - d) u e (x : ℂ)).re) ∧
    HasSum (fun n : ℕ => (airyWindowProd 1 (airyZero 1 - d) u e (airyZero (n + 1) : ℂ)).re /
        airyAi' (airyZero (n + 1)) ^ 2)
      (∫ x : ℝ, (airyWindowProd 1 (airyZero 1 - d) u e (x : ℂ)).re) := by
  obtain ⟨C, hC, hb⟩ := airyWindowProd_bound 1 le_rfl (airyZero 1 - d) u e hH
  have hb' : ∀ z : ℂ, ‖airyWindowProd 1 (airyZero 1 - d) u e z‖ ≤ C * (1 + ‖z‖) ^ (-(3 / 2 : ℝ)) * airyEnv z := fun z => by
    have := hb z
    rw [show -((2 * ((1 : ℕ) : ℝ) - 1 / 2)) = -(3 / 2 : ℝ) by norm_num] at this
    exact this
  have hdiff : Differentiable ℂ (airyWindowProd 1 (airyZero 1 - d) u e) :=
    airyWindowProd_differentiable 1 le_rfl (airyZero 1 - d) _ _ hH
  have hint := airy_integrable_real hdiff hC.le (by norm_num : (-(3 / 2 : ℝ)) < -1) hb'
  refine ⟨hint.re, ?_⟩
  have hq := airy_quadrature hdiff hC.le (by norm_num : (-(3 / 2 : ℝ)) < -1) hb'
  have h1 := Complex.reCLM.hasSum hq
  have he : ∫ x : ℝ, (airyWindowProd 1 (airyZero 1 - d) u e (x : ℂ)).re =
      (∫ x : ℝ, airyWindowProd 1 (airyZero 1 - d) u e (x : ℂ)).re := integral_re hint
  rw [he]
  have h2 : HasSum (fun n : ℕ => (airyWindowProd 1 (airyZero 1 - d) u e (airyZero (n + 1) : ℂ)).re /
        airyAi' (airyZero (n + 1)) ^ 2)
      (Complex.reCLM (∫ x : ℝ, airyWindowProd 1 (airyZero 1 - d) u e (x : ℂ))) := by
    convert h1 using 2 with n
    simp only [Complex.reCLM_apply, deriv_airyAiC_ofReal]
    rw [show ((airyAi' (airyZero (n + 1)) : ℂ)) ^ 2 = ((airyAi' (airyZero (n + 1)) ^ 2 : ℝ) : ℂ) by
      push_cast; rfl, Complex.div_ofReal_re]
  simpa only [Complex.reCLM_apply] using h2

/-- **Lemma V for the tapered sites over `D : UpperDatum`**. -/
theorem wtip_quadratureOf (D : OuterStrip.UpperDatum) (P : UpperParams) (c d : ℝ) :
    Integrable (fun u : ℝ => (WtipOf D P c d (u : ℂ)).re) ∧
    HasSum (fun n : ℕ => (WtipOf D P c d (airyZero (n + 1) : ℂ)).re / airyAi' (airyZero (n + 1)) ^ 2)
      (∫ u : ℝ, (WtipOf D P c d (u : ℂ)).re) :=
  wtip_quadrature_of_tail (wtip_tail_hypOf D P c) d

/-- **Lemma V for the tapered sites**: integrability and the quadrature `∫ Re W = ∑ Re W(a_n)/Ai'(a_n)²`. -/
theorem wtip_quadrature (P : UpperParams) (c d : ℝ) :
    Integrable (fun u : ℝ => (Wtip P c d (u : ℂ)).re) ∧
    HasSum (fun n : ℕ => (Wtip P c d (airyZero (n + 1) : ℂ)).re / airyAi' (airyZero (n + 1)) ^ 2)
      (∫ u : ℝ, (Wtip P c d (u : ℂ)).re) :=
  wtip_quadrature_of_tail (wtip_tail_hyp P c) d

/-- **Generic exact decomposition of the vacuum integral** for any tail-admissible `(u, e)`. -/
theorem vac_decomp_of_tail {u e : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u e) (d : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    let W := fun d' z => airyWindowProd 1 (airyZero 1 - d') u e z
    let P0 := fun n => (W 0 (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2
    Integrable (fun x : ℝ => (W d (x : ℂ)).re) ∧
    Summable (fun m : ℕ => P0 (m + 2)) ∧
    Summable (fun m : ℕ => P0 (m + 2) / (airyZero 1 - airyZero (m + 2))) ∧
    (∫ x : ℝ, (W d (x : ℂ)).re) + d - ∑ n ∈ Finset.Icc 2 (2 * N), P0 n =
      ((W d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d) +
        ∑' m : ℕ, P0 (2 * N + 1 + m) -
        d * ∑' m : ℕ, P0 (m + 2) / (airyZero 1 - airyZero (m + 2)) := by
  dsimp only
  set W := fun d' z => airyWindowProd 1 (airyZero 1 - d') u e z with hWdef
  set P0 := fun n => (W 0 (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 with hP0def
  obtain ⟨hint, hq⟩ := wtip_quadrature_of_tail hH d
  obtain ⟨-, hq0⟩ := wtip_quadrature_of_tail hH 0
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
  have hform : ∀ (d' : ℝ) (m : ℕ), (W d' (airyZero (m + 1 + 1) : ℂ)).re / airyAi' (airyZero (m + 1 + 1)) ^ 2 =
      P0 (m + 2) * (1 - d' / (airyZero 1 - airyZero (m + 2))) := fun d' m => by
    obtain ⟨T, -, -, h1, h2⟩ := wtip_at_zero_of_tail hH (n := m + 2) (by omega)
    rw [show m + 1 + 1 = m + 2 from rfl, hP0def]
    dsimp only
    rw [hWdef, h1 d', h2]
  have hform0 : ∀ m : ℕ, (W 0 (airyZero (m + 1 + 1) : ℂ)).re / airyAi' (airyZero (m + 1 + 1)) ^ 2 =
      P0 (m + 2) := fun m => by
    rw [hform 0 m]; simp
  have hsq : Summable (fun m : ℕ => P0 (m + 2)) := by
    refine hq01.summable.congr fun m => ?_
    simp only [Finset.range_one, Finset.sum_singleton] at *
    exact hform0 m
  have hsqg : Summable (fun m : ℕ => P0 (m + 2) / (airyZero 1 - airyZero (m + 2))) := by
    refine Summable.of_nonneg_of_le (fun m => div_nonneg (pi0_nonneg_of_tail hH (by omega)) (hg m).le)
      (fun m => ?_) (hsq.div_const (airyZero 1 - airyZero 2))
    exact div_le_div_of_nonneg_left (pi0_nonneg_of_tail hH (by omega)) (by linarith [hg0 0, hg 0]) (hg0 m)
  have hdsum : HasSum (fun m : ℕ => P0 (m + 2) * (1 - d / (airyZero 1 - airyZero (m + 2))))
      ((∑' m : ℕ, P0 (m + 2)) - d * ∑' m : ℕ, P0 (m + 2) / (airyZero 1 - airyZero (m + 2))) := by
    have := hsq.hasSum.sub (hsqg.hasSum.mul_left d)
    convert this using 2 with m
    ring
  have hL : (∫ x : ℝ, (W d (x : ℂ)).re) - (W d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 =
      (∑' m : ℕ, P0 (m + 2)) - d * ∑' m : ℕ, P0 (m + 2) / (airyZero 1 - airyZero (m + 2)) := by
    have hq1' : HasSum (fun m : ℕ => (W d (airyZero (m + 1 + 1) : ℂ)).re / airyAi' (airyZero (m + 1 + 1)) ^ 2)
        ((∫ x : ℝ, (W d (x : ℂ)).re) - (W d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2) := by
      simpa using hq1
    refine hq1'.unique ?_
    convert hdsum using 2 with m
    exact hform d m
  refine ⟨hint, hsq, hsqg, ?_⟩
  have hsplit := Summable.sum_add_tsum_nat_add (2 * N - 1) hsq
  have hfin : ∑ n ∈ Finset.Icc 2 (2 * N), P0 n =
      ∑ i ∈ Finset.range (2 * N - 1), P0 (i + 2) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by congr 1) fun i _ => ?_
    rw [add_comm 2 i]
  have htail : ∑' m : ℕ, P0 (m + (2 * N - 1) + 2) =
      ∑' m : ℕ, P0 (2 * N + 1 + m) := by
    refine tsum_congr fun m => ?_
    congr 1; omega
  rw [← htail, hfin]
  have : ∑' m : ℕ, P0 (m + 2) = ∑ i ∈ Finset.range (2 * N - 1), P0 (i + 2) +
      ∑' m : ℕ, P0 (m + (2 * N - 1) + 2) := by
    rw [← hsplit]
  linarith

/-- **Exact decomposition of the vacuum integral over `D : UpperDatum`**. -/
theorem vac_decompOf (D : OuterStrip.UpperDatum) (P : UpperParams) (c d : ℝ)
    (hN : 1 ≤ Nsplit P.toCutoffParams c) :
    Integrable (fun u : ℝ => (WtipOf D P c d (u : ℂ)).re) ∧
    Summable (fun m : ℕ => Pi0Of D P c (m + 2)) ∧
    Summable (fun m : ℕ => Pi0Of D P c (m + 2) / (airyZero 1 - airyZero (m + 2))) ∧
    (∫ u : ℝ, (WtipOf D P c d (u : ℂ)).re) + d - ∑ n ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), Pi0Of D P c n =
      ((WtipOf D P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d) +
        ∑' m : ℕ, Pi0Of D P c (2 * Nsplit P.toCutoffParams c + 1 + m) -
        d * ∑' m : ℕ, Pi0Of D P c (m + 2) / (airyZero 1 - airyZero (m + 2)) :=
  vac_decomp_of_tail (wtip_tail_hypOf D P c) d hN

/-- **Exact decomposition of the vacuum integral** (Lemma V for the tapered sites). -/
theorem vac_decomp (P : UpperParams) (c d : ℝ) (hN : 1 ≤ Nsplit P.toCutoffParams c) :
    Integrable (fun u : ℝ => (Wtip P c d (u : ℂ)).re) ∧
    Summable (fun m : ℕ => Pi0 P c (m + 2)) ∧
    Summable (fun m : ℕ => Pi0 P c (m + 2) / (airyZero 1 - airyZero (m + 2))) ∧
    (∫ u : ℝ, (Wtip P c d (u : ℂ)).re) + d - ∑ n ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), Pi0 P c n =
      ((Wtip P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d) +
        ∑' m : ℕ, Pi0 P c (2 * Nsplit P.toCutoffParams c + 1 + m) -
        d * ∑' m : ℕ, Pi0 P c (m + 2) / (airyZero 1 - airyZero (m + 2)) :=
  vac_decomp_of_tail (wtip_tail_hyp P c) d hN

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.vac_decompOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vac_decompOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.vac_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vac_decomp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
