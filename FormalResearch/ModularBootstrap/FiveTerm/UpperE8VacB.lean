module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Vac
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Factor
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Site

/-!
# FIVE-U package E8, part 12: bounds on the weights `Π_n(0)`

Deterministic estimates (fixed `P, c`; the constants `C_T` of `airyProdTailExcept_le_unif`, `C_s` of `site_data`, `C_0` of
Lemma Z are hypotheses): for `n ≥ 2`

* `pi0_le`: `Π_n(0) ≤ C_T ((a_n - u_n)² + ε_n²)/(a_1 - a_n)`;
* `pi0_div_sum`: `∑_{n ≥ 2} Π_n(0)/(a_1 - a_n) ≤ K_1 λ`;
* `pi0_tail_sum`: `∑_{n > 2N} Π_n(0) ≤ K_2 c^{-7/3}` (`u_n = u_n^W`, `ε_n = 0` there, `δ_n = O(n^{-4/3})`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special

/-- `a_1 - a_k ≥ (9/10) k^{2/3}` for `k ≥ 2`. -/
lemma g_ge {k : ℕ} (hk : 2 ≤ k) : 9 / 10 * (k : ℝ) ^ (2 / 3 : ℝ) ≤ airyZero 1 - airyZero k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h := sep_first hk
  have hlt : airyZero k < airyZero 1 := airyZero_lt_of_lt (n := 1) (m := k) le_rfl (by omega)
  rw [abs_of_pos (by linarith)] at h
  have e : (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) = 1 := by
    rw [← Real.rpow_add hk0]; norm_num
  have hp : 0 < (k : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hk0 _
  have hq : 0 < (k : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hk0 _
  by_contra hcon
  have hcon := not_le.mp hcon
  have : (airyZero 1 - airyZero k) * (k : ℝ) ^ (-(2 / 3) : ℝ) < 9 / 10 * (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) :=
    mul_lt_mul_of_pos_right hcon hq
  nlinarith only [this, e, h]

/-- Generic `Π_n(0) ≤ C_T ((a_n - u_n)² + ε_n²)/(a_1 - a_n)` for any tail-admissible `(u, e)`. -/
lemma pi0_le_of_tail {u e : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u e) {CT : ℝ}
    (hT : ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ, airyProdTailExcept 1 n u e (airyZero n : ℂ) = (T : ℂ) → T ≤ CT)
    {n : ℕ} (hn : 2 ≤ n) :
    (airyWindowProd 1 (airyZero 1 - 0) u e (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 ≤
      CT * ((airyZero n - u n) ^ 2 + e n ^ 2) / (airyZero 1 - airyZero n) := by
  obtain ⟨T, hT0, hTe, -, hpi⟩ := wtip_at_zero_of_tail hH hn
  rw [hpi]
  have hg : 0 < airyZero 1 - airyZero n := by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega)
    linarith
  have hQ : 0 ≤ (airyZero n - u n) ^ 2 + e n ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right hg]
  have := hT n hn T hTe
  nlinarith only [mul_le_mul_of_nonneg_left this hQ]

/-- `Π_n^{(D)}(0) ≤ C_T ((a_n - u_n^{(D)})² + ε_n^{(D)}²)/(a_1 - a_n)` over `D : UpperDatum`. -/
lemma pi0_leOf (D : OuterStrip.UpperDatum) (P : UpperParams) (c : ℝ) {CT : ℝ}
    (hT : ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ,
      airyProdTailExcept 1 n (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c)
        (airyZero n : ℂ) = (T : ℂ) → T ≤ CT) {n : ℕ} (hn : 2 ≤ n) :
    Pi0Of D P c n ≤ CT * ((airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 +
      epsUOf D P c n ^ 2) / (airyZero 1 - airyZero n) :=
  pi0_le_of_tail (wtip_tail_hypOf D P c) hT hn

/-- `Π_n(0) ≤ C_T ((a_n - u_n)² + ε_n²)/(a_1 - a_n)`. -/
lemma pi0_le (P : UpperParams) (c : ℝ) {CT : ℝ}
    (hT : ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ, airyProdTailExcept 1 n (uSite P.toCutoffParams c) (epsU P c) (airyZero n : ℂ) = (T : ℂ) →
      T ≤ CT) {n : ℕ} (hn : 2 ≤ n) :
    Pi0 P c n ≤ CT * ((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2) / (airyZero 1 - airyZero n) :=
  pi0_le_of_tail (wtip_tail_hyp P c) hT hn

/-- Generic squared defect bound at a site. -/
lemma Q_le_of_seqs {u e : ℕ → ℝ} {c Cs : ℝ} (hCs : 0 ≤ Cs) (hlam0 : 0 ≤ lam c) (hlam1 : lam c ≤ 1)
    (hδ : ∀ k : ℕ, 2 ≤ k → |airyZero k - u k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hε : ∀ k : ℕ, 2 ≤ k → e k ^ 2 ≤ Cs * lam c) {n : ℕ} (hn : 2 ≤ n) :
    (airyZero n - u n) ^ 2 + e n ^ 2 ≤ (Cs ^ 2 + Cs) * lam c := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hv0 : 0 ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hn0.le _
  have hv1 : (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have h1 := hδ n hn
  have h2 : |airyZero n - u n| ≤ Cs * lam c := by
    refine h1.trans ?_
    calc Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ Cs * lam c * 1 :=
          mul_le_mul_of_nonneg_left hv1 (mul_nonneg hCs hlam0)
      _ = Cs * lam c := mul_one _
  have h3 : (airyZero n - u n) ^ 2 ≤ (Cs * lam c) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h4 : (Cs * lam c) ^ 2 ≤ Cs ^ 2 * lam c := by
    have : (Cs * lam c) ^ 2 = Cs ^ 2 * (lam c * lam c) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hlam0, hlam1]) (sq_nonneg _)
  have h5 := hε n hn
  linarith only [h3, h4, h5]

/-- The squared defect at a site: `(a_n - u_n)² + ε_n² ≤ (C_s² + C_s) λ` for `λ ≤ 1`. -/
lemma Q_le {P : UpperParams} {c Cs : ℝ} (hCs : 0 ≤ Cs) (hlam0 : 0 ≤ lam c) (hlam1 : lam c ≤ 1)
    (hδ : ∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hε : ∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) {n : ℕ} (hn : 2 ≤ n) :
    (airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2 ≤ (Cs ^ 2 + Cs) * lam c :=
  Q_le_of_seqs hCs hlam0 hlam1 hδ hε hn

/-- Generic `∑_{n ≥ 2} Π_n(0)/(a_1 - a_n) ≤ K_1 λ`. -/
lemma pi0_div_sum_of_tail {u e : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u e)
    {c Cs CT : ℝ} (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hlam0 : 0 ≤ lam c) (hlam1 : lam c ≤ 1)
    (hδ : ∀ k : ℕ, 2 ≤ k → |airyZero k - u k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hε : ∀ k : ℕ, 2 ≤ k → e k ^ 2 ≤ Cs * lam c)
    (hT : ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ, airyProdTailExcept 1 n u e (airyZero n : ℂ) = (T : ℂ) → T ≤ CT)
    (hsum : Summable (fun m : ℕ => ((airyWindowProd 1 (airyZero 1 - 0) u e (airyZero (m + 2) : ℂ)).re /
      airyAi' (airyZero (m + 2)) ^ 2) / (airyZero 1 - airyZero (m + 2)))) :
    ∑' m : ℕ, ((airyWindowProd 1 (airyZero 1 - 0) u e (airyZero (m + 2) : ℂ)).re /
      airyAi' (airyZero (m + 2)) ^ 2) / (airyZero 1 - airyZero (m + 2)) ≤
      (CT * (Cs ^ 2 + Cs) * (10 / 9) ^ 2 * ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ)) * lam c := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(4 / 3) : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  have hs2 : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ)) := (summable_nat_add_iff 2).mpr hs
  have hbound : ∀ m : ℕ, ((airyWindowProd 1 (airyZero 1 - 0) u e (airyZero (m + 2) : ℂ)).re /
      airyAi' (airyZero (m + 2)) ^ 2) / (airyZero 1 - airyZero (m + 2)) ≤
      (CT * (Cs ^ 2 + Cs) * (10 / 9) ^ 2 * lam c) * ((m + 2 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) := by
    intro m
    set n := m + 2 with hn
    have hn2 : 2 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hgn := g_ge hn2
    have hp : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
    have hg : 0 < airyZero 1 - airyZero n := by linarith
    have h1 := pi0_le_of_tail hH hT hn2
    have hQ := Q_le_of_seqs hCs hlam0 hlam1 hδ hε hn2
    have hQ0 : 0 ≤ (airyZero n - u n) ^ 2 + e n ^ 2 := by positivity
    have e' : (n : ℝ) ^ (-(4 / 3) : ℝ) = ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ ^ 2 := by
      rw [← Real.rpow_neg hn0.le, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    rw [e']
    have hinv : (airyZero 1 - airyZero n)⁻¹ ≤ 10 / 9 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
      rw [inv_eq_one_div, div_le_iff₀ hg]
      have : (10 / 9 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹) * (airyZero 1 - airyZero n) ≥
          (10 / 9 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹) * (9 / 10 * (n : ℝ) ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hgn (by positivity)
      have e2 : (10 / 9 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹) * (9 / 10 * (n : ℝ) ^ (2 / 3 : ℝ)) = 1 := by
        field_simp
      linarith
    have hinv0 : 0 ≤ (airyZero 1 - airyZero n)⁻¹ := (inv_pos.mpr hg).le
    calc ((airyWindowProd 1 (airyZero 1 - 0) u e (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2) /
            (airyZero 1 - airyZero n)
        ≤ (CT * ((airyZero n - u n) ^ 2 + e n ^ 2) / (airyZero 1 - airyZero n)) /
            (airyZero 1 - airyZero n) := by gcongr
      _ = CT * ((airyZero n - u n) ^ 2 + e n ^ 2) * ((airyZero 1 - airyZero n)⁻¹) ^ 2 := by field_simp
      _ ≤ CT * ((Cs ^ 2 + Cs) * lam c) * (10 / 9 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹) ^ 2 := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑' m : ℕ, (CT * (Cs ^ 2 + Cs) * (10 / 9) ^ 2 * lam c) * ((m + 2 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) :=
        hsum.tsum_le_tsum hbound (hs2.mul_left _)
    _ = (CT * (Cs ^ 2 + Cs) * (10 / 9) ^ 2 * ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ)) * lam c := by
        rw [tsum_mul_left]; ring

/-- `∑_{n ≥ 2} Π_n^{(D)}(0)/(a_1 - a_n) ≤ K_1 λ` over `D : UpperDatum`. -/
lemma pi0_div_sumOf (D : OuterStrip.UpperDatum) (P : UpperParams) {c Cs CT : ℝ} (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT)
    (hlam0 : 0 ≤ lam c) (hlam1 : lam c ≤ 1)
    (hδ : ∀ k : ℕ, 2 ≤ k → |airyZero k - uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤
      Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hε : ∀ k : ℕ, 2 ≤ k → epsUOf D P c k ^ 2 ≤ Cs * lam c)
    (hT : ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ,
      airyProdTailExcept 1 n (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c)
        (airyZero n : ℂ) = (T : ℂ) → T ≤ CT)
    (hsum : Summable (fun m : ℕ => Pi0Of D P c (m + 2) / (airyZero 1 - airyZero (m + 2)))) :
    ∑' m : ℕ, Pi0Of D P c (m + 2) / (airyZero 1 - airyZero (m + 2)) ≤
      (CT * (Cs ^ 2 + Cs) * (10 / 9) ^ 2 * ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ)) * lam c :=
  pi0_div_sum_of_tail (wtip_tail_hypOf D P c) hCs hCT hlam0 hlam1 hδ hε hT hsum

/-- `∑_{n ≥ 2} Π_n(0)/(a_1 - a_n) ≤ K_1 λ`, `K_1 = C_T (C_s² + C_s)(10/9)² Z_0`. -/
lemma pi0_div_sum (P : UpperParams) {c Cs CT : ℝ} (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hlam0 : 0 ≤ lam c) (hlam1 : lam c ≤ 1)
    (hδ : ∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hε : ∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c)
    (hT : ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ, airyProdTailExcept 1 n (uSite P.toCutoffParams c) (epsU P c) (airyZero n : ℂ) = (T : ℂ) →
      T ≤ CT)
    (hsum : Summable (fun m : ℕ => Pi0 P c (m + 2) / (airyZero 1 - airyZero (m + 2)))) :
    ∑' m : ℕ, Pi0 P c (m + 2) / (airyZero 1 - airyZero (m + 2)) ≤
      (CT * (Cs ^ 2 + Cs) * (10 / 9) ^ 2 * ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ)) * lam c :=
  pi0_div_sum_of_tail (wtip_tail_hyp P c) hCs hCT hlam0 hlam1 hδ hε hT hsum

/-- Generic `∑_{n > 2N} Π_n(0) ≤ 2 A (2N)^{-7/3}` for any `(u, e)` equal to `(uWKB, 0)` beyond `2N`. -/
lemma pi0_tail_sum_of_cutoff {u e : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u e) {N : ℕ} (hN : 1 ≤ N)
    (hu_cut : ∀ n : ℕ, ¬ n ≤ 2 * N → u n = uWKB n)
    (he_cut : ∀ n : ℕ, ¬ n ≤ 2 * N → e n = 0)
    {CT C0 : ℝ} (hCT : 0 ≤ CT)
    (hZ : ∀ k : ℕ, 1 ≤ k → |deltaWKB k| ≤ C0 * (k : ℝ) ^ (-(4 / 3) : ℝ))
    (hT : ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ, airyProdTailExcept 1 n u e (airyZero n : ℂ) = (T : ℂ) → T ≤ CT) :
    ∑' m : ℕ, (airyWindowProd 1 (airyZero 1 - 0) u e (airyZero (2 * N + 1 + m) : ℂ)).re /
        airyAi' (airyZero (2 * N + 1 + m)) ^ 2 ≤
      2 * (CT * C0 ^ 2 * (10 / 9)) * ((2 * N : ℕ) : ℝ) ^ (-(7 / 3) : ℝ) := by
  set M : ℕ := 2 * N with hM
  have hM1 : 1 ≤ M := by omega
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set A : ℝ := CT * C0 ^ 2 * (10 / 9) with hA
  have hA0 : 0 ≤ A := by positivity
  have hbound : ∀ m : ℕ, (airyWindowProd 1 (airyZero 1 - 0) u e (airyZero (M + 1 + m) : ℂ)).re /
      airyAi' (airyZero (M + 1 + m)) ^ 2 ≤
      A * (M : ℝ) ^ (-(4 / 3) : ℝ) * ((((M + 1 + m : ℕ) : ℝ)) ^ 2)⁻¹ := by
    intro m
    set n := M + 1 + m with hn
    have hn2 : 2 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnM : (M : ℝ) ≤ n := by exact_mod_cast (by omega : M ≤ n)
    have hgn := g_ge hn2
    have hp : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
    have hg : 0 < airyZero 1 - airyZero n := by linarith
    have h1 := pi0_le_of_tail hH hT hn2
    have hk2 : ¬ n ≤ 2 * N := by omega
    have e1 : u n = uWKB n := hu_cut n hk2
    have e2 : e n = 0 := he_cut n hk2
    have hdel : (airyZero n - u n) ^ 2 + e n ^ 2 ≤ C0 ^ 2 * (n : ℝ) ^ (-(8 / 3) : ℝ) := by
      rw [e1, e2]
      have h := hZ n (by omega)
      have h' : |airyZero n - uWKB n| ≤ C0 * (n : ℝ) ^ (-(4 / 3) : ℝ) := h
      have := pow_le_pow_left₀ (abs_nonneg _) h' 2
      rw [sq_abs] at this
      have e0 : ((n : ℝ) ^ (-(4 / 3) : ℝ)) ^ 2 = (n : ℝ) ^ (-(8 / 3) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
      have e' : (C0 * (n : ℝ) ^ (-(4 / 3) : ℝ)) ^ 2 = C0 ^ 2 * (n : ℝ) ^ (-(8 / 3) : ℝ) := by
        rw [mul_pow, e0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      linarith [e']
    have hinv : (airyZero 1 - airyZero n)⁻¹ ≤ 10 / 9 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
      rw [inv_eq_one_div, div_le_iff₀ hg]
      have e3 : (n : ℝ) ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add hn0]; norm_num
      have : (10 / 9 * (n : ℝ) ^ (-(2 / 3) : ℝ)) * (airyZero 1 - airyZero n) ≥
          (10 / 9 * (n : ℝ) ^ (-(2 / 3) : ℝ)) * (9 / 10 * (n : ℝ) ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hgn (by positivity)
      nlinarith only [this, e3]
    have hinv0 : 0 ≤ (airyZero 1 - airyZero n)⁻¹ := (inv_pos.mpr hg).le
    have hn43 : (n : ℝ) ^ (-(4 / 3) : ℝ) ≤ (M : ℝ) ^ (-(4 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hM0 hnM (by norm_num)
    have hprod : (n : ℝ) ^ (-(8 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) =
        (n : ℝ) ^ (-(4 / 3) : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
      have e2 : ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hn0.le, Real.rpow_two]
      rw [e2, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      norm_num
    calc (airyWindowProd 1 (airyZero 1 - 0) u e (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2
        ≤ CT * ((airyZero n - u n) ^ 2 + e n ^ 2) / (airyZero 1 - airyZero n) := h1
      _ = CT * ((airyZero n - u n) ^ 2 + e n ^ 2) * (airyZero 1 - airyZero n)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ CT * (C0 ^ 2 * (n : ℝ) ^ (-(8 / 3) : ℝ)) * (10 / 9 * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by gcongr
      _ = A * ((n : ℝ) ^ (-(8 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by rw [hA]; ring
      _ = A * ((n : ℝ) ^ (-(4 / 3) : ℝ) * ((n : ℝ) ^ 2)⁻¹) := by rw [hprod]
      _ ≤ A * ((M : ℝ) ^ (-(4 / 3) : ℝ) * ((n : ℝ) ^ 2)⁻¹) := by gcongr
      _ = _ := by ring
  refine (Real.tsum_le_of_sum_range_le (fun m => pi0_nonneg_of_tail hH (by omega)) fun K => ?_)
  have hsub : ∑ m ∈ Finset.range K, (airyWindowProd 1 (airyZero 1 - 0) u e (airyZero (M + 1 + m) : ℂ)).re /
      airyAi' (airyZero (M + 1 + m)) ^ 2 ≤
      ∑ m ∈ Finset.range K, A * (M : ℝ) ^ (-(4 / 3) : ℝ) * ((((M + 1 + m : ℕ) : ℝ)) ^ 2)⁻¹ :=
    Finset.sum_le_sum fun m _ => hbound m
  refine hsub.trans ?_
  rw [← Finset.mul_sum]
  have hIoo : ∑ m ∈ Finset.range K, ((((M + 1 + m : ℕ) : ℝ)) ^ 2)⁻¹ ≤ 2 / ((M : ℝ) + 1) := by
    have := sum_Ioo_inv_sq_le (α := ℝ) M (M + 1 + K)
    refine le_trans (le_of_eq ?_) this
    rw [← Finset.Ico_add_one_left_eq_Ioo, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by congr 1; omega) fun m _ => ?_
    rw [add_comm (M + 1) m]
  have hq : 0 ≤ A * (M : ℝ) ^ (-(4 / 3) : ℝ) := mul_nonneg hA0 (Real.rpow_nonneg hM0.le _)
  calc A * (M : ℝ) ^ (-(4 / 3) : ℝ) * ∑ m ∈ Finset.range K, ((((M + 1 + m : ℕ) : ℝ)) ^ 2)⁻¹
      ≤ A * (M : ℝ) ^ (-(4 / 3) : ℝ) * (2 / ((M : ℝ) + 1)) := mul_le_mul_of_nonneg_left hIoo hq
    _ ≤ A * (M : ℝ) ^ (-(4 / 3) : ℝ) * (2 / (M : ℝ)) := by gcongr; linarith
    _ = 2 * A * (M : ℝ) ^ (-(7 / 3) : ℝ) := by
        have : (M : ℝ) ^ (-(7 / 3) : ℝ) = (M : ℝ) ^ (-(4 / 3) : ℝ) * (M : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hM0]; norm_num
        rw [this]; field_simp

/-- `∑_{n > 2N} Π_n^{(D)}(0) ≤ 2 A (2N)^{-7/3}` over `D : UpperDatum`. -/
lemma pi0_tail_sumOf (D : OuterStrip.UpperDatum) (P : UpperParams) {c CT C0 : ℝ} (hCT : 0 ≤ CT)
    (hZ : ∀ k : ℕ, 1 ≤ k → |deltaWKB k| ≤ C0 * (k : ℝ) ^ (-(4 / 3) : ℝ))
    (hT : ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ,
      airyProdTailExcept 1 n (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c)
        (airyZero n : ℂ) = (T : ℂ) → T ≤ CT) (hN : 1 ≤ Nsplit P.toCutoffParams c) :
    ∑' m : ℕ, Pi0Of D P c (2 * Nsplit P.toCutoffParams c + 1 + m) ≤
      2 * (CT * C0 ^ 2 * (10 / 9)) * ((2 * Nsplit P.toCutoffParams c : ℕ) : ℝ) ^ (-(7 / 3) : ℝ) :=
  pi0_tail_sum_of_cutoff (wtip_tail_hypOf D P c) hN
    (fun n hn => by
      have hn2 : ¬ n ≤ 2 * Nsplit P.toCutoffParams c := by omega
      have hn3 : ¬ n ≤ Nsplit P.toCutoffParams c := by omega
      simp only [uSiteOf, hn3, hn2, ite_false])
    (fun n hn => by
      have hn2 : ¬ n ≤ 2 * Nsplit P.toCutoffParams c := by omega
      simp only [epsUOf, hn2, and_false, ite_false])
    hCT hZ hT

/-- `∑_{n > 2N} Π_n(0) ≤ 2 A (2N)^{-7/3}`, `A = C_T C_0² (10/9)`. -/
lemma pi0_tail_sum (P : UpperParams) {c CT C0 : ℝ} (hCT : 0 ≤ CT)
    (hZ : ∀ k : ℕ, 1 ≤ k → |deltaWKB k| ≤ C0 * (k : ℝ) ^ (-(4 / 3) : ℝ))
    (hT : ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ, airyProdTailExcept 1 n (uSite P.toCutoffParams c) (epsU P c) (airyZero n : ℂ) = (T : ℂ) →
      T ≤ CT) (hN : 1 ≤ Nsplit P.toCutoffParams c) :
    ∑' m : ℕ, Pi0 P c (2 * Nsplit P.toCutoffParams c + 1 + m) ≤
      2 * (CT * C0 ^ 2 * (10 / 9)) * ((2 * Nsplit P.toCutoffParams c : ℕ) : ℝ) ^ (-(7 / 3) : ℝ) :=
  pi0_tail_sum_of_cutoff (wtip_tail_hyp P c) hN
    (fun n hn => by
      have hn2 : ¬ n ≤ 2 * Nsplit P.toCutoffParams c := by omega
      have hn3 : ¬ n ≤ Nsplit P.toCutoffParams c := by omega
      simp only [uSite, hn3, hn2, ite_false])
    (fun n hn => by
      have hn2 : ¬ n ≤ 2 * Nsplit P.toCutoffParams c := by omega
      simp only [epsU, hn2, and_false, ite_false])
    hCT hZ hT

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.pi0_tail_sumOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi0_tail_sumOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.pi0_div_sumOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi0_div_sumOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.pi0_tail_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi0_tail_sum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.pi0_div_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi0_div_sum

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
