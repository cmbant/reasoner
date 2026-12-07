module

public import FormalResearch.SignUncertainty.AiryFiniteException
public import FormalResearch.Special.AiryCftQUnc

/-!
# General Hermite–Biehler Finite-Exception Rigidity (`clark_airy.tex`, Lemma H.2a / `lem:hb-uniqueness`)

Source: `CFT/common/clark_airy.tex`, **Lemma H.2a** (`lem:hb-uniqueness`, lines 169–210) and eq.
`(eq:hb-profile)`.

This module applies Lemma Q3 (`ap:finite-exception`, `AiryFiniteException.lean`) to every
Hermite–Biehler pair `(P, Q)` (`AiryPQHB P Q`), covering both `Q ≠ 0` and `Q = 0` (`P = C c`,
`c ≠ 0`, `m = 1`, `N = c Ai`):

* `hbLevel P Q`: the paper's level `m = max (2 deg P + 1) (2 deg Q + 2)` with the convention
  `deg 0 = -∞` (`hbLevel P Q = at47_m P Q` when `Q ≠ 0`, and `hbLevel P Q = 1` when `Q = 0` and
  `AiryPQHB P Q`).
* `hb_finite_exception_exists`: converse existence for arbitrary finite node sets `J` and real
  polynomials `R` with `R = 0 ∨ R.natDegree + hbLevel P Q ≤ J.card`.
* `hb_finite_exception`: **Lemma H.2a (`lem:hb-uniqueness`)** in full generality for an arbitrary
  finite set `J` of zeros of `N = P Ai + Q Ai'`.
* `hb_terminal_uniqueness`: the terminal-node clause (`J = {t_1, …, t_m}`, `H = -b G_N`,
  `b = ‖H‖₁ / ‖G_N‖₁`, `H'(t_j) ≠ 0`) for every `AiryPQHB P Q` (both `Q ≠ 0` and `Q = 0`).
* `hb_uniqueness_from_general`, `airy_m1_uniqueness_from_general`: re-derivations of the existing
  declarations `hb_uniqueness` and `airy_m1_uniqueness` (`HermiteBiehlerUniq.lean`) as corollaries
  of `hb_finite_exception` / `hb_terminal_uniqueness`.
-/

@[expose] public section

open Complex Polynomial MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.Special

/-! ### Part 1: Hermite–Biehler level `m` and `Q = 0` classification -/

/-- The Hermite–Biehler level `m = max (2 deg P + 1) (2 deg Q + 2)` with `deg 0 = -∞`
(`clark_airy.tex`, eq. `(eq:hb-profile)`): equals `at47_m P Q` when `Q ≠ 0`, and `2 deg P + 1`
when `Q = 0`. -/
noncomputable def hbLevel (P Q : ℝ[X]) : ℕ :=
  if Q = 0 then 2 * P.natDegree + 1 else at47_m P Q

lemma hbLevel_eq_at47_m (P Q : ℝ[X]) (hQ : Q ≠ 0) : hbLevel P Q = at47_m P Q := by
  simp [hbLevel, hQ]

lemma hbLevel_pos (P Q : ℝ[X]) : 1 ≤ hbLevel P Q := by
  unfold hbLevel
  split_ifs
  · omega
  · unfold at47_m; omega

lemma airyPQHB_P_ne_zero_or_Q_ne_zero {P Q : ℝ[X]} (hHB : AiryPQHB P Q) : P ≠ 0 ∨ Q ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨rfl, rfl⟩ := h
  exact hHB.F_ne_zero (by simp [airyPQF])

/-- If `(P, 0)` is Hermite–Biehler, then `P` is a nonzero real constant (`P = C c`, `c ≠ 0`). -/
lemma hb_eq_C_of_Q_eq_zero {P Q : ℝ[X]} (hHB : AiryPQHB P Q) (hQ : Q = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ P = Polynomial.C c := by
  subst hQ
  have hPne : P ≠ 0 := (airyPQHB_P_ne_zero_or_Q_ne_zero hHB).resolve_right (not_not.mpr rfl)
  let Pc : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hPc_ne : Pc ≠ 0 := Polynomial.map_ne_zero hPne
  have hno_roots : Pc.roots = 0 := by
    by_contra hne
    obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hne
    have hPw : airyPQc P w = 0 := by
      have := (Polynomial.mem_roots hPc_ne).mp hw
      simpa [Pc, airyPQc] using this
    have h1 : w.im < 0 := hHB w (by rw [airyPQc_zero, hPw]; simp)
    have hPw' : airyPQc P ((starRingEnd ℂ) w) = 0 := by
      have hconj := conj_airyPQc P w
      rw [hPw, map_zero] at hconj
      exact hconj.symm
    have h2 : ((starRingEnd ℂ) w).im < 0 := hHB ((starRingEnd ℂ) w) (by rw [airyPQc_zero, hPw']; simp)
    simp only [Complex.conj_im] at h2
    linarith only [h1, h2]
  have hs := IsAlgClosed.splits Pc
  have hdeg_c : Pc.natDegree = 0 := by
    rw [hs.natDegree_eq_card_roots, hno_roots]; simp
  have hdeg : P.natDegree = 0 := by
    have hmap : Pc.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective P
    omega
  refine ⟨P.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
  intro h0
  apply hPne
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]

lemma hbLevel_eq_one_of_Q_eq_zero {P Q : ℝ[X]} (hHB : AiryPQHB P Q) (hQ : Q = 0) :
    hbLevel P Q = 1 := by
  obtain ⟨c, -, rfl⟩ := hb_eq_C_of_Q_eq_zero hHB hQ
  simp [hbLevel, hQ]

/-- Exact exponent match `m - 3/2 = 2κ` (`clark_airy.tex`, line 194) for every `(P, Q) ≠ (0, 0)`. -/
lemma hbLevel_sub_three_halves_eq_kappa {P Q : ℝ[X]} (hPQ : P ≠ 0 ∨ Q ≠ 0) :
    (hbLevel P Q : ℝ) - 3 / 2 = airyPQkappa P Q := by
  unfold hbLevel airyPQkappa
  rcases airyPQ_domP_or_domQ P Q hPQ with hP | hQ
  · simp only [hP, ite_true]
    rcases hP with ⟨rfl, _⟩ | ⟨_, hQne, hdeg⟩
    · simp only [ite_true]; push_cast; ring
    · simp only [hQne, ite_false]
      have hm : at47_m P Q = 2 * P.natDegree + 1 := by unfold at47_m; omega
      rw [hm]; push_cast; ring
  · have hnotP : ¬ AiryPQDomP P Q := fun hp => airyPQ_not_domP_domQ P Q ⟨hp, hQ⟩
    simp only [hnotP, hQ.1, ite_false]
    have hm : at47_m P Q = 2 * Q.natDegree + 2 := by
      unfold at47_m
      rcases hQ.2 with rfl | hdeg
      · simp
      · omega
    rw [hm]; push_cast; ring

/-! ### Part 2: Verifying the hypotheses of Lemma Q3 for every `AiryPQHB P Q` -/

lemma airyPQN_real (P Q : ℝ[X]) (x : ℝ) : (airyPQN P Q (x : ℂ)).im = 0 := by
  rw [airyPQN_ofReal]; simp

lemma airyPQN_zeros_real_simple {P Q : ℝ[X]} (hHB : AiryPQHB P Q) :
    ∀ z : ℂ, airyPQN P Q z = 0 → z.im = 0 ∧ deriv (airyPQN P Q) z ≠ 0 := by
  intro z hz
  refine ⟨airyPQ_zero_im hHB hz, ?_⟩
  by_cases hQ : Q = 0
  · obtain ⟨c, hc, rfl⟩ := hb_eq_C_of_Q_eq_zero hHB hQ
    subst hQ
    have hNeq : airyPQN (Polynomial.C c) 0 = fun w : ℂ => (c : ℂ) * airyAiC w := by
      funext w; simp [airyPQN, airyPQc_C, airyPQc_zero]
    rw [hNeq] at hz ⊢
    have hA0 : airyAiC z = 0 := (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hc)
    obtain ⟨n, hn1, rfl⟩ := (airyAiC_eq_zero_iff z).mp hA0
    have hd : deriv (fun w : ℂ => (c : ℂ) * airyAiC w) (airyZero n : ℂ) =
        (c : ℂ) * deriv airyAiC (airyZero n : ℂ) :=
      ((differentiable_airyAiC _).hasDerivAt.const_mul (c : ℂ)).deriv
    rw [hd]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) (airyZero_deriv_ne_zero n)
  · rw [deriv_airyPQN]
    exact airyPQ_simple_of_HB hHB hQ z hz

private lemma airyZero_lt_of_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    airyZero b < airyZero a := by
  induction b with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · exact airyZero_strictAnti ha
    · exact (airyZero_strictAnti (by omega)).trans (ih hlt)

/-- Positive quadrature on `𝒢` for every Hermite–Biehler pair `(P, Q)` (unifying `Q ≠ 0` via
`airyPQ_hasSum_unc` and `Q = 0` via `airyQ_hasSum_unc`). -/
theorem airyPQN_positive_quadrature {P Q : ℝ[X]} (hHB : AiryPQHB P Q) :
    ∃ w : {t : ℝ // airyPQN P Q (t : ℂ) = 0} → ℝ, (∀ t, 0 < w t) ∧
      ∀ F : ℂ → ℂ, InAiryClass F →
        HasSum (fun t : {t : ℝ // airyPQN P Q (t : ℂ) = 0} => (F (t.1 : ℂ)).re * w t)
          (∫ x : ℝ, (F (x : ℂ)).re) := by
  by_cases hQ : Q = 0
  · obtain ⟨c, hc, rfl⟩ := hb_eq_C_of_Q_eq_zero hHB hQ
    subst hQ
    have hNeq : ∀ z : ℂ, airyPQN (Polynomial.C c) 0 z = (c : ℂ) * airyAiC z := fun z => by
      simp [airyPQN, airyPQc_C, airyPQc_zero]
    let w : {t : ℝ // airyPQN (Polynomial.C c) 0 (t : ℂ) = 0} → ℝ :=
      fun t => 1 / (airyAi' t.1) ^ 2
    have hw_pos : ∀ t : {t : ℝ // airyPQN (Polynomial.C c) 0 (t : ℂ) = 0}, 0 < w t := by
      intro t
      have hA0 : airyAiC (t.1 : ℂ) = 0 := by
        have h := t.2; rw [hNeq] at h
        exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hc)
      obtain ⟨n, -, hn⟩ := (airyAiC_eq_zero_iff (t.1 : ℂ)).mp hA0
      have htn : t.1 = airyZero n := Complex.ofReal_injective hn
      have hd_ne : airyAi' t.1 ≠ 0 := by
        intro h0
        apply airyZero_deriv_ne_zero n
        rw [← htn, deriv_airyAiC_ofReal, h0]; simp
      dsimp [w]; positivity
    refine ⟨w, hw_pos, fun F hF => ?_⟩
    obtain ⟨hFd, hFi, ⟨C, ν, hC, hFb⟩, -⟩ := hF
    have hq := airyQ_hasSum_unc hFd hFi hC hFb
    have hq_re := Complex.hasSum_re hq
    have hre_int : (∫ x : ℝ, F (x : ℂ)).re = ∫ x : ℝ, (F (x : ℂ)).re := (integral_re hFi).symm
    rw [hre_int] at hq_re
    -- Bijection `ℕ ≃ {t : ℝ // airyPQN (C c) 0 t = 0}` via `n ↦ airyZero (n + 1)`.
    let e_to : ℕ → {t : ℝ // airyPQN (Polynomial.C c) 0 (t : ℂ) = 0} := fun n =>
      ⟨airyZero (n + 1), by rw [hNeq, airyAiC_airyZero, mul_zero]⟩
    have he_bij : Function.Bijective e_to := by
      constructor
      · intro n₁ n₂ h
        have hval : airyZero (n₁ + 1) = airyZero (n₂ + 1) := congrArg Subtype.val h
        rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
        · exact absurd hval (airyZero_lt_of_lt (by omega) (by omega)).ne'
        · exact heq
        · exact absurd hval (airyZero_lt_of_lt (by omega) (by omega)).ne
      · intro ⟨t, ht⟩
        rw [hNeq] at ht
        have hA0 : airyAiC (t : ℂ) = 0 :=
          (mul_eq_zero.mp ht).resolve_left (Complex.ofReal_ne_zero.mpr hc)
        obtain ⟨n, hn1, hnt⟩ := (airyAiC_eq_zero_iff (t : ℂ)).mp hA0
        refine ⟨n - 1, Subtype.ext ?_⟩
        dsimp [e_to]
        have h1 : n - 1 + 1 = n := by omega
        rw [h1]
        exact (Complex.ofReal_injective hnt).symm
    let e := Equiv.ofBijective e_to he_bij
    rw [← e.hasSum_iff]
    refine hq_re.congr_fun fun n => ?_
    change (F (airyZero (n + 1) : ℂ)).re * (1 / airyAi' (airyZero (n + 1)) ^ 2) =
      (F (airyZero (n + 1) : ℂ) / deriv airyAiC (airyZero (n + 1) : ℂ) ^ 2).re
    rw [deriv_airyAiC_ofReal, ← Complex.ofReal_pow, div_eq_mul_inv (F _), ← Complex.ofReal_inv,
      Complex.re_mul_ofReal, one_div]
  · let w : {t : ℝ // airyPQN P Q (t : ℂ) = 0} → ℝ :=
      fun t => airyPQDr P Q t.1 / ((airyPQN' P Q (t.1 : ℂ)).re) ^ 2
    have hw_pos : ∀ t : {t : ℝ // airyPQN P Q (t : ℂ) = 0}, 0 < w t := by
      intro t
      obtain ⟨hD, hN'⟩ := airyPQ_zero_weight_pos hHB hQ t.2
      have hre_ne : (airyPQN' P Q (t.1 : ℂ)).re ≠ 0 := by
        intro h0
        apply hN'
        rw [airyPQN'_ofReal] at h0 ⊢
        rw [Complex.ofReal_re] at h0
        rw [h0]; simp
      dsimp [w]; positivity
    refine ⟨w, hw_pos, fun F hF => ?_⟩
    obtain ⟨hFd, hFi, ⟨C, ν, hC, hFb⟩, -⟩ := hF
    have hq := airyPQ_hasSum_unc hHB hQ hFd hFi hC hFb
    have hq_re := Complex.hasSum_re hq
    have hre_int : (∫ x : ℝ, F (x : ℂ)).re = ∫ x : ℝ, (F (x : ℂ)).re := (integral_re hFi).symm
    rw [hre_int] at hq_re
    let e : {t : ℝ // airyPQN P Q (t : ℂ) = 0} ≃ {z : ℂ // airyPQN P Q z = 0} :=
      { toFun := fun t => ⟨(t.1 : ℂ), t.2⟩
        invFun := fun z => ⟨z.1.re, by
          have hz := z.2
          rw [airyPQ_zero_eq_ofReal hHB hz] at hz
          exact hz⟩
        left_inv := fun t => Subtype.ext (by simp)
        right_inv := fun z => Subtype.ext (airyPQ_zero_eq_ofReal hHB z.2).symm }
    rw [← e.hasSum_iff] at hq_re
    refine hq_re.congr_fun fun t => ?_
    change (F (t.1 : ℂ)).re * (airyPQDr P Q t.1 / (airyPQN' P Q (t.1 : ℂ)).re ^ 2) =
      (F (t.1 : ℂ) * (airyPQD P Q (t.1 : ℂ) / airyPQN' P Q (t.1 : ℂ) ^ 2)).re
    have hN'c : airyPQN' P Q (t.1 : ℂ) = (((airyPQN' P Q (t.1 : ℂ)).re : ℝ) : ℂ) := by
      rw [airyPQN'_ofReal, Complex.ofReal_re]
    rw [airyPQD_ofReal, hN'c, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.re_mul_ofReal,
      Complex.ofReal_re]

/-- Global upper bound `‖N(z)‖² ≤ C (1 + ‖z‖)^{m - 3/2} e(z)` for every `(P, Q) ≠ (0, 0)`. -/
lemma airyPQN_norm_sq_upper (P Q : ℝ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ, ‖airyPQN P Q z‖ ^ 2 ≤ C * (1 + ‖z‖) ^ ((hbLevel P Q : ℝ) - 3 / 2) * airyEnv z := by
  set BP := ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k|
  set BQ := ∑ k ∈ Finset.range (Q.natDegree + 1), |Q.coeff k|
  have hBP0 : 0 ≤ BP := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBQ0 : 0 ≤ BQ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 * (BP ^ 2 * 9 + BQ ^ 2 * 25), by positivity, fun z => ?_⟩
  set x : ℝ := 1 + ‖z‖
  have hx1 : 1 ≤ x := by linarith only [norm_nonneg z]
  have hx0 : 0 < x := by linarith only [hx1]
  have henv : 0 < airyEnv z := airyEnv_pos z
  have hPterm : ‖airyPQc P z‖ ^ 2 * ‖airyAiC z‖ ^ 2 ≤
      BP ^ 2 * 9 * x ^ ((hbLevel P Q : ℝ) - 3 / 2) * airyEnv z := by
    by_cases hP : P = 0
    · rw [hP, airyPQc_zero, norm_zero, zero_pow two_ne_zero, zero_mul]
      have : 0 ≤ x ^ ((hbLevel 0 Q : ℝ) - 3 / 2) := Real.rpow_nonneg hx0.le _
      have : 0 ≤ airyEnv z := henv.le
      positivity
    · have h1 : ‖airyPQc P z‖ ^ 2 ≤ BP ^ 2 * x ^ (2 * P.natDegree) := by
        have hp := at47_cpoly_norm_le P z
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2
        rw [mul_pow, ← pow_mul, mul_comm P.natDegree 2] at hsq
        exact hsq
      have h2 := airyAiC_norm_sq_le z
      have hexp : x ^ (2 * P.natDegree) * x ^ (-(1 / 2 : ℝ)) =
          x ^ ((2 * (P.natDegree : ℝ) + 1) - 3 / 2) := by
        rw [← Real.rpow_natCast x (2 * P.natDegree), ← Real.rpow_add hx0]
        congr 1; push_cast; ring
      have hdeg_le : (2 * (P.natDegree : ℝ) + 1) - 3 / 2 ≤ (hbLevel P Q : ℝ) - 3 / 2 := by
        have hnat : 2 * P.natDegree + 1 ≤ hbLevel P Q := by
          unfold hbLevel
          split_ifs
          · exact le_rfl
          · exact at47_m_ge_P P Q
        have hcast : (2 * (P.natDegree : ℝ) + 1) ≤ (hbLevel P Q : ℝ) := by exact_mod_cast hnat
        linarith only [hcast]
      have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      calc ‖airyPQc P z‖ ^ 2 * ‖airyAiC z‖ ^ 2
          ≤ (BP ^ 2 * x ^ (2 * P.natDegree)) * (9 * x ^ (-(1 / 2 : ℝ)) * airyEnv z) := h3
        _ = BP ^ 2 * 9 * (x ^ (2 * P.natDegree) * x ^ (-(1 / 2 : ℝ))) * airyEnv z := by ring
        _ = BP ^ 2 * 9 * x ^ ((2 * (P.natDegree : ℝ) + 1) - 3 / 2) * airyEnv z := by rw [hexp]
        _ ≤ BP ^ 2 * 9 * x ^ ((hbLevel P Q : ℝ) - 3 / 2) * airyEnv z := by
            have hpow_le := Real.rpow_le_rpow_of_exponent_le hx1 hdeg_le
            have henv0 := henv.le
            gcongr
  have hQterm : ‖airyPQc Q z‖ ^ 2 * ‖deriv airyAiC z‖ ^ 2 ≤
      BQ ^ 2 * 25 * x ^ ((hbLevel P Q : ℝ) - 3 / 2) * airyEnv z := by
    by_cases hQ : Q = 0
    · rw [hQ, airyPQc_zero, norm_zero, zero_pow two_ne_zero, zero_mul]
      have : 0 ≤ x ^ ((hbLevel P 0 : ℝ) - 3 / 2) := Real.rpow_nonneg hx0.le _
      have : 0 ≤ airyEnv z := henv.le
      positivity
    · have h1 : ‖airyPQc Q z‖ ^ 2 ≤ BQ ^ 2 * x ^ (2 * Q.natDegree) := by
        have hq := at47_cpoly_norm_le Q z
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hq 2
        rw [mul_pow, ← pow_mul, mul_comm Q.natDegree 2] at hsq
        exact hsq
      have h2 := at47_airyAiC_deriv_norm_sq_le z
      have hexp : x ^ (2 * Q.natDegree) * x ^ (1 / 2 : ℝ) =
          x ^ ((2 * (Q.natDegree : ℝ) + 2) - 3 / 2) := by
        rw [← Real.rpow_natCast x (2 * Q.natDegree), ← Real.rpow_add hx0]
        congr 1; push_cast; ring
      have hdeg_le : (2 * (Q.natDegree : ℝ) + 2) - 3 / 2 ≤ (hbLevel P Q : ℝ) - 3 / 2 := by
        have hnat : 2 * Q.natDegree + 2 ≤ hbLevel P Q := by
          rw [hbLevel_eq_at47_m P Q hQ]
          exact at47_m_ge_Q P Q
        have hcast : (2 * (Q.natDegree : ℝ) + 2) ≤ (hbLevel P Q : ℝ) := by exact_mod_cast hnat
        linarith only [hcast]
      have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      calc ‖airyPQc Q z‖ ^ 2 * ‖deriv airyAiC z‖ ^ 2
          ≤ (BQ ^ 2 * x ^ (2 * Q.natDegree)) * (25 * x ^ (1 / 2 : ℝ) * airyEnv z) := h3
        _ = BQ ^ 2 * 25 * (x ^ (2 * Q.natDegree) * x ^ (1 / 2 : ℝ)) * airyEnv z := by ring
        _ = BQ ^ 2 * 25 * x ^ ((2 * (Q.natDegree : ℝ) + 2) - 3 / 2) * airyEnv z := by rw [hexp]
        _ ≤ BQ ^ 2 * 25 * x ^ ((hbLevel P Q : ℝ) - 3 / 2) * airyEnv z := by
            have hpow_le := Real.rpow_le_rpow_of_exponent_le hx1 hdeg_le
            have henv0 := henv.le
            gcongr
  have hN_tri : ‖airyPQN P Q z‖ ≤
      ‖airyPQc P z‖ * ‖airyAiC z‖ + ‖airyPQc Q z‖ * ‖deriv airyAiC z‖ := by
    unfold airyPQN
    exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
  have hN_sq : ‖airyPQN P Q z‖ ^ 2 ≤
      2 * (‖airyPQc P z‖ ^ 2 * ‖airyAiC z‖ ^ 2 + ‖airyPQc Q z‖ ^ 2 * ‖deriv airyAiC z‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hN_tri 2
    nlinarith only [hsq, sq_nonneg (‖airyPQc P z‖ * ‖airyAiC z‖ - ‖airyPQc Q z‖ * ‖deriv airyAiC z‖)]
  linarith only [hN_sq, hPterm, hQterm]

/-- Good-circle lower bound `c (1 + s)^{m - 3/2} e(z) ≤ ‖N(z)‖²` on circles `‖z‖ = s → ∞`. -/
lemma airyPQN_norm_sq_circle_lower {P Q : ℝ[X]} (hPQ : P ≠ 0 ∨ Q ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ R : ℝ, ∃ s : ℝ, R ≤ s ∧ ∀ z : ℂ, ‖z‖ = s →
        c * (1 + s) ^ ((hbLevel P Q : ℝ) - 3 / 2) * airyEnv z ≤ ‖airyPQN P Q z‖ ^ 2 := by
  obtain ⟨c, hc, k₀, hk₀⟩ := airyPQ_good_circle_kappa P Q hPQ
  set κ : ℝ := (hbLevel P Q : ℝ) - 3 / 2
  have hκ_eq : κ = airyPQkappa P Q := hbLevel_sub_three_halves_eq_kappa hPQ
  refine ⟨c / 2 ^ |κ|, by positivity, fun R => ?_⟩
  let k : ℕ := max (max k₀ 1) ⌈R⌉₊
  obtain ⟨s, hs1, -, hs⟩ := hk₀ k ((le_max_left k₀ 1).trans (le_max_left _ _))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have : 1 ≤ k := (le_max_right k₀ 1).trans (le_max_left _ _)
    exact_mod_cast this
  have hsR : R ≤ s := (Nat.le_ceil R).trans
    ((by exact_mod_cast le_max_right (max k₀ 1) ⌈R⌉₊ : (⌈R⌉₊ : ℝ) ≤ (k : ℝ)).trans hs1)
  have hs_ge1 : 1 ≤ s := hk1.trans hs1
  refine ⟨s, hsR, fun z hz => ?_⟩
  have hcirc := (hs z hz).2.1
  rw [← hκ_eq] at hcirc
  have hpow := at47_one_add_rpow_le (ν := κ) hs_ge1
  have h2pos : (0 : ℝ) < 2 ^ |κ| := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : (1 + s) ^ κ / 2 ^ |κ| ≤ s ^ κ := (div_le_iff₀ h2pos).mpr (by linarith only [hpow])
  have henv : 0 ≤ airyEnv z := (airyEnv_pos z).le
  calc c / 2 ^ |κ| * (1 + s) ^ κ * airyEnv z
      = c * ((1 + s) ^ κ / 2 ^ |κ|) * airyEnv z := by ring
    _ ≤ c * s ^ κ * airyEnv z := by gcongr
    _ ≤ ‖airyPQN P Q z‖ ^ 2 := hcirc

/-! ### Part 3: General Lemma H.2a (`lem:hb-uniqueness`) -/

/-- **Converse existence for Lemma H.2a (`lem:hb-uniqueness`)**: for any Hermite–Biehler pair
`(P, Q)` (`AiryPQHB P Q`), any finite set `J` of zeros of `N = P Ai + Q Ai'`, and any real
polynomial `R` with `R = 0 ∨ R.natDegree + hbLevel P Q ≤ J.card`, there is a unique entire `H`
with `H(z) ∏_{t ∈ J} (t - z) = N(z)² R(z)`; it belongs to `𝒢`, has `∫ H = 0`, vanishes at every
zero of `N`, and satisfies `H'(t) = 0` at every zero `t ∉ J`. -/
theorem hb_finite_exception_exists {P Q : ℝ[X]} (hHB : AiryPQHB P Q)
    (J : Finset ℝ) (hJz : ∀ t ∈ J, airyPQN P Q (t : ℂ) = 0)
    (R : ℝ[X]) (hdeg : R = 0 ∨ R.natDegree + hbLevel P Q ≤ J.card) :
    ∃! H : ℂ → ℂ, Differentiable ℂ H ∧
      (∀ z : ℂ, H z * ∏ t ∈ J, ((t : ℂ) - z) = airyPQN P Q z ^ 2 * Polynomial.aeval z R) ∧
      InAiryClass H ∧
      (∫ x : ℝ, (H (x : ℂ)).re) = 0 ∧
      (∀ t : ℝ, airyPQN P Q (t : ℂ) = 0 → H (t : ℂ) = 0) ∧
      (∀ t : ℝ, airyPQN P Q (t : ℂ) = 0 → t ∉ J → deriv H (t : ℂ) = 0) := by
  obtain ⟨w, -, hquad⟩ := airyPQN_positive_quadrature hHB
  exact airy_finite_exception_exists (differentiable_airyPQN P Q) (airyPQN_real P Q) hquad
    (hbLevel P Q) (airyPQN_norm_sq_upper P Q) J hJz R hdeg

/-- **Lemma H.2a (`lem:hb-uniqueness`, general finite exceptional set `J`)**
(`CFT/common/clark_airy.tex`, lines 169–180): for any Hermite–Biehler pair `(P, Q)`
(`AiryPQHB P Q`, covering both `Q ≠ 0` and `Q = 0`) and any finite set `J` of zeros of
`N = P Ai + Q Ai'`, the functions `H ∈ 𝒢` with `∫ H ≥ 0`, `H(t) ≤ 0` at every zero `t` of `N`,
and `H'(t) = 0` at every zero `t ∉ J` are precisely the entire functions satisfying
`H(z) ∏_{t ∈ J} (t - z) = N(z)² R(z)` for a real polynomial `R` with
`deg R ≤ |J| - m` (`R = 0 ∨ R.natDegree + hbLevel P Q ≤ J.card`). -/
theorem hb_finite_exception {P Q : ℝ[X]} (hHB : AiryPQHB P Q)
    (J : Finset ℝ) (hJz : ∀ t ∈ J, airyPQN P Q (t : ℂ) = 0) (H : ℂ → ℂ) :
    (InAiryClass H ∧
      0 ≤ ∫ x : ℝ, (H (x : ℂ)).re ∧
      (∀ t : ℝ, airyPQN P Q (t : ℂ) = 0 → (H (t : ℂ)).re ≤ 0) ∧
      (∀ t : ℝ, airyPQN P Q (t : ℂ) = 0 → t ∉ J → deriv H (t : ℂ) = 0))
    ↔
    (Differentiable ℂ H ∧
      ∃ R : ℝ[X], (R = 0 ∨ R.natDegree + hbLevel P Q ≤ J.card) ∧
        ∀ z : ℂ, H z * ∏ t ∈ J, ((t : ℂ) - z) = airyPQN P Q z ^ 2 * Polynomial.aeval z R) := by
  obtain ⟨w, hw_pos, hquad⟩ := airyPQN_positive_quadrature hHB
  have hNne : ∃ z : ℂ, airyPQN P Q z ≠ 0 := ⟨I, fun h0 => by
    have := airyPQ_zero_im hHB h0; simp at this⟩
  have hPQ := airyPQHB_P_ne_zero_or_Q_ne_zero hHB
  exact airy_finite_exception (differentiable_airyPQN P Q) (airyPQN_real P Q) hNne
    (airyPQN_zeros_real_simple hHB) hw_pos hquad (hbLevel P Q)
    (airyPQN_norm_sq_upper P Q) (airyPQN_norm_sq_circle_lower hPQ) J hJz H

/-! ### Part 4: Terminal-node rigidity and re-derivation of `hb_uniqueness` and `airy_m1_uniqueness` -/

private lemma deriv_ne_zero_of_mul_prod_sub_eq_sq {P Q : ℝ[X]} (hHB : AiryPQHB P Q)
    (S : Finset ℝ) (hSz : ∀ t ∈ S, airyPQN P Q (t : ℂ) = 0)
    {G : ℂ → ℂ} (hGd : Differentiable ℂ G)
    (hGeq : ∀ z : ℂ, G z * ∏ t ∈ S, ((t : ℂ) - z) = airyPQN P Q z ^ 2)
    {t : ℝ} (ht : t ∈ S) :
    deriv G (t : ℂ) ≠ 0 := by
  have hNd := differentiable_airyPQN P Q
  have hGeq' : ∀ z : ℂ, G z * at47_pr S z = (((-1 : ℝ) ^ S.card : ℝ) : ℂ) * airyPQN P Q z ^ 2 := by
    intro z
    have hprod : ∏ s ∈ S, ((s : ℂ) - z) = (((-1 : ℝ) ^ S.card : ℝ) : ℂ) * at47_pr S z := by
      unfold at47_pr
      push_cast
      rw [← Finset.prod_const (b := (-1 : ℂ)), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ => by ring
    have h := hGeq z
    rw [hprod] at h
    have h1 : ((((-1 : ℝ) ^ S.card : ℝ) : ℂ)) ^ 2 = 1 := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination ((((-1 : ℝ) ^ S.card : ℝ) : ℂ)) * h - (G z * at47_pr S z) * h1
  have hprt : at47_pr S (t : ℂ) = 0 := at47_pr_eq_zero ht
  have heq_fn : (fun z => G z * at47_pr S z) =
      fun z => (((-1 : ℝ) ^ S.card : ℝ) : ℂ) * airyPQN P Q z ^ 2 := funext hGeq'
  have hGt : G (t : ℂ) = 0 := by
    have hd1 : deriv (fun z => G z * at47_pr S z) (t : ℂ) =
        deriv G (t : ℂ) * at47_pr S (t : ℂ) + G (t : ℂ) * deriv (at47_pr S) (t : ℂ) :=
      ((hGd _).hasDerivAt.mul ((at47_pr_differentiable S _).hasDerivAt)).deriv
    have hsq : deriv (fun z => airyPQN P Q z ^ 2) (t : ℂ) = 0 := by
      have hd_sq := (hNd (t : ℂ)).hasDerivAt.pow 2
      change deriv (airyPQN P Q ^ 2) (t : ℂ) = 0
      rw [hd_sq.deriv, hSz t ht]; simp
    have hd2 : deriv (fun z => (((-1 : ℝ) ^ S.card : ℝ) : ℂ) * airyPQN P Q z ^ 2) (t : ℂ) = 0 := by
      have hd_sq_diff : Differentiable ℂ (fun z => airyPQN P Q z ^ 2) := by fun_prop
      rw [((hd_sq_diff (t : ℂ)).hasDerivAt.const_mul _).deriv, hsq, mul_zero]
    rw [heq_fn, hd2, hprt, mul_zero, zero_add] at hd1
    exact (mul_eq_zero.mp hd1.symm).resolve_right (at47_pr_deriv_ne_zero ht)
  intro hG't
  have h1 := at47_deriv2_mul_zero hGd (at47_pr_differentiable S) hGt hG't hprt
  have hd_sq : Differentiable ℂ (fun z => airyPQN P Q z ^ 2) := by fun_prop
  have e2 : deriv (fun z => (((-1 : ℝ) ^ S.card : ℝ) : ℂ) * airyPQN P Q z ^ 2) =
      fun z => (((-1 : ℝ) ^ S.card : ℝ) : ℂ) * deriv (fun z => airyPQN P Q z ^ 2) z := by
    funext z; exact (((hd_sq z).hasDerivAt.const_mul _).deriv)
  have h_cm2 : deriv (fun z => (((-1 : ℝ) ^ S.card : ℝ) : ℂ) * deriv (fun z => airyPQN P Q z ^ 2) z)
      (t : ℂ) = (((-1 : ℝ) ^ S.card : ℝ) : ℂ) * deriv (deriv (fun z => airyPQN P Q z ^ 2)) (t : ℂ) :=
    (((hd_sq.deriv (t : ℂ)).hasDerivAt.const_mul _).deriv)
  rw [heq_fn, e2, h_cm2, at47_deriv2_sq hNd (hSz t ht)] at h1
  have hε : (((-1 : ℝ) ^ S.card : ℝ) : ℂ) ≠ 0 := by push_cast; exact pow_ne_zero _ (by norm_num)
  have hN'ne : deriv (airyPQN P Q) (t : ℂ) ≠ 0 := (airyPQN_zeros_real_simple hHB _ (hSz t ht)).2
  have h2 : (2 : ℂ) * deriv (airyPQN P Q) (t : ℂ) ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hε
  rcases mul_eq_zero.mp h2 with h20 | hN20
  · norm_num at h20
  · exact hN'ne (pow_eq_zero_iff two_ne_zero |>.mp hN20)

/-- **Lemma H.2a (`lem:hb-uniqueness`, terminal-node clause for all Hermite–Biehler `(P, Q)`)**:
covering both `Q ≠ 0` and `Q = 0` (`m = 1`). Proved directly from `hb_finite_exception`. -/
theorem hb_terminal_uniqueness {P Q : ℝ[X]} (hHB : AiryPQHB P Q) (S : Finset ℝ)
    (hcard : S.card = hbLevel P Q) (hSz : ∀ t ∈ S, airyPQN P Q (t : ℂ) = 0)
    (hS_top : ∀ x : ℝ, airyPQN P Q (x : ℂ) = 0 → x ∉ S → ∀ t ∈ S, x < t)
    {tm : ℝ} (htm : tm ∈ S) (hmin : ∀ t ∈ S, tm ≤ t)
    {G_N : ℂ → ℂ} (hGd : Differentiable ℂ G_N)
    (hGeq : ∀ z : ℂ, G_N z * ∏ t ∈ S, ((t : ℂ) - z) = airyPQN P Q z ^ 2)
    {H : ℂ → ℂ} (hH : InAiryClass H)
    (hHint : 0 ≤ ∫ x : ℝ, (H (x : ℂ)).re)
    (hHS : ∀ t ∈ S, t ≠ tm → (H (t : ℂ)).re ≤ 0)
    (hHneg : ∀ x : ℝ, x ≤ tm → (H (x : ℂ)).re ≤ 0) :
    ∃ b : ℝ, 0 ≤ b ∧ (∀ z : ℂ, H z = -((b : ℂ) * G_N z)) ∧
      ((∃ z : ℂ, H z ≠ 0) →
        0 < b ∧
        0 < ∫ x : ℝ, ‖G_N (x : ℂ)‖ ∧
        b = (∫ x : ℝ, ‖H (x : ℂ)‖) / (∫ x : ℝ, ‖G_N (x : ℂ)‖) ∧
        ∀ t ∈ S, deriv H (t : ℂ) ≠ 0) := by
  have hHnodes : ∀ t : ℝ, airyPQN P Q (t : ℂ) = 0 → (H (t : ℂ)).re ≤ 0 := by
    intro t ht
    by_cases htS : t ∈ S
    · by_cases httm : t = tm
      · subst httm; exact hHneg t le_rfl
      · exact hHS t htS httm
    · exact hHneg t (hS_top t ht htS tm htm).le
  obtain ⟨w, hw_pos, hquad⟩ := airyPQN_positive_quadrature hHB
  obtain ⟨-, hHvan⟩ := airy_finite_exception_vanish hw_pos hquad hH hHint hHnodes
  have hHderiv : ∀ t : ℝ, airyPQN P Q (t : ℂ) = 0 → t ∉ S → deriv H (t : ℂ) = 0 := by
    intro t ht htS
    have hlt : t < tm := hS_top t ht htS tm htm
    refine deriv_eq_zero_of_isLocalMax_zero hH.1 hH.2.2.2 (hHvan t ht) ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    exact hHneg x (le_of_lt hx)
  obtain ⟨-, R, hdeg, hHeq⟩ := (hb_finite_exception hHB S hSz H).mp ⟨hH, hHint, hHnodes, hHderiv⟩
  have hRdeg0 : R.natDegree = 0 := by
    rcases hdeg with rfl | hle
    · simp
    · omega
  set c : ℝ := R.coeff 0
  have hReq : R = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hRdeg0
  have hHcG : ∀ z : ℂ, H z = (c : ℂ) * G_N z := fun z =>
    eq_of_mul_prod_sub_eq hH.1.continuous (continuous_const.mul hGd.continuous) (fun w => by
      rw [hHeq w, hReq, Polynomial.aeval_C, Complex.coe_algebraMap]
      calc airyPQN P Q w ^ 2 * (c : ℂ)
          = (c : ℂ) * airyPQN P Q w ^ 2 := by ring
        _ = (c : ℂ) * (G_N w * ∏ t ∈ S, ((t : ℂ) - w)) := by rw [← hGeq w]
        _ = ((c : ℂ) * G_N w) * ∏ t ∈ S, ((t : ℂ) - w) := by ring) z
  -- Determine the sign `c ≤ 0` from a point `x < tm` where `N(x) ≠ 0`.
  obtain ⟨x₁, hx₁lt, hx₁ne⟩ := at47_exists_real_ne_zero hHB tm
  have hprod_x₁_pos : 0 < ∏ t ∈ S, (t - x₁) :=
    Finset.prod_pos fun t ht => sub_pos.mpr (hx₁lt.trans_le (hmin t ht))
  have hc_le : c ≤ 0 := by
    have hN1_re : (airyPQN P Q (x₁ : ℂ)).re ≠ 0 := fun h0 =>
      hx₁ne (Complex.ext h0 (airyPQN_real P Q x₁))
    have hN1 : airyPQN P Q (x₁ : ℂ) = (((airyPQN P Q (x₁ : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (airyPQN_real P Q x₁)
    have hH1 : H (x₁ : ℂ) = (((H (x₁ : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (hH.2.2.2 x₁)
    have hEq := congrArg Complex.re (hHeq (x₁ : ℂ))
    have hprod_c : ∏ t ∈ S, ((t : ℂ) - (x₁ : ℂ)) = ((∏ t ∈ S, (t - x₁) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hH1, hprod_c, hN1, hReq, Polynomial.aeval_C, Complex.coe_algebraMap, ← Complex.ofReal_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at hEq
    have hlhs_le : (H (x₁ : ℂ)).re * ∏ t ∈ S, (t - x₁) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hHneg x₁ hx₁lt.le) hprod_x₁_pos.le
    have hNsq_pos : 0 < (airyPQN P Q (x₁ : ℂ)).re ^ 2 := sq_pos_of_ne_zero hN1_re
    nlinarith only [hEq, hlhs_le, hNsq_pos]
  set b : ℝ := -c
  have hb_nn : 0 ≤ b := by linarith only [hc_le]
  have hHbG : ∀ z : ℂ, H z = -((b : ℂ) * G_N z) := fun z => by
    rw [hHcG z]; dsimp [b]; push_cast; ring
  refine ⟨b, hb_nn, hHbG, fun ⟨z₀, hz₀⟩ => ?_⟩
  have hb_pos : 0 < b := lt_of_le_of_ne hb_nn fun hb0 => hz₀ (by rw [hHbG z₀, ← hb0]; simp)
  -- Show `G_N ∈ 𝒢` via `hb_finite_exception_exists` with `R = 1`.
  obtain ⟨F, ⟨hFd, hFeq, hFin, -, -, -⟩, -⟩ :=
    hb_finite_exception_exists hHB S hSz 1 (Or.inr (by simp [hcard]))
  have hGF : G_N = F := funext fun z =>
    eq_of_mul_prod_sub_eq hGd.continuous hFd.continuous (fun w => by
      rw [hGeq w, hFeq w, map_one, mul_one]) z
  have hGin : InAiryClass G_N := hGF ▸ hFin
  have hGx₁_ne : G_N (x₁ : ℂ) ≠ 0 := by
    intro h0
    have h := hGeq (x₁ : ℂ)
    rw [h0, zero_mul] at h
    exact hx₁ne (pow_eq_zero_iff two_ne_zero |>.mp h.symm)
  have hG_l1_pos : 0 < ∫ x : ℝ, ‖G_N (x : ℂ)‖ := by
    have hg_cont : Continuous (fun x : ℝ => ‖G_N (x : ℂ)‖) :=
      (hGd.continuous.comp Complex.continuous_ofReal).norm
    have hg_pos : 0 < ‖G_N (x₁ : ℂ)‖ := norm_pos_iff.mpr hGx₁_ne
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (‖G_N (x₁ : ℂ)‖ / 2)
      (by positivity)
    have hlow : ∀ x ∈ Ioo (x₁ - δ) (x₁ + δ), ‖G_N (x₁ : ℂ)‖ / 2 ≤ ‖G_N (x : ℂ)‖ := by
      intro x hx
      have hdist : dist ‖G_N (x : ℂ)‖ ‖G_N (x₁ : ℂ)‖ < ‖G_N (x₁ : ℂ)‖ / 2 :=
        hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hx.1, hx.2])
      rw [Real.dist_eq, abs_lt] at hdist
      linarith only [hdist.1]
    have hmono := setIntegral_mono_on
      (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      hGin.2.1.norm.integrableOn measurableSet_Ioo hlow
    have hval : ∫ _x in Ioo (x₁ - δ) (x₁ + δ), (‖G_N (x₁ : ℂ)‖ / 2 : ℝ) =
        (2 * δ) * (‖G_N (x₁ : ℂ)‖ / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith only [hδ])]
      ring
    have hle_tot := setIntegral_le_integral (s := Ioo (x₁ - δ) (x₁ + δ)) hGin.2.1.norm
      (Eventually.of_forall fun _ => norm_nonneg _)
    have hpos_prod : 0 < (2 * δ) * (‖G_N (x₁ : ℂ)‖ / 2) := by positivity
    linarith only [hmono, hval, hle_tot, hpos_prod]
  have hH_l1_eq : ∫ x : ℝ, ‖H (x : ℂ)‖ = b * ∫ x : ℝ, ‖G_N (x : ℂ)‖ := by
    have hpt : (fun x : ℝ => ‖H (x : ℂ)‖) = fun x : ℝ => b * ‖G_N (x : ℂ)‖ := by
      funext x
      rw [hHbG (x : ℂ), norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
    rw [hpt, integral_const_mul]
  have hb_ratio : b = (∫ x : ℝ, ‖H (x : ℂ)‖) / (∫ x : ℝ, ‖G_N (x : ℂ)‖) :=
    eq_div_of_mul_eq hG_l1_pos.ne' hH_l1_eq.symm
  have hH_deriv : ∀ t ∈ S, deriv H (t : ℂ) ≠ 0 := by
    intro t ht
    have hG'ne := deriv_ne_zero_of_mul_prod_sub_eq_sq hHB S hSz hGd hGeq ht
    have heq_fn : H = fun z => -((b : ℂ) * G_N z) := funext hHbG
    have hd : deriv (fun z => -((b : ℂ) * G_N z)) (t : ℂ) = -((b : ℂ) * deriv G_N (t : ℂ)) :=
      (((hGd (t : ℂ)).hasDerivAt.const_mul (b : ℂ)).neg).deriv
    rw [heq_fn, hd]
    exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hb_pos.ne') hG'ne)
  exact ⟨hb_pos, hG_l1_pos, hb_ratio, hH_deriv⟩

/-- Re-derivation of `HermiteBiehlerUniq.hb_uniqueness` (identical statement) as a corollary of
the general `hb_finite_exception` / `hb_terminal_uniqueness`. -/
theorem hb_uniqueness_from_general {P Q : ℝ[X]} (hHB : AiryPQHB P Q) (hQ : Q ≠ 0) (S : Finset ℝ)
    (hcard : S.card = at47_m P Q) (hSz : ∀ t ∈ S, airyPQN P Q (t : ℂ) = 0)
    (hS_top : ∀ x : ℝ, airyPQN P Q (x : ℂ) = 0 → x ∉ S → ∀ t ∈ S, x < t)
    {tm : ℝ} (htm : tm ∈ S) (hmin : ∀ t ∈ S, tm ≤ t)
    {G_N : ℂ → ℂ} (hGd : Differentiable ℂ G_N)
    (hGeq : ∀ z : ℂ, G_N z * at47_pr S z = (((-1 : ℝ) ^ S.card : ℝ) : ℂ) * airyPQN P Q z ^ 2)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hHi : Integrable (fun x : ℝ => H (x : ℂ)))
    {C ν : ℝ} (hC : 0 ≤ C) (hHb : ∀ u : ℂ, ‖H u‖ ≤ C * (1 + ‖u‖) ^ ν * airyEnv u)
    (hHreal : ∀ x : ℝ, (H (x : ℂ)).im = 0) (hHint : 0 ≤ (∫ x : ℝ, H (x : ℂ)).re)
    (hHS : ∀ t ∈ S, t ≠ tm → (H (t : ℂ)).re ≤ 0)
    (hHneg : ∀ x : ℝ, x ≤ tm → (H (x : ℂ)).re ≤ 0) :
    ∃ b : ℝ, 0 ≤ b ∧ (∀ z : ℂ, H z = -((b : ℂ) * G_N z)) ∧
      ((∃ z : ℂ, H z ≠ 0) →
        0 < b ∧
        0 < ∫ x : ℝ, ‖G_N (x : ℂ)‖ ∧
        b = (∫ x : ℝ, ‖H (x : ℂ)‖) / (∫ x : ℝ, ‖G_N (x : ℂ)‖) ∧
        ∀ t ∈ S, deriv H (t : ℂ) ≠ 0) := by
  have hGeq' : ∀ z : ℂ, G_N z * ∏ t ∈ S, ((t : ℂ) - z) = airyPQN P Q z ^ 2 := by
    intro z
    have hprod : ∏ t ∈ S, ((t : ℂ) - z) = (((-1 : ℝ) ^ S.card : ℝ) : ℂ) * at47_pr S z := by
      unfold at47_pr
      push_cast
      rw [← Finset.prod_const (b := (-1 : ℂ)), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ => by ring
    have h1 : ((((-1 : ℝ) ^ S.card : ℝ) : ℂ)) ^ 2 = 1 := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hprod]
    linear_combination ((((-1 : ℝ) ^ S.card : ℝ) : ℂ)) * hGeq z + airyPQN P Q z ^ 2 * h1
  have hHint' : 0 ≤ ∫ x : ℝ, (H (x : ℂ)).re := by
    have hre := integral_re hHi
    simp only [RCLike.re_to_complex] at hre
    linarith only [hre, hHint]
  exact hb_terminal_uniqueness hHB S (hcard.trans (hbLevel_eq_at47_m P Q hQ).symm)
    hSz hS_top htm hmin hGd hGeq' ⟨hHd, hHi, ⟨C, ν, hC, hHb⟩, hHreal⟩ hHint' hHS hHneg

/-- Re-derivation of `HermiteBiehlerUniq.airy_m1_uniqueness` (`(P, Q) = (1, 0)`, `m = 1`) as a
corollary of `hb_terminal_uniqueness`. -/
theorem airy_m1_uniqueness_from_general {H : ℂ → ℂ}
    (hHd : Differentiable ℂ H) (hHi : Integrable (fun x : ℝ => H (x : ℂ)))
    {C ν : ℝ} (hC : 0 ≤ C) (hHb : ∀ u : ℂ, ‖H u‖ ≤ C * (1 + ‖u‖) ^ ν * airyEnv u)
    (hHreal : ∀ x : ℝ, (H (x : ℂ)).im = 0) (hHint : 0 ≤ (∫ x : ℝ, H (x : ℂ)).re)
    (hHneg : ∀ x : ℝ, x ≤ airyZero 1 → (H (x : ℂ)).re ≤ 0) :
    ∃ b : ℝ, 0 ≤ b ∧ (∀ z : ℂ, H z = -((b : ℂ) * airyExtremal z)) ∧
      (∀ u : ℂ, u ≠ (airyZero 1 : ℂ) →
        H u = -((b : ℂ) * (airyAiC u ^ 2 / ((airyZero 1 : ℂ) - u)))) ∧
      ((∃ z : ℂ, H z ≠ 0) →
        0 < b ∧
        0 < ∫ x : ℝ, ‖airyExtremal (x : ℂ)‖ ∧
        b = (∫ x : ℝ, ‖H (x : ℂ)‖) / (∫ x : ℝ, ‖airyExtremal (x : ℂ)‖) ∧
        deriv H (airyZero 1 : ℂ) ≠ 0) := by
  have hHB : AiryPQHB (Polynomial.C 1) (0 : ℝ[X]) := by
    simpa using airyPQHB_C 1 0 (Or.inl one_ne_zero)
  have hN_eq : ∀ z : ℂ, airyPQN (Polynomial.C 1) (0 : ℝ[X]) z = airyAiC z := fun z => by
    simp [airyPQN, airyPQc]
  let S : Finset ℝ := {airyZero 1}
  have hcard : S.card = hbLevel (Polynomial.C 1) (0 : ℝ[X]) := by
    simp [S, hbLevel]
  have hSz : ∀ t ∈ S, airyPQN (Polynomial.C 1) (0 : ℝ[X]) (t : ℂ) = 0 := by
    intro t ht
    rw [Finset.mem_singleton.mp ht, hN_eq, airyAiC_airyZero]
  have hS_top : ∀ x : ℝ, airyPQN (Polynomial.C 1) (0 : ℝ[X]) (x : ℂ) = 0 → x ∉ S →
      ∀ t ∈ S, x < t := by
    intro x hx hxS t ht
    rw [Finset.mem_singleton.mp ht]
    rw [hN_eq] at hx
    obtain ⟨n, hn1, hnx⟩ := (airyAiC_eq_zero_iff (x : ℂ)).mp hx
    have hxn : x = airyZero n := Complex.ofReal_injective hnx
    have hne1 : n ≠ 1 := fun h => hxS (by simp [S, hxn, h])
    rw [hxn]
    exact airyZero_lt_of_lt (by omega) (by omega)
  have hGeq : ∀ z : ℂ, airyExtremal z * ∏ t ∈ S, ((t : ℂ) - z) =
      airyPQN (Polynomial.C 1) (0 : ℝ[X]) z ^ 2 := by
    intro z
    rw [Finset.prod_singleton, hN_eq]
    have h := sub_smul_dslope airyAiC (airyZero 1 : ℂ) z
    rw [airyAiC_airyZero, sub_zero, smul_eq_mul] at h
    unfold airyExtremal
    linear_combination (airyAiC z) * h
  have hHint' : 0 ≤ ∫ x : ℝ, (H (x : ℂ)).re := by
    have hre := integral_re hHi
    simp only [RCLike.re_to_complex] at hre
    linarith only [hre, hHint]
  obtain ⟨b, hb_nn, hHbG, hnz⟩ := hb_terminal_uniqueness hHB S hcard hSz hS_top
    (Finset.mem_singleton_self _) (fun t ht => (Finset.mem_singleton.mp ht).ge)
    differentiable_airyExtremal hGeq ⟨hHd, hHi, ⟨C, ν, hC, hHb⟩, hHreal⟩ hHint'
    (fun t ht hne => absurd (Finset.mem_singleton.mp ht) hne) hHneg
  refine ⟨b, hb_nn, hHbG, fun u hu => ?_, fun hne => ?_⟩
  · rw [hHbG u, airyExtremal_eq hu]
    have h1 : (airyZero 1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr hu.symm
    have h2 : u - (airyZero 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hu
    congr 1; field_simp [h1, h2]; ring
  · obtain ⟨h1, h2, h3, h4⟩ := hnz hne
    exact ⟨h1, h2, h3, h4 (airyZero 1) (Finset.mem_singleton_self _)⟩

/-- info: 'FormalResearch.SignUncertainty.hb_finite_exception_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hb_finite_exception_exists

/-- info: 'FormalResearch.SignUncertainty.hb_finite_exception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hb_finite_exception

/-- info: 'FormalResearch.SignUncertainty.hb_terminal_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hb_terminal_uniqueness

/-- info: 'FormalResearch.SignUncertainty.hb_uniqueness_from_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hb_uniqueness_from_general

/-- info: 'FormalResearch.SignUncertainty.airy_m1_uniqueness_from_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airy_m1_uniqueness_from_general

end FormalResearch.SignUncertainty
