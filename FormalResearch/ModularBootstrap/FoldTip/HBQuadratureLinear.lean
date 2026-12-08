module

public import FormalResearch.ModularBootstrap.FoldTip.SlitAveraging
public import FormalResearch.ModularBootstrap.FoldTip.TailsAndSlope
public import FormalResearch.ModularBootstrap.ConcreteBootstrap.ClarkDiscBounds
public import FormalResearch.ModularBootstrap.ConcreteBootstrap.QuadratureBounds
public import FormalResearch.SignUncertainty.HankelBootMultilevelNodes

/-!
# Unified Hermite–Biehler Good Circles, Defect Split, and `O(R)` Weight Sum

Auxiliary quadrature infrastructure for Lemma FT-R (`ft:riesz`,
`CFT/sign_uncertainty/paper/fold_tip_universality.tex`, lines 207–274) at every polynomial
Hermite–Biehler level `D : ShellHBData` (covering both `D.Q = 0` and `D.Q ≠ 0` uniformly):

* `HBGoodCircleLoose`, `hb_good_circle_window`: every real window `[t, t + 2]` (`t ≥ T₀`) contains
  a good radius `R` with `N ≠ 0` on `|u| = R` and `‖M/N ∓ i‖ e ≤ 168 √π` on the upper/lower
  semicircles (named `HBGoodCircleLoose` to distinguish from `FixedWeightBand.HBGoodCircle`).
* `hb_defect_ball_split`: unified integral-split quadrature defect bound on `ball 0 R'` (`R < R'`).
* `hb_weight_sum_linear`: `∑_{z ∈ hbZerosInDisc D R} hbWeight D z ≤ C_w * R` (`O(R)` weight sum)
  for every `D : ShellHBData` (both `D.Q = 0` and `D.Q ≠ 0`).
* `integral_pow_mul_exp_neg_le`, `factorial_le_succ_pow`, `ftEtaIntegrand_mul_exp_half_dom`:
  arc- and line-integral moment bounds used by `FiniteDiscBound.lean`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set Polynomial
open scoped Real

namespace FormalResearch.ModularBootstrap.FoldTip

open FormalResearch.Special FormalResearch.SignUncertainty
  FormalResearch.ModularBootstrap.ConcreteBootstrap

/-! ### Unified good circles, defect bound, and `O(R)` weight sum for `D : ShellHBData` -/

lemma shellHBData_PQ_ne_zero (D : ShellHBData) : D.P ≠ 0 ∨ D.Q ≠ 0 := by
  by_contra h
  push Not at h
  exact airyPQHB_ne_zero_real D.hHB 0 ⟨by simp [h.2], by simp [h.1]⟩

/-- Good circle predicate for `D : ShellHBData` at radius `R` with constant `C_gc = 168 √π`
(named `HBGoodCircleLoose` to avoid clashing with `FixedWeightBand.HBGoodCircle`). -/
def HBGoodCircleLoose (D : ShellHBData) (R : ℝ) : Prop :=
  0 < R ∧
  ∀ u : ℂ, ‖u‖ = R →
    airyPQN D.P D.Q u ≠ 0 ∧
    (0 ≤ u.im → ‖airyPQM D.P D.Q u / airyPQN D.P D.Q u - I‖ * airyEnv u ≤ 168 * √π) ∧
    (u.im ≤ 0 → ‖airyPQM D.P D.Q u / airyPQN D.P D.Q u + I‖ * airyEnv u ≤ 168 * √π)

/-- **Unified good-circle existence** for every `D : ShellHBData` (both `D.Q = 0` and `D.Q ≠ 0`):
every real window `[t, t + 2]` (`t ≥ T₀`) contains a good radius `R`. -/
theorem hb_good_circle_window (D : ShellHBData) :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → ∃ R : ℝ, t ≤ R ∧ R ≤ t + 2 ∧ HBGoodCircleLoose D R := by
  obtain ⟨k₀, hgc⟩ := airyPQ_good_circle D.P D.Q (shellHBData_PQ_ne_zero D)
  refine ⟨max (k₀ : ℝ) 100, le_max_right _ _, fun t ht => ?_⟩
  let k : ℕ := Nat.ceil t
  have hk0 : k₀ ≤ k := by
    have h1 : (k₀ : ℝ) ≤ (k : ℝ) := ((le_max_left _ _).trans ht).trans (Nat.le_ceil t)
    exact_mod_cast h1
  obtain ⟨R, hR1, hR2, hRprop⟩ := hgc k hk0
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100) ((le_max_right _ _).trans ht)
  have hk_lt : (k : ℝ) < t + 1 := Nat.ceil_lt_add_one ht_pos.le
  have hR_pos : 0 < R := lt_of_lt_of_le ht_pos ((Nat.le_ceil t).trans hR1)
  refine ⟨R, (Nat.le_ceil t).trans hR1, by linarith only [hR2, hk_lt], hR_pos, fun u hu => ?_⟩
  obtain ⟨hW, hlow, hup, hlo⟩ := hRprop u hu
  have hNne : airyPQN D.P D.Q u ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hlow
    have hen := airyEnv_pos u
    have hsr : 0 < √R := Real.sqrt_pos.mpr hR_pos
    have hpos : 0 < airyPQW D.P D.Q u ^ 2 * airyEnv u / (64 * π * √R) := by positivity
    linarith only [hlow, hpos]
  exact ⟨hNne, hup, hlo⟩

/-- **Unified integral-split defect bound** for every `D : ShellHBData` and `f` holomorphic on
`ball 0 R'` (`R < R'`). -/
theorem hb_defect_ball_split (D : ShellHBData) {f : ℂ → ℂ} {R R' : ℝ}
    (hgc : HBGoodCircleLoose D R) (hRR : R < R') (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R'))
    {B : ℝ → ℝ} (hB_int : IntervalIntegrable B volume (-π) π)
    (hB_bd : ∀ θ ∈ Icc (-π) π, ‖f (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) ≤ B θ) :
    ‖(∑ z ∈ hbZerosInDisc D R, f z * (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)) -
        ∫ x in (-R)..R, f (x : ℂ)‖ ≤
      (168 * √π / 2 * R) * ∫ θ in (-π)..π, B θ := by
  have hin : ∀ z ∈ hbZerosInDisc D R, ‖z‖ < R := by
    intro z hz
    obtain ⟨h0, hle⟩ := (mem_hbZerosInDisc D).mp hz
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd h0 (hgc.2 z heq).1
  have hder : ∀ z ∈ hbZerosInDisc D R, deriv (airyPQN D.P D.Q) z ≠ 0 := by
    intro z hz
    obtain ⟨h0, -⟩ := (mem_hbZerosInDisc D).mp hz
    rw [deriv_airyPQN]
    have hzr := airyPQ_zero_eq_ofReal D.hHB h0
    have hre_ne := (hb_zero_weight_pos_all D (hzr ▸ h0)).2
    intro hzero
    apply hre_ne
    rw [← hzr, hzero, Complex.zero_re]
  obtain ⟨c, s, hCD, hsum_eq⟩ := cft2_circleData_of_finset (differentiable_airyPQN D.P D.Q) hgc.1
    (hbZerosInDisc D R) hin (fun z hz => ((mem_hbZerosInDisc D).mp hz).1) hder
    (fun w hw h0 => (mem_hbZerosInDisc D).mpr ⟨h0, hw⟩)
  have hdef := cft2_defect_ball_split hCD (differentiable_airyPQM D.P D.Q) hRR hf airyEnv_pos
    (fun w hw him => (hgc.2 w hw).2.1 him) (fun w hw him => (hgc.2 w hw).2.2 him) hB_int hB_bd
  have hsum : (-(π : ℂ)) * (∑ i ∈ s, f (c i) * airyPQM D.P D.Q (c i) / deriv (airyPQN D.P D.Q) (c i)) =
      ∑ z ∈ hbZerosInDisc D R, f z * (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2) := by
    rw [hsum_eq (fun z => f z * airyPQM D.P D.Q z / deriv (airyPQN D.P D.Q) z), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨h0, -⟩ := (mem_hbZerosInDisc D).mp hz
    have hd := hder z hz
    rw [deriv_airyPQN] at hd ⊢
    rw [← airyPQ_weight_eq D.P D.Q h0 hd]
    ring
  rwa [hsum] at hdef

/-- Elementary algebraic sum bound `∑_{n < N} (n + 1)^{-1/3} ≤ (3/2) N^{2/3}`. -/
private lemma sum_range_rpow_neg_one_third (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤ (3 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep : ((N : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤
        (3 / 2 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) - (N : ℝ) ^ (2 / 3 : ℝ)) := by
      let a : ℝ := ((N : ℝ) + 1) ^ (1 / 3 : ℝ)
      let b : ℝ := (N : ℝ) ^ (1 / 3 : ℝ)
      have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith only [hN_nn]
      have ha_pos : 0 < a := Real.rpow_pos_of_pos hN1_pos _
      have hb_nn : 0 ≤ b := Real.rpow_nonneg hN_nn _
      have hba : b ≤ a := Real.rpow_le_rpow hN_nn (by linarith only []) (by norm_num)
      have ha3 : a ^ 3 = (N : ℝ) + 1 := by
        dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN1_pos.le]; norm_num
      have hb3 : b ^ 3 = (N : ℝ) := by
        dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_nn]; norm_num
      have ha2 : a ^ 2 = ((N + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
        dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN1_pos.le]; push_cast; norm_num
      have hb2 : b ^ 2 = (N : ℝ) ^ (2 / 3 : ℝ) := by
        dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_nn]; norm_num
      have hinv : ((N : ℝ) + 1) ^ (-(1 / 3 : ℝ)) = a⁻¹ := by
        dsimp only [a]; rw [Real.rpow_neg hN1_pos.le]
      rw [hinv, ← ha2, ← hb2]
      have hkey : 2 ≤ 3 * a * (a ^ 2 - b ^ 2) := by
        have hdiff3 : a ^ 3 - b ^ 3 = 1 := by linarith only [ha3, hb3]
        have hfac : (a - b) * (a + 2 * b) ≥ 0 := mul_nonneg (by linarith only [hba]) (by linarith only [ha_pos, hb_nn])
        nlinarith only [hdiff3, hfac, ha_pos, hb_nn]
      have hkey2 : 1 ≤ (3 / 2 : ℝ) * (a ^ 2 - b ^ 2) * a := by linarith only [hkey]
      exact (inv_le_iff_one_le_mul₀ ha_pos).mpr hkey2
    linarith only [ih, hstep]

/-- **Linear `O(R)` weight sum** for every `D : ShellHBData` (both `D.Q = 0` and `D.Q ≠ 0`):
`∑_{z ∈ hbZerosInDisc D R} hbWeight D z ≤ C_w * R` for all `R ≥ 1`. -/
theorem hb_weight_sum_linear (D : ShellHBData) :
    ∃ C_w : ℝ, 0 < C_w ∧ ∀ R : ℝ, 1 ≤ R → ∑ z ∈ hbZerosInDisc D R, hbWeight D z ≤ C_w * R := by
  classical
  by_cases hQ : D.Q = 0
  · obtain ⟨p₀, hp₀, hP⟩ := airyPQHB_eq_C_of_Q_eq_zero (hQ ▸ D.hHB)
    refine ⟨162 * π ^ 2, by positivity, fun R hR => ?_⟩
    have hwt_ai : ∀ z ∈ hbZerosInDisc D R, ∃ n : ℕ, 1 ≤ n ∧ z = (airyZero n : ℂ) ∧
        hbWeight D z ≤ 36 * π ^ 2 * ((n : ℝ)) ^ (-(1 / 3 : ℝ)) ∧ n < ⌈R ^ (3 / 2 : ℝ)⌉₊ + 1 := by
      intro z hz
      obtain ⟨hz0, hzR⟩ := (mem_hbZerosInDisc D).mp hz
      have hzr := airyPQ_zero_eq_ofReal D.hHB hz0
      have hAi0 : airyAi z.re = 0 := by
        have h1 := hzr ▸ hz0
        rw [airyPQN_ofReal, hP, hQ] at h1
        simp only [Polynomial.eval_C, Polynomial.eval_zero, zero_mul, add_zero,
          Complex.ofReal_eq_zero, mul_eq_zero] at h1
        exact h1.resolve_left hp₀
      have hle0 : z.re ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact (airyAi_pos hpos.le).ne' hAi0
      obtain ⟨n, hn1, hzn⟩ := exists_airyZero_eq hAi0 hle0
      have hzeq : z = (airyZero n : ℂ) := by rw [hzr, hzn]
      have hwt_eq : hbWeight D z = ‖((deriv airyAiC (airyZero n : ℂ)) ^ 2)⁻¹‖ := by
        have hN'_eq : airyPQN' D.P D.Q z = (p₀ : ℂ) * deriv airyAiC (airyZero n : ℂ) := by
          unfold airyPQN' airyPQc
          rw [hP, hQ, hzeq, Polynomial.map_C, Polynomial.map_zero, Polynomial.derivative_C,
            Polynomial.derivative_zero, Polynomial.eval_C, Polynomial.eval_zero]
          simp [airyAiC_airyZero]
        have hD_eq : airyPQD D.P D.Q z = (p₀ : ℂ) ^ 2 := by
          unfold airyPQD airyPQc
          simp [hP, hQ, sq]
        have hquot : airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2 = ((deriv airyAiC (airyZero n : ℂ)) ^ 2)⁻¹ := by
          rw [hD_eq, hN'_eq, mul_pow]
          have hp₀C : (p₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp₀
          field_simp [hp₀C]
        have hreal := hbWeight_real_of_zero D hz0
        have hnn := hbWeight_nonneg_of_zero D hz0
        have hnrm : ‖airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2‖ = hbWeight D z := by
          rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnn]
        rw [← hnrm, hquot]
      have hbd1 := airyZero_inv_deriv_sq_le n
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hab : (n : ℝ) ^ (2 / 3 : ℝ) ≤ -airyZero n := by
        by_cases hn2 : 2 ≤ n
        · have h1 := (airyZero_abs_bounds (n := n) hn2).1
          have h2 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hn_pos.le _
          linarith only [h1, h2]
        · have hn_eq1 : n = 1 := by omega
          subst hn_eq1
          have h1 := airyZero_one.2
          norm_num
          linarith only [h1]
      have hge_n : (n : ℝ) ^ (2 / 3 : ℝ) ≤ 1 + (-airyZero n) := by linarith only [hab]
      have hrpow_le : (1 + (-airyZero n)) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        have h1 : (1 + (-airyZero n)) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hge_n (by norm_num)
        rw [← Real.rpow_mul hn_pos.le] at h1
        norm_num at h1
        exact h1
      have hlt_N : n < ⌈R ^ (3 / 2 : ℝ)⌉₊ + 1 := by
        have h1 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ R := by
          have h2 : |airyZero n| ≤ R := by
            have := hzR; rw [hzeq, Complex.norm_real, Real.norm_eq_abs] at this; exact this
          have h2' : -airyZero n = |airyZero n| := (abs_of_neg (airyZero_neg n)).symm
          linarith only [hab, h2, h2']
        have h2 : (n : ℝ) ≤ R ^ (3 / 2 : ℝ) := by
          have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
          rw [← Real.rpow_mul hn_pos.le] at h3
          norm_num at h3
          exact h3
        have h3 : (n : ℝ) < (⌈R ^ (3 / 2 : ℝ)⌉₊ : ℝ) + 1 := by linarith only [h2, Nat.le_ceil (R ^ (3 / 2 : ℝ))]
        exact_mod_cast h3
      exact ⟨n, hn1, hzeq, by rw [hwt_eq]; exact hbd1.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity)), hlt_N⟩
    choose idx hidx using hwt_ai
    let N_ub : ℕ := ⌈R ^ (3 / 2 : ℝ)⌉₊ + 1
    let g_idx : ℂ → ℕ := fun z => if h : z ∈ hbZerosInDisc D R then idx z h - 1 else 0
    have hinj : Set.InjOn g_idx (hbZerosInDisc D R : Set ℂ) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hm1 : z₁ ∈ hbZerosInDisc D R := Finset.mem_coe.mp hz₁
      have hm2 : z₂ ∈ hbZerosInDisc D R := Finset.mem_coe.mp hz₂
      dsimp only [g_idx] at heq
      simp only [dite_eq_left, hm1, hm2] at heq
      have h1 := (hidx z₁ hm1).1
      have h2 := (hidx z₂ hm2).1
      have hidx_eq : idx z₁ hm1 = idx z₂ hm2 := by omega
      rw [(hidx z₁ hm1).2.1, (hidx z₂ hm2).2.1, hidx_eq]
    have hsum1 : ∑ z ∈ hbZerosInDisc D R, hbWeight D z ≤
        36 * π ^ 2 * ∑ z ∈ hbZerosInDisc D R, ((g_idx z : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      dsimp only [g_idx]
      simp only [dite_eq_left, hz]
      have h1 := (hidx z hz).1
      have hcast : (((idx z hz - 1 : ℕ) : ℝ) + 1) = (idx z hz : ℝ) := by
        rw [Nat.cast_sub h1]; simp
      rw [hcast]
      exact (hidx z hz).2.2.1
    have hsub : (hbZerosInDisc D R).image g_idx ⊆ Finset.range N_ub := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨z, hz, rfl⟩ := hm
      dsimp only [g_idx]
      simp only [dite_eq_left, hz, Finset.mem_range]
      have hlt := (hidx z hz).2.2.2
      omega
    have hsum2 : ∑ z ∈ hbZerosInDisc D R, ((g_idx z : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤
        (3 / 2 : ℝ) * (N_ub : ℝ) ^ (2 / 3 : ℝ) := by
      have himg := Finset.sum_image (f := fun m : ℕ => ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)))
        (s := hbZerosInDisc D R) (g := g_idx) (fun a ha b hb h => hinj ha hb h)
      rw [← himg]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_range_rpow_neg_one_third N_ub)
    have hNub_le : (N_ub : ℝ) ^ (2 / 3 : ℝ) ≤ 3 * R := by
      have h1 : (N_ub : ℝ) ≤ 3 * R ^ (3 / 2 : ℝ) := by
        have hc : (⌈R ^ (3 / 2 : ℝ)⌉₊ : ℝ) < R ^ (3 / 2 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h1R : (1 : ℝ) ≤ R ^ (3 / 2 : ℝ) := Real.one_le_rpow hR (by norm_num)
        dsimp only [N_ub]; push_cast; linarith only [hc, h1R]
      have h2 := Real.rpow_le_rpow (Nat.cast_nonneg N_ub) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity),
        ← Real.rpow_mul (by linarith only [hR])] at h2
      norm_num at h2
      have h32 : (3 : ℝ) ^ (2 / 3 : ℝ) ≤ 3 := by
        calc (3 : ℝ) ^ (2 / 3 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 3 := Real.rpow_one 3
      exact h2.trans (by nlinarith only [h32, hR])
    have hpi2 : 0 ≤ π ^ 2 := sq_nonneg π
    nlinarith only [hsum1, hsum2, hNub_le, hpi2]
  · -- Case `D.Q ≠ 0`
    obtain ⟨T₀, _, hT₀⟩ := airyPQ_weight_norm_le D.hHB hQ
    obtain ⟨T₁, _, hT₁⟩ := airyPQ_far_ex hQ
    obtain ⟨T_s, hTs_ge1, hTs⟩ := airyPQ_no_zero_sector D.P D.Q (Or.inr hQ)
    let T_cut : ℝ := max (max T₀ T₁) T_s
    have hT_ge1 : 1 ≤ T_cut := hTs_ge1.trans (le_max_right _ _)
    let C_near : ℝ := ∑ z ∈ hbZerosInDisc D T_cut, hbWeight D z
    have hC_near_nn : 0 ≤ C_near := Finset.sum_nonneg fun z hz =>
      hbWeight_nonneg_of_zero D ((mem_hbZerosInDisc D).mp hz).1
    refine ⟨C_near + 3969 * π ^ 2 + 1, by positivity, fun R hR => ?_⟩
    let S_near := (hbZerosInDisc D R).filter (fun z => -T_cut ≤ z.re)
    let S_far := (hbZerosInDisc D R).filter (fun z => z.re < -T_cut)
    have hsplit : ∑ z ∈ hbZerosInDisc D R, hbWeight D z =
        (∑ z ∈ S_near, hbWeight D z) + ∑ z ∈ S_far, hbWeight D z :=
      (Finset.sum_filter_add_sum_filter_not (hbZerosInDisc D R) (fun z => -T_cut ≤ z.re)
        (hbWeight D)).symm.trans (by congr 2; ext z; simp only [Finset.mem_filter, not_le, S_far])
    have hS_near_sub : S_near ⊆ hbZerosInDisc D T_cut := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hz0, _⟩ := (mem_hbZerosInDisc D).mp hz.1
      have hzr := airyPQ_zero_eq_ofReal D.hHB hz0
      have hz_ub : z.re ≤ T_cut := by
        by_contra hgt; push Not at hgt
        have hpos : 0 < z.re := by linarith only [hT_ge1, hgt]
        have hnorm : T_s ≤ ‖z‖ := by
          rw [hzr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
          exact (le_max_right _ _).trans hgt.le
        exact hTs z hnorm (by linarith only [norm_nonneg z, hpos]) hz0
      refine (mem_hbZerosInDisc D).mpr ⟨hz0, ?_⟩
      rw [hzr, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨hz.2, hz_ub⟩
    have hnear_le : ∑ z ∈ S_near, hbWeight D z ≤ C_near :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_near_sub fun z hz _ =>
        hbWeight_nonneg_of_zero D ((mem_hbZerosInDisc D).mp hz).1
    have hfar_inj : Set.InjOn (fun z : ℂ => airyNIdx z.re) (S_far : Set ℂ) := by
      intro z₁ hz₁ z₂ hz₂ hidx
      rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      obtain ⟨h10, _⟩ := (mem_hbZerosInDisc D).mp hz₁.1
      obtain ⟨h20, _⟩ := (mem_hbZerosInDisc D).mp hz₂.1
      have hr1 := airyPQ_zero_eq_ofReal D.hHB h10
      have hr2 := airyPQ_zero_eq_ofReal D.hHB h20
      have hT1 : ∀ t : ℝ, t ≤ -T_cut → D.Q.eval t ≠ 0 := fun t ht =>
        hT₁ t (ht.trans (neg_le_neg ((le_max_right T₀ T₁).trans (le_max_left _ T_s))))
      rw [hr1, hr2, airyPQ_injOn_far D.hHB hT1 hz₁.2.le hz₂.2.le (hr1 ▸ h10) (hr2 ▸ h20) hidx]
    let N_ub : ℕ := ⌈R ^ (3 / 2 : ℝ)⌉₊ + 1
    have hfar_term : ∀ z ∈ S_far,
        hbWeight D z ≤ 882 * π ^ 2 * ((airyNIdx z.re : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ∧
        airyNIdx z.re ∈ Finset.range N_ub := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hz0, hzR⟩ := (mem_hbZerosInDisc D).mp hz.1
      have hzr := airyPQ_zero_eq_ofReal D.hHB hz0
      have hQne : D.Q.eval z.re ≠ 0 :=
        hT₁ z.re (by linarith only [hz.2, (le_max_right T₀ T₁).trans (le_max_left _ T_s)])
      have hAi_ne := airyPQ_airyAi_ne hQne (hzr ▸ hz0)
      have hz1 : z.re ≤ -1 := by linarith only [hz.2, hT_ge1]
      have hgr := airyPQ_root_growth hAi_ne hz1
      have hT0_le : z.re ≤ -T₀ := by linarith only [hz.2, (le_max_left T₀ T₁).trans (le_max_left _ T_s)]
      have hle := hT₀ z.re hT0_le (hzr ▸ hz0)
      have hwt_nrm : hbWeight D z = ‖airyPQD D.P D.Q (z.re : ℂ) / airyPQN' D.P D.Q (z.re : ℂ) ^ 2‖ := by
        rw [← hzr, hbWeight_real_of_zero D hz0, Complex.norm_real,
          Real.norm_of_nonneg (hbWeight_nonneg_of_zero D hz0)]
      have hn1_pos : (0 : ℝ) < (airyNIdx z.re : ℝ) + 1 := by positivity
      have hsqrt_ge : ((airyNIdx z.re : ℝ) + 1) ^ (1 / 3 : ℝ) ≤ √(-z.re) := by
        have h6 : (((airyNIdx z.re : ℝ) + 1) ^ (1 / 3 : ℝ)) ^ 6 ≤ (√(-z.re)) ^ 6 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]; norm_num; exact hgr
        exact (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) (by norm_num : 6 ≠ 0)).mp h6
      have hinv_le : 1 / √(-z.re) ≤ ((airyNIdx z.re : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg hn1_pos.le, one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hn1_pos _) hsqrt_ge
      have hR_ge_z : -z.re ≤ R := by
        have habs : |z.re| ≤ R := by
          calc |z.re| = ‖(z.re : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
            _ = ‖z‖ := by rw [← hzr]
            _ ≤ R := hzR
        linarith only [(abs_le.mp habs).1]
      have hpow6 : (√(-z.re)) ^ 6 ≤ (R ^ (3 / 2 : ℝ)) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hR_ge_z) 6
        have hR6 : (√R) ^ 6 = (R ^ (3 / 2 : ℝ)) ^ 2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith only [hR]), ← Real.rpow_mul (by linarith only [hR])]; norm_num
        rwa [← hR6]
      have hidx_le : (airyNIdx z.re : ℝ) + 1 ≤ R ^ (3 / 2 : ℝ) :=
        (abs_le_of_sq_le_sq' (hgr.trans hpow6) (by positivity)).2
      have hidx_lt : (airyNIdx z.re : ℝ) < (⌈R ^ (3 / 2 : ℝ)⌉₊ : ℝ) + 1 := by
        linarith only [hidx_le, Nat.le_ceil (R ^ (3 / 2 : ℝ))]
      refine ⟨by rw [hwt_nrm]; exact hle.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity)),
        Finset.mem_range.mpr (by exact_mod_cast hidx_lt)⟩
    have hfar_le : ∑ z ∈ S_far, hbWeight D z ≤ 3969 * π ^ 2 * R := by
      have h1 : ∑ z ∈ S_far, hbWeight D z ≤
          882 * π ^ 2 * ∑ z ∈ S_far, ((airyNIdx z.re : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun z hz => (hfar_term z hz).1
      have hsub : S_far.image (fun z : ℂ => airyNIdx z.re) ⊆ Finset.range N_ub := by
        intro m hm
        rw [Finset.mem_image] at hm
        obtain ⟨z, hz, rfl⟩ := hm
        exact (hfar_term z hz).2
      have h2 : ∑ z ∈ S_far, ((airyNIdx z.re : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤
          (3 / 2 : ℝ) * (N_ub : ℝ) ^ (2 / 3 : ℝ) := by
        have himg := Finset.sum_image (f := fun m : ℕ => ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)))
          (s := S_far) (g := fun z : ℂ => airyNIdx z.re) (fun a ha b hb h => hfar_inj ha hb h)
        rw [← himg]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_range_rpow_neg_one_third N_ub)
      have hNub_le : (N_ub : ℝ) ^ (2 / 3 : ℝ) ≤ 3 * R := by
        have h1' : (N_ub : ℝ) ≤ 3 * R ^ (3 / 2 : ℝ) := by
          have hc : (⌈R ^ (3 / 2 : ℝ)⌉₊ : ℝ) < R ^ (3 / 2 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          have h1R : (1 : ℝ) ≤ R ^ (3 / 2 : ℝ) := Real.one_le_rpow hR (by norm_num)
          dsimp only [N_ub]; push_cast; linarith only [hc, h1R]
        have h2' := Real.rpow_le_rpow (Nat.cast_nonneg N_ub) h1' (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity),
          ← Real.rpow_mul (by linarith only [hR])] at h2'
        norm_num at h2'
        have h32 : (3 : ℝ) ^ (2 / 3 : ℝ) ≤ 3 := by
          calc (3 : ℝ) ^ (2 / 3 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
        nlinarith only [h2', h32, hR]
      have hpi2 : 0 ≤ π ^ 2 := sq_nonneg π
      nlinarith only [h1, h2, hNub_le, hpi2]
    nlinarith only [hsplit, hnear_le, hfar_le, hC_near_nn, hR]

/-! ### Elementary arc and line-integral helpers for Lemma FT-R -/

/-- Exact exponential moment bound on `[0, π]`: `∫_0^π ψ^n exp(-γ ψ) dψ ≤ n! / γ^{n + 1}`. -/
lemma integral_pow_mul_exp_neg_le (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∫ ψ in (0 : ℝ)..π, ψ ^ n * Real.exp (-γ * ψ) ≤ (n.factorial : ℝ) / γ ^ (n + 1) := by
  induction n with
  | zero =>
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) π,
        HasDerivAt (fun t : ℝ => -Real.exp (-γ * t) / γ) (Real.exp (-γ * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -γ * t) (-γ) x := by
        simpa using (hasDerivAt_id x).const_mul (-γ)
      have h2 := ((h1.exp).neg).div_const γ
      refine h2.congr_deriv ?_
      field_simp [hγ.ne']
    have hcont : Continuous (fun t : ℝ => Real.exp (-γ * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 π)
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [hev]
    have hexp0 : -Real.exp (-γ * 0) / γ = -(1 / γ) := by
      rw [mul_zero, Real.exp_zero, neg_div]
    have hexp_nn : 0 ≤ Real.exp (-γ * π) / γ := div_nonneg (Real.exp_pos _).le hγ.le
    have hneg : -Real.exp (-γ * π) / γ = -(Real.exp (-γ * π) / γ) := neg_div _ _
    linarith only [hexp0, hexp_nn, hneg]
  | succ n ih =>
    let F : ℝ → ℝ := fun t => -t ^ (n + 1) * Real.exp (-γ * t) / γ
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) π,
        HasDerivAt F (x ^ (n + 1) * Real.exp (-γ * x) -
          ((n + 1 : ℕ) : ℝ) / γ * (x ^ n * Real.exp (-γ * x))) x := by
      intro x _
      have hp : HasDerivAt (fun t : ℝ => -(t ^ (n + 1))) (-(((n + 1 : ℕ) : ℝ) * x ^ n)) x :=
        (hasDerivAt_pow (n + 1) x).neg
      have he : HasDerivAt (fun t : ℝ => Real.exp (-γ * t)) (Real.exp (-γ * x) * (-γ)) x := by
        have h1 : HasDerivAt (fun t : ℝ => -γ * t) (-γ) x := by simpa using (hasDerivAt_id x).const_mul (-γ)
        exact h1.exp
      have hmul := (hp.mul he).div_const γ
      refine hmul.congr_deriv ?_
      field_simp [hγ.ne']
      ring
    have hc1 : Continuous (fun t : ℝ => t ^ (n + 1) * Real.exp (-γ * t)) :=
      (continuous_pow (n + 1)).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hc2 : Continuous (fun t : ℝ => ((n + 1 : ℕ) : ℝ) / γ * (t ^ n * Real.exp (-γ * t))) :=
      continuous_const.mul ((continuous_pow n).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hc1.sub hc2).intervalIntegrable 0 π)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 π) (hc2.intervalIntegrable 0 π),
      intervalIntegral.integral_const_mul] at hev
    have hF0 : F 0 = 0 := by simp [F]
    have hFπ : F π ≤ 0 := by
      dsimp only [F]
      have h1 : 0 ≤ π ^ (n + 1) * Real.exp (-γ * π) := mul_nonneg (pow_nonneg Real.pi_pos.le _) (Real.exp_pos _).le
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [h1]) hγ.le
    have hrec : ∫ ψ in (0 : ℝ)..π, ψ ^ (n + 1) * Real.exp (-γ * ψ) ≤
        ((n + 1 : ℕ) : ℝ) / γ * ∫ ψ in (0 : ℝ)..π, ψ ^ n * Real.exp (-γ * ψ) := by
      linarith only [hev, hF0, hFπ]
    refine hrec.trans ?_
    have hmul := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / γ)
    refine hmul.trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hγ.ne']
    ring

lemma factorial_le_succ_pow (n : ℕ) : (n.factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ n := by
  exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.le_succ n) n)

/-- On `[1, ∞)`, `ftEtaIntegrand 1 B_nn q v * (1 + v * exp (v / 2))` is dominated by `M₁ exp(-v)`. -/
lemma ftEtaIntegrand_mul_exp_half_dom {B_nn q : ℝ} (_hB : 0 ≤ B_nn) (hq : 0 ≤ q) :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ v : ℝ, 1 ≤ v →
      ftEtaIntegrand 1 B_nn q v * (1 + v * Real.exp (v / 2)) ≤ M₁ * Real.exp (-v) := by
  let g : ℝ → ℝ := fun v => ftEtaIntegrand 1 B_nn q v * (1 + v * Real.exp (v / 2)) * Real.exp v
  have hg_cont : ContinuousOn g (Ici 1) := by
    have h1 : ContinuousOn (fun v : ℝ => Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + 1 * √v)) (Ici 1) :=
      Real.continuous_exp.comp_continuousOn <|
        (continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => Or.inl (by
          have hx' : 1 ≤ x := hx; dsimp only [id]; linarith only [hx']))).add
          (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
    have h2 : ContinuousOn (fun v : ℝ => (1 + v) ^ B_nn) (Ici 1) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun x hx => Or.inl (by
        have hx' : 1 ≤ x := hx; dsimp only [Pi.add_apply, id]; linarith only [hx'])
    have h3 : ContinuousOn (fun v : ℝ => v ^ (-(q / 2))) (Ici 1) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (by
        have hx' : 1 ≤ x := hx; dsimp only [id]; linarith only [hx'])
    have h4 : ContinuousOn (fun v : ℝ => 1 + v * Real.exp (v / 2)) (Ici 1) :=
      continuousOn_const.add (continuousOn_id.mul (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn)
    exact (((h1.mul h2).mul h3).mul h4).mul Real.continuous_exp.continuousOn
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    let k : ℕ := Nat.ceil (B_nn + 1)
    have hbase : Tendsto (fun v : ℝ => (1 + v) ^ k * Real.exp (-(1 + v))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    refine squeeze_zero' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
      exact mul_nonneg (mul_nonneg (ftEtaIntegrand_nonneg (by linarith only [hv])) (by positivity)) (Real.exp_pos _).le)
      ?_ (by simpa [mul_zero] using hbase.const_mul (2 * Real.exp 1))
    filter_upwards [eventually_ge_atTop (16 : ℝ)] with v hv
    have hv_pos : 0 < v := by linarith only [hv]
    have h1v_ge1 : 1 ≤ 1 + v := by linarith only [hv]
    have hsq_ge4 : 4 ≤ √v := by
      rw [show (4 : ℝ) = √16 by norm_num]; exact Real.sqrt_le_sqrt hv
    have hsq_le_v : √v ≤ v := by
      have := Real.sq_sqrt hv_pos.le; nlinarith only [this, hsq_ge4, hv]
    have hv32_ge : 4 * v ≤ v ^ (3 / 2 : ℝ) := by
      have h1 : v ^ (3 / 2 : ℝ) = v * √v := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hv_pos.le (by norm_num)]; norm_num
      rw [h1]; nlinarith only [hsq_ge4, hv_pos]
    have hq_le1 : v ^ (-(q / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hv]) (by linarith only [hq])
    have hpoly : (1 + v) ^ B_nn * (1 + v) ≤ (1 + v) ^ k := by
      have h1 : (1 + v) ^ B_nn * (1 + v) = (1 + v) ^ (B_nn + 1) := by
        rw [Real.rpow_add (by linarith only [hv]), Real.rpow_one]
      rw [h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1v_ge1 (Nat.le_ceil _)
    have h1ve : 1 + v * Real.exp (v / 2) ≤ 2 * (1 + v) * Real.exp (v / 2) := by
      have he1 : 1 ≤ Real.exp (v / 2) := Real.one_le_exp (by linarith only [hv])
      nlinarith only [he1, hv]
    have hexp_bd : Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + 1 * √v) * Real.exp (v / 2) * Real.exp v ≤
        Real.exp 1 * Real.exp (-(1 + v)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [hv32_ge, hsq_le_v, hv]
    dsimp only [g, ftEtaIntegrand]
    calc Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + 1 * √v) * (1 + v) ^ B_nn * v ^ (-(q / 2)) *
            (1 + v * Real.exp (v / 2)) * Real.exp v
        ≤ Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + 1 * √v) * (1 + v) ^ B_nn * 1 *
            (2 * (1 + v) * Real.exp (v / 2)) * Real.exp v := by
          have hnn1 : 0 ≤ Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + 1 * √v) := (Real.exp_pos _).le
          have hnn2 : 0 ≤ (1 + v) ^ B_nn := by positivity
          have hnn3 : 0 ≤ Real.exp v := (Real.exp_pos _).le
          gcongr
      _ = 2 * ((1 + v) ^ B_nn * (1 + v)) *
            (Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + 1 * √v) * Real.exp (v / 2) * Real.exp v) := by ring
      _ ≤ 2 * (1 + v) ^ k * (Real.exp 1 * Real.exp (-(1 + v))) := by
          have hnn1 : 0 ≤ (1 + v) ^ k := by positivity
          have hnn2 : 0 ≤ Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + 1 * √v) * Real.exp (v / 2) * Real.exp v := by positivity
          gcongr
      _ = 2 * Real.exp 1 * ((1 + v) ^ k * Real.exp (-(1 + v))) := by ring
      _ = 2 * Real.exp 1 * ((1 + v) ^ k * Real.exp (-v + -1)) := by ring_nf
  obtain ⟨V, hV⟩ := eventually_atTop.mp (hg_lim.eventually (Iio_mem_nhds zero_lt_one))
  let V₁ : ℝ := max V 1
  obtain ⟨M_c, hM_c⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := V₁)).exists_bound_of_continuousOn
    (hg_cont.mono fun x hx => hx.1)
  refine ⟨max (max M_c 1) 1, by positivity, fun v hv => ?_⟩
  have hgv : g v ≤ max (max M_c 1) 1 := by
    by_cases hle : v ≤ V₁
    · exact ((le_abs_self (g v)).trans (hM_c v ⟨hv, hle⟩)).trans
        ((le_max_left M_c 1).trans (le_max_left _ 1))
    · have hlt : g v < 1 := hV v (le_trans (le_max_left V 1) (le_of_not_ge hle))
      exact hlt.le.trans (le_max_right _ 1)
  have h1 : ftEtaIntegrand 1 B_nn q v * (1 + v * Real.exp (v / 2)) = g v * Real.exp (-v) := by
    dsimp only [g]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [h1]
  exact mul_le_mul_of_nonneg_right hgv (Real.exp_pos _).le

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.hb_good_circle_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.hb_good_circle_window

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.hb_weight_sum_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.hb_weight_sum_linear

end FormalResearch.ModularBootstrap.FoldTip
