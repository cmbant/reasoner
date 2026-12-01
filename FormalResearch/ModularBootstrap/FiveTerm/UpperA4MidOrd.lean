module

public import Mathlib

/-!
# FIVE-U assembly A4, Mid cells: order lemmas (pure real arithmetic)

Absorption lemmas used to discharge the three order conditions `H1`-`H3` of `UpperA4MidCmp.mid_wire`.
With `a = n^{1/3}`, `b = c^{1/3}` every error term is a monomial `a^i b^j` (times `log c` or an exponential), and the comparisons
are elementary:

* `absorb_ab`: `K b⁻² a⁻¹ ≤ C (b⁻¹ a⁻² + b⁻³ L)` once `L ≥ K²/C²` (a `P`-dependent constant `K` times `λ n^{-1/3}` is absorbed by the
  buffer terms `c^{-1/3} n^{-2/3}` and `c^{-1} log c` of `ε_b` for `c ≥ c_0(P)`);
* `exp_pow_le`: `A³ L e^{-κ A² L} ≤ 1 + 6 κ^{-3}` (for the third term of the `Ẽ` envelope);
* `r3`: `c^{k/3} = (c^{1/3})^k` (conversion of the exponents to integer powers).
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd

lemma r3 {c : ℝ} (hc : 0 < c) (k : ℤ) : c ^ ((k : ℝ) / 3) = (c ^ (1 / 3 : ℝ)) ^ k := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul hc.le]; congr 1; ring

lemma absorb_ab {K C a b L : ℝ} (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) (hL : K ^ 2 / C ^ 2 ≤ L) :
    K * (b⁻¹ ^ 2 * a⁻¹) ≤ C * (b⁻¹ * a⁻¹ ^ 2 + b⁻¹ ^ 3 * L) := by
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have key : K * (b * a) ≤ C * (b ^ 2 + a ^ 2 * L) := by
    by_cases h : K * a ≤ C * b
    · have : K * (b * a) ≤ C * b * b := by nlinarith only [h, hb]
      nlinarith only [this, mul_nonneg (sq_nonneg a) hL0, hC]
    · push Not at h
      have h1 : K * a > C * b := h
      have hK : 0 < K := by
        by_contra hK; push Not at hK
        nlinarith only [h1, hK, ha, hC, hb, mul_pos hC hb]
      have h2 : b < K * a / C := by rw [lt_div_iff₀ hC]; linarith only [h1]
      have h3 : K * (b * a) ≤ K * (K * a / C * a) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        exact mul_le_mul_of_nonneg_right h2.le ha.le
      have h4 : K * (K * a / C * a) = K ^ 2 / C ^ 2 * (C * a ^ 2) := by field_simp
      have h5 : K ^ 2 / C ^ 2 * (C * a ^ 2) ≤ L * (C * a ^ 2) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
      nlinarith only [h3, h4, h5, sq_nonneg b, hC]
  have e1 : K * (b⁻¹ ^ 2 * a⁻¹) = K * (b * a) / (b ^ 3 * a ^ 2) := by field_simp
  have e2 : C * (b⁻¹ * a⁻¹ ^ 2 + b⁻¹ ^ 3 * L) = C * (b ^ 2 + a ^ 2 * L) / (b ^ 3 * a ^ 2) := by field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right key (by positivity)

lemma exp_pow_le {κ A L : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (hL : 1 ≤ L) :
    A ^ 3 * L * Real.exp (-(κ * (A ^ 2 * L))) ≤ 1 + 6 / κ ^ 3 := by
  set y : ℝ := κ * (A ^ 2 * L) with hy
  have hy0 : 0 ≤ y := by positivity
  have he : y ^ 3 / 6 ≤ Real.exp y := by
    have := Real.sum_le_exp_of_nonneg hy0 4
    simp [Finset.sum_range_succ, Nat.factorial] at this
    nlinarith only [this, hy0, pow_nonneg hy0 2, pow_nonneg hy0 3]
  set m : ℝ := A ^ 3 * L * Real.exp (-y) with hm
  have hm0 : 0 ≤ m := by positivity
  have hsq : m ^ 2 ≤ 6 / κ ^ 3 := by
    have h1 : (A ^ 3 * L) ^ 2 ≤ y ^ 3 / κ ^ 3 := by
      have : y ^ 3 / κ ^ 3 = (A ^ 2 * L) ^ 3 := by rw [hy]; field_simp
      rw [this]
      have : (A ^ 3 * L) ^ 2 = A ^ 6 * L ^ 2 := by ring
      rw [this]
      have : (A ^ 2 * L) ^ 3 = A ^ 6 * L ^ 3 := by ring
      rw [this]
      have hA6 : 0 ≤ A ^ 6 := by positivity
      have : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL]
      exact mul_le_mul_of_nonneg_left this hA6
    have h2 : m ^ 2 = (A ^ 3 * L) ^ 2 * Real.exp (-y) ^ 2 := by rw [hm]; ring
    have h3 : Real.exp (-y) ^ 2 * Real.exp y = Real.exp (-y) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have h4 : y ^ 3 ≤ 6 * Real.exp y := by linarith only [he]
    have hκ3 : 0 < κ ^ 3 := by positivity
    have h5 : (A ^ 3 * L) ^ 2 ≤ 6 * Real.exp y / κ ^ 3 := by
      refine h1.trans ?_
      exact div_le_div_of_nonneg_right h4 hκ3.le
    have hex : 0 ≤ Real.exp (-y) ^ 2 := by positivity
    calc m ^ 2 = (A ^ 3 * L) ^ 2 * Real.exp (-y) ^ 2 := h2
      _ ≤ 6 * Real.exp y / κ ^ 3 * Real.exp (-y) ^ 2 := mul_le_mul_of_nonneg_right h5 hex
      _ = 6 / κ ^ 3 * (Real.exp (-y) ^ 2 * Real.exp y) := by ring
      _ = 6 / κ ^ 3 * Real.exp (-y) := by rw [h3]
      _ ≤ 6 / κ ^ 3 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_one_iff.2 (by linarith)
      _ = 6 / κ ^ 3 := by ring
  have hb : 0 ≤ 6 / κ ^ 3 := by positivity
  -- m ≤ 6/κ³ when m ≤ 1 else m ≤ m²
  by_cases h1 : m ≤ 1
  · linarith
  · push Not at h1
    nlinarith only [hsq, h1]

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd

/-- The relative buffer budget `ε_b = n^{-2} + c^{-1/3} n^{-2/3} + λ n^{-1/3} + c^{-1} log c` as a function of `(c, n, λ)`. -/
noncomputable def epsB (c nr l : ℝ) : ℝ :=
  nr ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ) + l * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c

lemma epsB_nonneg {c nr l : ℝ} (hc : 1 ≤ c) (hn : 0 < nr) (hl : 0 ≤ l) : 0 ≤ epsB c nr l := by
  unfold epsB
  have := Real.log_nonneg hc
  have hc0 : 0 < c := by linarith
  positivity

/-- `K c^{-2/3} n^{-1/3} ≤ C (c^{-1/3} n^{-2/3} + c^{-1} log c)` for `c ≥ c_0` (all `n > 0`). -/
lemma absorb_lam (K C : ℝ) (hC : 0 < C) : ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ∀ nr : ℝ, 0 < nr →
    K * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ)) ≤
      C * (c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c) := by
  refine ⟨max 1 (Real.exp (K ^ 2 / C ^ 2)), le_max_left _ _, fun c hc nr hn => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hL : K ^ 2 / C ^ 2 ≤ Real.log c := by
    have := (Real.le_log_iff_exp_le hc0).2 ((le_max_right _ _).trans hc)
    exact this
  have key := absorb_ab (K := K) (C := C) (a := nr ^ (1 / 3 : ℝ)) (b := c ^ (1 / 3 : ℝ)) hC
    (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hc0 _) hL
  have e1 : c ^ (-(2 / 3) : ℝ) = (c ^ (1 / 3 : ℝ))⁻¹ ^ 2 := by
    rw [inv_pow]
    have := r3 hc0 (-2); norm_num at this; exact this
  have e2 : nr ^ (-(1 / 3) : ℝ) = (nr ^ (1 / 3 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hn.le]
  have e3 : c ^ (-(1 / 3) : ℝ) = (c ^ (1 / 3 : ℝ))⁻¹ := by rw [Real.rpow_neg hc0.le]
  have e4 : nr ^ (-(2 / 3) : ℝ) = (nr ^ (1 / 3 : ℝ))⁻¹ ^ 2 := by
    rw [inv_pow]
    have := r3 hn (-2); norm_num at this; exact this
  have e5 : c ^ (-1 : ℝ) = (c ^ (1 / 3 : ℝ))⁻¹ ^ 3 := by
    rw [Real.rpow_neg_one, inv_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  rw [e1, e2, e3, e4, e5]
  exact key

lemma absorb_c (K C : ℝ) (hC : 0 < C) : ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c →
    K * c ^ (-1 : ℝ) ≤ C * (c ^ (-1 : ℝ) * Real.log c) := by
  refine ⟨max 1 (Real.exp (K / C)), le_max_left _ _, fun c hc => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hL : K / C ≤ Real.log c := (Real.le_log_iff_exp_le hc0).2 ((le_max_right _ _).trans hc)
  have hp : 0 < c ^ (-1 : ℝ) := Real.rpow_pos_of_pos hc0 _
  rw [div_le_iff₀ hC] at hL
  nlinarith only [hL, hp]

/-- `K c^{-2/3} n^{2/3} ≤ C c^{-1/3} n^{-2/3}` for `n ≤ M` (the cells next to `n_0`), `c ≥ c_0(K, C, M)`. -/
lemma absorb_n0 (K C M : ℝ) (hC : 0 < C) : ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ∀ nr : ℝ, 1 ≤ nr → nr ≤ M →
    K * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) ≤ C * (c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ)) := by
  refine ⟨max 1 ((|K| * (|M| + 1) ^ 4 / C) ^ 3 + 1), le_max_left _ _, fun c hc nr hn hM => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hn0 : 0 < nr := by linarith
  have hb : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hc3 : (|K| * (|M| + 1) ^ 4 / C) ^ 3 + 1 ≤ c := (le_max_right _ _).trans hc
  have hb3 : (c ^ (1 / 3 : ℝ)) ^ 3 = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hbig : |K| * (|M| + 1) ^ 4 / C ≤ c ^ (1 / 3 : ℝ) := by
    by_contra h; push Not at h
    have := pow_lt_pow_left₀ h hb.le (by norm_num : (3 : ℕ) ≠ 0)
    rw [hb3] at this; linarith
  set a : ℝ := nr ^ (1 / 3 : ℝ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hn0 _
  have ha3 : a ^ 3 = nr := by rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hale : a ≤ nr := by
    have : 1 ≤ a := Real.one_le_rpow hn (by norm_num)
    nlinarith only [ha3, this, pow_nonneg ha0.le 2]
  set b : ℝ := c ^ (1 / 3 : ℝ) with hbd
  have hLHS : c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ) = b⁻¹ ^ 2 * a ^ 2 := by
    have e1 : c ^ (-(2 / 3) : ℝ) = b⁻¹ ^ 2 := by
      rw [hbd, inv_pow]
      have := r3 hc0 (-2); norm_num at this; exact this
    have e2 : nr ^ (2 / 3 : ℝ) = a ^ 2 := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    rw [e1, e2]
  have hRHS : c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ) = b⁻¹ * a⁻¹ ^ 2 := by
    have e1 : c ^ (-(1 / 3) : ℝ) = b⁻¹ := by rw [hbd, Real.rpow_neg hc0.le]
    have e2 : nr ^ (-(2 / 3) : ℝ) = a⁻¹ ^ 2 := by
      rw [ha, inv_pow]
      have := r3 hn0 (-2); norm_num at this; exact this
    rw [e1, e2]
  rw [hLHS, hRHS]
  -- K b⁻² a² ≤ C b⁻¹ a⁻²  ⟸  K a⁴ ≤ C b
  have ha4 : a ^ 4 ≤ (|M| + 1) ^ 4 := by
    have : a ≤ |M| + 1 := by
      have := le_abs_self M; linarith [hM, hale]
    exact pow_le_pow_left₀ ha0.le this 4
  have hK : K * a ^ 4 ≤ C * b := by
    have h1 : K * a ^ 4 ≤ |K| * (|M| + 1) ^ 4 := by
      calc K * a ^ 4 ≤ |K| * a ^ 4 := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
        _ ≤ |K| * (|M| + 1) ^ 4 := mul_le_mul_of_nonneg_left ha4 (abs_nonneg K)
    have h2 : |K| * (|M| + 1) ^ 4 ≤ C * b := by
      rw [div_le_iff₀ hC] at hbig; linarith only [hbig]
    linarith only [h1, h2]
  have e : K * (b⁻¹ ^ 2 * a ^ 2) = K * a ^ 4 / (b ^ 2 * a ^ 2) := by field_simp
  have e' : C * (b⁻¹ * a⁻¹ ^ 2) = C * b / (b ^ 2 * a ^ 2) := by field_simp
  rw [e, e']
  exact div_le_div_of_nonneg_right hK (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd.absorb_ab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms absorb_ab

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd.exp_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exp_pow_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd.absorb_lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms absorb_lam

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd.absorb_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms absorb_c

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd.absorb_n0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms absorb_n0

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd
