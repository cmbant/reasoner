module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Engine.CorrectorLocal

/-!
# Paper J, charts: polynomial expansions in `h` uniform over an arbitrary family

`PAF S N f` says that the family `f a : ℝ → ℝ` (`a ∈ S`, any index type) has a polynomial expansion of order
`N` in `h` whose degree bound, coefficient bound, remainder constant and radius are **common to all members**:
`f a h = p_a(h) + O(|h|^N)`.  This is `PApproxOn` with the interval `I ⊆ ℝ` replaced by an arbitrary index set,
so that "uniform in a parameter `θ` and in `u ∈ I`" is one statement (`PApproxOn_iff_PAF`).  The calculus
(`add`, `mul`, `sum`, `hpow`, `of_bdd`, `congr`, ...) is the one of `PApproxOn`, with explicit constants.

Used by `ODEFlowParam.lean` and `WeberLadderExpansion.lean` to state the `h`-expansion of the Weber
propagators with constants that depend only on the smoothness bounds (`weber_symbolExp_uniform`).
-/

@[expose] public section

noncomputable section

open Set Finset Polynomial

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Engine

/-- Uniform polynomial expansion of order `N` in `h` of a family `f a`, `a ∈ S`: a common degree bound `D`,
coefficient bound `C`, remainder constant `K` and radius `δ`. -/
def PAF {α : Type*} (S : Set α) (N : ℕ) (f : α → ℝ → ℝ) : Prop :=
  ∃ (D : ℕ) (C K δ : ℝ), 0 < δ ∧ ∀ a ∈ S, ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧ (∀ n, |p.coeff n| ≤ C) ∧
    ∀ h : ℝ, |h| < δ → |f a h - p.eval h| ≤ K * |h| ^ N

variable {α : Type*} {S : Set α} {N : ℕ} {f g : α → ℝ → ℝ}

/-- Normal form: nonnegative constants and `δ ≤ 1`. -/
lemma PAF.norm (hf : PAF S N f) :
    ∃ (D : ℕ) (C K δ : ℝ), 0 ≤ C ∧ 0 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ a ∈ S, ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧
      (∀ n, |p.coeff n| ≤ C) ∧ ∀ h : ℝ, |h| < δ → |f a h - p.eval h| ≤ K * |h| ^ N := by
  obtain ⟨D, C, K, δ, hδ, H⟩ := hf
  refine ⟨D, max C 0, max K 0, min δ 1, le_max_right _ _, le_max_right _ _, lt_min hδ one_pos,
    min_le_right _ _, fun a ha => ?_⟩
  obtain ⟨p, hp, hc, hr⟩ := H a ha
  refine ⟨p, hp, fun n => (hc n).trans (le_max_left _ _), fun h hh => ?_⟩
  exact (hr h (lt_of_lt_of_le hh (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

lemma PAF.mono {M : ℕ} (hMN : M ≤ N) (hf : PAF S N f) : PAF S M f := by
  obtain ⟨D, C, K, δ, hC, hK, hδ, hδ1, H⟩ := hf.norm
  refine ⟨D, C, K, δ, hδ, fun a ha => ?_⟩
  obtain ⟨p, hp, hc, hr⟩ := H a ha
  refine ⟨p, hp, hc, fun h hh => ?_⟩
  refine (hr h hh).trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact pow_le_pow_of_le_one (abs_nonneg h) (hh.trans_le hδ1).le hMN

lemma PAF.subset {T : Set α} (hTS : T ⊆ S) (hf : PAF S N f) : PAF T N f := by
  obtain ⟨D, C, K, δ, hδ, H⟩ := hf
  exact ⟨D, C, K, δ, hδ, fun a ha => H a (hTS ha)⟩

/-- Reindexing along a map `φ : β → α` that sends `T` into `S`. -/
lemma PAF.comap {β : Type*} {T : Set β} (φ : β → α) (hφ : ∀ b ∈ T, φ b ∈ S) (hf : PAF S N f) :
    PAF T N (fun b => f (φ b)) := by
  obtain ⟨D, C, K, δ, hδ, H⟩ := hf
  exact ⟨D, C, K, δ, hδ, fun b hb => H (φ b) (hφ b hb)⟩

lemma PAF.congr (hf : PAF S N f) (hfg : ∀ a ∈ S, ∀ h, f a h = g a h) : PAF S N g := by
  obtain ⟨D, C, K, δ, hδ, H⟩ := hf
  refine ⟨D, C, K, δ, hδ, fun a ha => ?_⟩
  obtain ⟨p, hp, hc, hr⟩ := H a ha
  exact ⟨p, hp, hc, fun h hh => by rw [← hfg a ha h]; exact hr h hh⟩

lemma PAF.add (hf : PAF S N f) (hg : PAF S N g) : PAF S N (fun a h => f a h + g a h) := by
  obtain ⟨D, C, K, δ, hC, hK, hδ, hδ1, H⟩ := hf.norm
  obtain ⟨D', C', K', δ', hC', hK', hδ', hδ1', H'⟩ := hg.norm
  refine ⟨max D D', C + C', K + K', min δ δ', lt_min hδ hδ', fun a ha => ?_⟩
  obtain ⟨p, hp, hc, hr⟩ := H a ha
  obtain ⟨q, hq, hc', hr'⟩ := H' a ha
  refine ⟨p + q, (natDegree_add_le _ _).trans (max_le_max hp hq), fun n => ?_, fun h hh => ?_⟩
  · rw [coeff_add]; exact (abs_add_le _ _).trans (add_le_add (hc n) (hc' n))
  · have h1 := hr h (lt_of_lt_of_le hh (min_le_left _ _))
    have h2 := hr' h (lt_of_lt_of_le hh (min_le_right _ _))
    have e : f a h + g a h - (p + q).eval h = (f a h - p.eval h) + (g a h - q.eval h) := by
      simp only [eval_add]; ring
    rw [e]
    calc _ ≤ |f a h - p.eval h| + |g a h - q.eval h| := abs_add_le _ _
      _ ≤ K * |h| ^ N + K' * |h| ^ N := add_le_add h1 h2
      _ = (K + K') * |h| ^ N := by ring

lemma PAF.neg (hf : PAF S N f) : PAF S N (fun a h => -f a h) := by
  obtain ⟨D, C, K, δ, hδ, H⟩ := hf
  refine ⟨D, C, K, δ, hδ, fun a ha => ?_⟩
  obtain ⟨p, hp, hc, hr⟩ := H a ha
  refine ⟨-p, by simpa using hp, fun n => by simpa using hc n, fun h hh => ?_⟩
  have := hr h hh
  have e : -f a h - (-p).eval h = -(f a h - p.eval h) := by simp only [eval_neg]; ring
  rw [e, abs_neg]; exact this

lemma PAF.sub (hf : PAF S N f) (hg : PAF S N g) : PAF S N (fun a h => f a h - g a h) := by
  have := hf.add hg.neg
  simpa [sub_eq_add_neg] using this

lemma PAF.mul (hf : PAF S N f) (hg : PAF S N g) : PAF S N (fun a h => f a h * g a h) := by
  obtain ⟨D, C, K, δ, hC, hK, hδ, hδ1, H⟩ := hf.norm
  obtain ⟨D', C', K', δ', hC', hK', hδ', hδ1', H'⟩ := hg.norm
  refine ⟨D + D', (D + D' + 1) * (C * C'), K * K' + K * ((D' + 1) * C') + ((D + 1) * C) * K',
    min δ δ', lt_min hδ hδ', fun a ha => ?_⟩
  obtain ⟨p, hp, hc, hr⟩ := H a ha
  obtain ⟨q, hq, hc', hr'⟩ := H' a ha
  refine ⟨p * q, natDegree_mul_le.trans (add_le_add hp hq),
    fun n => coeff_mul_abs_le hp hq hc hc' n, fun h hh => ?_⟩
  have hhδ : |h| < δ := lt_of_lt_of_le hh (min_le_left _ _)
  have hhδ' : |h| < δ' := lt_of_lt_of_le hh (min_le_right _ _)
  have h1 : |h| ≤ 1 := (hhδ.trans_le hδ1).le
  have e1 := hr h hhδ
  have e2 := hr' h hhδ'
  have hQ := eval_abs_le hq hc' h1
  have hP := eval_abs_le hp hc h1
  set e := f a h - p.eval h with he
  set e' := g a h - q.eval h with he'
  have key : f a h * g a h - (p * q).eval h = e * e' + e * q.eval h + p.eval h * e' := by
    simp only [he, he', eval_mul]; ring
  rw [key]
  have hpow : |h| ^ N * |h| ^ N ≤ |h| ^ N := by
    have : |h| ^ N ≤ 1 := pow_le_one₀ (abs_nonneg h) h1
    nlinarith only [this, pow_nonneg (abs_nonneg h) N]
  have t1 : |e * e'| ≤ K * K' * |h| ^ N := by
    rw [abs_mul]
    calc |e| * |e'| ≤ (K * |h| ^ N) * (K' * |h| ^ N) :=
          mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
      _ = K * K' * (|h| ^ N * |h| ^ N) := by ring
      _ ≤ K * K' * |h| ^ N := mul_le_mul_of_nonneg_left hpow (by positivity)
  have t2 : |e * q.eval h| ≤ K * ((D' + 1) * C') * |h| ^ N := by
    rw [abs_mul]
    calc |e| * |q.eval h| ≤ (K * |h| ^ N) * ((D' + 1) * C') :=
          mul_le_mul e1 hQ (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have t3 : |p.eval h * e'| ≤ ((D + 1) * C) * K' * |h| ^ N := by
    rw [abs_mul]
    calc |p.eval h| * |e'| ≤ ((D + 1) * C) * (K' * |h| ^ N) :=
          mul_le_mul hP e2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc _ ≤ |e * e'| + |e * q.eval h| + |p.eval h * e'| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by linarith only [t1, t2, t3]

lemma PAF.of_bdd (c : α → ℝ) {C : ℝ} (hc : ∀ a ∈ S, |c a| ≤ C) : PAF S N (fun a _ => c a) := by
  refine ⟨0, C, 0, 1, one_pos, fun a ha => ⟨Polynomial.C (c a), by simp, fun n => ?_, fun h _ => ?_⟩⟩
  · rw [coeff_C]; split_ifs
    · exact hc a ha
    · simpa using (abs_nonneg _).trans (hc a ha)
  · simp

lemma PAF.const (N : ℕ) (c : ℝ) : PAF S N (fun (_ : α) (_ : ℝ) => c) :=
  PAF.of_bdd (fun _ => c) (C := |c|) (fun _ _ => le_rfl)

lemma PAF.hpow (N j : ℕ) : PAF S N (fun (_ : α) (h : ℝ) => h ^ j) := by
  refine ⟨j, 1, 0, 1, one_pos, fun a _ => ⟨X ^ j, by simp, fun n => ?_, fun h _ => ?_⟩⟩
  · rw [coeff_X_pow]; split_ifs <;> simp
  · simp

lemma PAF.hid (N : ℕ) : PAF S N (fun (_ : α) (h : ℝ) => h) := by
  simpa using PAF.hpow (S := S) N 1

lemma PAF.sum {ι : Type*} (s : Finset ι) {F : ι → α → ℝ → ℝ} (hF : ∀ i ∈ s, PAF S N (F i)) :
    PAF S N (fun a h => ∑ i ∈ s, F i a h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PAF.const (S := S) N 0
  | insert i s hi ih =>
    refine ((hF i (mem_insert_self i s)).add (ih fun j hj => hF j (mem_insert_of_mem hj))).congr
      fun a _ h => ?_
    rw [Finset.sum_insert hi]

lemma PAF.pow (hf : PAF S N f) (j : ℕ) : PAF S N (fun a h => f a h ^ j) := by
  induction j with
  | zero => simpa using PAF.const (S := S) N 1
  | succ j ih => exact (ih.mul hf).congr fun a _ h => by ring

lemma PAF.mul_left_const (c : ℝ) (hf : PAF S N f) : PAF S N (fun a h => c * f a h) :=
  ((PAF.const N c).mul hf)

/-- A family that is `O(|h|^N)`. -/
lemma PAF.of_big (K δ : ℝ) (hδ : 0 < δ) (H : ∀ a ∈ S, ∀ h, |h| < δ → |f a h| ≤ K * |h| ^ N) :
    PAF S N f :=
  ⟨0, 0, K, δ, hδ, fun a ha => ⟨0, by simp, fun n => by simp, fun h hh => by simpa using H a ha h hh⟩⟩

/-- Bounded for small `h`. -/
lemma PAF.bdd (hf : PAF S N f) : ∃ B δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ h, |h| < δ → |f a h| ≤ B := by
  obtain ⟨D, C, K, δ, hC, hK, hδ, hδ1, H⟩ := hf.norm
  refine ⟨(D + 1) * C + K, δ, hδ, fun a ha h hh => ?_⟩
  obtain ⟨p, hp, hc, hr⟩ := H a ha
  have h1 : |h| ≤ 1 := (hh.trans_le hδ1).le
  have a1 := hr h hh
  have a2 := eval_abs_le hp hc h1
  have a3 : |h| ^ N ≤ 1 := pow_le_one₀ (abs_nonneg h) h1
  have : f a h = (f a h - p.eval h) + p.eval h := by ring
  calc |f a h| = |(f a h - p.eval h) + p.eval h| := by rw [← this]
    _ ≤ |f a h - p.eval h| + |p.eval h| := abs_add_le _ _
    _ ≤ K * |h| ^ N + (D + 1) * C := add_le_add a1 a2
    _ ≤ K * 1 + (D + 1) * C := by gcongr
    _ = _ := by ring

/-! ### Truncated coefficients -/

/-- A `PAF` expansion from `N` bounded coefficient functions. -/
lemma PAF.of_trunc (N : ℕ) (c : ℕ → α → ℝ) {C : ℝ} (hc : ∀ n < N, ∀ a ∈ S, |c n a| ≤ C) (K δ : ℝ)
    (hδ : 0 < δ) (hr : ∀ a ∈ S, ∀ h : ℝ, |h| < δ → |f a h - ∑ n ∈ range N, c n a * h ^ n| ≤ K * |h| ^ N) :
    PAF S N f := by
  have hC0 : ∀ a ∈ S, 0 ≤ C ∨ N = 0 := fun a ha => by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · exact Or.inr h0
    · exact Or.inl ((abs_nonneg _).trans (hc 0 hpos a ha))
  refine ⟨N, max C 0, K, δ, hδ, fun a ha => ?_⟩
  refine ⟨∑ n ∈ range N, Polynomial.C (c n a) * X ^ n, ?_, fun m => ?_, fun h hh => ?_⟩
  · refine (natDegree_sum_le_of_forall_le _ _ (n := N) fun n hn => ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.mp hn).le
  · rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h1
    · exact (hc m (Finset.mem_range.mp h1) a ha).trans (le_max_left _ _)
    · simp
  · have e : (∑ n ∈ range N, Polynomial.C (c n a) * X ^ n).eval h = ∑ n ∈ range N, c n a * h ^ n := by
      simp [eval_finsetSum]
    rw [e]; exact hr a ha h hh

/-- The leading coefficient functions of a `PAF` expansion: bounded coefficients `c n a`, `n < N`, and an
`O(|h|^N)` remainder. -/
lemma PAF.trunc (hf : PAF S N f) :
    ∃ (c : ℕ → α → ℝ) (C K δ : ℝ), 0 ≤ C ∧ 0 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ (∀ n a, a ∈ S → |c n a| ≤ C) ∧
      ∀ a ∈ S, ∀ h : ℝ, |h| < δ → |f a h - ∑ n ∈ range N, c n a * h ^ n| ≤ K * |h| ^ N := by
  classical
  obtain ⟨D, C, K, δ, hC, hK, hδ, hδ1, H⟩ := hf.norm
  choose! p hp hc hr using H
  refine ⟨fun n a => (p a).coeff n, C, K + (D + 1) * C, δ, hC, by positivity, hδ, hδ1, fun n a ha => hc a ha n,
    fun a ha h hh => ?_⟩
  have h1 : |h| ≤ 1 := (hh.trans_le hδ1).le
  have hdeg : (p a).natDegree < D + N + 1 := by have := hp a ha; omega
  have e : (p a).eval h = ∑ n ∈ range (D + N + 1), (p a).coeff n * h ^ n :=
    eval_eq_sum_range' hdeg h
  have split : ∑ n ∈ range (D + N + 1), (p a).coeff n * h ^ n =
      ∑ n ∈ range N, (p a).coeff n * h ^ n + ∑ n ∈ Ico N (D + N + 1), (p a).coeff n * h ^ n :=
    (Finset.sum_range_add_sum_Ico _ (by omega)).symm
  have tail : |∑ n ∈ Ico N (D + N + 1), (p a).coeff n * h ^ n| ≤ (D + 1) * C * |h| ^ N := by
    calc _ ≤ ∑ n ∈ Ico N (D + N + 1), |(p a).coeff n * h ^ n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Ico N (D + N + 1), C * |h| ^ N := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [abs_mul, abs_pow]
          exact mul_le_mul (hc a ha n) (pow_le_pow_of_le_one (abs_nonneg h) h1
            (Finset.mem_Ico.mp hn).1) (by positivity) hC
      _ = (D + 1) * C * |h| ^ N := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have : D + N + 1 - N = D + 1 := by omega
          rw [this]; push_cast; ring
  have a1 := hr a ha h hh
  have : f a h - ∑ n ∈ range N, (p a).coeff n * h ^ n =
      (f a h - (p a).eval h) + ∑ n ∈ Ico N (D + N + 1), (p a).coeff n * h ^ n := by
    rw [e, split]; ring
  rw [this]
  calc _ ≤ |f a h - (p a).eval h| + |∑ n ∈ Ico N (D + N + 1), (p a).coeff n * h ^ n| := abs_add_le _ _
    _ ≤ K * |h| ^ N + (D + 1) * C * |h| ^ N := add_le_add a1 tail
    _ = _ := by ring

/-! ### Bridge to `PApproxOn` -/

/-- `PApproxOn` on an interval (or any set of reals) is `PAF` with the set as index set. -/
lemma papproxOn_iff_paf {I : Set ℝ} {f : ℝ → ℝ → ℝ} : PApproxOn I N f ↔ PAF I N f := by
  classical
  constructor
  · rintro ⟨D, C, p, hD, hC, K, δ, hδ, H⟩
    exact ⟨D, C, K, δ, hδ, fun u hu => ⟨p u, hD u hu, hC u hu, fun h hh => H u hu h hh⟩⟩
  · rintro ⟨D, C, K, δ, hδ, H⟩
    choose! p hp hc hr using H
    exact ⟨D, C, p, hp, hc, K, δ, hδ, hr⟩

/-- A `PAF` expansion of order `3` from three bounded coefficient functions. -/
lemma PAF.of_three (x0 x1 x2 : α → ℝ) {C : ℝ} (hb : ∀ a ∈ S, |x0 a| ≤ C ∧ |x1 a| ≤ C ∧ |x2 a| ≤ C)
    (K δ : ℝ) (hδ : 0 < δ)
    (hr : ∀ a ∈ S, ∀ h : ℝ, |h| < δ → |f a h - (x0 a + h * x1 a + h ^ 2 * x2 a)| ≤ K * |h| ^ 3) :
    PAF S 3 f := by
  refine PAF.of_trunc 3 (fun k a => if k = 0 then x0 a else if k = 1 then x1 a else x2 a)
    (C := C) (fun n hn a ha => ?_) K δ hδ (fun a ha h hh => ?_)
  · obtain ⟨b0, b1, b2⟩ := hb a ha
    by_cases h0 : n = 0
    · simpa [h0] using b0
    · by_cases h1 : n = 1
      · simpa [h1] using b1
      · simpa [h0, h1] using b2
  · have e : ∑ n ∈ range 3, (fun k => if k = 0 then x0 a else if k = 1 then x1 a else x2 a) n * h ^ n =
        x0 a + h * x1 a + h ^ 2 * x2 a := by
      simp [Finset.sum_range_succ]; ring
    rw [e]; exact hr a ha h hh

/-- `f = P + O(|h|^N)` with `P` a `PAF`. -/
lemma PAF.of_remainder {P : α → ℝ → ℝ} (hP : PAF S N P) (K ρ : ℝ) (hρ : 0 < ρ)
    (hr : ∀ a ∈ S, ∀ h : ℝ, |h| < ρ → |f a h - P a h| ≤ K * |h| ^ N) : PAF S N f :=
  (hP.add (PAF.of_big (f := fun a h => f a h - P a h) K ρ hρ hr)).congr fun a _ h => by ring

end FormalResearch.JacobiEigenvectors.Charts
