module

public import FormalResearch.ModularBootstrap.Rigidity.CardinalPairingSeries

/-!
# Repaired truncations with a free block length, and a weighted tail bound (PM-3A, weighted extension)

`paper: positive_mixtures.tex`, proof of Theorem PM.12 (`pmix:rigidity`) (c), the `(B - u)`-weighted extension.

The ordinary extension (`CardinalPairingSeries`) repairs the coefficient sum `s_l` of a truncation by the constant
`-s_l / L` on a block `[l, l + L)` of the fixed length `L = l² + 1`.  For the weighted extension the block length
`L l` is a free parameter, to be chosen so that both `s_l² / L l` and the weighted block cost
`(s_l / L l)² Σ_{k < L l} w_{l+k}` are summable-small.  This file collects the sequence lemmas, for an arbitrary
block-length function `L` and an arbitrary weight `w ≥ 0`:

* `repL L a l`: the repaired truncation; `sum_repL_zero`, `sum_repL_range`, `sum_repL_wsq`, `sum_repL_extend`;
* `sum_wsq_repL_sub_le`: weighted tail bound for the distance of `repL L a l` to `a` on any finite set;
* `tendsto_repL_sum`: pointwise convergence of the repaired sums against an `ℓ²` evaluation vector;
* `exists_blockLen`: for a weight with `w (l + L) / L → 0` there is a block length with both costs `≤ 1 / (l + 1)`.
-/

@[expose] public section

open Filter Topology Finset

namespace FormalResearch.ModularBootstrap.Rigidity

/-- Repaired truncation with block length `L l`: `a_i` for `i < l`, then `-s_l / L l` on `[l, l + L l)`, `0` after. -/
noncomputable def repL (L : ℕ → ℕ) (a : ℕ → ℝ) (l i : ℕ) : ℝ :=
  if i < l then a i else if i < l + L l then -(partSum a l / L l) else 0

lemma repL_of_lt (L : ℕ → ℕ) (a : ℕ → ℝ) {l i : ℕ} (h : i < l) : repL L a l i = a i := by
  simp [repL, h]

lemma repL_block (L : ℕ → ℕ) (a : ℕ → ℝ) {l k : ℕ} (h : k < L l) :
    repL L a l (l + k) = -(partSum a l / L l) := by
  simp [repL, h]

lemma repL_of_ge (L : ℕ → ℕ) (a : ℕ → ℝ) {l i : ℕ} (h : l + L l ≤ i) : repL L a l i = 0 := by
  have h1 : ¬ i < l := by omega
  have h2 : ¬ i < l + L l := by omega
  simp [repL, h1, h2]

lemma sum_repL_range (L : ℕ → ℕ) (a : ℕ → ℝ) (l : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ range (l + L l), repL L a l i * F i =
      ∑ i ∈ range l, a i * F i - (partSum a l / L l) * ∑ k ∈ range (L l), F (l + k) := by
  rw [sum_range_add]
  have h1 : ∑ i ∈ range l, repL L a l i * F i = ∑ i ∈ range l, a i * F i :=
    sum_congr rfl fun i hi => by rw [repL_of_lt L a (mem_range.1 hi)]
  have h2 : ∑ k ∈ range (L l), repL L a l (l + k) * F (l + k) =
      -(partSum a l / L l) * ∑ k ∈ range (L l), F (l + k) := by
    rw [mul_sum]
    exact sum_congr rfl fun k hk => by rw [repL_block L a (mem_range.1 hk)]
  rw [h1, h2]; ring

lemma sum_repL_zero (L : ℕ → ℕ) (a : ℕ → ℝ) {l : ℕ} (hL : 0 < L l) :
    ∑ i ∈ range (l + L l), repL L a l i = 0 := by
  have := sum_repL_range L a l (fun _ => 1)
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul, mul_one] at this
  rw [this, partSum, div_mul_cancel₀ _ (by exact_mod_cast hL.ne' : (L l : ℝ) ≠ 0)]; ring

/-- Weighted square sum of the repaired truncation: `Σ w_i r_i² = Σ_{i<l} w_i a_i² + (s_l / L)² Σ_k w_{l+k}`. -/
lemma sum_repL_wsq (L : ℕ → ℕ) (a w : ℕ → ℝ) (l : ℕ) :
    ∑ i ∈ range (l + L l), w i * repL L a l i ^ 2 =
      ∑ i ∈ range l, w i * a i ^ 2 + (partSum a l / L l) ^ 2 * ∑ k ∈ range (L l), w (l + k) := by
  rw [sum_range_add]
  have h1 : ∑ i ∈ range l, w i * repL L a l i ^ 2 = ∑ i ∈ range l, w i * a i ^ 2 :=
    sum_congr rfl fun i hi => by rw [repL_of_lt L a (mem_range.1 hi)]
  have h2 : ∑ k ∈ range (L l), w (l + k) * repL L a l (l + k) ^ 2 =
      (partSum a l / L l) ^ 2 * ∑ k ∈ range (L l), w (l + k) := by
    rw [mul_sum]
    exact sum_congr rfl fun k hk => by rw [repL_block L a (mem_range.1 hk), neg_sq]; ring
  rw [h1, h2]

/-- Outside `range (l + L l)` the repaired coefficients vanish, so the finite support may be enlarged. -/
lemma sum_repL_extend (L : ℕ → ℕ) (a : ℕ → ℝ) (l : ℕ) {T : Finset ℕ} (hT : range (l + L l) ⊆ T)
    (F : ℕ → ℝ) : ∑ i ∈ T, repL L a l i * F i = ∑ i ∈ range (l + L l), repL L a l i * F i :=
  (sum_subset hT fun i _ hi => by
    rw [repL_of_ge L a (by simpa using hi), zero_mul]).symm

/-- Weighted tail bound for the distance of the repaired truncation to `a` on any finite set. -/
lemma sum_wsq_repL_sub_le {L : ℕ → ℕ} {a w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {A : ℝ}
    (hA : HasSum (fun i => w i * a i ^ 2) A) (l : ℕ) (T : Finset ℕ) :
    ∑ i ∈ T, w i * (repL L a l i - a i) ^ 2 ≤
      2 * (A - ∑ i ∈ range l, w i * a i ^ 2) +
        2 * ((partSum a l / L l) ^ 2 * ∑ k ∈ range (L l), w (l + k)) := by
  classical
  set x : ℝ := (partSum a l / L l) ^ 2 with hx
  have hpt : ∀ i, w i * (repL L a l i - a i) ^ 2 ≤
      2 * (if l ≤ i then w i * a i ^ 2 else 0) + 2 * (if i ∈ Ico l (l + L l) then w i * x else 0) :=
    fun i => by
    by_cases h1 : i < l
    · rw [repL_of_lt L a h1, sub_self]
      have : ¬ l ≤ i := by omega
      simp only [this, ite_false]
      have : i ∉ Ico l (l + L l) := by simp [h1.not_ge]
      simp [this]
    · have hl : l ≤ i := not_lt.1 h1
      simp only [hl, ite_true]
      by_cases h2 : i < l + L l
      · have hi : i ∈ Ico l (l + L l) := mem_Ico.2 ⟨hl, h2⟩
        simp only [hi, ite_true]
        have : repL L a l i = -(partSum a l / L l) := by
          have := repL_block L a (l := l) (k := i - l) (by omega)
          rwa [show l + (i - l) = i by omega] at this
        rw [this, hx]
        have := mul_le_mul_of_nonneg_left
          (show (-(partSum a l / L l) - a i) ^ 2 ≤ 2 * a i ^ 2 + 2 * (partSum a l / L l) ^ 2 by
            nlinarith [sq_nonneg (partSum a l / L l - a i)]) (hw i)
        nlinarith [this]
      · have hi : i ∉ Ico l (l + L l) := by simp [h2]
        simp only [hi, ite_false]
        rw [repL_of_ge L a (not_lt.1 h2)]
        have := hw i
        nlinarith [mul_nonneg this (sq_nonneg (a i))]
  have hS1 : ∑ i ∈ T, (if l ≤ i then w i * a i ^ 2 else 0) ≤
      A - ∑ i ∈ range l, w i * a i ^ 2 := by
    rw [← sum_filter]
    have hd : Disjoint (T.filter (fun i => l ≤ i)) (range l) :=
      disjoint_left.2 fun i hi hi' => by
        have := (mem_filter.1 hi).2; have := mem_range.1 hi'; omega
    have := sum_le_hasSum (T.filter (fun i => l ≤ i) ∪ range l)
      (fun i _ => mul_nonneg (hw i) (sq_nonneg (a i))) hA
    rw [sum_union hd] at this
    linarith
  have hS2 : ∑ i ∈ T, (if i ∈ Ico l (l + L l) then w i * x else 0) ≤ x * ∑ k ∈ range (L l), w (l + k) := by
    rw [sum_ite_mem]
    have hx0 : 0 ≤ x := by positivity
    calc ∑ i ∈ T ∩ Ico l (l + L l), w i * x ≤ ∑ i ∈ Ico l (l + L l), w i * x :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => mul_nonneg (hw i) hx0
      _ = x * ∑ k ∈ range (L l), w (l + k) := by
          rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, mul_sum]
          exact sum_congr rfl fun k _ => mul_comm _ _
  calc ∑ i ∈ T, w i * (repL L a l i - a i) ^ 2
      ≤ ∑ i ∈ T, (2 * (if l ≤ i then w i * a i ^ 2 else 0) +
          2 * (if i ∈ Ico l (l + L l) then w i * x else 0)) := sum_le_sum fun i _ => hpt i
    _ = 2 * ∑ i ∈ T, (if l ≤ i then w i * a i ^ 2 else 0) +
          2 * ∑ i ∈ T, (if i ∈ Ico l (l + L l) then w i * x else 0) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by linarith

/-- Pointwise convergence of the repaired sums against an `ℓ²` evaluation vector, provided `s_l² / L l → 0`. -/
theorem tendsto_repL_sum {L : ℕ → ℕ} (hL : ∀ l, 0 < L l) {a F : ℕ → ℝ} {fv M : ℝ}
    (hq : Tendsto (fun l => partSum a l ^ 2 / L l) atTop (𝓝 0))
    (hf : HasSum (fun i => a i * F i) fv) (hF : HasSum (fun i => F i ^ 2) M) :
    Tendsto (fun l => ∑ i ∈ range (l + L l), repL L a l i * F i) atTop (𝓝 fv) := by
  have hM0 : 0 ≤ M := hF.nonneg fun i => sq_nonneg _
  have hLpos : ∀ l, (0 : ℝ) < L l := fun l => by exact_mod_cast hL l
  have hblk : ∀ l, ((partSum a l / L l) * ∑ k ∈ range (L l), F (l + k)) ^ 2 ≤
      partSum a l ^ 2 / L l * M := fun l => by
    have hLl := hLpos l
    have hcs := sq_sum_le_card_mul_sum_sq (s := range (L l)) (f := fun k => F (l + k))
    simp only [card_range] at hcs
    have himg : ∑ k ∈ range (L l), F (l + k) ^ 2 ≤ M := by
      have := sum_le_hasSum ((range (L l)).image (fun k => l + k)) (fun i _ => sq_nonneg (F i)) hF
      rwa [sum_image (fun x _ y _ h => by simpa using h)] at this
    calc ((partSum a l / L l) * ∑ k ∈ range (L l), F (l + k)) ^ 2
        = (partSum a l / L l) ^ 2 * (∑ k ∈ range (L l), F (l + k)) ^ 2 := by ring
      _ ≤ (partSum a l / L l) ^ 2 * (L l * M) := by
          refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left himg (Nat.cast_nonneg _)
      _ = partSum a l ^ 2 / L l * M := by rw [div_pow]; field_simp
  have hblk0 : Tendsto (fun l => (partSum a l / L l) * ∑ k ∈ range (L l), F (l + k))
      atTop (𝓝 0) := by
    have hs : Tendsto (fun l => Real.sqrt (partSum a l ^ 2 / L l * M)) atTop (𝓝 0) := by
      have := (hq.mul_const M).sqrt
      simpa using this
    refine squeeze_zero_norm (fun l => ?_) hs
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (hblk l)
  have h1 : Tendsto (fun l => ∑ i ∈ range l, a i * F i) atTop (𝓝 fv) := hf.tendsto_sum_nat
  have := h1.sub hblk0
  rw [sub_zero] at this
  refine this.congr fun l => ?_
  rw [sum_repL_range]

/-- Existence of a block length making both the plain cost `s_l² / L` and the weighted cost
`(s_l / L)² Σ_{k<L} w_{l+k}` at most `1 / (l + 1)`: it suffices that `w` is monotone and
`w (l + L) / L → 0` as `L → ∞` for each `l`. -/
lemma exists_blockLen {w : ℕ → ℝ} (hwm : Monotone w)
    (hwo : ∀ l, Tendsto (fun L : ℕ => w (l + L) / L) atTop (𝓝 0)) (a : ℕ → ℝ) :
    ∃ L : ℕ → ℕ, (∀ l, 0 < L l) ∧
      (∀ l, partSum a l ^ 2 / L l ≤ 1 / ((l : ℝ) + 1)) ∧
      (∀ l, (partSum a l / L l) ^ 2 * ∑ k ∈ range (L l), w (l + k) ≤ 1 / ((l : ℝ) + 1)) := by
  have key : ∀ l : ℕ, ∃ L : ℕ, 0 < L ∧ partSum a l ^ 2 / L ≤ 1 / ((l : ℝ) + 1) ∧
      (partSum a l / L) ^ 2 * ∑ k ∈ range L, w (l + k) ≤ 1 / ((l : ℝ) + 1) := by
    intro l
    set s2 : ℝ := partSum a l ^ 2 with hs2
    have hs20 : 0 ≤ s2 := sq_nonneg _
    have hl1 : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
    have h1 : Tendsto (fun L : ℕ => s2 / L) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat s2)
      exact this
    have h2 : Tendsto (fun L : ℕ => s2 * (w (l + L) / L)) atTop (𝓝 0) := by
      simpa using (hwo l).const_mul s2
    obtain ⟨L, hL⟩ := (((h1.eventually (ge_mem_nhds hl1)).and (h2.eventually (ge_mem_nhds hl1))).and
      (eventually_gt_atTop 0)).exists
    refine ⟨L, hL.2, hL.1.1, ?_⟩
    have hLp : (0 : ℝ) < L := by exact_mod_cast hL.2
    have hsum : ∑ k ∈ range L, w (l + k) ≤ L * w (l + L) := by
      calc ∑ k ∈ range L, w (l + k) ≤ ∑ k ∈ range L, w (l + L) :=
            sum_le_sum fun k hk => hwm (by have := mem_range.1 hk; omega)
        _ = L * w (l + L) := by simp
    calc (partSum a l / L) ^ 2 * ∑ k ∈ range L, w (l + k)
        ≤ (partSum a l / L) ^ 2 * (L * w (l + L)) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = s2 * (w (l + L) / L) := by rw [hs2, div_pow]; field_simp
      _ ≤ 1 / ((l : ℝ) + 1) := hL.1.2
  choose L hL1 hL2 hL3 using key
  exact ⟨L, hL1, hL2, hL3⟩

end FormalResearch.ModularBootstrap.Rigidity
