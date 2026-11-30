module

public import FormalResearch.ModularBootstrap.Rigidity.CardinalPairing
public import FormalResearch.ModularBootstrap.Rigidity.CardinalPairingFatou

/-!
# Exact pairing of real cardinal series with `ℓ²` coefficients (PM-3A, Step 5)

`paper: positive_mixtures.tex`, proof of Theorem PM.12 (`pmix:rigidity`) (c), extension to `ℓ²`.

For `ν` as in `CardinalPairing` and *any* real `c ∈ ℓ²` (no condition on the coefficient sum, which need not
converge), `f_c = Σ c_i k_i` (`airyCardinalSeriesR c`) satisfies `f_c² ∈ L¹(ν)` and `∫ f_c² dν = ‖c‖²`
(`cardinal_series_sq_pairing`); polarising, `∫ f_c f_d dν = ⟪c, d⟫` (`cardinal_series_pairing`).
Method: truncate at `l`, repair the coefficient sum `s_l` by the constant `-s_l / L_l` on the disjoint block
`[l, l + L_l)`, `L_l = l² + 1` (cost `s_l²/L_l → 0`), apply `cardinal_zeroSum_pairing`, then Fatou
(`sq_integral_of_cauchy_pointwise`).  This file: the coefficient bookkeeping (`repaired`).
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Rigidity

/-- Block length `L_l = l² + 1`. -/
def blkLen (l : ℕ) : ℕ := l ^ 2 + 1

/-- Partial sum `s_l = Σ_{i<l} a_i`. -/
def partSum (a : ℕ → ℝ) (l : ℕ) : ℝ := ∑ i ∈ range l, a i

/-- Repaired truncation: `a_i` for `i < l`, then the constant `-s_l / L_l` on `[l, l + L_l)`, `0` after. -/
noncomputable def repaired (a : ℕ → ℝ) (l i : ℕ) : ℝ :=
  if i < l then a i else if i < l + blkLen l then -(partSum a l / blkLen l) else 0

lemma blkLen_pos (l : ℕ) : (0 : ℝ) < blkLen l := by unfold blkLen; positivity

lemma repaired_of_lt (a : ℕ → ℝ) {l i : ℕ} (h : i < l) : repaired a l i = a i := by
  simp [repaired, h]

lemma repaired_block (a : ℕ → ℝ) {l k : ℕ} (h : k < blkLen l) :
    repaired a l (l + k) = -(partSum a l / blkLen l) := by
  simp [repaired, h]

lemma repaired_of_ge (a : ℕ → ℝ) {l i : ℕ} (h : l + blkLen l ≤ i) : repaired a l i = 0 := by
  have h1 : ¬ i < l := by omega
  have h2 : ¬ i < l + blkLen l := by omega
  simp [repaired, h1, h2]

lemma sum_repaired_range (a : ℕ → ℝ) (l : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ range (l + blkLen l), repaired a l i * F i =
      ∑ i ∈ range l, a i * F i - (partSum a l / blkLen l) * ∑ k ∈ range (blkLen l), F (l + k) := by
  rw [sum_range_add]
  have h1 : ∑ i ∈ range l, repaired a l i * F i = ∑ i ∈ range l, a i * F i :=
    sum_congr rfl fun i hi => by rw [repaired_of_lt a (mem_range.1 hi)]
  have h2 : ∑ k ∈ range (blkLen l), repaired a l (l + k) * F (l + k) =
      -(partSum a l / blkLen l) * ∑ k ∈ range (blkLen l), F (l + k) := by
    rw [mul_sum]
    exact sum_congr rfl fun k hk => by rw [repaired_block a (mem_range.1 hk)]
  rw [h1, h2]; ring

lemma sum_repaired_zero (a : ℕ → ℝ) (l : ℕ) : ∑ i ∈ range (l + blkLen l), repaired a l i = 0 := by
  have := sum_repaired_range a l (fun _ => 1)
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul, mul_one] at this
  rw [this, partSum, div_mul_cancel₀ _ (blkLen_pos l).ne']; ring

lemma sum_repaired_sq (a : ℕ → ℝ) (l : ℕ) :
    ∑ i ∈ range (l + blkLen l), repaired a l i ^ 2 =
      ∑ i ∈ range l, a i ^ 2 + partSum a l ^ 2 / blkLen l := by
  rw [sum_range_add]
  have h1 : ∑ i ∈ range l, repaired a l i ^ 2 = ∑ i ∈ range l, a i ^ 2 :=
    sum_congr rfl fun i hi => by rw [repaired_of_lt a (mem_range.1 hi)]
  have h2 : ∑ k ∈ range (blkLen l), repaired a l (l + k) ^ 2 = partSum a l ^ 2 / blkLen l := by
    rw [sum_congr rfl fun k hk => by rw [repaired_block a (mem_range.1 hk)]]
    simp only [sum_const, card_range, nsmul_eq_mul, neg_sq, div_pow]
    have := (blkLen_pos l).ne'
    field_simp
  rw [h1, h2]

/-- Outside `range (l + L_l)` the repaired coefficients vanish, so the finite support may be enlarged. -/
lemma sum_repaired_extend (a : ℕ → ℝ) (l : ℕ) {T : Finset ℕ} (hT : range (l + blkLen l) ⊆ T)
    (F : ℕ → ℝ) : ∑ i ∈ T, repaired a l i * F i = ∑ i ∈ range (l + blkLen l), repaired a l i * F i :=
  (sum_subset hT fun i _ hi => by
    rw [repaired_of_ge a (by simpa using hi), zero_mul]).symm

/-- Tail bound for the distance of the repaired truncation to `a` on any finite set. -/
lemma sum_sq_repaired_sub_le {a : ℕ → ℝ} {A : ℝ} (hA : HasSum (fun i => a i ^ 2) A) (l : ℕ)
    (T : Finset ℕ) : ∑ i ∈ T, (repaired a l i - a i) ^ 2 ≤
      2 * (A - ∑ i ∈ range l, a i ^ 2) + 2 * (partSum a l ^ 2 / blkLen l) := by
  classical
  set x : ℝ := (partSum a l / blkLen l) ^ 2 with hx
  have hpt : ∀ i, (repaired a l i - a i) ^ 2 ≤
      2 * (if l ≤ i then a i ^ 2 else 0) + 2 * (if i ∈ Ico l (l + blkLen l) then x else 0) := fun i => by
    by_cases h1 : i < l
    · rw [repaired_of_lt a h1, sub_self]
      have : ¬ l ≤ i := by omega
      simp only [this, ite_false]
      have : i ∉ Ico l (l + blkLen l) := by simp [h1.not_ge]
      simp [this]
    · have hl : l ≤ i := not_lt.1 h1
      simp only [hl, ite_true]
      by_cases h2 : i < l + blkLen l
      · have hi : i ∈ Ico l (l + blkLen l) := mem_Ico.2 ⟨hl, h2⟩
        simp only [hi, ite_true]
        have : repaired a l i = -(partSum a l / blkLen l) := by
          have := repaired_block a (l := l) (k := i - l) (by omega)
          rwa [show l + (i - l) = i by omega] at this
        rw [this, hx]
        nlinarith [sq_nonneg (partSum a l / blkLen l - a i)]
      · have hi : i ∉ Ico l (l + blkLen l) := by simp [h2]
        simp only [hi, ite_false]
        rw [repaired_of_ge a (not_lt.1 h2)]
        nlinarith [sq_nonneg (a i)]
  have hS1 : ∑ i ∈ T, (if l ≤ i then a i ^ 2 else 0) ≤ A - ∑ i ∈ range l, a i ^ 2 := by
    rw [← sum_filter]
    have hd : Disjoint (T.filter (fun i => l ≤ i)) (range l) :=
      disjoint_left.2 fun i hi hi' => by
        have := (mem_filter.1 hi).2; have := mem_range.1 hi'; omega
    have := sum_le_hasSum (T.filter (fun i => l ≤ i) ∪ range l) (fun i _ => sq_nonneg (a i)) hA
    rw [sum_union hd] at this
    linarith
  have hS2 : ∑ i ∈ T, (if i ∈ Ico l (l + blkLen l) then x else 0) ≤ partSum a l ^ 2 / blkLen l := by
    rw [sum_ite_mem]
    simp only [sum_const, nsmul_eq_mul]
    have hc : ((T ∩ Ico l (l + blkLen l)).card : ℝ) ≤ blkLen l := by
      have := card_le_card (inter_subset_right (s₁ := T) (s₂ := Ico l (l + blkLen l)))
      simp only [Nat.card_Ico] at this
      exact_mod_cast (by omega : (T ∩ Ico l (l + blkLen l)).card ≤ blkLen l)
    have hL := blkLen_pos l
    calc ((T ∩ Ico l (l + blkLen l)).card : ℝ) * x ≤ blkLen l * x :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = partSum a l ^ 2 / blkLen l := by rw [hx, div_pow]; field_simp
  calc ∑ i ∈ T, (repaired a l i - a i) ^ 2
      ≤ ∑ i ∈ T, (2 * (if l ≤ i then a i ^ 2 else 0) +
          2 * (if i ∈ Ico l (l + blkLen l) then x else 0)) := sum_le_sum fun i _ => hpt i
    _ = 2 * ∑ i ∈ T, (if l ≤ i then a i ^ 2 else 0) +
          2 * ∑ i ∈ T, (if i ∈ Ico l (l + blkLen l) then x else 0) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by linarith

lemma tendsto_partSum_sq_div {a : ℕ → ℝ} {A : ℝ} (hA : HasSum (fun i => a i ^ 2) A) :
    Tendsto (fun l => partSum a l ^ 2 / blkLen l) atTop (𝓝 0) := by
  have hA0 : 0 ≤ A := hA.nonneg fun i => sq_nonneg _
  have hb : ∀ l : ℕ, partSum a l ^ 2 / blkLen l ≤ A * (1 / (l : ℝ)) := fun l => by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [partSum, blkLen]
    · have h1 : partSum a l ^ 2 ≤ l * A := by
        have := sq_sum_le_card_mul_sum_sq (s := range l) (f := a)
        simp only [card_range] at this
        have h2 : ∑ i ∈ range l, a i ^ 2 ≤ A := sum_le_hasSum _ (fun i _ => sq_nonneg _) hA
        calc partSum a l ^ 2 ≤ l * ∑ i ∈ range l, a i ^ 2 := this
          _ ≤ l * A := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      have hl' : (0 : ℝ) < l := by exact_mod_cast hl
      have hL := blkLen_pos l
      rw [div_le_iff₀ hL]
      have : (blkLen l : ℝ) = (l : ℝ) ^ 2 + 1 := by simp [blkLen]
      rw [this]
      have : A * (1 / (l : ℝ)) * ((l : ℝ) ^ 2 + 1) = A * l + A / l := by field_simp
      rw [this]
      nlinarith [div_nonneg hA0 hl'.le]
  refine squeeze_zero (fun l => by positivity) hb ?_
  have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A
  simpa using this

/-- Pointwise convergence of the repaired truncations of a series with square-summable coefficients and
an `ℓ²` evaluation vector. -/
theorem tendsto_repaired_sum {a F : ℕ → ℝ} {fv M A : ℝ} (hf : HasSum (fun i => a i * F i) fv)
    (hF : HasSum (fun i => F i ^ 2) M) (hA : HasSum (fun i => a i ^ 2) A) :
    Tendsto (fun l => ∑ i ∈ range (l + blkLen l), repaired a l i * F i) atTop (𝓝 fv) := by
  have hM0 : 0 ≤ M := hF.nonneg fun i => sq_nonneg _
  have hq := tendsto_partSum_sq_div hA
  have hblk : ∀ l, ((partSum a l / blkLen l) * ∑ k ∈ range (blkLen l), F (l + k)) ^ 2 ≤
      partSum a l ^ 2 / blkLen l * M := fun l => by
    have hL := blkLen_pos l
    have hcs := sq_sum_le_card_mul_sum_sq (s := range (blkLen l)) (f := fun k => F (l + k))
    simp only [card_range] at hcs
    have himg : ∑ k ∈ range (blkLen l), F (l + k) ^ 2 ≤ M := by
      have := sum_le_hasSum ((range (blkLen l)).image (fun k => l + k)) (fun i _ => sq_nonneg (F i)) hF
      rwa [sum_image (fun x _ y _ h => by simpa using h)] at this
    calc ((partSum a l / blkLen l) * ∑ k ∈ range (blkLen l), F (l + k)) ^ 2
        = (partSum a l / blkLen l) ^ 2 * (∑ k ∈ range (blkLen l), F (l + k)) ^ 2 := by ring
      _ ≤ (partSum a l / blkLen l) ^ 2 * (blkLen l * M) := by
          refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left himg (Nat.cast_nonneg _)
      _ = partSum a l ^ 2 / blkLen l * M := by rw [div_pow]; field_simp
  have hblk0 : Tendsto (fun l => (partSum a l / blkLen l) * ∑ k ∈ range (blkLen l), F (l + k))
      atTop (𝓝 0) := by
    have hs : Tendsto (fun l => Real.sqrt (partSum a l ^ 2 / blkLen l * M)) atTop (𝓝 0) := by
      have := (hq.mul_const M).sqrt
      simpa using this
    refine squeeze_zero_norm (fun l => ?_) hs
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (hblk l)
  have h1 : Tendsto (fun l => ∑ i ∈ range l, a i * F i) atTop (𝓝 fv) := hf.tendsto_sum_nat
  have := h1.sub hblk0
  rw [sub_zero] at this
  refine this.congr fun l => ?_
  rw [sum_repaired_range]


open FormalResearch.Special FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity

lemma hasSum_sq_cardinal_eval (x : ℝ) :
    HasSum (fun n : ℕ => airyCardinalR n x ^ 2) (‖airyEvalVec x‖ ^ 2) := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (airyEvalVec x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, airyEvalVec_apply, Real.norm_eq_abs, sq_abs] using h1

/-- **Step 5**: for every real `c ∈ ℓ²` (any coefficient sum), `f_c² ∈ L¹(ν)` and `∫ f_c² dν = ‖c‖²`. -/
theorem cardinal_series_sq_pairing {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B : ℝ}
    (hB : ν (Set.Ioi B) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B δ.win δ.q (∫ u, δ.win u))
    (c : lp (fun _ : ℕ => ℝ) 2) :
    Integrable (fun u => airyCardinalSeriesR c u ^ 2) ν ∧
      ∫ u, airyCardinalSeriesR c u ^ 2 ∂ν = ‖c‖ ^ 2 := by
  set a : ℕ → ℝ := fun i => c i with ha
  have hA : HasSum (fun i => a i ^ 2) (‖c‖ ^ 2) := by
    have := hasSum_sq_airyCardinalSeriesR c
    rwa [integral_sq_airyCardinalSeriesR] at this
  set A : ℝ := ‖c‖ ^ 2 with hAdef
  set R : ℕ → ℝ := fun l => A - ∑ i ∈ range l, a i ^ 2 with hR
  set q : ℕ → ℝ := fun l => partSum a l ^ 2 / blkLen l with hq
  have hR0 : Tendsto R atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := A)).sub hA.tendsto_sum_nat
    simpa [hR] using this
  have hq0 : Tendsto q atTop (𝓝 0) := tendsto_partSum_sq_div hA
  set ε : ℕ → ℝ := fun l => 4 * R l + 4 * q l with hε
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have := (hR0.const_mul 4).add (hq0.const_mul 4)
    simpa [hε] using this
  set g : ℕ → ℝ → ℝ := fun l u => ∑ i ∈ range (l + blkLen l), repaired a l i * airyCardinalR i u with hg
  have hgc : ∀ l, Continuous (g l) := fun l => by
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.mul (continuous_airyCardinalR i)
  have hgcomb : ∀ l u, g l u = cardComb (range (l + blkLen l)) (repaired a l) u := fun l u => rfl
  -- exact squares at level `l`
  have hlev : ∀ l, Integrable (fun u => (g l u) ^ 2) ν ∧
      ∫ u, (g l u) ^ 2 ∂ν = ∑ i ∈ range l, a i ^ 2 + q l := fun l => by
    have h := cardinal_zeroSum_pairing hB hI (range (l + blkLen l)) (repaired a l) (repaired a l)
      (sum_repaired_zero a l) (sum_repaired_zero a l)
    have e : (fun u => (g l u) ^ 2) = fun u => cardComb (range (l + blkLen l)) (repaired a l) u *
        cardComb (range (l + blkLen l)) (repaired a l) u := funext fun u => by rw [hgcomb, sq]
    rw [e]
    refine ⟨h.1, ?_⟩
    rw [h.2]
    simp only [← sq]
    exact sum_repaired_sq a l
  have hσ : Tendsto (fun l => ∫ u, (g l u) ^ 2 ∂ν) atTop (𝓝 A) := by
    have h1 : ∀ l, ∫ u, (g l u) ^ 2 ∂ν = A - R l + q l := fun l => by
      rw [(hlev l).2]; simp only [hR]; ring
    simp_rw [h1]
    have := ((tendsto_const_nhds (x := A)).sub hR0).add hq0
    simpa using this
  have hcauchy : ∀ l j, ∫ u, (g l u - g j u) ^ 2 ∂ν ≤ ε l + ε j := fun l j => by
    set M : ℕ := max (l + blkLen l) (j + blkLen j) with hM
    have hl : range (l + blkLen l) ⊆ range M := range_subset_range.2 (le_max_left _ _)
    have hj : range (j + blkLen j) ⊆ range M := range_subset_range.2 (le_max_right _ _)
    set d : ℕ → ℝ := fun i => repaired a l i - repaired a j i with hd
    have hdz : ∑ i ∈ range M, d i = 0 := by
      have e1 := sum_repaired_extend a l hl (fun _ => 1)
      have e2 := sum_repaired_extend a j hj (fun _ => 1)
      simp only [mul_one] at e1 e2
      simp only [hd, sum_sub_distrib, e1, e2, sum_repaired_zero, sub_self]
    have hdiff : ∀ u, g l u - g j u = cardComb (range M) d u := fun u => by
      have e1 := sum_repaired_extend a l hl (fun i => airyCardinalR i u)
      have e2 := sum_repaired_extend a j hj (fun i => airyCardinalR i u)
      simp only [cardComb, hd, sub_mul, sum_sub_distrib, e1, e2, hg]
    have h := cardinal_zeroSum_pairing hB hI (range M) d d hdz hdz
    have h2 : ∫ u, (g l u - g j u) ^ 2 ∂ν = ∑ i ∈ range M, d i ^ 2 := by
      have e : (fun u => (g l u - g j u) ^ 2) = fun u => cardComb (range M) d u * cardComb (range M) d u :=
        funext fun u => by rw [hdiff, sq]
      rw [e, h.2]
      simp only [← sq]
    rw [h2]
    have hb : ∀ i, d i ^ 2 ≤ 2 * (repaired a l i - a i) ^ 2 + 2 * (repaired a j i - a i) ^ 2 := fun i => by
      simp only [hd]; nlinarith [sq_nonneg (repaired a l i + repaired a j i - 2 * a i)]
    calc ∑ i ∈ range M, d i ^ 2 ≤ ∑ i ∈ range M, (2 * (repaired a l i - a i) ^ 2 +
          2 * (repaired a j i - a i) ^ 2) := sum_le_sum fun i _ => hb i
      _ = 2 * ∑ i ∈ range M, (repaired a l i - a i) ^ 2 + 2 * ∑ i ∈ range M, (repaired a j i - a i) ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ ε l + ε j := by
        have b1 := sum_sq_repaired_sub_le hA l (range M)
        have b2 := sum_sq_repaired_sub_le hA j (range M)
        simp only [hε, hR, hq]; linarith
  have hlim : ∀ᵐ u ∂ν, Tendsto (fun l => g l u) atTop (𝓝 (airyCardinalSeriesR c u)) := by
    refine Eventually.of_forall fun u => ?_
    exact tendsto_repaired_sum (airyCardinalSeriesR_hasSum c u) (hasSum_sq_cardinal_eval u) hA
  exact sq_integral_of_cauchy_pointwise hgc (continuous_airyCardinalSeriesR c) hlim
    (fun l => (hlev l).1) hε0 hcauchy hσ

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.cardinal_series_sq_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cardinal_series_sq_pairing


lemma airyCardinalSeriesR_add (c d : lp (fun _ : ℕ => ℝ) 2) (u : ℝ) :
    airyCardinalSeriesR (c + d) u = airyCardinalSeriesR c u + airyCardinalSeriesR d u := by
  refine (airyCardinalSeriesR_hasSum (c + d) u).unique ?_
  have := (airyCardinalSeriesR_hasSum c u).add (airyCardinalSeriesR_hasSum d u)
  refine this.congr_fun fun n => ?_
  simp [add_mul]

lemma airyCardinalSeriesR_sub (c d : lp (fun _ : ℕ => ℝ) 2) (u : ℝ) :
    airyCardinalSeriesR (c - d) u = airyCardinalSeriesR c u - airyCardinalSeriesR d u := by
  refine (airyCardinalSeriesR_hasSum (c - d) u).unique ?_
  have := (airyCardinalSeriesR_hasSum c u).sub (airyCardinalSeriesR_hasSum d u)
  refine this.congr_fun fun n => ?_
  simp [sub_mul]

/-- **Step 5, polarised**: for real `c, d ∈ ℓ²`, `f_c f_d ∈ L¹(ν)` and `∫ f_c f_d dν = ⟪c, d⟫ = Σ c_i d_i`
(`lp.inner_eq_tsum`); that is, `ν` pairs real cardinal series exactly as Lebesgue measure does. -/
theorem cardinal_series_pairing {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B : ℝ}
    (hB : ν (Set.Ioi B) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B δ.win δ.q (∫ u, δ.win u))
    (c d : lp (fun _ : ℕ => ℝ) 2) :
    Integrable (fun u => airyCardinalSeriesR c u * airyCardinalSeriesR d u) ν ∧
      ∫ u, airyCardinalSeriesR c u * airyCardinalSeriesR d u ∂ν = inner ℝ c d := by
  obtain ⟨i1, v1⟩ := cardinal_series_sq_pairing hB hI (c + d)
  obtain ⟨i2, v2⟩ := cardinal_series_sq_pairing hB hI (c - d)
  have e : (fun u => airyCardinalSeriesR c u * airyCardinalSeriesR d u) = fun u =>
      (1 / 4 : ℝ) * (airyCardinalSeriesR (c + d) u ^ 2 - airyCardinalSeriesR (c - d) u ^ 2) := by
    funext u; rw [airyCardinalSeriesR_add, airyCardinalSeriesR_sub]; ring
  rw [e]
  refine ⟨(i1.sub i2).const_mul _, ?_⟩
  have e1 := integral_sub i1 i2
  rw [integral_const_mul, e1, v1, v2, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.cardinal_series_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cardinal_series_pairing

end FormalResearch.ModularBootstrap.Rigidity
