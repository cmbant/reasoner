module

public import FormalResearch.ModularBootstrap.Rigidity.CardinalPairingBlocks
public import FormalResearch.ModularBootstrap.Rigidity.CardinalPairingFinite
public import FormalResearch.Special.AiryZeroThirdLimits

/-!
# `(B - u)`-weighted exact pairing of real cardinal series (PM-3A, weighted extension)

`paper: positive_mixtures.tex`, proof of Theorem PM.12 (`pmix:rigidity`) (c).

For `ν` locally finite, carried by `(-∞, B₀]`, with the ideal inequality for every admissible two-zero datum, and
real `c ∈ ℓ²` with `Σ |a_i| c_i² < ∞` (`a_i = airyZ i`), the cardinal series `f_c = Σ c_i k_i` satisfies

  `(B - u) f_c² ∈ L¹(ν)`  and  `∫ (B - u) f_c² dν = Σ (B - a_i) c_i²`

for every real `B` (`cardinal_series_weighted_sq_pairing`), and polarised (`cardinal_series_weighted_pairing`).

Method: for `B ≥ max(B₀, a_0)` the weight `B - u` is `≥ 0` on the carrier of `ν`, so `ν_w = (B - u) ν` is a
measure, and the Fatou step `sq_integral_of_cauchy_pointwise` is applied to `ν_w`.  The finite levels are the
zero-sum repaired truncations `repL L c l` with a block length `L l` chosen (`exists_blockLen`) so that both the plain
and the weighted block costs are `≤ 1 / (l + 1)`; this needs only `|a_n| / n → 0` (`tendsto_neg_airyZ_div`).
Other `B` follow from the unweighted `cardinal_series_sq_pairing`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity

/-! ### Growth of the Airy zeros: `a_n / n → 0` -/

lemma tendsto_neg_airyZero_div :
    Tendsto (fun n : ℕ => (-airyZero n) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 := airyZero_abs_div_tendsto
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = n := by
    rw [← Real.rpow_add hn']; norm_num
  have hp : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn' _
  have hq : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn' _
  rw [Real.rpow_neg hn'.le]
  calc -airyZero n / (n : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹
      = -airyZero n / ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by field_simp
    _ = -airyZero n / n := by rw [e]

lemma tendsto_neg_airyZ_div : Tendsto (fun n : ℕ => (-airyZ n) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (-airyZero (n + 1)) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => (-airyZero n) / (n : ℝ)) 1).2 tendsto_neg_airyZero_div
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  have h3 := h1.mul h2
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  unfold airyZ
  field_simp

lemma tendsto_weight_div (B : ℝ) (l : ℕ) :
    Tendsto (fun L : ℕ => (B - airyZ (l + L)) / (L : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℕ => (-airyZ (l + L)) / ((l + L : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_neg_airyZ_div.comp (tendsto_atTop_mono (fun L : ℕ => Nat.le_add_left L l) tendsto_id)
  have h2 : Tendsto (fun L : ℕ => ((l : ℝ) + L) / (L : ℝ)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (l : ℝ))
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    ring
  have h3 := h1.mul h2
  rw [zero_mul] at h3
  have h4 := (tendsto_const_div_atTop_nhds_zero_nat B).add h3
  rw [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : (0 : ℝ) < (l : ℝ) + n := by positivity
  push_cast
  field_simp
  ring

/-! ### The weighted measure `(B - u) ν` -/

/-- Density `(B - u)⁺` as an `NNReal`-valued density. -/
lemma integral_withDensity_toNNReal_sub {ν : Measure ℝ} {B : ℝ} (hB : ν (Ioi B) = 0) (g : ℝ → ℝ) :
    (Integrable g (ν.withDensity fun u => ((Real.toNNReal (B - u) : ℝ≥0) : ℝ≥0∞)) ↔
      Integrable (fun u => (B - u) * g u) ν) ∧
    ∫ u, g u ∂(ν.withDensity fun u => ((Real.toNNReal (B - u) : ℝ≥0) : ℝ≥0∞)) =
      ∫ u, (B - u) * g u ∂ν := by
  have hm : Measurable fun u : ℝ => Real.toNNReal (B - u) :=
    (measurable_const.sub measurable_id).real_toNNReal
  have hae : ∀ᵐ u ∂ν, (Real.toNNReal (B - u) : ℝ) = B - u := by
    filter_upwards [ae_le_of_supp hB] with u hu
    rw [Real.coe_toNNReal _ (by linarith)]
  have hae2 : (fun u => (Real.toNNReal (B - u)) • g u) =ᵐ[ν] fun u => (B - u) * g u := by
    filter_upwards [hae] with u hu
    rw [NNReal.smul_def, smul_eq_mul, hu]
  refine ⟨?_, ?_⟩
  · rw [integrable_withDensity_iff_integrable_smul hm]
    exact integrable_congr hae2
  · rw [integral_withDensity_eq_integral_smul hm]
    exact integral_congr_ae hae2

/-! ### The weighted theorem for `B ≥ max (B₀, a_0)` -/

/-- Core weighted exactness, for a weight parameter `B ≥ B₀` (the carrier bound) with `B ≥ a_0 = airyZ 0`. -/
theorem cardinal_series_weighted_sq_pairing_core {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B₀ : ℝ}
    (hB₀ : ν (Ioi B₀) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B₀ δ.win δ.q (∫ u, δ.win u))
    {B : ℝ} (hBB : B₀ ≤ B) (hBa : airyZ 0 ≤ B)
    (c : lp (fun _ : ℕ => ℝ) 2) (hc : Summable fun i => |airyZ i| * c i ^ 2) :
    Integrable (fun u => (B - u) * airyCardinalSeriesR c u ^ 2) ν ∧
      ∫ u, (B - u) * airyCardinalSeriesR c u ^ 2 ∂ν = ∑' i, (B - airyZ i) * c i ^ 2 := by
  classical
  have hB : ν (Ioi B) = 0 := measure_mono_null (Ioi_subset_Ioi hBB) hB₀
  set x : ℕ → ℝ := fun i => c i with hx
  set w : ℕ → ℝ := fun i => B - airyZ i with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    have := airyZ_anti (Nat.zero_le i); simp only [hw]; linarith
  have hwm : Monotone w := fun m n hmn => by
    have := airyZ_anti hmn; simp only [hw]; linarith
  have hA : HasSum (fun i => x i ^ 2) (‖c‖ ^ 2) := by
    have := hasSum_sq_airyCardinalSeriesR c
    rwa [integral_sq_airyCardinalSeriesR] at this
  set Aw : ℝ := B * ‖c‖ ^ 2 + ∑' i, |airyZ i| * c i ^ 2 with hAwdef
  have hAw : HasSum (fun i => w i * x i ^ 2) Aw := by
    have := (hA.mul_left B).add hc.hasSum
    refine this.congr_fun fun i => ?_
    simp only [hw, hx, abs_of_neg (airyZ_neg i)]; ring
  obtain ⟨L, hL0, hLq, hLc⟩ := exists_blockLen hwm (fun l => tendsto_weight_div B l) x
  set νw : Measure ℝ := ν.withDensity fun u => ((Real.toNNReal (B - u) : ℝ≥0) : ℝ≥0∞) with hνw
  have hdens := fun g => integral_withDensity_toNNReal_sub hB g
  set g : ℕ → ℝ → ℝ := fun l u => ∑ i ∈ range (l + L l), repL L x l i * airyCardinalR i u with hg
  have hgc : ∀ l, Continuous (g l) := fun l => by
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.mul (continuous_airyCardinalR i)
  have hgcomb : ∀ l u, g l u = cardComb (range (l + L l)) (repL L x l) u := fun l u => rfl
  set P : ℕ → ℝ := fun l => ∑ i ∈ range l, w i * x i ^ 2 with hP
  set cost : ℕ → ℝ := fun l => (partSum x l / L l) ^ 2 * ∑ k ∈ range (L l), w (l + k) with hcost
  have hcost0 : ∀ l, 0 ≤ cost l := fun l =>
    mul_nonneg (sq_nonneg _) (sum_nonneg fun k _ => hw0 _)
  have hcost_tend : Tendsto cost atTop (𝓝 0) := by
    refine squeeze_zero hcost0 hLc ?_
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact this
  have hq_tend : Tendsto (fun l => partSum x l ^ 2 / L l) atTop (𝓝 0) := by
    refine squeeze_zero (fun l => by positivity) hLq ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlev : ∀ l, Integrable (fun u => (g l u) ^ 2) νw ∧ ∫ u, (g l u) ^ 2 ∂νw = P l + cost l := fun l => by
    have h := finite_weighted_pairing hB₀ hI B (range (l + L l)) (repL L x l) (sum_repL_zero L x (hL0 l))
    have e : (fun u => (B - u) * cardComb (range (l + L l)) (repL L x l) u ^ 2) =
        fun u => (B - u) * (g l u) ^ 2 := funext fun u => by rw [hgcomb]
    rw [e] at h
    refine ⟨(hdens (fun u => (g l u) ^ 2)).1.2 h.1, ?_⟩
    rw [(hdens _).2, h.2, ← sum_repL_wsq L x w l]
  have hP_tend : Tendsto P atTop (𝓝 Aw) := hAw.tendsto_sum_nat
  have hσ : Tendsto (fun l => ∫ u, (g l u) ^ 2 ∂νw) atTop (𝓝 Aw) := by
    have h1 : ∀ l, ∫ u, (g l u) ^ 2 ∂νw = P l + cost l := fun l => (hlev l).2
    simp_rw [h1]
    have := hP_tend.add hcost_tend
    simpa using this
  set ε : ℕ → ℝ := fun l => 4 * (Aw - P l) + 4 * cost l with hε
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := Aw)).sub hP_tend).const_mul 4 |>.add (hcost_tend.const_mul 4)
    simpa [hε] using this
  have hcauchy : ∀ l j, ∫ u, (g l u - g j u) ^ 2 ∂νw ≤ ε l + ε j := fun l j => by
    set M : ℕ := max (l + L l) (j + L j) with hM
    have hl : range (l + L l) ⊆ range M := range_subset_range.2 (le_max_left _ _)
    have hj : range (j + L j) ⊆ range M := range_subset_range.2 (le_max_right _ _)
    set d : ℕ → ℝ := fun i => repL L x l i - repL L x j i with hd
    have hdz : ∑ i ∈ range M, d i = 0 := by
      have e1 := sum_repL_extend L x l hl (fun _ => 1)
      have e2 := sum_repL_extend L x j hj (fun _ => 1)
      simp only [mul_one] at e1 e2
      simp only [hd, sum_sub_distrib, e1, e2, sum_repL_zero L x (hL0 l), sum_repL_zero L x (hL0 j), sub_self]
    have hdiff : ∀ u, g l u - g j u = cardComb (range M) d u := fun u => by
      have e1 := sum_repL_extend L x l hl (fun i => airyCardinalR i u)
      have e2 := sum_repL_extend L x j hj (fun i => airyCardinalR i u)
      simp only [cardComb, hd, sub_mul, sum_sub_distrib, e1, e2, hg]
    have h := finite_weighted_pairing hB₀ hI B (range M) d hdz
    have e : (fun u => (B - u) * cardComb (range M) d u ^ 2) =
        fun u => (B - u) * (g l u - g j u) ^ 2 := funext fun u => by rw [hdiff]
    rw [e] at h
    rw [(hdens _).2, h.2]
    have hb : ∀ i, w i * d i ^ 2 ≤ 2 * (w i * (repL L x l i - x i) ^ 2) +
        2 * (w i * (repL L x j i - x i) ^ 2) := fun i => by
      have := mul_le_mul_of_nonneg_left
        (show d i ^ 2 ≤ 2 * (repL L x l i - x i) ^ 2 + 2 * (repL L x j i - x i) ^ 2 by
          simp only [hd]; nlinarith [sq_nonneg (repL L x l i + repL L x j i - 2 * x i)]) (hw0 i)
      linarith
    calc ∑ i ∈ range M, (B - airyZ i) * d i ^ 2 = ∑ i ∈ range M, w i * d i ^ 2 := rfl
      _ ≤ ∑ i ∈ range M, (2 * (w i * (repL L x l i - x i) ^ 2) +
          2 * (w i * (repL L x j i - x i) ^ 2)) := sum_le_sum fun i _ => hb i
      _ = 2 * ∑ i ∈ range M, w i * (repL L x l i - x i) ^ 2 +
          2 * ∑ i ∈ range M, w i * (repL L x j i - x i) ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ ε l + ε j := by
        have b1 := sum_wsq_repL_sub_le (L := L) hw0 hAw l (range M)
        have b2 := sum_wsq_repL_sub_le (L := L) hw0 hAw j (range M)
        simp only [hε, hP, hcost]; linarith
  have hlim : ∀ᵐ u ∂νw, Tendsto (fun l => g l u) atTop (𝓝 (airyCardinalSeriesR c u)) :=
    Eventually.of_forall fun u =>
      tendsto_repL_sum hL0 hq_tend (airyCardinalSeriesR_hasSum c u) (hasSum_sq_cardinal_eval u)
  obtain ⟨hint, hval⟩ := sq_integral_of_cauchy_pointwise hgc (continuous_airyCardinalSeriesR c) hlim
    (fun l => (hlev l).1) hε0 hcauchy hσ
  refine ⟨(hdens _).1.1 hint, ?_⟩
  rw [← (hdens _).2, hval, hAw.tsum_eq]

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.cardinal_series_weighted_sq_pairing_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cardinal_series_weighted_sq_pairing_core

/-! ### Every weight parameter `B`, and polarisation -/

lemma summable_weighted_of_sq {c : lp (fun _ : ℕ => ℝ) 2} (hc : Summable fun i => |airyZ i| * c i ^ 2) (B : ℝ) :
    HasSum (fun i => (B - airyZ i) * c i ^ 2) (B * ‖c‖ ^ 2 + ∑' i, |airyZ i| * c i ^ 2) := by
  have hA : HasSum (fun i => c i ^ 2) (‖c‖ ^ 2) := by
    have := hasSum_sq_airyCardinalSeriesR c
    rwa [integral_sq_airyCardinalSeriesR] at this
  refine ((hA.mul_left B).add hc.hasSum).congr_fun fun i => ?_
  simp only [abs_of_neg (airyZ_neg i)]; ring

/-- **Weighted exact pairing** (`pmix:rigidity`(c), weighted extension): for every real `B`, every real `c ∈ ℓ²`
with `Σ |a_i| c_i² < ∞`, `(B - u) f_c² ∈ L¹(ν)` and `∫ (B - u) f_c² dν = Σ (B - a_i) c_i²`, where `ν` is locally
finite, carried by `(-∞, B₀]`, and satisfies the ideal inequality for every admissible two-zero datum. -/
theorem cardinal_series_weighted_sq_pairing {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B₀ : ℝ}
    (hB₀ : ν (Ioi B₀) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B₀ δ.win δ.q (∫ u, δ.win u)) (B : ℝ)
    (c : lp (fun _ : ℕ => ℝ) 2) (hc : Summable fun i => |airyZ i| * c i ^ 2) :
    Integrable (fun u => (B - u) * airyCardinalSeriesR c u ^ 2) ν ∧
      HasSum (fun i => (B - airyZ i) * c i ^ 2) (∫ u, (B - u) * airyCardinalSeriesR c u ^ 2 ∂ν) := by
  set B' : ℝ := max B (max B₀ (airyZ 0)) with hB'
  have h1 : B₀ ≤ B' := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : airyZ 0 ≤ B' := (le_max_right _ _).trans (le_max_right _ _)
  have h3 : B ≤ B' := le_max_left _ _
  obtain ⟨hint, hval⟩ := cardinal_series_weighted_sq_pairing_core hB₀ hI h1 h2 c hc
  obtain ⟨hint0, hval0⟩ := cardinal_series_sq_pairing (ν := ν) (B := B₀) hB₀ hI c
  have e : (fun u => (B - u) * airyCardinalSeriesR c u ^ 2) = fun u =>
      (B' - u) * airyCardinalSeriesR c u ^ 2 - (B' - B) * airyCardinalSeriesR c u ^ 2 := by
    funext u; ring
  rw [e]
  refine ⟨hint.sub (hint0.const_mul _), ?_⟩
  rw [integral_sub hint (hint0.const_mul _), integral_const_mul, hval0, hval]
  have hs' := summable_weighted_of_sq hc B'
  have := hs'.sub ((hasSum_sq_airyCardinalSeriesR c).mul_left (B' - B))
  rw [integral_sq_airyCardinalSeriesR] at this
  have e2 : (fun i => (B' - airyZ i) * c i ^ 2 - (B' - B) * c i ^ 2) = fun i => (B - airyZ i) * c i ^ 2 := by
    funext i; ring
  rw [e2] at this
  rw [hs'.tsum_eq]
  exact this

/-- **Weighted exact pairing, polarised**: for real `c, d ∈ ℓ²` with `Σ |a_i| c_i² < ∞`, `Σ |a_i| d_i² < ∞`,
`(B - u) f_c f_d ∈ L¹(ν)` and `∫ (B - u) f_c f_d dν = Σ (B - a_i) c_i d_i`. -/
theorem cardinal_series_weighted_pairing {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B₀ : ℝ}
    (hB₀ : ν (Ioi B₀) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B₀ δ.win δ.q (∫ u, δ.win u)) (B : ℝ)
    (c d : lp (fun _ : ℕ => ℝ) 2) (hc : Summable fun i => |airyZ i| * c i ^ 2)
    (hd : Summable fun i => |airyZ i| * d i ^ 2) :
    Integrable (fun u => (B - u) * (airyCardinalSeriesR c u * airyCardinalSeriesR d u)) ν ∧
      HasSum (fun i => (B - airyZ i) * (c i * d i))
        (∫ u, (B - u) * (airyCardinalSeriesR c u * airyCardinalSeriesR d u) ∂ν) := by
  have hsum : ∀ (e : lp (fun _ : ℕ => ℝ) 2), Summable (fun i => |airyZ i| * (c i + d i) ^ 2) ∧
      Summable (fun i => |airyZ i| * (c i - d i) ^ 2) := fun _ => by
    constructor
    · refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
        ((hc.mul_left 2).add (hd.mul_left 2))
      nlinarith [mul_nonneg (abs_nonneg (airyZ i)) (sq_nonneg (c i - d i))]
    · refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
        ((hc.mul_left 2).add (hd.mul_left 2))
      nlinarith [mul_nonneg (abs_nonneg (airyZ i)) (sq_nonneg (c i + d i))]
  obtain ⟨hp, hm⟩ := hsum c
  obtain ⟨i1, v1⟩ := cardinal_series_weighted_sq_pairing hB₀ hI B (c + d)
    (by simpa using hp)
  obtain ⟨i2, v2⟩ := cardinal_series_weighted_sq_pairing hB₀ hI B (c - d)
    (by simpa using hm)
  have e : (fun u => (B - u) * (airyCardinalSeriesR c u * airyCardinalSeriesR d u)) = fun u =>
      (1 / 4 : ℝ) * ((B - u) * airyCardinalSeriesR (c + d) u ^ 2 -
        (B - u) * airyCardinalSeriesR (c - d) u ^ 2) := by
    funext u; rw [airyCardinalSeriesR_add, airyCardinalSeriesR_sub]; ring
  rw [e]
  refine ⟨(i1.sub i2).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub i1 i2]
  have := (v1.sub v2).mul_left (1 / 4 : ℝ)
  refine this.congr_fun fun i => ?_
  simp only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply]
  ring

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.cardinal_series_weighted_sq_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cardinal_series_weighted_sq_pairing

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.cardinal_series_weighted_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cardinal_series_weighted_pairing

end FormalResearch.ModularBootstrap.Rigidity
