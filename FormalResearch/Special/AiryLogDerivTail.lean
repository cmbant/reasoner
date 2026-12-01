module

public import FormalResearch.Special.AiryCellPotential
public import FormalResearch.Special.AiryCftMittagLeffler
public import FormalResearch.Special.AiryLogDerivAsym
public import FormalResearch.Special.AiryPositive
public import FormalResearch.Special.AiryZeroOrder

/-!
# The regularised Mittag-Leffler identity for `Ai'/Ai` (phase-free)

Write `m_k = |a_k|`, `s(ν) = κ ν^{2/3}`, `P_t` the primitive of `1/(t + s(ν))` (`AiryCellPotential`).  For real `t` with
`Ai(t) ≠ 0` and `K ≥ 1` in the window `t ≥ -(2/3) s(K + 1/4)`:

`|Σ_{k ≤ K} 1/(t + m_k) - Ai'(t)/Ai(t) - P_t(K + 1/4) - √t| ≤ C K^{-1/3} (t + s(K+1/4))^{-2}`  (`airy_logderiv_comparison`),

where `√t = 0` for `t ≤ 0`.  No Hadamard product and no zeta-regularisation is used: the constant `β_M = -Ai'(0)/Ai(0) +
Σ_{k≤M} 1/m_k - P_0(M + 1/4) → 0` (`airyBeta_tendsto`) is identified from `Ai'/Ai ~ -√x` at `+∞`
(`riccG_sub_sqrt_le`) and the Mittag-Leffler expansion; the remaining tail is `airy_tail_h`.  All proved.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter Topology
open scoped Real

namespace FormalResearch.Special

/-- `Ai'(0)/Ai(0)`. -/
noncomputable def airyC0 : ℝ := airyAi' 0 / airyAi 0

/-- `β_M = -Ai'(0)/Ai(0) + Σ_{k ≤ M} 1/m_k - P_0(M + 1/4)`. -/
noncomputable def airyBeta (M : ℕ) : ℝ :=
  -airyC0 + ∑ i ∈ Finset.range M, 1 / airyZeroAbs (i + 1) - airyPcl 0 ((M : ℝ) + 1 / 4)

/-- Mittag-Leffler remainder. -/
noncomputable def airyMLrem (x : ℝ) (M : ℕ) : ℝ :=
  ∑ i ∈ Finset.range M, (1 / (x + airyZeroAbs (i + 1)) - 1 / airyZeroAbs (i + 1)) - (airyAi' x / airyAi x - airyC0)

lemma airyZeroAbs_nonneg (k : ℕ) : 0 ≤ airyZeroAbs k := by
  unfold airyZeroAbs; linarith [airyZero_nonpos k]

lemma airyZeroAbs_pos (k : ℕ) : 0 < airyZeroAbs k := by
  unfold airyZeroAbs
  have h1 : airyZero k ≠ 0 := by
    intro h
    have := airyAi_airyZero k
    rw [h] at this
    exact airyAi_ne_zero_of_nonneg (le_refl (0 : ℝ)) this
  exact neg_pos.mpr (lt_of_le_of_ne (airyZero_nonpos k) h1)

lemma airyMLrem_tendsto {x : ℝ} (hx : airyAi x ≠ 0) : Tendsto (airyMLrem x) atTop (𝓝 0) := by
  have h := (airyAi_logDeriv_mittagLeffler_real hx).tendsto_sum_nat
  have e : ∀ i : ℕ, 1 / (x - airyZero (i + 1)) + 1 / airyZero (i + 1) =
      1 / (x + airyZeroAbs (i + 1)) - 1 / airyZeroAbs (i + 1) := by
    intro i
    simp only [airyZeroAbs, one_div, inv_neg, sub_neg_eq_add]
    rw [← sub_eq_add_neg]
  simp only [e] at h
  have h2 := h.sub_const (airyAi' x / airyAi x - airyAi' 0 / airyAi 0)
  rw [sub_self] at h2
  exact h2

/-- Exact partial identity. -/
lemma airy_partial_identity (x : ℝ) (M : ℕ) :
    ∑ i ∈ Finset.range M, 1 / (x + airyZeroAbs (i + 1)) - airyAi' x / airyAi x =
      airyBeta M + airyPcl 0 ((M : ℝ) + 1 / 4) + airyMLrem x M := by
  unfold airyBeta airyMLrem
  rw [Finset.sum_sub_distrib]
  ring

/-- Exact identity relating the window sum to `P_t`, `β` and the zero-sum tail. -/
lemma airy_exact_identity {t : ℝ} (K n : ℕ) (hts : 0 < t + airyCell ((K : ℝ) + 1 / 4)) :
    ∑ i ∈ Finset.range K, 1 / (t + airyZeroAbs (i + 1)) - airyAi' t / airyAi t -
        airyPcl t ((K : ℝ) + 1 / 4) - √t =
      (airyPcl 0 ((K : ℝ) + 1 / 4 + n) - airyPcl t ((K : ℝ) + 1 / 4 + n) - √t) +
        airyBeta (K + n) + airyMLrem t (K + n) -
        (∑ j ∈ Finset.range n, 1 / (t + airyZeroAbs (K + 1 + j)) -
          ∫ ν in ((K : ℝ) + 1 / 4)..((K : ℝ) + 1 / 4 + n), 1 / (t + airyCell ν)) := by
  have hp := airy_partial_identity t (K + n)
  have hsplit : ∑ i ∈ Finset.range (K + n), 1 / (t + airyZeroAbs (i + 1)) =
      ∑ i ∈ Finset.range K, 1 / (t + airyZeroAbs (i + 1)) +
        ∑ j ∈ Finset.range n, 1 / (t + airyZeroAbs (K + 1 + j)) := by
    rw [Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show K + j + 1 = K + 1 + j by ring]
  have hint := airy_integral_inv_cell (t := t) (a := (K : ℝ) + 1 / 4)
    (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith) hts n
  have hcast : ((K + n : ℕ) : ℝ) + 1 / 4 = (K : ℝ) + 1 / 4 + n := by push_cast; ring
  rw [hsplit, hcast] at hp
  rw [hint]
  linarith

lemma hsmall_of {Cη : ℝ} (hCη : 0 ≤ Cη) {K : ℕ} (hK : 1 ≤ K)
    (h : 6 * Cη ≤ airyKap * (K : ℝ) ^ (2 / 3 : ℝ)) :
    Cη * (K : ℝ) ^ (-(4 / 3) : ℝ) ≤ airyCell ((K : ℝ) + 1 / 4) / 6 := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (K : ℝ) ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK1 (by norm_num)
  have h2 : airyCell (K : ℝ) ≤ airyCell ((K : ℝ) + 1 / 4) := airyCell_mono (by linarith) (by linarith)
  have h3 : airyCell (K : ℝ) = airyKap * (K : ℝ) ^ (2 / 3 : ℝ) := rfl
  nlinarith [mul_le_mul_of_nonneg_left h1 hCη]

lemma exists_K0 {Cη : ℝ} (hCη : 0 ≤ Cη) :
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ K : ℕ, K0 ≤ K → 6 * Cη ≤ airyKap * (K : ℝ) ^ (2 / 3 : ℝ) := by
  have hk := airyKap_pos
  set X : ℝ := (6 * Cη / airyKap) ^ (3 / 2 : ℝ) with hX
  refine ⟨⌈X⌉₊ + 1, by omega, fun K hK => ?_⟩
  have hKX : X ≤ K := by
    have h1 := Nat.le_ceil X
    have h2 : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hK
    push_cast at h2; linarith
  have hX0 : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have h1 : X ^ (2 / 3 : ℝ) ≤ (K : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hX0 hKX (by norm_num)
  have h2 : X ^ (2 / 3 : ℝ) = 6 * Cη / airyKap := by
    rw [hX, ← Real.rpow_mul (by positivity)]; norm_num
  rw [h2, div_le_iff₀ hk] at h1
  linarith

lemma airyA_tendsto (t : ℝ) (K : ℕ) :
    Tendsto (fun n : ℕ => airyPcl 0 ((K : ℝ) + 1 / 4 + n) - airyPcl t ((K : ℝ) + 1 / 4 + n) - √t)
      atTop (𝓝 0) := by
  have h := ((airyPcl_diff_tendsto t).comp (tendsto_add_atTop_nat K)).sub_const (√t)
  rw [sub_self] at h
  refine h.congr (fun n => ?_)
  have : (((n + K : ℕ) : ℝ) + 1 / 4) = (K : ℝ) + 1 / 4 + n := by push_cast; ring
  simp only [Function.comp, this]

theorem airyBeta_tendsto : Tendsto airyBeta atTop (𝓝 0) := by
  obtain ⟨Cη, hCη, hη⟩ := airyZero_cell
  obtain ⟨K, hK1, hK0⟩ := exists_K0 hCη
  have hKK := hK0 K le_rfl
  have hsm := hsmall_of hCη hK1 hKK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hk := airyKap_pos
  set a : ℝ := (K : ℝ) + 1 / 4 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set C₁ : ℝ := airyKap / 6 + 6 * Cη with hC₁
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  set Cb : ℝ := K + 1 + a + C₁ with hCb
  have hCb0 : 0 < Cb := by rw [hCb]; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set U : ℝ := max 1 (4 * Cb / ε + 1) with hU
  have hU1 : 1 ≤ U := le_max_left _ _
  have hUpos : 0 < U := by linarith
  have hUε : 4 * Cb / ε + 1 ≤ U := le_max_right _ _
  have hCbU : Cb / U ≤ ε / 4 := by
    rw [div_le_iff₀ hUpos]
    have : 4 * Cb / ε ≤ U := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  have hAi : airyAi U ≠ 0 := (airyAi_pos (by linarith)).ne'
  have hA := airyA_tendsto U K
  have hE : Tendsto (fun n : ℕ => airyMLrem U (K + n)) atTop (𝓝 0) := by
    refine ((airyMLrem_tendsto hAi).comp (tendsto_add_atTop_nat K)).congr (fun n => ?_)
    simp [Function.comp, Nat.add_comm]
  obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.mp hA (ε / 4) (by positivity)
  obtain ⟨n1, hn1⟩ := Metric.tendsto_atTop.mp hE (ε / 4) (by positivity)
  refine ⟨K + max n0 n1, fun M hM => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, M = K + n := ⟨M - K, by omega⟩
  have hn : max n0 n1 ≤ n := by omega
  have hA' := hn0 n (le_trans (le_max_left _ _) hn)
  have hE' := hn1 n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero] at hA' hE'
  have hts : 0 < U + airyCell a := by
    have := airyCell_nonneg ha0.le; linarith
  have hid := airy_exact_identity (t := U) K n hts
  -- bounds
  have hterm : ∀ i ∈ Finset.range K, 1 / (U + airyZeroAbs (i + 1)) ≤ 1 / U := by
    intro i _
    exact one_div_le_one_div_of_le hUpos (by linarith [airyZeroAbs_nonneg (i + 1)])
  have hS0 : 0 ≤ ∑ i ∈ Finset.range K, 1 / (U + airyZeroAbs (i + 1)) :=
    Finset.sum_nonneg (fun i _ => by have := airyZeroAbs_nonneg (i + 1); positivity)
  have hS1 : ∑ i ∈ Finset.range K, 1 / (U + airyZeroAbs (i + 1)) ≤ K / U := by
    refine (Finset.sum_le_sum hterm).trans ?_
    simp [div_eq_mul_inv]
  have hric := riccG_sub_sqrt_le (x := U) hU1
  have hriccU : 22 / 43 / U ≤ 1 / U := by
    apply div_le_div_of_nonneg_right (by norm_num) hUpos.le
  have hneg : -(airyAi' U / airyAi U) = riccG U := by unfold riccG; ring
  obtain ⟨hP0, hP1⟩ := airyPcl_pos_bounds hUpos ha0
  have htail := airy_tail_h hCη hη hK1 hsm (t := U) (by have := airyCell_nonneg ha0.le; linarith) n
  have hKm : (K : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hKR (by norm_num)
  have hD2 : U ≤ (U + airyCell a) ^ 2 := by
    have := airyCell_nonneg ha0.le
    nlinarith
  have htail' : |∑ j ∈ Finset.range n, 1 / (U + airyZeroAbs (K + 1 + j)) -
      ∫ ν in a..(a + n), 1 / (U + airyCell ν)| ≤ C₁ / U := by
    refine htail.trans ?_
    calc C₁ * (K : ℝ) ^ (-(1 / 3) : ℝ) / (U + airyCell a) ^ 2 ≤ C₁ * 1 / U := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hKm hC₁0) hUpos hD2
      _ = C₁ / U := by ring
  set X' : ℝ := ∑ i ∈ Finset.range K, 1 / (U + airyZeroAbs (i + 1)) - airyAi' U / airyAi U -
      airyPcl U a - √U with hX'
  have hX'b : |X'| ≤ (K + 1 + a) / U := by
    have e : X' = (∑ i ∈ Finset.range K, 1 / (U + airyZeroAbs (i + 1))) + (riccG U - √U) - airyPcl U a := by
      rw [hX', ← hneg]; ring
    rw [e]
    have h1 : |riccG U - √U| ≤ 1 / U := hric.trans hriccU
    have h2 := abs_le.mp h1
    rw [abs_le]
    constructor
    · have : -(a / U) ≤ -airyPcl U a := by linarith
      have : -(1 / U) ≤ riccG U - √U := h2.1
      have e1 : -((K + 1 + a) / U) = -(K / U) - 1 / U - a / U := by ring
      have hKU : 0 ≤ (K : ℝ) / U := by positivity
      linarith
    · have : (K + 1 + a) / U = K / U + 1 / U + a / U := by ring
      linarith [h2.2]
  have hbeta : airyBeta (K + n) = X' - (airyPcl 0 (a + n) - airyPcl U (a + n) - √U) - airyMLrem U (K + n) +
      (∑ j ∈ Finset.range n, 1 / (U + airyZeroAbs (K + 1 + j)) -
        ∫ ν in a..(a + n), 1 / (U + airyCell ν)) := by
    rw [hX']; linarith [hid]
  rw [Real.dist_eq, sub_zero, hbeta]
  have hCbU' : (K + 1 + a) / U + C₁ / U = Cb / U := by rw [hCb]; ring
  have h5 := abs_le.mp hX'b
  have h6 := abs_le.mp hA'.le
  have h7 := abs_le.mp hE'.le
  have h8 := abs_le.mp htail'
  rw [abs_lt]
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

/-- **Regularised Mittag-Leffler comparison** (derivative level of the Airy lemma of E7.6). -/
theorem airy_logderiv_comparison {Cη : ℝ} (hCη : 0 ≤ Cη)
    (hη : ∀ k : ℕ, 1 ≤ k → |airyZeroAbs k - airyCell ((k : ℝ) - 1 / 4)| ≤ Cη * (k : ℝ) ^ (-(4 / 3) : ℝ))
    {K : ℕ} (hK : 1 ≤ K) (hKK : 6 * Cη ≤ airyKap * (K : ℝ) ^ (2 / 3 : ℝ))
    {t : ℝ} (ht : -(2 / 3) * airyCell ((K : ℝ) + 1 / 4) ≤ t) (hAi : airyAi t ≠ 0) :
    |∑ i ∈ Finset.range K, 1 / (t + airyZeroAbs (i + 1)) - airyAi' t / airyAi t -
        airyPcl t ((K : ℝ) + 1 / 4) - √t| ≤
      (airyKap / 6 + 6 * Cη) * (K : ℝ) ^ (-(1 / 3) : ℝ) / (t + airyCell ((K : ℝ) + 1 / 4)) ^ 2 := by
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hsm := hsmall_of hCη hK hKK
  set a : ℝ := (K : ℝ) + 1 / 4 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hCa : 0 < airyCell a := airyCell_pos ha0
  have hts : 0 < t + airyCell a := by linarith
  set T : ℝ := (airyKap / 6 + 6 * Cη) * (K : ℝ) ^ (-(1 / 3) : ℝ) / (t + airyCell a) ^ 2 with hT
  set X' : ℝ := ∑ i ∈ Finset.range K, 1 / (t + airyZeroAbs (i + 1)) - airyAi' t / airyAi t -
      airyPcl t a - √t with hX'
  have hbound : ∀ n : ℕ, |X'| ≤ |airyPcl 0 (a + n) - airyPcl t (a + n) - √t| +
      |airyBeta (K + n)| + |airyMLrem t (K + n)| + T := by
    intro n
    have hid := airy_exact_identity (t := t) K n hts
    have htail := airy_tail_h hCη hη hK hsm ht n
    rw [← hX'] at hid
    rw [hid]
    have h1 := abs_sub (airyPcl 0 (a + n) - airyPcl t (a + n) - √t + airyBeta (K + n) + airyMLrem t (K + n))
      (∑ j ∈ Finset.range n, 1 / (t + airyZeroAbs (K + 1 + j)) -
        ∫ ν in a..(a + n), 1 / (t + airyCell ν))
    have h2 := abs_add_le (airyPcl 0 (a + n) - airyPcl t (a + n) - √t + airyBeta (K + n)) (airyMLrem t (K + n))
    have h3 := abs_add_le (airyPcl 0 (a + n) - airyPcl t (a + n) - √t) (airyBeta (K + n))
    linarith
  have hA := airyA_tendsto t K
  have hB : Tendsto (fun n : ℕ => airyBeta (K + n)) atTop (𝓝 0) := by
    refine (airyBeta_tendsto.comp (tendsto_add_atTop_nat K)).congr (fun n => ?_)
    simp [Function.comp, Nat.add_comm]
  have hE : Tendsto (fun n : ℕ => airyMLrem t (K + n)) atTop (𝓝 0) := by
    refine ((airyMLrem_tendsto hAi).comp (tendsto_add_atTop_nat K)).congr (fun n => ?_)
    simp [Function.comp, Nat.add_comm]
  have hlim : Tendsto (fun n : ℕ => |airyPcl 0 (a + n) - airyPcl t (a + n) - √t| +
      |airyBeta (K + n)| + |airyMLrem t (K + n)| + T) atTop (𝓝 (0 + 0 + 0 + T)) := by
    have := ((hA.abs.add hB.abs).add hE.abs).add_const T
    simpa [ha] using this
  simp only [zero_add] at hlim
  exact ge_of_tendsto' hlim hbound

/-- info: 'FormalResearch.Special.airy_logderiv_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_logderiv_comparison

/-- info: 'FormalResearch.Special.airyBeta_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyBeta_tendsto

end FormalResearch.Special
