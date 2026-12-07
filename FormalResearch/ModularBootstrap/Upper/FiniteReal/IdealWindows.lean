module

public import FormalResearch.ModularBootstrap.Upper.FiniteReal.IdealApproxM
public import FormalResearch.ModularBootstrap.TwoLevel.IdealApproxTail

/-!
# General `m`-zero ideal windows: quadrature convergence and Radon measure transfer (`upper_transfer.tex`, `ut:ideal`)

Source: `CFT/modular_bootstrap/paper/upper_transfer.tex`, Lemma "ideal windows" (`ut:ideal`, lines 507--526).

For every `m ≥ 1` and every ideal window datum `δ : MIdealDatum m`:
* `nodeCM`, `winCM_node`: explicit Airy-zero node formula for general `m ≥ 1`;
* `tendsto_nodeCM`: fixed-node convergence `nodeCM (approxDesign δ j) ν → nodeCM H ν` for all `ν ≥ 1`;
* `intH_eq_sum`, `intWr_decompM`: Airy quadrature decomposition at cutoff `δ.K`;
* `GnuM_bound`, `nodeCM_eq_GnuM`, `tail_sum_boundM`: comparison with `designPi0` and Lemma E (`ut:E`) tail
  bound `O(η_j² + (K + 1 + j)^{-1/3})` uniformly for all `m ≥ 1`;
* `approxDesign_tendsto_integral`: `∫ (δ.approxDesign j).Wr du → ∫ δ.H du`;
* `lemma_ideal_a` (`ut:ideal` (a)): `H ∈ 𝒢_{-m - 1/2}`, `H ≥ 0` on `(-∞, q]`, and `H` is the locally uniform
  and `L¹`-integral limit of windows `W_j ∈ ℱ_m` nonnegative on `(-∞, q]`;
* `lemma_ideal_b` (`ut:ideal` (b)): for any positive locally finite (Radon) measure `μ` supported in `(-∞, B]`
  with `∫ W dμ ≤ ∫ W du` for all `W ∈ ℱ_m`, every ideal window `H` is `μ`-integrable and satisfies
  `∫ H dμ ≤ ∫ H du`.

All results are proved unconditionally.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators ENNReal

namespace FormalResearch.ModularBootstrap.Upper.FiniteReal

open FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Window
open FormalResearch.ModularBootstrap.TwoLevel
open FormalResearch.ModularBootstrap.TwoLevel.IdealApprox
open FormalResearch.ModularBootstrap.TwoLevel.NegativeVacuum
open FiniteRealDesign MIdealDatum

/-! ### 1. General `m ≥ 1` node formula and fixed-node convergence -/

/-- Node value `W(a_n) / Ai'(a_n)²` for an `(m, m - 1)` Airy window (`m ≥ 1`, `n ≥ 1`). -/
noncomputable def nodeCM (m : ℕ) (pTop : Fin (m - 1) → ℝ) (q : ℝ) (S W : ℕ → ℝ) (n : ℕ) : ℂ :=
  ((∏ j : Fin (m - 1), ((pTop j : ℂ) - (airyZero n : ℂ))) * (-((airyZero n : ℂ) - (q : ℂ))) /
      (∏ k ∈ (Finset.Icc 1 m).erase n, ((airyZero n : ℂ) - (airyZero k : ℂ)) ^ 2)) *
    (if m < n then ((airyZero n : ℂ) - (S n : ℂ)) ^ 2 + (W n : ℂ) ^ 2 else 1) *
    airyProdTailExcept m n S W (airyZero n : ℂ)

lemma airyProdTailExcept_of_le_m {m n : ℕ} (hnm : n ≤ m) (S W : ℕ → ℝ) (u : ℂ) :
    airyProdTailExcept m n S W u = airyProdTail m S W u := by
  unfold airyProdTailExcept airyProdTail
  refine tprod_congr fun i => ?_
  have : ¬(m + 1 + i = n) := by omega
  simp [this]

/-- Explicit node formula `W(a_n) / Ai'(a_n)² = nodeCM m pTop q S W n` for all `m ≥ 1` and `n ≥ 1`. -/
lemma winCM_node (m : ℕ) (pTop : Fin (m - 1) → ℝ) (q : ℝ) (S W : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((∏ j : Fin (m - 1), ((pTop j : ℂ) - (airyZero n : ℂ))) *
      airyWindowProd m q S W (airyZero n : ℂ)) / (deriv airyAiC (airyZero n : ℂ)) ^ 2 =
      nodeCM m pTop q S W n := by
  have hD : deriv airyAiC (airyZero n : ℂ) ≠ 0 := airyZero_deriv_ne_zero n
  unfold nodeCM
  by_cases hmn : m < n
  · have her : (Finset.Icc 1 m).erase n = Finset.Icc 1 m :=
      Finset.erase_eq_of_notMem (by simp only [Finset.mem_Icc]; omega)
    rw [airyWindowProd_at_airyZero_gt m q S W hmn, her]
    simp only [hmn, ↓reduceIte]
    field_simp
  · have hnm : n ≤ m := Nat.le_of_not_lt hmn
    rw [airyWindowProd_at_airyZero_le m q S W hn hnm, airyProdTailExcept_of_le_m hnm]
    simp only [hmn, ↓reduceIte, mul_one]
    field_simp

/-- Uniform `1/k²` bound on `airyProdFactor - 1` at `a_n` (`k > m`, `k ≠ n`) for any `UnifTail` family. -/
lemma exists_node_bound_m {m : ℕ} {S W : ℕ → ℕ → ℝ} (hU : UnifTail S W) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j k : ℕ), m < k → k ≠ n →
      ‖airyProdFactor (S j) (W j) k (airyZero n : ℂ) - 1‖ ≤ C / (k : ℝ) ^ 2 := by
  obtain ⟨A, hA, hb⟩ := hU
  obtain ⟨N₀, hN₀, C₁, hC₁, hbd⟩ := exists_tail_bound ⟨A, hA, hb⟩ |airyZero n|
  set Bk : ℕ → ℝ := fun k => ((|airyZero n| + |airyZero k| + A) ^ 2 + A ^ 2) / (airyZero n - airyZero k) ^ 2 + 1
    with hBk
  have hBk0 : ∀ k, 0 ≤ Bk k := fun _ => by positivity
  set SB : ℝ := ∑ k ∈ Finset.Ioc m N₀, Bk k * (k : ℝ) ^ 2 with hSB
  have hSB0 : 0 ≤ SB := Finset.sum_nonneg fun k _ => mul_nonneg (hBk0 k) (by positivity)
  refine ⟨C₁ + SB, by positivity, fun j k hmk hkn => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  by_cases hk : N₀ ≤ k
  · have hn' : ‖((airyZero n : ℝ) : ℂ)‖ ≤ |airyZero n| := by rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hbd j (airyZero n : ℂ) hn' k hk).trans (div_le_div_of_nonneg_right (by linarith only [hSB0]) (by positivity))
  · have hk' : k ∈ Finset.Ioc m N₀ := Finset.mem_Ioc.mpr ⟨hmk, by omega⟩
    obtain ⟨h1, h2⟩ := hb j k hk1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hp1 : (k : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1' (by norm_num)
    have hp2 : (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1' (by norm_num)
    have hS : |S j k - airyZero k| ≤ A := h1.trans (by nlinarith only [hA, hp1])
    have hWk : |W j k| ≤ A := h2.trans (by nlinarith only [hA, hp2])
    have hSk : |S j k| ≤ |airyZero k| + A := by
      have : S j k = airyZero k + (S j k - airyZero k) := by ring
      calc |S j k| = |airyZero k + (S j k - airyZero k)| := by rw [← this]
        _ ≤ |airyZero k| + |S j k - airyZero k| := abs_add_le _ _
        _ ≤ |airyZero k| + A := by linarith only [hS]
    have hxS : |airyZero n - S j k| ≤ |airyZero n| + |airyZero k| + A :=
      (abs_sub _ _).trans (by linarith only [hSk])
    have hden : 0 < (airyZero n - airyZero k) ^ 2 := by
      have : airyZero n ≠ airyZero k := fun h => hkn (airyZero_injective_on hk1 hn h.symm)
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr this)
    rw [airyProdFactor_at_airyZero, norm_ofReal_sub_one']
    set x : ℝ := ((airyZero n - S j k) ^ 2 + W j k ^ 2) / (airyZero n - airyZero k) ^ 2 with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ Bk k - 1 := by
      rw [hx, hBk]; simp only [add_sub_cancel_right]
      refine div_le_div_of_nonneg_right ?_ hden.le
      have a1 : (airyZero n - S j k) ^ 2 ≤ (|airyZero n| + |airyZero k| + A) ^ 2 := by
        rw [← sq_abs (airyZero n - S j k)]; exact pow_le_pow_left₀ (abs_nonneg _) hxS 2
      have a2 : W j k ^ 2 ≤ A ^ 2 := by
        rw [← sq_abs (W j k)]; exact pow_le_pow_left₀ (abs_nonneg _) hWk 2
      linarith only [a1, a2]
    have habs : |x - 1| ≤ Bk k := by rw [abs_le]; constructor <;> linarith only [hx0, hx1]
    have hle : Bk k * (k : ℝ) ^ 2 ≤ SB :=
      Finset.single_le_sum (f := fun k : ℕ => Bk k * (k : ℝ) ^ 2)
        (fun k _ => mul_nonneg (hBk0 k) (by positivity)) hk'
    calc |x - 1| ≤ Bk k := habs
      _ = Bk k * (k : ℝ) ^ 2 / (k : ℝ) ^ 2 := by field_simp
      _ ≤ SB / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hle (by positivity)
      _ ≤ (C₁ + SB) / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith only [hC₁]) (by positivity)

/-- Dominated convergence for `airyProdTailExcept m n` at `a_n` for arbitrary `m ≥ 1`. -/
lemma tendsto_tailExcept_m {m n : ℕ} (hn : 1 ≤ n) {S W : ℕ → ℕ → ℝ} (hU : UnifTail S W)
    (S' W' : ℕ → ℝ) (hS : ∀ k, m < k → Tendsto (fun j => S j k) atTop (𝓝 (S' k)))
    (hW : ∀ k, m < k → Tendsto (fun j => W j k) atTop (𝓝 (W' k))) :
    Tendsto (fun j => airyProdTailExcept m n (S j) (W j) (airyZero n : ℂ)) atTop
      (𝓝 (airyProdTailExcept m n S' W' (airyZero n : ℂ))) := by
  obtain ⟨Cb, hCb0, hCb⟩ := exists_node_bound_m (m := m) hU hn
  have key : ∀ (S W : ℕ → ℝ), airyProdTailExcept m n S W (airyZero n : ℂ) =
      ∏' i : ℕ, (1 + (if m + 1 + i = n then (0 : ℂ) else airyProdFactor S W (m + 1 + i) (airyZero n : ℂ) - 1)) := by
    intro S W; unfold airyProdTailExcept
    refine tprod_congr fun i => ?_
    by_cases h : m + 1 + i = n <;> simp [h]
  simp only [key]
  have hsum : Summable (fun i : ℕ => Cb / ((i : ℝ) + ((m + 1 : ℕ) : ℝ)) ^ 2) := by
    have h := ((summable_nat_add_iff (m + 1)).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))).mul_left Cb
    refine h.congr fun i => ?_; push_cast; rw [mul_one_div]
  refine tendsto_tprod_one_add_of_dominated_convergence (g := fun i =>
    if m + 1 + i = n then (0 : ℂ) else airyProdFactor S' W' (m + 1 + i) (airyZero n : ℂ) - 1) hsum ?_ ?_
  · intro i
    by_cases h : m + 1 + i = n
    · simp only [h, ↓reduceIte]; exact tendsto_const_nhds
    · simp only [h, ↓reduceIte]
      unfold airyProdFactor
      have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp (hS (m + 1 + i) (by omega))
      have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp (hW (m + 1 + i) (by omega))
      exact ((((tendsto_const_nhds.sub h1).pow 2).add (h2.pow 2)).div_const _).sub_const 1
  · refine Eventually.of_forall fun j i => ?_
    by_cases h : m + 1 + i = n
    · simp only [h, ↓reduceIte, norm_zero]; positivity
    · simp only [h, ↓reduceIte]
      refine (hCb j (m + 1 + i) (by omega) h).trans (le_of_eq ?_)
      congr 2; push_cast; ring

/-- Fixed-node convergence `(nodeCM ... (approxDesign δ j) ν) → nodeCM ... H ν`. -/
lemma tendsto_nodeCM {m : ℕ} (δ : MIdealDatum m) {ν : ℕ} (hν : 1 ≤ ν) :
    Tendsto (fun j => nodeCM m δ.pTop δ.q (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
        (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) ν) atTop
      (𝓝 (nodeCM m δ.pTop δ.q (idealLimM m δ.b δ.K) (fun _ => 0) ν)) := by
  have hS : ∀ k, m < k → Tendsto (fun j => idealSiteM m δ.b δ.K (δ.K - m + 1 + j) k) atTop
      (𝓝 (idealLimM m δ.b δ.K k)) := fun k hkm =>
    tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun j hj => by
      have hkn : k ≤ m + (δ.K - m + 1 + j) := by have := δ.hK; omega
      unfold idealSiteM idealLimM; simp [hkm, hkn])
  have hW : ∀ k, m < k → Tendsto (fun j => idealWidthM m (δ.K - m + 1 + j) (etaSeq j) k) atTop (𝓝 0) := by
    intro k hkm
    have h1 : Tendsto (fun j => etaSeq j * gapWKB k) atTop (𝓝 0) := by
      simpa using tendsto_etaSeq.mul_const (gapWKB k)
    exact h1.congr' ((eventually_ge_atTop k).mono fun j hj => by
      have hkn : k ≤ m + (δ.K - m + 1 + j) := by have := δ.hK; omega
      unfold idealWidthM; simp [hkm, hkn])
  have hmid : Tendsto (fun j => if m < ν then ((airyZero ν : ℂ) -
        (idealSiteM m δ.b δ.K (δ.K - m + 1 + j) ν : ℂ)) ^ 2 +
        (idealWidthM m (δ.K - m + 1 + j) (etaSeq j) ν : ℂ) ^ 2 else 1)
      atTop (𝓝 (if m < ν then ((airyZero ν : ℂ) - (idealLimM m δ.b δ.K ν : ℂ)) ^ 2 + ((0 : ℝ) : ℂ) ^ 2 else 1)) := by
    by_cases hmv : m < ν
    · simp only [hmv, ↓reduceIte]
      exact ((tendsto_const_nhds.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp (hS ν hmv))).pow 2).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hW ν hmv)).pow 2)
    · simp only [hmv, ↓reduceIte]; exact tendsto_const_nhds
  unfold nodeCM
  exact (tendsto_const_nhds.mul hmid).mul (tendsto_tailExcept_m hν δ.unifTail_approxDesign _ _ hS hW)

lemma nodeCM_idealLim_eq_zero {m : ℕ} (δ : MIdealDatum m) {ν : ℕ} (hν : δ.K < ν) :
    nodeCM m δ.pTop δ.q (idealLimM m δ.b δ.K) (fun _ => 0) ν = 0 := by
  have hmν : m < ν := lt_of_le_of_lt δ.hK hν
  have hKν : ¬(ν ≤ δ.K) := by omega
  unfold nodeCM idealLimM
  simp [hmν, hKν]

/-- Airy quadrature of the ideal window: `∫ δ.H = ∑_{ν=1}^K Re nodeCM(H, ν)`. -/
lemma intH_eq_sum {m : ℕ} (δ : MIdealDatum m) :
    ∫ u, δ.H u = ∑ i ∈ Finset.range δ.K,
      (nodeCM m δ.pTop δ.q (idealLimM m δ.b δ.K) (fun _ => 0) (i + 1)).re := by
  obtain ⟨C, hC, hb⟩ := δ.H_C_bound
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast δ.hm
  have hq := airy_quadrature δ.H_C_differentiable hC.le (by linarith only [h1m]) hb
  have hre := Complex.hasSum_re hq
  have hint : (∫ x : ℝ, δ.H_C (x : ℂ)).re = ∫ u, δ.H u := by
    simpa [MIdealDatum.H] using (integral_re δ.H_C_integrable).symm
  rw [hint] at hre
  have hterm : ∀ i : ℕ, (δ.H_C (airyZero (i + 1) : ℂ) / (deriv airyAiC (airyZero (i + 1) : ℂ)) ^ 2).re =
      (nodeCM m δ.pTop δ.q (idealLimM m δ.b δ.K) (fun _ => 0) (i + 1)).re := fun i => by
    unfold H_C; rw [winCM_node m δ.pTop δ.q _ _ (by omega)]
  have hre' : HasSum (fun i : ℕ => (nodeCM m δ.pTop δ.q (idealLimM m δ.b δ.K) (fun _ => 0) (i + 1)).re)
      (∫ u, δ.H u) := by
    convert hre using 1; funext i; exact (hterm i).symm
  have hfin : HasSum (fun i : ℕ => (nodeCM m δ.pTop δ.q (idealLimM m δ.b δ.K) (fun _ => 0) (i + 1)).re)
      (∑ i ∈ Finset.range δ.K, (nodeCM m δ.pTop δ.q (idealLimM m δ.b δ.K) (fun _ => 0) (i + 1)).re) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by
      rw [nodeCM_idealLim_eq_zero δ (by simp only [Finset.mem_range] at hi; omega)]; simp
  exact hre'.unique hfin

/-- Node decomposition of `∫ (δ.approxDesign j).Wr` into `ν ≤ K` and `ν > K`. -/
lemma intWr_decompM {m : ℕ} (δ : MIdealDatum m) (j : ℕ) :
    ∫ u, (δ.approxDesign j).Wr u =
      (∑ i ∈ Finset.range δ.K, (nodeCM m δ.pTop δ.q (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
        (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) (i + 1)).re) +
      ∑' i : ℕ, (nodeCM m δ.pTop δ.q (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
        (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) (δ.K + 1 + i)).re := by
  have hfr : (m - 1) + 2 ≤ 2 * m := by have := δ.hm; omega
  have h := Complex.hasSum_re ((δ.approxDesign j).W_hasSum hfr)
  have hint : (∫ x : ℝ, (δ.approxDesign j).W (x : ℂ)).re = ∫ u, (δ.approxDesign j).Wr u := by
    simpa [FiniteRealDesign.Wr] using (integral_re ((δ.approxDesign j).W_integrable hfr)).symm
  rw [hint] at h
  have h' : HasSum (fun i : ℕ => (nodeCM m δ.pTop δ.q (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
      (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) (i + 1)).re) (∫ u, (δ.approxDesign j).Wr u) := by
    convert h using 2 with i
    unfold FiniteRealDesign.W FiniteRealDesign.P
    rw [δ.approxDesign_site j, δ.approxDesign_width j, mul_comm]
    dsimp only [approxDesign]
    rw [winCM_node m δ.pTop δ.q _ _ (by omega)]
  have hs := h'.summable.sum_add_tsum_nat_add δ.K
  rw [h'.tsum_eq] at hs
  rw [← hs]
  congr 1
  refine tsum_congr fun i => ?_
  have : i + δ.K + 1 = δ.K + 1 + i := by omega
  simp only [this]

/-! ### 2. Tail sum `∑_{ν > K}` via `designPi0` and Lemma E (`ut:E`) for all `m ≥ 1` -/

/-- General `m ≥ 1` multiplier relating `nodeCM` at `ν > K` to `designPi0 N η ν`. -/
noncomputable def GnuM {m : ℕ} (δ : MIdealDatum m) (η : ℝ) (ν : ℕ) : ℝ :=
  ((∏ j : Fin (m - 1), (δ.pTop j - airyZero ν)) * (-(airyZero ν - δ.q)) /
      (∏ k ∈ Finset.Icc 1 m, (airyZero ν - airyZero k) ^ 2)) *
    |airyZero ν - airyZero 1| *
    (∏ k ∈ Finset.Ioc m δ.K, rrFac δ.b δ.K η ν k) /
    (∏ k ∈ Finset.Icc 2 m, (((airyZero ν - airyZero k) ^ 2 + (η * gapWKB k) ^ 2) / (airyZero ν - airyZero k) ^ 2))

/-- Uniform bound on `rrFac` for `1 ≤ k ≤ K < ν` (works for all `K ≥ 1`). -/
lemma rrFac_le_ge_one (b : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ R : ℕ → ℝ, ∀ ν k : ℕ, K < ν → ∀ η : ℝ, 0 ≤ η → η ≤ 1 → 1 ≤ k → k ≤ K → rrFac b K η ν k ≤ R k := by
  set g : ℝ := airyGap K with hg
  have hg0 : 0 < g := airyGap_pos hK
  refine ⟨fun k => 2 + (2 * (airyZero k - b k) ^ 2 + gapWKB k ^ 2) / g ^ 2, fun ν k hν η hη0 hη1 hk1 hkK => ?_⟩
  unfold rrFac
  simp only [hkK, ↓reduceIte]
  have hy : g ≤ |airyZero ν - airyZero k| := by
    have h1 : airyZero K ≤ airyZero k := airyZero_le_of_le hk1 hkK
    have h2 : airyZero ν ≤ airyZero (K + 1) := airyZero_le_of_le (by omega) hν
    have hg' : g = airyZero K - airyZero (K + 1) := by rw [hg]; rfl
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [h1, h2, hg0, hg'])]
    linarith only [h1, h2, hg']
  have hxy : |(airyZero ν - b k) - (airyZero ν - airyZero k)| ≤ |airyZero k - b k| := by
    apply le_of_eq; congr 1; ring
  have hrb := ratio_bound (e := η * gapWKB k) hg0 hy hxy
  refine hrb.trans ?_
  have hgw := (gapWKB_pos hk1).le
  have he : (η * gapWKB k) ^ 2 ≤ gapWKB k ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith only [hη1, hgw]) 2
  rw [sq_abs]; gcongr

/-- **`|GnuM δ η ν| ≤ M`** uniformly in `ν > K` and `0 < η ≤ 1/4`, for ALL `m ≥ 1`. -/
lemma GnuM_bound {m : ℕ} (δ : MIdealDatum m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ν : ℕ, δ.K < ν → ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → |GnuM δ η ν| ≤ M := by
  have hK1 : 1 ≤ δ.K := le_trans δ.hm δ.hK
  obtain ⟨R, hR⟩ := rrFac_le_ge_one δ.b hK1
  set Rp : ℝ := ∏ k ∈ Finset.Ioc m δ.K, R k with hRp
  have hRp0 : 0 ≤ Rp := by
    have h0 : 0 ≤ ∏ k ∈ Finset.Ioc m δ.K, rrFac δ.b δ.K 0 (δ.K + 1) k :=
      Finset.prod_nonneg fun _ _ => rrFac_nonneg _ _ _ _ _
    refine h0.trans (Finset.prod_le_prod₀ (fun _ _ => rrFac_nonneg _ _ _ _ _) fun k hk => ?_)
    have hk' := Finset.mem_Ioc.mp hk
    exact hR (δ.K + 1) k (by omega) 0 le_rfl (by norm_num) (by have := δ.hm; omega) hk'.2
  set g : ℝ := airyGap m with hg
  have hg0 : 0 < g := airyGap_pos δ.hm
  set L : ℝ := ∏ i : Fin m, (1 + |airyZero (i.1 + 1) - δ.p i| / g) with hL
  have hL0 : 0 ≤ L := Finset.prod_nonneg fun _ _ => by positivity
  refine ⟨L / g ^ (m - 1) * Rp, by positivity, fun ν hν η hη0 hη1 => ?_⟩
  have hmν : m < ν := lt_of_le_of_lt δ.hK hν
  -- 1. Each denominator factor `k ∈ Icc 2 m` is `≥ 1`.
  have hden_ge : 1 ≤ ∏ k ∈ Finset.Icc 2 m,
      (((airyZero ν - airyZero k) ^ 2 + (η * gapWKB k) ^ 2) / (airyZero ν - airyZero k) ^ 2) := by
    calc (1 : ℝ) = ∏ _ ∈ Finset.Icc 2 m, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun k hk => by
        have hk' := Finset.mem_Icc.mp hk
        have hlt : airyZero ν < airyZero k := airyZero_lt_of_lt (by omega) (by omega)
        have hsq : 0 < (airyZero ν - airyZero k) ^ 2 := sq_pos_of_ne_zero (by linarith only [hlt])
        rw [le_div_iff₀ hsq]; nlinarith only [sq_nonneg (η * gapWKB k)]
  -- 2. `∏ rrFac ≤ Rp`.
  have hrr0 : 0 ≤ ∏ k ∈ Finset.Ioc m δ.K, rrFac δ.b δ.K η ν k :=
    Finset.prod_nonneg fun _ _ => rrFac_nonneg _ _ _ _ _
  have hrr_le : ∏ k ∈ Finset.Ioc m δ.K, rrFac δ.b δ.K η ν k ≤ Rp :=
    Finset.prod_le_prod₀ (fun _ _ => rrFac_nonneg _ _ _ _ _) fun k hk => by
      have hk' := Finset.mem_Ioc.mp hk
      exact hR ν k hν η hη0.le (by linarith only [hη1]) (by have := δ.hm; omega) hk'.2
  -- 3. Numerator product `|(∏ (pTop j - a_ν)) * (-(a_ν - q))| = ∏ i : Fin m, |a_ν - p i|`.
  have hnum_abs : |(∏ j : Fin (m - 1), (δ.pTop j - airyZero ν)) * (-(airyZero ν - δ.q))| =
      ∏ i : Fin m, |airyZero ν - δ.p i| := by
    have hc := δ.prod_zeros_eq (airyZero ν : ℂ)
    have hre := congrArg norm hc
    have hL' : ‖(∏ j : Fin (m - 1), ((δ.pTop j : ℂ) - (airyZero ν : ℂ))) * (-((airyZero ν : ℂ) - (δ.q : ℂ)))‖ =
        |(∏ j : Fin (m - 1), (δ.pTop j - airyZero ν)) * (-(airyZero ν - δ.q))| := by
      have e : (∏ j : Fin (m - 1), ((δ.pTop j : ℂ) - (airyZero ν : ℂ))) * (-((airyZero ν : ℂ) - (δ.q : ℂ))) =
          (((∏ j : Fin (m - 1), (δ.pTop j - airyZero ν)) * (-(airyZero ν - δ.q)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [e, Complex.norm_real, Real.norm_eq_abs]
    have hR' : ‖(-1 : ℂ) ^ m * ∏ i : Fin m, ((airyZero ν : ℂ) - (δ.p i : ℂ))‖ =
        ∏ i : Fin m, |airyZero ν - δ.p i| := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith only [hre, hL', hR']
  -- 4. Denominator product `∏_{k=1}^m (a_ν - a_k)^2 = (∏_{i : Fin m} |a_ν - a_{i+1}|) * (|a_ν - a_1| * ∏_{k=2}^m |a_ν - a_k|)`.
  have hdist_ge : ∀ k : ℕ, 1 ≤ k → k ≤ m → g ≤ |airyZero ν - airyZero k| := fun k hk1 hkm => by
    have h1 : airyZero m ≤ airyZero k := airyZero_le_of_le hk1 hkm
    have h2 : airyZero ν ≤ airyZero (m + 1) := airyZero_le_of_le (by omega) hmν
    have hg' : g = airyZero m - airyZero (m + 1) := by rw [hg]; rfl
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [h1, h2, hg0, hg'])]
    linarith only [h1, h2, hg']
  have hprod_fin : ∏ k ∈ Finset.Icc 1 m, |airyZero ν - airyZero k| =
      ∏ i : Fin m, |airyZero ν - airyZero (i.1 + 1)| := by
    have hIcc : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.prod_Ico_eq_prod_range, show m + 1 - 1 = m by omega,
      Fin.prod_univ_eq_prod_range (fun k => |airyZero ν - airyZero (k + 1)|) m]
    refine Finset.prod_congr rfl fun i _ => by rw [add_comm]
  have hprod_split : ∏ k ∈ Finset.Icc 1 m, |airyZero ν - airyZero k| =
      |airyZero ν - airyZero 1| * ∏ k ∈ Finset.Icc 2 m, |airyZero ν - airyZero k| := by
    have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; have := δ.hm; omega
    rw [hIcc, Finset.prod_insert (by simp)]
  have hprod_sq : ∏ k ∈ Finset.Icc 1 m, (airyZero ν - airyZero k) ^ 2 =
      (∏ i : Fin m, |airyZero ν - airyZero (i.1 + 1)|) *
        (|airyZero ν - airyZero 1| * ∏ k ∈ Finset.Icc 2 m, |airyZero ν - airyZero k|) := by
    rw [← hprod_fin, ← hprod_split, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by rw [← sq, sq_abs]
  have hratio_le : (∏ i : Fin m, |airyZero ν - δ.p i|) / (∏ i : Fin m, |airyZero ν - airyZero (i.1 + 1)|) ≤ L := by
    rw [← Finset.prod_div_distrib, hL]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    have hd : g ≤ |airyZero ν - airyZero (i.1 + 1)| := hdist_ge (i.1 + 1) (by omega) (by omega)
    have hd0 : 0 < |airyZero ν - airyZero (i.1 + 1)| := lt_of_lt_of_le hg0 hd
    have htri : |airyZero ν - δ.p i| ≤ |airyZero ν - airyZero (i.1 + 1)| + |airyZero (i.1 + 1) - δ.p i| := by
      have : airyZero ν - δ.p i = (airyZero ν - airyZero (i.1 + 1)) + (airyZero (i.1 + 1) - δ.p i) := by ring
      rw [this]; exact abs_add_le _ _
    calc |airyZero ν - δ.p i| / |airyZero ν - airyZero (i.1 + 1)|
        ≤ (|airyZero ν - airyZero (i.1 + 1)| + |airyZero (i.1 + 1) - δ.p i|) / |airyZero ν - airyZero (i.1 + 1)| :=
          div_le_div_of_nonneg_right htri hd0.le
      _ = 1 + |airyZero (i.1 + 1) - δ.p i| / |airyZero ν - airyZero (i.1 + 1)| := by
          rw [add_div, div_self hd0.ne']
      _ ≤ 1 + |airyZero (i.1 + 1) - δ.p i| / g :=
          add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) hg0 hd)
  have htail_ge : g ^ (m - 1) ≤ ∏ k ∈ Finset.Icc 2 m, |airyZero ν - airyZero k| := by
    have hcard : (Finset.Icc 2 m).card = m - 1 := by simp [Nat.card_Icc]
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hg0.le) fun k hk => hdist_ge k (by have := (Finset.mem_Icc.mp hk).1; omega)
      (Finset.mem_Icc.mp hk).2
  have ha1pos : 0 < |airyZero ν - airyZero 1| := lt_of_lt_of_le hg0 (hdist_ge 1 le_rfl δ.hm)
  have hPpos : 0 < ∏ i : Fin m, |airyZero ν - airyZero (i.1 + 1)| :=
    Finset.prod_pos fun i _ => lt_of_lt_of_le hg0 (hdist_ge (i.1 + 1) (by omega) (by omega))
  have hTpos : 0 < ∏ k ∈ Finset.Icc 2 m, |airyZero ν - airyZero k| :=
    lt_of_lt_of_le (pow_pos hg0 _) htail_ge
  unfold GnuM
  rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos hden_ge)]
  refine (div_le_self (abs_nonneg _) hden_ge).trans ?_
  rw [abs_mul, abs_mul, abs_div, hnum_abs, abs_of_nonneg hrr0, abs_abs,
    hprod_sq, abs_of_pos (mul_pos hPpos (mul_pos ha1pos hTpos))]
  have hsimp : (∏ i : Fin m, |airyZero ν - δ.p i|) /
      ((∏ i : Fin m, |airyZero ν - airyZero (i.1 + 1)|) *
        (|airyZero ν - airyZero 1| * ∏ k ∈ Finset.Icc 2 m, |airyZero ν - airyZero k|)) *
      |airyZero ν - airyZero 1| =
      ((∏ i : Fin m, |airyZero ν - δ.p i|) / (∏ i : Fin m, |airyZero ν - airyZero (i.1 + 1)|)) /
        (∏ k ∈ Finset.Icc 2 m, |airyZero ν - airyZero k|) := by
    have := ha1pos.ne'; have := hPpos.ne'; have := hTpos.ne'; field_simp
  rw [hsimp]
  have h1 : ((∏ i : Fin m, |airyZero ν - δ.p i|) / (∏ i : Fin m, |airyZero ν - airyZero (i.1 + 1)|)) /
      (∏ k ∈ Finset.Icc 2 m, |airyZero ν - airyZero k|) ≤ L / g ^ (m - 1) := by
    calc _ ≤ L / (∏ k ∈ Finset.Icc 2 m, |airyZero ν - airyZero k|) :=
          div_le_div_of_nonneg_right hratio_le hTpos.le
      _ ≤ L / g ^ (m - 1) := div_le_div_of_nonneg_left hL0 (pow_pos hg0 _) htail_ge
  exact mul_le_mul h1 hrr_le hrr0 (by positivity)

/-- Peeling `k = 2, …, m` off `airyProdTailExcept 1 ν` for the `f = 1` reference design (`m ≥ 1`, `ν > m`). -/
lemma tailExcept_one_eq_m {m N ν : ℕ} (hm : 1 ≤ m) (hN : m ≤ N) (hν : m < ν) (η : ℝ) :
    airyProdTailExcept 1 ν (designSiteU N) (designWidthU N η) (airyZero ν : ℂ) =
      ((∏ k ∈ Finset.Icc 2 m, (((airyZero ν - airyZero k) ^ 2 + (η * gapWKB k) ^ 2) /
          (airyZero ν - airyZero k) ^ 2) : ℝ) : ℂ) *
        airyProdTailExcept m ν (designSiteU N) (designWidthU N η) (airyZero ν : ℂ) := by
  have hH := tailHyp_mono hm (design_tail_hypothesis N η)
  have hpd := hasProd_airyProdTailExcept (f := m) (n := ν) (u := (airyZero ν : ℂ)) hH
    (fun k hk hkν => airyZero_ne_cast (by omega) (by omega) hkν)
  have hshift : (fun i : ℕ => (fun r : ℕ => if 1 + 1 + r = ν then (1 : ℂ) else
      airyProdFactor (designSiteU N) (designWidthU N η) (1 + 1 + r) (airyZero ν : ℂ)) (i + (m - 1))) =
      (fun i : ℕ => if m + 1 + i = ν then (1 : ℂ) else
      airyProdFactor (designSiteU N) (designWidthU N η) (m + 1 + i) (airyZero ν : ℂ)) := by
    funext i; simp only [show 1 + 1 + (i + (m - 1)) = m + 1 + i by omega]
  have hmul := Multipliable.prod_mul_tprod_nat_mul'
    (f := fun r : ℕ => if 1 + 1 + r = ν then (1 : ℂ) else
      airyProdFactor (designSiteU N) (designWidthU N η) (1 + 1 + r) (airyZero ν : ℂ))
    (k := m - 1) (by rw [hshift]; exact hpd.multipliable)
  unfold airyProdTailExcept
  rw [← hmul, hshift]
  congr 1
  have hIcc : Finset.Icc 2 m = Finset.Ico 2 (m + 1) := by ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, Finset.prod_Ico_eq_prod_range, show m + 1 - 2 = m - 1 by omega, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  have hne : ¬(1 + 1 + r = ν) := by omega
  have hle : 2 + r ≤ N := by omega
  simp only [hne, ↓reduceIte, show 1 + 1 + r = 2 + r by omega, airyProdFactor_at_airyZero,
    designSiteU_of_le hle, designWidthU_of_le η hle]

/-- Factor comparison for `airyProdTailExcept m ν` between `approxDesign δ j` and `designSiteU/WidthU`. -/
lemma tailExcept_m_eq {m : ℕ} (δ : MIdealDatum m) (j : ℕ) {ν : ℕ} (hν : δ.K < ν) :
    airyProdTailExcept m ν (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
        (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) (airyZero ν : ℂ) =
      ((∏ k ∈ Finset.Ioc m δ.K, rrFac δ.b δ.K (etaSeq j) ν k : ℝ) : ℂ) *
        airyProdTailExcept m ν (designSiteU (δ.K + 1 + j)) (designWidthU (δ.K + 1 + j) (etaSeq j)) (airyZero ν : ℂ) := by
  set N := δ.K + 1 + j with hNdef
  have hmn : m + (δ.K - m + 1 + j) = N := by have := δ.hK; omega
  have hne : ∀ k : ℕ, m < k → k ≠ ν → (airyZero ν : ℂ) ≠ (airyZero k : ℂ) :=
    fun k hk hkν => airyZero_ne_cast (by have := δ.hm; omega) (by have := δ.hm; omega) hkν
  have hH_j : AiryProdTailHypothesis m (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
      (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) := by
    obtain ⟨A, hA, hbU⟩ := δ.unifTail_approxDesign
    exact tailHyp_of_unif hA (fun k hk => hbU j k hk) m
  have hpD := hasProd_airyProdTailExcept (f := m) (n := ν) (u := (airyZero ν : ℂ)) hH_j hne
  have hpd := hasProd_airyProdTailExcept (f := m) (n := ν) (u := (airyZero ν : ℂ))
    (tailHyp_mono δ.hm (design_tail_hypothesis N (etaSeq j))) hne
  have hrr : HasProd (fun i : ℕ => ((rrFac δ.b δ.K (etaSeq j) ν (m + 1 + i) : ℝ) : ℂ))
      ((∏ k ∈ Finset.Ioc m δ.K, rrFac δ.b δ.K (etaSeq j) ν k : ℝ) : ℂ) := by
    have h1 : HasProd (fun i : ℕ => ((rrFac δ.b δ.K (etaSeq j) ν (m + 1 + i) : ℝ) : ℂ))
        (∏ i ∈ Finset.range (δ.K - m), ((rrFac δ.b δ.K (etaSeq j) ν (m + 1 + i) : ℝ) : ℂ)) :=
      hasProd_prod_of_ne_finset_one fun i hi => by
        simp only [Finset.mem_range] at hi; simp [rrFac, show ¬(m + 1 + i ≤ δ.K) by omega]
    have hIoc : Finset.Ioc m δ.K = Finset.Ico (m + 1) (δ.K + 1) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hIoc, Finset.prod_Ico_eq_prod_range, show δ.K + 1 - (m + 1) = δ.K - m by omega, Complex.ofReal_prod]
    exact h1
  have hstep : (fun i : ℕ => if m + 1 + i = ν then (1 : ℂ) else
      airyProdFactor (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
        (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) (m + 1 + i) (airyZero ν : ℂ)) =
      (fun i : ℕ => ((rrFac δ.b δ.K (etaSeq j) ν (m + 1 + i) : ℝ) : ℂ) *
        (if m + 1 + i = ν then (1 : ℂ) else
          airyProdFactor (designSiteU N) (designWidthU N (etaSeq j)) (m + 1 + i) (airyZero ν : ℂ))) := by
    funext i
    set k := m + 1 + i
    have hkm : m < k := by omega
    by_cases hkν : k = ν
    · simp only [hkν, ↓reduceIte, mul_one]; simp [rrFac, show ¬(ν ≤ δ.K) by omega]
    · simp only [hkν, ↓reduceIte]
      rw [airyProdFactor_at_airyZero, airyProdFactor_at_airyZero]
      have hWk : idealWidthM m (δ.K - m + 1 + j) (etaSeq j) k = designWidthU N (etaSeq j) k := by
        unfold idealWidthM designWidthU; rw [hmn]
        by_cases hkN : k ≤ N <;> simp [hkm, hkN]
      rw [hWk]
      by_cases hkK : k ≤ δ.K
      · have hkN : k ≤ N := by omega
        have hSk : idealSiteM m δ.b δ.K (δ.K - m + 1 + j) k = δ.b k := by
          unfold idealSiteM; rw [hmn]; simp [hkm, hkN, hkK]
        rw [hSk, designSiteU_of_le hkN, designWidthU_of_le (etaSeq j) hkN]
        simp only [rrFac, hkK, ↓reduceIte]
        have hd0 : 0 < (airyZero ν - airyZero k) ^ 2 + (etaSeq j * gapWKB k) ^ 2 := by
          have := gapWKB_pos (by omega : 1 ≤ k); have := etaSeq_pos j; positivity
        have hd1 : (airyZero ν - airyZero k) ^ 2 ≠ 0 := by
          have : airyZero ν ≠ airyZero k := fun h => hkν (airyZero_injective_on (by omega) (by have := δ.hm; omega) h.symm)
          exact pow_ne_zero 2 (sub_ne_zero.mpr this)
        rw [← Complex.ofReal_mul]; congr 1; field_simp
      · have hSk : idealSiteM m δ.b δ.K (δ.K - m + 1 + j) k = designSiteU N k := by
          unfold idealSiteM designSiteU; rw [hmn]
          by_cases hkN : k ≤ N <;> simp [hkm, hkN, hkK]
        rw [hSk]; simp [rrFac, hkK]
  have hprod := hrr.mul hpd
  rw [← hstep] at hprod
  exact hpD.unique hprod

/-- **`nodeCM` at `ν > K` equals `GnuM * designPi0`**, for all `m ≥ 1`. -/
lemma nodeCM_eq_GnuM {m : ℕ} (δ : MIdealDatum m) (j : ℕ) {ν : ℕ} (hν : δ.K < ν) :
    nodeCM m δ.pTop δ.q (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
        (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) ν =
      ((GnuM δ (etaSeq j) ν * designPi0 (δ.K + 1 + j) (etaSeq j) ν : ℝ) : ℂ) := by
  set N := δ.K + 1 + j with hNdef
  have hmn : m + (δ.K - m + 1 + j) = N := by have := δ.hK; omega
  have hmν : m < ν := lt_of_le_of_lt δ.hK hν
  have hν2 : 2 ≤ ν := by have := δ.hm; omega
  have hE1 := tailExcept_one_eq_m δ.hm (by have := δ.hK; omega : m ≤ N) hmν (etaSeq j)
  obtain ⟨-, hE1T⟩ := designPi0_hasProd N (etaSeq j) hν2
  have hE2D := tailExcept_m_eq δ j hν
  set D_fac : ℝ := ∏ k ∈ Finset.Icc 2 m,
      (((airyZero ν - airyZero k) ^ 2 + (etaSeq j * gapWKB k) ^ 2) / (airyZero ν - airyZero k) ^ 2) with hDdef
  have hDpos : 0 < D_fac := Finset.prod_pos fun k hk => by
    have hk' := Finset.mem_Icc.mp hk
    have hlt : airyZero ν < airyZero k := airyZero_lt_of_lt (by omega) (by omega)
    have hsq : 0 < (airyZero ν - airyZero k) ^ 2 := sq_pos_of_ne_zero (by linarith only [hlt])
    have := etaSeq_pos j; have := gapWKB_pos (by omega : 1 ≤ k)
    positivity
  have hEm : airyProdTailExcept m ν (designSiteU N) (designWidthU N (etaSeq j)) (airyZero ν : ℂ) =
      (((∏' i : ℕ, if i + 2 = ν then 1 else designRealFactor N (etaSeq j) ν (i + 2)) / D_fac : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr hDpos.ne'), mul_comm, ← hE1T, hE1]
  have her : (Finset.Icc 1 m).erase ν = Finset.Icc 1 m :=
    Finset.erase_eq_of_notMem (by simp only [Finset.mem_Icc]; omega)
  have hSν : idealSiteM m δ.b δ.K (δ.K - m + 1 + j) ν = designSiteU N ν := by
    unfold idealSiteM designSiteU; rw [hmn]
    by_cases hνN : ν ≤ N <;> simp [hmν, hνN, show ¬(ν ≤ δ.K) by omega]
  have hWν : idealWidthM m (δ.K - m + 1 + j) (etaSeq j) ν = designWidthU N (etaSeq j) ν := by
    unfold idealWidthM designWidthU; rw [hmn]
    by_cases hνN : ν ≤ N <;> simp [hmν, hνN]
  have ha1ne : |airyZero ν - airyZero 1| ≠ 0 := by
    have hlt : airyZero ν < airyZero 1 := airyZero_lt_of_lt le_rfl (by omega)
    exact abs_ne_zero.mpr (by linarith only [hlt])
  have hprod_ne : (∏ k ∈ Finset.Icc 1 m, (airyZero ν - airyZero k) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => by
      have hk' := Finset.mem_Icc.mp hk
      have hlt : airyZero ν < airyZero k := airyZero_lt_of_lt hk'.1 (by omega)
      exact pow_ne_zero 2 (by linarith only [hlt])
  unfold nodeCM
  simp only [hmν, ↓reduceIte]
  rw [her, hE2D, hEm, hSν, hWν]
  unfold designPi0 GnuM
  rw [← hDdef]
  have ha1c : ((|airyZero ν - airyZero 1| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha1ne
  have hDc : (D_fac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDpos.ne'
  have hpc : ((∏ k ∈ Finset.Icc 1 m, (airyZero ν - airyZero k) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hprod_ne
  have hcast1 : (∏ k ∈ Finset.Icc 1 m, ((airyZero ν : ℂ) - (airyZero k : ℂ)) ^ 2) =
      ((∏ k ∈ Finset.Icc 1 m, (airyZero ν - airyZero k) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have hcast2 : (∏ j : Fin (m - 1), ((δ.pTop j : ℂ) - (airyZero ν : ℂ))) =
      ((∏ j : Fin (m - 1), (δ.pTop j - airyZero ν) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast1, hcast2]
  push_cast
  field_simp

/-- **Integral convergence `∫ (δ.approxDesign j).Wr du → ∫ δ.H du`** for ALL `m ≥ 1` (`ut:ideal` (a)). -/
theorem approxDesign_tendsto_integral {m : ℕ} (δ : MIdealDatum m) :
    Tendsto (fun j => ∫ u, (δ.approxDesign j).Wr u) atTop (𝓝 (∫ u, δ.H u)) := by
  have hK1 : 1 ≤ δ.K := le_trans δ.hm δ.hK
  -- 1. Finite prefix `ν ≤ K` converges termwise.
  have hfin : Tendsto (fun j => ∑ i ∈ Finset.range δ.K,
      (nodeCM m δ.pTop δ.q (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
        (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) (i + 1)).re) atTop
      (𝓝 (∫ u, δ.H u)) := by
    rw [intH_eq_sum δ]
    have hsum_t : ∀ s : Finset ℕ, Tendsto (fun j => ∑ i ∈ s,
        (nodeCM m δ.pTop δ.q (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
          (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) (i + 1)).re) atTop
        (𝓝 (∑ i ∈ s, (nodeCM m δ.pTop δ.q (idealLimM m δ.b δ.K) (fun _ => 0) (i + 1)).re)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have h1 := (Complex.continuous_re.continuousAt.tendsto).comp (tendsto_nodeCM δ (by omega : 1 ≤ a + 1))
        simpa [Finset.sum_insert ha] using h1.add ih
    exact hsum_t (Finset.range δ.K)
  -- 2. Tail `∑_{ν > K}` is `O(η_j² + (K + 1 + j)^{-1/3}) → 0` by `GnuM_bound` + `lemma_E`.
  have htail : Tendsto (fun j => ∑' i : ℕ, (nodeCM m δ.pTop δ.q (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
      (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) (δ.K + 1 + i)).re) atTop (𝓝 0) := by
    obtain ⟨M, hM0, hM⟩ := GnuM_bound δ
    obtain ⟨C, hC0, N₀, _, hE⟩ := lemma_E
    have hbd : ∀ᶠ j : ℕ in atTop,
        |∑' i : ℕ, (nodeCM m δ.pTop δ.q (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
          (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) (δ.K + 1 + i)).re| ≤
        M * C * (etaSeq j ^ 2 + ((δ.K + 1 + j : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) := by
      filter_upwards [eventually_ge_atTop N₀] with j hj
      have hEj := (hE (δ.K + 1 + j) (by omega) (etaSeq j) (etaSeq_pos j).le (etaSeq_le_quarter j)).2.2.1
      have hsh : Summable (fun i : ℕ => designPi0 (δ.K + 1 + j) (etaSeq j) (i + (δ.K - 1) + 2)) :=
        (summable_nat_add_iff (f := fun i => designPi0 (δ.K + 1 + j) (etaSeq j) (i + 2)) (δ.K - 1)).2
          (pi0_summable (δ.K + 1 + j) (etaSeq j))
      have hfun : (fun i : ℕ => designPi0 (δ.K + 1 + j) (etaSeq j) (δ.K + 1 + i)) =
          fun i => designPi0 (δ.K + 1 + j) (etaSeq j) (i + (δ.K - 1) + 2) := by
        funext i; congr 1; omega
      have hhas0 : HasSum (fun i : ℕ => designPi0 (δ.K + 1 + j) (etaSeq j) (δ.K + 1 + i))
          (∑' i : ℕ, designPi0 (δ.K + 1 + j) (etaSeq j) (i + (δ.K - 1) + 2)) := by
        rw [hfun]; exact hsh.hasSum
      have hhas : HasSum (fun i : ℕ => M * designPi0 (δ.K + 1 + j) (etaSeq j) (δ.K + 1 + i))
          (M * ∑' i : ℕ, designPi0 (δ.K + 1 + j) (etaSeq j) (i + (δ.K - 1) + 2)) :=
        hhas0.mul_left M
      have hterm : ∀ i : ℕ, ‖(nodeCM m δ.pTop δ.q (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
          (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) (δ.K + 1 + i)).re‖ ≤
          M * designPi0 (δ.K + 1 + j) (etaSeq j) (δ.K + 1 + i) := fun i => by
        rw [nodeCM_eq_GnuM δ j (by omega), Complex.ofReal_re, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (designPi0_nonneg (δ.K + 1 + j) (etaSeq j) (by omega))]
        exact mul_le_mul_of_nonneg_right (hM (δ.K + 1 + i) (by omega) (etaSeq j) (etaSeq_pos j) (etaSeq_le_quarter j))
          (designPi0_nonneg (δ.K + 1 + j) (etaSeq j) (by omega))
      have h1 := tsum_of_norm_bounded hhas hterm
      rw [Real.norm_eq_abs] at h1
      calc _ ≤ M * ∑' i : ℕ, designPi0 (δ.K + 1 + j) (etaSeq j) (i + (δ.K - 1) + 2) := h1
        _ ≤ M * designE0 (δ.K + 1 + j) (etaSeq j) :=
            mul_le_mul_of_nonneg_left (pi0_tail_le (δ.K + 1 + j) (etaSeq j) (δ.K - 1)) hM0
        _ ≤ M * (C * (etaSeq j ^ 2 + ((δ.K + 1 + j : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hEj hM0
        _ = M * C * (etaSeq j ^ 2 + ((δ.K + 1 + j : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) := by ring
    have hrhs : Tendsto (fun j : ℕ => M * C * (etaSeq j ^ 2 + ((δ.K + 1 + j : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => ((δ.K + 1 + j : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
          (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat (δ.K + 1)).congr fun j => by omega))
      simpa using ((tendsto_etaSeq.pow 2).add h1).const_mul (M * C)
    exact squeeze_zero_norm' (hbd.mono fun j hj => by simpa [Real.norm_eq_abs] using hj) hrhs
  simpa [intWr_decompM δ] using hfin.add htail

/-! ### 3. Lemma "ideal windows" (`ut:ideal` (a) and (b)) -/

/-- **Lemma "ideal windows" (`ut:ideal` (a))** for every `m ≥ 1`:
for `K ≥ m` and centres `b_k < 0` (`m < k ≤ K`; `b_k = a_k` allowed), the ideal window `δ.H` lies in
`𝒢_{-m - 1/2}`, is nonnegative on `(-∞, q]`, and is the locally uniform limit of windows `W_j ∈ ℱ_m`,
nonnegative on `(-∞, q]`, with `∫ W_j du → ∫ H du`. -/
theorem lemma_ideal_a {m : ℕ} (δ : MIdealDatum m) :
    (Differentiable ℂ δ.H_C ∧
      ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, ‖δ.H_C u‖ ≤ C * (1 + ‖u‖) ^ (-((m : ℝ) + 1 / 2)) * airyEnv u) ∧
    (∀ u : ℝ, u ≤ δ.q → 0 ≤ δ.H u) ∧
    ∃ W : ℕ → ℝ → ℝ,
      (∀ j, W j ∈ familyFm m) ∧
      (∀ j u, u ≤ δ.q → 0 ≤ W j u) ∧
      TendstoLocallyUniformly W δ.H atTop ∧
      Tendsto (fun j => ∫ u, W j u) atTop (𝓝 (∫ u, δ.H u)) :=
  ⟨⟨δ.H_C_differentiable, δ.H_C_bound⟩, fun _ hu => δ.H_nonneg_of_le hu,
    fun j => (δ.approxDesign j).Wr, fun j => δ.approxDesign_mem_familyFm j,
    fun j _ hu => δ.approxDesign_nonneg_of_le j hu,
    δ.approxDesign_tendstoLocallyUniformly, approxDesign_tendsto_integral δ⟩

/-- **Lemma "ideal windows" (`ut:ideal` (b))** for every `m ≥ 1`:
if `μ` is a positive locally finite (Radon) measure on `ℝ` supported in `(-∞, B]` with
`∫ W dμ ≤ ∫ W du` for all `W ∈ ℱ_m`, then every ideal window `H` is `μ`-integrable and satisfies
`∫ H dμ ≤ ∫ H du`. -/
theorem lemma_ideal_b {m : ℕ} (B : ℝ) (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    (hsupp : μ (Ioi B) = 0)
    (hFm : ∀ W ∈ familyFm m, Integrable W μ ∧ ∫ u, W u ∂μ ≤ ∫ u, W u)
    (δ : MIdealDatum m) :
    Integrable δ.H μ ∧ ∫ u, δ.H u ∂μ ≤ ∫ u, δ.H u := by
  set R : ℝ := max (|δ.q| + 1) (|B| + 1) with hRdef
  have hRq : -R < δ.q := by
    have h1 : |δ.q| + 1 ≤ R := le_max_left _ _
    have h2 : -δ.q ≤ |δ.q| := neg_le_abs δ.q
    linarith only [h1, h2]
  have hRB : -R < B := by
    have h1 : |B| + 1 ≤ R := le_max_right _ _
    have h2 : -B ≤ |B| := neg_le_abs B
    linarith only [h1, h2]
  set W : ℕ → ℝ → ℝ := fun j => (δ.approxDesign j).Wr
  have hW_mem : ∀ j, W j ∈ familyFm m := fun j => δ.approxDesign_mem_familyFm j
  have hW_int : ∀ j, Integrable (W j) μ := fun j => (hFm (W j) (hW_mem j)).1
  have hW_le : ∀ j, ∫ u, W j u ∂μ ≤ ∫ u, W j u := fun j => (hFm (W j) (hW_mem j)).2
  have hW_nn : ∀ j u, u ∈ Iio (-R) → 0 ≤ W j u := fun j u hu =>
    δ.approxDesign_nonneg_of_le j (le_of_lt (lt_trans hu hRq))
  have hH_nn : ∀ u ∈ Iio (-R), 0 ≤ δ.H u := fun u hu =>
    δ.H_nonneg_of_le (le_of_lt (lt_trans hu hRq))
  -- 1. Partition `ℝ = Iio (-R) ∪ Icc (-R) B ∪ Ioi B`, with `μ (Ioi B) = 0`.
  have hdisj1 : Disjoint (Iio (-R)) (Icc (-R) B) := Set.disjoint_left.2 fun u h1 h2 => not_lt_of_ge h2.1 h1
  have hdisj2 : Disjoint (Iio (-R) ∪ Icc (-R) B) (Ioi B) := Set.disjoint_left.2 fun u h1 h2 => by
    rcases h1 with h1 | h1
    · exact not_lt_of_ge (le_of_lt (lt_trans h1 hRB)) h2
    · exact not_lt_of_ge h1.2 h2
  have huniv : Iio (-R) ∪ Icc (-R) B ∪ Ioi B = univ := by
    ext u; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge u (-R) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt u B with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  have hsplit_int : ∀ {f : ℝ → ℝ}, Integrable f μ →
      ∫ u, f u ∂μ = (∫ u in Iio (-R), f u ∂μ) + ∫ u in Icc (-R) B, f u ∂μ := fun {f} hf => by
    have h0 : ∫ u in Ioi B, f u ∂μ = 0 := by rw [Measure.restrict_eq_zero.mpr hsupp, integral_zero_measure]
    have h1 := setIntegral_union hdisj2 measurableSet_Ioi
      (hf.integrableOn (s := Iio (-R) ∪ Icc (-R) B)) (hf.integrableOn (s := Ioi B))
    have h2 := setIntegral_union hdisj1 measurableSet_Icc
      (hf.integrableOn (s := Iio (-R))) (hf.integrableOn (s := Icc (-R) B))
    rw [huniv, Measure.restrict_univ, h2, h0, add_zero] at h1
    exact h1
  -- 2. Uniform convergence on the compact `Icc (-R) B` gives `∫_{Icc} W_j dμ → ∫_{Icc} H dμ`.
  have hμ_fin : μ (Icc (-R) B) < ⊤ := isCompact_Icc.measure_lt_top
  have hH_Icc : IntegrableOn δ.H (Icc (-R) B) μ :=
    δ.H_continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hIcc_unif : TendstoUniformlyOn W δ.H atTop (Icc (-R) B) :=
    (δ.approxDesign_tendstoUniformlyOn R).mono fun u hu => ⟨hu.1, hu.2.trans (by
      have h1 : |B| + 1 ≤ R := le_max_right _ _
      have h2 : B ≤ |B| := le_abs_self B
      linarith only [h1, h2])⟩
  have hIcc_tendsto : Tendsto (fun j => ∫ u in Icc (-R) B, W j u ∂μ) atTop (𝓝 (∫ u in Icc (-R) B, δ.H u ∂μ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M := μ.real (Icc (-R) B) with hMdef
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have hδ : 0 < ε / (M + 1) := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hIcc_unif
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hIcc_unif (ε / (M + 1)) hδ)
    refine ⟨N, fun j hj => ?_⟩
    rw [Real.dist_eq, ← integral_sub (hW_int j).integrableOn hH_Icc]
    have hbd : ∀ u ∈ Icc (-R) B, ‖W j u - δ.H u‖ ≤ ε / (M + 1) := fun u hu => by
      have := hN j hj u hu
      rw [dist_comm, Real.dist_eq] at this
      exact this.le
    have hle := norm_setIntegral_le_of_norm_le_const hμ_fin hbd
    rw [Real.norm_eq_abs] at hle
    refine hle.trans_lt ?_
    rw [← hMdef]
    have : ε / (M + 1) * M < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith only [hε, hM0]
    exact this
  -- 3. Fatou on `Iio (-R)`: `∫⁻_{Iio (-R)} ofReal (H) dμ ≤ ofReal (∫ H du - ∫_{Icc} H dμ)`.
  set L : ℝ := (∫ u, δ.H u) - ∫ u in Icc (-R) B, δ.H u ∂μ with hLdef
  have hRhs_lim : Tendsto (fun j => (∫ u, W j u) - ∫ u in Icc (-R) B, W j u ∂μ) atTop (𝓝 L) :=
    (approxDesign_tendsto_integral δ).sub hIcc_tendsto
  have hfatou : ∫⁻ u in Iio (-R), ENNReal.ofReal (δ.H u) ∂μ ≤ ENNReal.ofReal L := by
    have hliminf_eq : ∀ u ∈ Iio (-R), ENNReal.ofReal (δ.H u) =
        liminf (fun j => ENNReal.ofReal (W j u)) atTop := fun u _ =>
      (Tendsto.liminf_eq ((ENNReal.continuous_ofReal.tendsto (δ.H u)).comp
        ((δ.approxDesign_tendstoUniformlyOn |u|).tendsto_at ⟨neg_abs_le u, le_abs_self u⟩))).symm
    have hmeas : ∀ j, Measurable fun u => ENNReal.ofReal (W j u) := fun j =>
      ENNReal.continuous_ofReal.measurable.comp ((δ.approxDesign j).continuous_Wr δ.hm).measurable
    have h1 : ∫⁻ u in Iio (-R), ENNReal.ofReal (δ.H u) ∂μ =
        ∫⁻ u in Iio (-R), liminf (fun j => ENNReal.ofReal (W j u)) atTop ∂μ :=
      setLIntegral_congr_fun measurableSet_Iio hliminf_eq
    have h2 : ∫⁻ u in Iio (-R), liminf (fun j => ENNReal.ofReal (W j u)) atTop ∂μ ≤
        liminf (fun j => ∫⁻ u in Iio (-R), ENNReal.ofReal (W j u) ∂μ) atTop :=
      lintegral_liminf_le hmeas
    have h3 : ∀ j, ∫⁻ u in Iio (-R), ENNReal.ofReal (W j u) ∂μ ≤
        ENNReal.ofReal ((∫ u, W j u) - ∫ u in Icc (-R) B, W j u ∂μ) := fun j => by
      have hnn_ae : 0 ≤ᵐ[μ.restrict (Iio (-R))] W j :=
        (ae_restrict_iff' measurableSet_Iio).mpr (Eventually.of_forall (hW_nn j))
      rw [← ofReal_integral_eq_lintegral_ofReal (hW_int j).integrableOn hnn_ae]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsp := hsplit_int (hW_int j)
      linarith only [hsp, hW_le j]
    have h4 : liminf (fun j => ∫⁻ u in Iio (-R), ENNReal.ofReal (W j u) ∂μ) atTop ≤
        liminf (fun j => ENNReal.ofReal ((∫ u, W j u) - ∫ u in Icc (-R) B, W j u ∂μ)) atTop :=
      liminf_le_liminf (Eventually.of_forall h3)
    have h5 : liminf (fun j => ENNReal.ofReal ((∫ u, W j u) - ∫ u in Icc (-R) B, W j u ∂μ)) atTop =
        ENNReal.ofReal L :=
      Tendsto.liminf_eq ((ENNReal.continuous_ofReal.tendsto L).comp hRhs_lim)
    exact h1.le.trans (h2.trans (h4.trans h5.le))
  -- 4. Deduce `IntegrableOn δ.H (Iio (-R)) μ` and `∫_{Iio (-R)} δ.H dμ ≤ L`.
  have hH_Iio : IntegrableOn δ.H (Iio (-R)) μ := by
    refine ⟨δ.H_continuous.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ u in Iio (-R), ‖δ.H u‖ₑ ∂μ = ∫⁻ u in Iio (-R), ENNReal.ofReal (δ.H u) ∂μ := by
      refine setLIntegral_congr_fun measurableSet_Iio fun u hu => ?_
      rw [Real.eNorm_eq_ofReal (hH_nn u hu)]
    rw [hcongr]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hH_Iio_le : ∫ u in Iio (-R), δ.H u ∂μ ≤ L := by
    have hnn_ae : 0 ≤ᵐ[μ.restrict (Iio (-R))] δ.H :=
      (ae_restrict_iff' measurableSet_Iio).mpr (Eventually.of_forall hH_nn)
    rw [← ofReal_integral_eq_lintegral_ofReal hH_Iio hnn_ae] at hfatou
    have hL0 : 0 ≤ L := by
      have hIio_nn : 0 ≤ ∫ u in Iio (-R), δ.H u ∂μ := setIntegral_nonneg measurableSet_Iio hH_nn
      by_contra hlt
      push Not at hlt
      rw [ENNReal.ofReal_of_nonpos hlt.le] at hfatou
      have hW0 : ∀ j, 0 ≤ (∫ u, W j u) - ∫ u in Icc (-R) B, W j u ∂μ := fun j => by
        have hsp := hsplit_int (hW_int j)
        have hnn_j : 0 ≤ ∫ u in Iio (-R), W j u ∂μ := setIntegral_nonneg measurableSet_Iio (hW_nn j)
        linarith only [hsp, hW_le j, hnn_j]
      have := ge_of_tendsto hRhs_lim (Eventually.of_forall hW0)
      linarith only [this, hlt]
    exact (ENNReal.ofReal_le_ofReal_iff hL0).mp hfatou
  -- 5. Assemble `Integrable δ.H μ` and `∫ δ.H dμ ≤ ∫ δ.H du`.
  have hH_Ioi : IntegrableOn δ.H (Ioi B) μ := by
    unfold IntegrableOn; rw [Measure.restrict_eq_zero.mpr hsupp]; exact integrable_zero_measure
  have hH_int : Integrable δ.H μ := by
    rw [← integrableOn_univ, ← huniv]
    exact (hH_Iio.union hH_Icc).union hH_Ioi
  refine ⟨hH_int, ?_⟩
  rw [hsplit_int hH_int]
  linarith only [hH_Iio_le, hLdef]

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.approxDesign_tendsto_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms approxDesign_tendsto_integral

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.lemma_ideal_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemma_ideal_a

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.lemma_ideal_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemma_ideal_b

end FormalResearch.ModularBootstrap.Upper.FiniteReal
