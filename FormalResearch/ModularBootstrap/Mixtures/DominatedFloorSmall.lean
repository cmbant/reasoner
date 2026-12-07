module

public import FormalResearch.ModularBootstrap.Mixtures.DominatedFloorSeries
public import FormalResearch.ModularBootstrap.Mixtures.FloorQ0

/-!
# PM-S0 sufficiency, small-`k/a` binomial range for compactly supported signed shift measures
(`positive_mixtures.tex`, Proposition PM-S0 `pmix:floor-criterion`, lines 639–654)

For any finite real signed Borel measure `λ : SignedMeasure ℝ` supported on `[0, R]` (`0 ≤ R`)
whose first `m` moments `∫ r^j dλ` (`j < m`) vanish:

* `lamU_expand`: binomial expansion `U_{a,k} = ∑_{j=0}^k binom(k,j) (-1/a)^j ∫ r^j dλ`.
* **`lamU_sub_main`**: `|U_{a,k} - b_m Bn(m,a,k)| ≤ ‖λ‖_TV R^m (e^{kR/a} - 1) Bn(m,a,k)` for every
  `a > 0` and `k : ℕ`, where `b_m = (-1)^m ∫ r^m dλ` and `Bn(m,a,k) = binom(k,m) / a^m` (in
  particular `U_{a,k} = 0` for `k < m`).
* **`exists_small_dom`**: if `b_m > 0`, there exists `δ > 0` such that
  `(b_m / 2) Bn(m,a,k) ≤ U_{a,k} ≤ (3 b_m / 2) Bn(m,a,k)` whenever `a > 0` and `k ≤ δ a`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Mixtures.FloorCriterion

lemma lamU_expand {R : ℝ} {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) (a : ℝ) (k : ℕ) :
    lamU lam a k =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (-1 / a) ^ j * lamMom lam j := by
  have hs := lamSupp hsupp
  have hpt : ∀ r : ℝ, (1 - r / a) ^ k =
      ∑ j ∈ range (k + 1), ((k.choose j : ℝ) * (-1 / a) ^ j) * r ^ j := fun r => by
    have h1 : 1 - r / a = (-(r / a)) + 1 := by ring
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : (-(r / a)) ^ j = r ^ j * (-1 / a) ^ j := by
      rw [neg_pow, div_pow, div_pow, neg_pow 1, one_pow]; ring
    rw [h2, one_pow]; ring
  have hint_sum : ∀ {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ r ∂μ, r ∈ Icc 0 R) →
      ∫ r, (1 - r / a) ^ k ∂μ =
        ∑ j ∈ range (k + 1), ((k.choose j : ℝ) * (-1 / a) ^ j) * ∫ r, r ^ j ∂μ := by
    intro μ _ hμ
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j _ => integrable_of_cont hμ (by fun_prop)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  unfold lamU sInt
  rw [hint_sum hs.p, hint_sum hs.n, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold lamMom sInt; ring

/-- **Binomial expansion bound (`k/a` small)** (`positive_mixtures.tex`, Proposition PM-S0
`pmix:floor-criterion`, lines 639–654): if `∫ r^j dλ = 0` for `j < m`, then for every `a > 0` and
`k : ℕ`, `|U_{a,k} - b_m Bn(m,a,k)| ≤ ‖λ‖_TV R^m (e^{kR/a} - 1) Bn(m,a,k)`, with `U_{a,k} = 0`
for `k < m`. -/
theorem lamU_sub_main {R : ℝ} (hR : 0 ≤ R) {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) {m : ℕ}
    (hm : ∀ j < m, lamMom lam j = 0) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    |lamU lam a k - (-1 : ℝ) ^ m * lamMom lam m * Bn m a k| ≤
      lamTv lam * R ^ m * (Real.exp (k * R / a) - 1) * Bn m a k := by
  by_cases hkm : k < m
  · have hU : lamU lam a k = 0 := by
      rw [lamU_expand hsupp a k]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_lt : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) hkm
      rw [hm j hj_lt, mul_zero]
    have hB : Bn m a k = 0 := by
      unfold Bn; rw [Nat.choose_eq_zero_of_lt hkm]; simp
    rw [hU, hB]; simp
  · push Not at hkm
    let f : ℕ → ℝ := fun j => (k.choose j : ℝ) * (-1 / a) ^ j * lamMom lam j
    have hsplit : lamU lam a k = ∑ h ∈ range (k - m), f (m + (h + 1)) + f m := by
      rw [lamU_expand hsupp a k, ← Finset.sum_range_add_sum_Ico f (show m ≤ k + 1 by omega)]
      have h0 : ∑ j ∈ range m, f j = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [f, hm j (Finset.mem_range.mp hj)]
      rw [h0, zero_add, Finset.sum_Ico_eq_sum_range]
      have hk_sub : k + 1 - m = (k - m) + 1 := by omega
      rw [hk_sub, Finset.sum_range_succ']
      simp
    have hmain : f m = (-1 : ℝ) ^ m * lamMom lam m * Bn m a k := by
      simp only [f, Bn]; rw [div_pow]; ring
    rw [hsplit, hmain]
    have e1 : ∑ h ∈ range (k - m), f (m + (h + 1)) + (-1 : ℝ) ^ m * lamMom lam m * Bn m a k -
        (-1 : ℝ) ^ m * lamMom lam m * Bn m a k =
        ∑ h ∈ range (k - m), f (m + (h + 1)) := by ring
    rw [e1]
    set x : ℝ := (k : ℝ) * R / a with hx
    have hx0 : 0 ≤ x := by positivity [hR, ha]
    have hBn : 0 ≤ Bn m a k := Bn_nonneg m ha k
    have hterm : ∀ h : ℕ, |f (m + (h + 1))| ≤
        lamTv lam * R ^ m * Bn m a k * (x ^ (h + 1) / ((h + 1).factorial : ℝ)) := by
      intro h
      have hch := choose_real_le k m (h + 1)
      have hmom := abs_lamMom_le hsupp (m + (h + 1))
      have habs : |f (m + (h + 1))| =
          (k.choose (m + (h + 1)) : ℝ) * (1 / a) ^ (m + (h + 1)) * |lamMom lam (m + (h + 1))| := by
        simp only [f, abs_mul, abs_pow, Nat.abs_cast, abs_div, abs_neg, abs_one, abs_of_pos ha]
      rw [habs]
      calc (k.choose (m + (h + 1)) : ℝ) * (1 / a) ^ (m + (h + 1)) * |lamMom lam (m + (h + 1))|
          ≤ (k.choose m * (k : ℝ) ^ (h + 1) / ((h + 1).factorial : ℝ)) *
              (1 / a) ^ (m + (h + 1)) * (lamTv lam * R ^ (m + (h + 1))) := by gcongr
        _ = lamTv lam * R ^ m * Bn m a k * (x ^ (h + 1) / ((h + 1).factorial : ℝ)) := by
            simp only [hx, Bn, div_pow, one_pow, mul_pow, pow_add]; field_simp [ha.ne']
    calc |∑ h ∈ range (k - m), f (m + (h + 1))|
        ≤ ∑ h ∈ range (k - m), |f (m + (h + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ range (k - m), lamTv lam * R ^ m * Bn m a k *
            (x ^ (h + 1) / ((h + 1).factorial : ℝ)) := Finset.sum_le_sum fun h _ => hterm h
      _ = lamTv lam * R ^ m * Bn m a k *
            ∑ h ∈ range (k - m), x ^ (h + 1) / ((h + 1).factorial : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ lamTv lam * R ^ m * Bn m a k * (Real.exp x - 1) :=
          mul_le_mul_of_nonneg_left (sum_exp_tail_le hx0 _)
            (mul_nonneg (mul_nonneg (lamTv_nonneg lam) (pow_nonneg hR m)) hBn)
      _ = lamTv lam * R ^ m * (Real.exp ((k : ℝ) * R / a) - 1) * Bn m a k := by ring

/-- **Small-`k/a` two-sided binomial comparison** (`positive_mixtures.tex`, Proposition PM-S0
`pmix:floor-criterion`): if `b_m = (-1)^m ∫ r^m dλ > 0` is the first nonzero moment, there exists
`δ > 0` such that `(b_m / 2) Bn(m,a,k) ≤ U_{a,k} ≤ (3 b_m / 2) Bn(m,a,k)` for all `a > 0` and
`k ≤ δ a`. -/
theorem exists_small_dom {R : ℝ} (hR : 0 ≤ R) {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) {m : ℕ}
    (hm : ∀ j < m, lamMom lam j = 0) (hb : 0 < (-1 : ℝ) ^ m * lamMom lam m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a : ℝ}, 0 < a → ∀ k : ℕ, (k : ℝ) ≤ δ * a →
      ((-1 : ℝ) ^ m * lamMom lam m / 2) * Bn m a k ≤ lamU lam a k ∧
        lamU lam a k ≤ (3 * ((-1 : ℝ) ^ m * lamMom lam m) / 2) * Bn m a k := by
  set b : ℝ := (-1 : ℝ) ^ m * lamMom lam m
  have hcont : Continuous fun δ : ℝ => lamTv lam * R ^ m * (Real.exp (δ * R) - 1) := by fun_prop
  have hlim : Tendsto (fun δ : ℝ => lamTv lam * R ^ m * (Real.exp (δ * R) - 1))
      (𝓝 0) (𝓝 0) := by simpa using hcont.tendsto 0
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < b / 2 by linarith only [hb]))
  obtain ⟨ε, hε, hεδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε / 2, half_pos hε, fun {a} ha k hk => ?_⟩
  have hδ : lamTv lam * R ^ m * (Real.exp (ε / 2 * R) - 1) < b / 2 :=
    hεδ (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
  have herr := lamU_sub_main hR hsupp hm ha k
  have hBn : 0 ≤ Bn m a k := Bn_nonneg m ha k
  have hx : (k : ℝ) * R / a ≤ ε / 2 * R := by
    rw [div_le_iff₀ ha]
    have hmul := mul_le_mul_of_nonneg_right hk hR
    linarith only [hmul]
  have hexp : Real.exp ((k : ℝ) * R / a) ≤ Real.exp (ε / 2 * R) := Real.exp_le_exp.mpr hx
  have hbd : lamTv lam * R ^ m * (Real.exp ((k : ℝ) * R / a) - 1) ≤ b / 2 := by
    have h1 : lamTv lam * R ^ m * (Real.exp ((k : ℝ) * R / a) - 1) ≤
        lamTv lam * R ^ m * (Real.exp (ε / 2 * R) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hexp])
        (mul_nonneg (lamTv_nonneg lam) (pow_nonneg hR m))
    linarith only [h1, hδ]
  have h2 : lamTv lam * R ^ m * (Real.exp ((k : ℝ) * R / a) - 1) * Bn m a k ≤
      b / 2 * Bn m a k :=
    mul_le_mul_of_nonneg_right hbd hBn
  obtain ⟨hlo, hhi⟩ := abs_le.mp herr
  exact ⟨by linarith only [hlo, h2], by linarith only [hhi, h2]⟩

end FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.lamU_sub_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.lamU_sub_main

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.exists_small_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.exists_small_dom
