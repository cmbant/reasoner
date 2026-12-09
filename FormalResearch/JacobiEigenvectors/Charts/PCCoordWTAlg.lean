module

public import Mathlib

/-!
# Paper J, Phase II (WP4): weighted transport — algebraic division and weighted mean

Source: Paper J `app_smooth.tex` Section `sec:smo-wt`:
- `lem:smo-WT1` (`eq:smo-WT.4`--`eq:smo-WT.5`): polynomial division for
  `D_{λ,α} b = (x^2 - α) b' + λ x b = x^n - c_{n,λ}(α)`.
- `eq:smo-WT.3`: the weighted mean `wtMean λ f α` (Chebyshev mean for `λ = 1`, semicircle mean
  for `λ = 3`), written in the singularity-free angle variable `θ ∈ [0, π]` (`t = cos θ`).
- `x`-Taylor decomposition with integral remainder for functions `C^q` in `x`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory Finset

/-! ### 1. Algebraic polynomial division (`lem:smo-WT1`) -/

/-- Coefficients `d_{n,j}` of `eq:smo-WT.4` for `D_{λ,α} b_{n,λ} = x^n - c_{n,λ}(α)`. -/
def wtCoeff (lam : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => if n = 0 then 0 else 1 / ((n : ℝ) - 1 + lam)
  | j + 1 =>
      ((n : ℝ) - 1 - 2 * (j : ℝ)) / ((n : ℝ) - 3 - 2 * (j : ℝ) + lam) * wtCoeff lam n j

/-- Polynomial solution `b_{n,λ}(x, α)` of `eq:smo-WT.4`. -/
def wtPolyB (lam : ℝ) (n : ℕ) (x α : ℝ) : ℝ :=
  if n = 0 then 0
  else ∑ j ∈ range ((n - 1) / 2 + 1), wtCoeff lam n j * α ^ j * x ^ (n - 1 - 2 * j)

/-- Polynomial obstruction `c_{n,λ}(α)` of `eq:smo-WT.5`: `1` for `n = 0`, `0` for odd `n`,
and `d_{2k, k-1} α^k` for `n = 2k ≥ 2`. -/
def wtPolyC (lam : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  if n = 0 then 1
  else if n % 2 = 0 then wtCoeff lam n (n / 2 - 1) * α ^ (n / 2)
  else 0

lemma wtPolyB_zero (lam x α : ℝ) : wtPolyB lam 0 x α = 0 := by
  simp [wtPolyB]

lemma wtPolyC_zero (lam α : ℝ) : wtPolyC lam 0 α = 1 := by
  simp [wtPolyC]

lemma wtPolyB_contDiff (lam : ℝ) (n : ℕ) (α : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun x => wtPolyB lam n x α) := by
  unfold wtPolyB
  split_ifs
  · exact contDiff_const
  · fun_prop

lemma wtPolyB_continuous_joint (lam : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => wtPolyB lam n p.1 p.2) := by
  unfold wtPolyB
  split_ifs
  · exact continuous_const
  · fun_prop

lemma wtPolyC_contDiff (lam : ℝ) (n : ℕ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun α => wtPolyC lam n α) := by
  unfold wtPolyC
  split_ifs <;> fun_prop

/-- Exact derivative of `wtPolyB lam n · α` at `x`. -/
lemma wtPolyB_hasDerivAt (lam : ℝ) (n : ℕ) (x α : ℝ) :
    HasDerivAt (fun s => wtPolyB lam n s α)
      (if n = 0 then 0
       else ∑ j ∈ range ((n - 1) / 2 + 1),
         wtCoeff lam n j * α ^ j * ((n - 1 - 2 * j : ℕ) : ℝ) * x ^ (n - 1 - 2 * j - 1)) x := by
  unfold wtPolyB
  split_ifs with hn
  · exact hasDerivAt_const x 0
  · have hsum : HasDerivAt
        (fun s => ∑ j ∈ range ((n - 1) / 2 + 1), wtCoeff lam n j * α ^ j * s ^ (n - 1 - 2 * j))
        (∑ j ∈ range ((n - 1) / 2 + 1),
          wtCoeff lam n j * α ^ j * (((n - 1 - 2 * j : ℕ) : ℝ) * x ^ (n - 1 - 2 * j - 1))) x := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      exact (hasDerivAt_pow (n - 1 - 2 * j) x).const_mul (wtCoeff lam n j * α ^ j)
    refine hsum.congr_deriv ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **`lem:smo-WT1`**: `(x^2 - α) ∂_x b_{n,λ}(x, α) + λ x b_{n,λ}(x, α) = x^n - c_{n,λ}(α)`
for all `λ > 0`, `n : ℕ`, `x, α : ℝ`. -/
theorem wtPoly_eq {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (x α : ℝ) :
    (x ^ 2 - α) * deriv (fun s => wtPolyB lam n s α) x + lam * x * wtPolyB lam n x α =
      x ^ n - wtPolyC lam n α := by
  rw [(wtPolyB_hasDerivAt lam n x α).deriv]
  by_cases hn : n = 0
  · subst hn; simp [wtPolyB, wtPolyC]
  · simp only [wtPolyB, hn, ↓reduceIte]
    set m := (n - 1) / 2
    -- Rewrite LHS as a telescoping sum over `j ∈ range (m + 1)`.
    -- For each `j ≤ m`, let `p_j = n - 1 - 2*j`. Then:
    -- `((x^2 - α) * (p_j * x^(p_j - 1)) + lam * x * x^(p_j))`
    -- `= (p_j + lam) * x^(p_j + 1) - p_j * α * x^(p_j - 1)`.
    have hterm : ∀ j ∈ range (m + 1),
        (x ^ 2 - α) * (wtCoeff lam n j * α ^ j * ((n - 1 - 2 * j : ℕ) : ℝ) * x ^ (n - 1 - 2 * j - 1)) +
          lam * x * (wtCoeff lam n j * α ^ j * x ^ (n - 1 - 2 * j)) =
        wtCoeff lam n j * ((n - 1 - 2 * j : ℕ) + lam) * α ^ j * x ^ (n - 2 * j) -
          wtCoeff lam n j * ((n - 1 - 2 * j : ℕ) : ℝ) * α ^ (j + 1) * x ^ (n - 1 - 2 * j - 1) := by
      intro j hj
      have hjle : 2 * j ≤ n - 1 := by
        have := Finset.mem_range.mp hj; omega
      set p := n - 1 - 2 * j
      have hp1 : n - 2 * j = p + 1 := by omega
      rw [hp1]
      rcases Nat.eq_zero_or_pos p with hp0 | hppos
      · simp [hp0]; ring
      · have hxp : x ^ 2 * x ^ (p - 1) = x ^ (p + 1) := by
          rw [← pow_add]; congr 1; omega
        have hxp2 : x * x ^ p = x ^ (p + 1) := by
          rw [pow_succ]; ring
        calc (x ^ 2 - α) * (wtCoeff lam n j * α ^ j * (p : ℝ) * x ^ (p - 1)) +
              lam * x * (wtCoeff lam n j * α ^ j * x ^ p)
            = wtCoeff lam n j * α ^ j * (p : ℝ) * (x ^ 2 * x ^ (p - 1)) -
              wtCoeff lam n j * (p : ℝ) * (α ^ j * α) * x ^ (p - 1) +
              wtCoeff lam n j * lam * α ^ j * (x * x ^ p) := by ring
          _ = wtCoeff lam n j * ((p : ℝ) + lam) * α ^ j * x ^ (p + 1) -
              wtCoeff lam n j * (p : ℝ) * α ^ (j + 1) * x ^ (p - 1) := by
            rw [hxp, hxp2, ← pow_succ]; ring
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    -- Define `A j = wtCoeff lam n j * ((n - 1 - 2*j) + lam) * α^j * x^(n - 2*j)`
    -- and `B j = wtCoeff lam n j * (n - 1 - 2*j) * α^(j+1) * x^(n - 1 - 2*j - 1)`.
    -- By the recursion for `wtCoeff`, `A (j + 1) = B j` for `j < m`.
    set A : ℕ → ℝ := fun j =>
      wtCoeff lam n j * ((n - 1 - 2 * j : ℕ) + lam) * α ^ j * x ^ (n - 2 * j)
    set B : ℕ → ℝ := fun j =>
      wtCoeff lam n j * ((n - 1 - 2 * j : ℕ) : ℝ) * α ^ (j + 1) * x ^ (n - 1 - 2 * j - 1)
    have hstep : ∀ j < m, A (j + 1) = B j := by
      intro j hj
      dsimp only [A, B, wtCoeff]
      have hj1 : 2 * (j + 1) ≤ n - 1 := by omega
      have hc1 : ((n - 1 - 2 * (j + 1) : ℕ) : ℝ) = (n : ℝ) - 3 - 2 * (j : ℝ) := by
        have : 3 + 2 * j ≤ n := by omega
        rw [show n - 1 - 2 * (j + 1) = n - (3 + 2 * j) by omega, Nat.cast_sub this]
        push_cast; ring
      have hc2 : ((n - 1 - 2 * j : ℕ) : ℝ) = (n : ℝ) - 1 - 2 * (j : ℝ) := by
        have : 1 + 2 * j ≤ n := by omega
        rw [show n - 1 - 2 * j = n - (1 + 2 * j) by omega, Nat.cast_sub this]
        push_cast; ring
      have hden : (n : ℝ) - 3 - 2 * (j : ℝ) + lam ≠ 0 := by
        have : (0 : ℝ) ≤ ((n - 1 - 2 * (j + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith only [this, hc1, hlam]
      have hexp : n - 2 * (j + 1) = n - 1 - 2 * j - 1 := by omega
      rw [hexp, hc1, hc2]
      field_simp [hden]
    -- Telescope: `∑ j ∈ range (m + 1), A j - ∑ j ∈ range (m + 1), B j = A 0 - B m`.
    have hteles : ∑ j ∈ range (m + 1), A j - ∑ j ∈ range (m + 1), B j = A 0 - B m := by
      rw [Finset.sum_range_succ' A m, Finset.sum_range_succ B m]
      have hsum_eq : ∑ j ∈ range m, A (j + 1) = ∑ j ∈ range m, B j :=
        Finset.sum_congr rfl fun j hj => hstep j (Finset.mem_range.mp hj)
      rw [hsum_eq]; ring
    rw [hteles]
    -- Evaluate `A 0 = x^n` and `B m = wtPolyC lam n α`.
    have hA0 : A 0 = x ^ n := by
      dsimp only [A, wtCoeff]
      simp only [hn, ↓reduceIte, mul_zero, Nat.sub_zero, pow_zero, mul_one]
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      have hden : (n : ℝ) - 1 + lam ≠ 0 := by
        have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith only [this, h1, hlam]
      rw [h1]; field_simp [hden]
    have hBm : B m = wtPolyC lam n α := by
      dsimp only [B, wtPolyC]
      simp only [hn, ↓reduceIte]
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hm_eq : m = n / 2 - 1 := by omega
        have hp_eq : n - 1 - 2 * m = 1 := by omega
        have hm1 : m + 1 = n / 2 := by omega
        rw [hp_eq, hm_eq, show n / 2 - 1 + 1 = n / 2 by omega]
        simp
      · simp only [hev, ↓reduceIte]
        have hp_eq : n - 1 - 2 * m = 0 := by omega
        rw [hp_eq]; simp
    rw [hA0, hBm]

/-! ### 2. Weighted mean in angle coordinates (`eq:smo-WT.3`) -/

/-- Normalising constant `∫_0^π (sin θ)^{λ - 1} dθ` (equals `π` for `λ = 1`, `π / 2` for `λ = 3`). -/
def wtNorm (lam : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (lam - 1)

lemma wtNorm_one : wtNorm 1 = Real.pi := by
  simp [wtNorm]

lemma wtNorm_three : wtNorm 3 = Real.pi / 2 := by
  unfold wtNorm
  have hrew : (fun θ : ℝ => Real.sin θ ^ ((3 : ℝ) - 1)) = fun θ => Real.sin θ ^ 2 := by
    ext θ; norm_num
  rw [hrew]
  have h := integral_sin_sq (a := (0 : ℝ)) (b := Real.pi)
  simp [h]

lemma wtNorm_pos {lam : ℝ} (hlam : 1 ≤ lam) : 0 < wtNorm lam := by
  unfold wtNorm
  have hcont : ContinuousOn (fun θ : ℝ => Real.sin θ ^ (lam - 1)) (Icc 0 Real.pi) := by
    intro θ hθ
    exact (Real.continuous_sin.continuousAt.rpow_const (Or.inr (by linarith))).continuousWithinAt
  have hnonneg : ∀ θ ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ Real.sin θ ^ (lam - 1) := fun θ hθ =>
    Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2) _
  have hpos_mid : 0 < Real.sin (Real.pi / 2) ^ (lam - 1) := by
    rw [Real.sin_pi_div_two]; norm_num
  exact intervalIntegral.integral_pos Real.pi_pos hcont hnonneg
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hpos_mid⟩

/-- The weighted mean `C_{λ,α} f` (`eq:smo-WT.3`) for `α ≥ 0`, written in angle coordinates:
`(1 / wtNorm λ) ∫_0^π (sin θ)^{λ - 1} f(√α cos θ) dθ`. -/
def wtMean (lam : ℝ) (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  (wtNorm lam)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (lam - 1) * f (Real.sqrt α * Real.cos θ)

lemma wtMean_one (f : ℝ → ℝ) (α : ℝ) :
    wtMean 1 f α = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, f (Real.sqrt α * Real.cos θ) := by
  simp [wtMean, wtNorm_one]

lemma wtMean_three (f : ℝ → ℝ) (α : ℝ) :
    wtMean 3 f α = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * f (Real.sqrt α * Real.cos θ) := by
  unfold wtMean
  rw [wtNorm_three, inv_div]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  norm_num

lemma wtMean_zero {lam : ℝ} (hlam : 1 ≤ lam) (f : ℝ → ℝ) :
    wtMean lam f 0 = f 0 := by
  unfold wtMean
  simp only [Real.sqrt_zero, zero_mul]
  rw [intervalIntegral.integral_mul_const]
  change (wtNorm lam)⁻¹ * (wtNorm lam * f 0) = f 0
  rw [← mul_assoc, inv_mul_cancel₀ (wtNorm_pos hlam).ne', one_mul]

lemma wtMean_const {lam : ℝ} (hlam : 1 ≤ lam) (c α : ℝ) :
    wtMean lam (fun _ => c) α = c := by
  unfold wtMean
  rw [intervalIntegral.integral_mul_const]
  change (wtNorm lam)⁻¹ * (wtNorm lam * c) = c
  rw [← mul_assoc, inv_mul_cancel₀ (wtNorm_pos hlam).ne', one_mul]

lemma wtMean_sub {lam : ℝ} (hlam : 1 ≤ lam) {f g : ℝ → ℝ} {α : ℝ}
    (hf : ContinuousOn f (Icc (-Real.sqrt α) (Real.sqrt α)))
    (hg : ContinuousOn g (Icc (-Real.sqrt α) (Real.sqrt α))) :
    wtMean lam (fun s => f s - g s) α = wtMean lam f α - wtMean lam g α := by
  unfold wtMean
  have hsin : ContinuousOn (fun θ : ℝ => Real.sin θ ^ (lam - 1)) (Icc 0 Real.pi) :=
    fun θ hθ => (Real.continuous_sin.continuousAt.rpow_const (Or.inr (by linarith))).continuousWithinAt
  have hmap : MapsTo (fun θ => Real.sqrt α * Real.cos θ) (Icc 0 Real.pi) (Icc (-Real.sqrt α) (Real.sqrt α)) := by
    intro θ _
    have h1 := Real.neg_one_le_cos θ
    have h2 := Real.cos_le_one θ
    have hs := Real.sqrt_nonneg α
    exact ⟨by nlinarith only [h1, hs], by nlinarith only [h2, hs]⟩
  have hfc : ContinuousOn (fun θ => Real.sin θ ^ (lam - 1) * f (Real.sqrt α * Real.cos θ)) (Icc 0 Real.pi) :=
    hsin.mul (hf.comp (continuous_const.mul Real.continuous_cos).continuousOn hmap)
  have hgc : ContinuousOn (fun θ => Real.sin θ ^ (lam - 1) * g (Real.sqrt α * Real.cos θ)) (Icc 0 Real.pi) :=
    hsin.mul (hg.comp (continuous_const.mul Real.continuous_cos).continuousOn hmap)
  have hrew : (fun θ => Real.sin θ ^ (lam - 1) * (f (Real.sqrt α * Real.cos θ) - g (Real.sqrt α * Real.cos θ))) =
      fun θ => Real.sin θ ^ (lam - 1) * f (Real.sqrt α * Real.cos θ) -
        Real.sin θ ^ (lam - 1) * g (Real.sqrt α * Real.cos θ) := by
    ext θ; ring
  rw [hrew, intervalIntegral.integral_sub (hfc.intervalIntegrable_of_Icc Real.pi_pos.le)
    (hgc.intervalIntegrable_of_Icc Real.pi_pos.le)]
  ring

lemma wtMean_abs_le {lam : ℝ} (hlam : 1 ≤ lam) {f : ℝ → ℝ} {α M : ℝ}
    (hf : ContinuousOn f (Icc (-Real.sqrt α) (Real.sqrt α)))
    (hb : ∀ s ∈ Icc (-Real.sqrt α) (Real.sqrt α), |f s| ≤ M) :
    |wtMean lam f α| ≤ M := by
  unfold wtMean
  have hpos := wtNorm_pos hlam
  rw [abs_mul, abs_inv, abs_of_pos hpos]
  have hsin : ContinuousOn (fun θ : ℝ => Real.sin θ ^ (lam - 1)) (Icc 0 Real.pi) :=
    fun θ hθ => (Real.continuous_sin.continuousAt.rpow_const (Or.inr (by linarith))).continuousWithinAt
  have hmap : MapsTo (fun θ => Real.sqrt α * Real.cos θ) (Icc 0 Real.pi) (Icc (-Real.sqrt α) (Real.sqrt α)) := by
    intro θ _
    have h1 := Real.neg_one_le_cos θ
    have h2 := Real.cos_le_one θ
    have hs := Real.sqrt_nonneg α
    exact ⟨by nlinarith only [h1, hs], by nlinarith only [h2, hs]⟩
  have hint1 : IntervalIntegrable (fun θ => Real.sin θ ^ (lam - 1) * f (Real.sqrt α * Real.cos θ)) volume 0 Real.pi :=
    (hsin.mul (hf.comp (continuous_const.mul Real.continuous_cos).continuousOn hmap)).intervalIntegrable_of_Icc Real.pi_pos.le
  have hint2 : IntervalIntegrable (fun θ => Real.sin θ ^ (lam - 1) * M) volume 0 Real.pi :=
    (hsin.mul continuousOn_const).intervalIntegrable_of_Icc Real.pi_pos.le
  have hle : |∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (lam - 1) * f (Real.sqrt α * Real.cos θ)| ≤
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (lam - 1) * M := by
    calc |∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (lam - 1) * f (Real.sqrt α * Real.cos θ)|
        ≤ ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ ^ (lam - 1) * f (Real.sqrt α * Real.cos θ)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (lam - 1) * M := by
          refine intervalIntegral.integral_mono_on Real.pi_pos.le hint1.abs hint2 fun θ hθ => ?_
          have hsn : 0 ≤ Real.sin θ ^ (lam - 1) :=
            Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) _
          rw [abs_mul, abs_of_nonneg hsn]
          exact mul_le_mul_of_nonneg_left (hb _ (hmap hθ)) hsn
  have heq : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (lam - 1) * M) = wtNorm lam * M :=
    intervalIntegral.integral_mul_const M _
  calc (wtNorm lam)⁻¹ * |∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (lam - 1) * f (Real.sqrt α * Real.cos θ)|
      ≤ (wtNorm lam)⁻¹ * (wtNorm lam * M) :=
        mul_le_mul_of_nonneg_left (hle.trans_eq heq) (inv_nonneg.mpr hpos.le)
    _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- The semicircle mean (`λ = 3`) equals `(2 / π) ∫_{-1}^1 √(1 - t^2) f(√α t) dt` (`eq:smo-MPS.2`). -/
theorem wtMean_three_eq_semicircle (f : ℝ → ℝ) (α : ℝ)
    (hf : ContinuousOn f (Icc (-Real.sqrt α) (Real.sqrt α))) :
    wtMean 3 f α = (2 / Real.pi) * ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) * f (Real.sqrt α * t) := by
  rw [wtMean_three]
  congr 1
  -- Substitute `t = cos θ` on `[0, π]` using `integral_comp_mul_deriv''`.
  have hsub := intervalIntegral.integral_comp_mul_deriv''
    (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (g := fun t => Real.sqrt (1 - t ^ 2) * f (Real.sqrt α * t))
    (a := (0 : ℝ)) (b := Real.pi)
    Real.continuous_cos.continuousOn
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    Real.continuous_sin.neg.continuousOn
    (by
      have hsub1 : (Real.cos '' uIcc 0 Real.pi) ⊆ Icc (-1) 1 := by
        rintro _ ⟨θ, _, rfl⟩; exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      refine ContinuousOn.mono ?_ hsub1
      have hsq : ContinuousOn (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (Icc (-1) 1) := by fun_prop
      have hmap : MapsTo (fun t : ℝ => Real.sqrt α * t) (Icc (-1) 1) (Icc (-Real.sqrt α) (Real.sqrt α)) := by
        intro t ht; have hs := Real.sqrt_nonneg α
        exact ⟨by nlinarith only [ht.1, hs], by nlinarith only [ht.2, hs]⟩
      exact hsq.mul (hf.comp (continuous_const.mul continuous_id).continuousOn hmap))
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have hneg : (∫ θ in (0 : ℝ)..Real.pi,
      (Real.sqrt (1 - Real.cos θ ^ 2) * f (Real.sqrt α * Real.cos θ)) * -Real.sin θ) =
      -(∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * f (Real.sqrt α * Real.cos θ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hsn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq hsn]; ring
  simp only [Function.comp] at hsub
  linarith only [hsub, hneg]

/-- For `α ≥ 0` and `λ ≥ 1`, `wtPolyC lam n α = wtMean lam (fun s => s ^ n) α` (`lem:smo-WT1`). -/
theorem wtPolyC_eq_wtMean {lam : ℝ} (hlam : 1 ≤ lam) (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    wtPolyC lam n α = wtMean lam (fun s => s ^ n) α := by
  rcases eq_or_lt_of_le hα with rfl | hαpos
  · rw [wtMean_zero hlam]
    unfold wtPolyC
    split_ifs with hn hev
    · subst hn; simp
    · have : n / 2 ≠ 0 := by omega
      simp [zero_pow this, zero_pow hn]
    · simp [zero_pow hn]
  · -- For `α > 0`, put `a = √α > 0` and integrate `d/dθ [(sin θ)^λ b(a cos θ)]` on `[0, π]`.
    set a := Real.sqrt α
    have ha : 0 < a := Real.sqrt_pos.mpr hαpos
    have ha2 : a ^ 2 = α := Real.sq_sqrt hαpos.le
    set b := fun s => wtPolyB lam n s α
    set c := wtPolyC lam n α
    -- `H(θ) = a * (sin θ)^λ * b(a cos θ)` has derivative
    -- `(sin θ)^(λ - 1) * ((a cos θ)^n - c)` on `(0, π)`!
    have hH_deriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        HasDerivAt (fun φ => a * (Real.sin φ ^ lam * b (a * Real.cos φ)))
          (Real.sin θ ^ (lam - 1) * ((a * Real.cos θ) ^ n - c)) θ := by
      intro θ hθ
      have hsp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hd1 : HasDerivAt (fun φ => Real.sin φ ^ lam) (lam * Real.sin θ ^ (lam - 1) * Real.cos θ) θ := by
        have h := HasDerivAt.rpow_const (p := lam) (Real.hasDerivAt_sin θ) (Or.inl hsp.ne')
        refine h.congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun φ => b (a * Real.cos φ))
          (deriv b (a * Real.cos θ) * (-a * Real.sin θ)) θ := by
        have hb : HasDerivAt b (deriv b (a * Real.cos θ)) (a * Real.cos θ) :=
          (wtPolyB_contDiff lam n α 1).differentiable one_ne_zero (a * Real.cos θ) |>.hasDerivAt
        have hc : HasDerivAt (fun φ => a * Real.cos φ) (-a * Real.sin θ) θ := by
          have := (Real.hasDerivAt_cos θ).const_mul a
          refine this.congr_deriv ?_; ring
        exact HasDerivAt.comp (h₂ := b) θ hb hc
      have hprod := (hd1.mul hd2).const_mul a
      refine hprod.congr_deriv ?_
      have heq := wtPoly_eq (by linarith : 0 < lam) n (a * Real.cos θ) α
      have hsin_pow : Real.sin θ ^ lam * Real.sin θ = Real.sin θ ^ (lam - 1) * Real.sin θ ^ 2 := by
        have h1 : Real.sin θ ^ lam = Real.sin θ ^ (lam - 1) * Real.sin θ := by
          conv_lhs => rw [show lam = (lam - 1) + 1 by ring]
          exact Real.rpow_add_one hsp.ne' (lam - 1)
        rw [h1]; ring
      have hcos_sq : (a * Real.cos θ) ^ 2 - α = -(a ^ 2 * Real.sin θ ^ 2) := by
        rw [mul_pow, ha2]; nlinarith [Real.sin_sq_add_cos_sq θ]
      have hkey : a * (lam * Real.cos θ * b (a * Real.cos θ) - a * Real.sin θ ^ 2 * deriv b (a * Real.cos θ)) =
          (a * Real.cos θ) ^ n - c := by
        calc a * (lam * Real.cos θ * b (a * Real.cos θ) - a * Real.sin θ ^ 2 * deriv b (a * Real.cos θ))
            = ((a * Real.cos θ) ^ 2 - α) * deriv b (a * Real.cos θ) + lam * (a * Real.cos θ) * b (a * Real.cos θ) := by
              rw [hcos_sq]; ring
          _ = (a * Real.cos θ) ^ n - c := heq
      calc a * (lam * Real.sin θ ^ (lam - 1) * Real.cos θ * b (a * Real.cos θ) +
            Real.sin θ ^ lam * (deriv b (a * Real.cos θ) * (-a * Real.sin θ)))
          = a * (lam * Real.sin θ ^ (lam - 1) * Real.cos θ * b (a * Real.cos θ) -
            a * deriv b (a * Real.cos θ) * (Real.sin θ ^ lam * Real.sin θ)) := by ring
        _ = Real.sin θ ^ (lam - 1) *
            (a * (lam * Real.cos θ * b (a * Real.cos θ) - a * Real.sin θ ^ 2 * deriv b (a * Real.cos θ))) := by
          rw [hsin_pow]; ring
        _ = Real.sin θ ^ (lam - 1) * ((a * Real.cos θ) ^ n - c) := by rw [hkey]
    have hH_cont : ContinuousOn (fun φ => a * (Real.sin φ ^ lam * b (a * Real.cos φ))) (Icc 0 Real.pi) := by
      have h1 : ContinuousOn (fun φ => Real.sin φ ^ lam) (Icc 0 Real.pi) :=
        fun φ _ => (Real.continuous_sin.continuousAt.rpow_const (Or.inr (by linarith))).continuousWithinAt
      have h2 : Continuous (fun φ => b (a * Real.cos φ)) :=
        (wtPolyB_contDiff lam n α 0).continuous.comp (continuous_const.mul Real.continuous_cos)
      exact continuousOn_const.mul (h1.mul h2.continuousOn)
    have hg_cont : ContinuousOn (fun θ => Real.sin θ ^ (lam - 1) * ((a * Real.cos θ) ^ n - c)) (Icc 0 Real.pi) := by
      have h1 : ContinuousOn (fun θ => Real.sin θ ^ (lam - 1)) (Icc 0 Real.pi) :=
        fun θ _ => (Real.continuous_sin.continuousAt.rpow_const (Or.inr (by linarith))).continuousWithinAt
      exact h1.mul (by fun_prop)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hH_cont
      hH_deriv (hg_cont.intervalIntegrable_of_Icc Real.pi_pos.le)
    have h0 : a * (Real.sin 0 ^ lam * b (a * Real.cos 0)) = 0 := by
      rw [Real.sin_zero, Real.zero_rpow (by linarith)]; ring
    have hpi : a * (Real.sin Real.pi ^ lam * b (a * Real.cos Real.pi)) = 0 := by
      rw [Real.sin_pi, Real.zero_rpow (by linarith)]; ring
    rw [h0, hpi, sub_self] at hftc
    have hmean_sub := wtMean_sub hlam (f := fun s => s ^ n) (g := fun _ => c) (α := α)
      (by fun_prop) continuousOn_const
    rw [wtMean_const hlam] at hmean_sub
    have hmean_zero : wtMean lam (fun s => s ^ n - c) α = 0 := by
      unfold wtMean; rw [hftc, mul_zero]
    linarith only [hmean_sub, hmean_zero]

/-! ### 3. `x`-Taylor decomposition with remainder bounds -/

/-- Taylor polynomial of `f` at `0` of degree `< q` on `s = Icc (-R) R`. -/
def taylorPolyAtZero (f : ℝ → ℝ) (R : ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ range q, (iteratedDerivWithin n f (Icc (-R) R) 0 / (Nat.factorial n : ℝ)) * x ^ n

/-- Taylor remainder `R(x) = f(x) - ∑_{n < q} (f^{(n)}(0) / n!) x^n`. -/
def taylorRemAtZero (f : ℝ → ℝ) (R : ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  f x - taylorPolyAtZero f R q x

/-- `iteratedDerivWithin i (taylorRemAtZero f R q) (Icc (-R) R) 0 = 0` for `i < q`,
and `|iteratedDerivWithin i (taylorRemAtZero f R q) (Icc (-R) R) x| ≤ M * |x|^(q - i) / (q - i)!`
for `i ≤ q` when `|iteratedDerivWithin q f (Icc (-R) R) s| ≤ M` on `Icc (-R) R`. -/
lemma taylorRemAtZero_contDiffOn {f : ℝ → ℝ} {R : ℝ} {q : ℕ}
    (hf : ContDiffOn ℝ (q : WithTop ℕ∞) f (Icc (-R) R)) :
    ContDiffOn ℝ (q : WithTop ℕ∞) (taylorRemAtZero f R q) (Icc (-R) R) := by
  unfold taylorRemAtZero taylorPolyAtZero
  refine hf.sub (ContDiff.contDiffOn ?_)
  fun_prop

/-- Integral bound: if `g` is `C^k` on `Icc (-R) R` (`R > 0`), `g^{(j)}(0) = 0` for `j < k`,
and `|g^{(k)}(s)| ≤ M` on `Icc (-R) R`, then `|g(x)| ≤ M * |x|^k / k!` for `x ∈ Icc (-R) R`. -/
lemma abs_le_of_iteratedDerivWithin_zero {R M : ℝ} (hR : 0 < R) :
    ∀ (k : ℕ) (g : ℝ → ℝ), ContDiffOn ℝ (k : WithTop ℕ∞) g (Icc (-R) R) →
      (∀ j < k, iteratedDerivWithin j g (Icc (-R) R) 0 = 0) →
      (∀ s ∈ Icc (-R) R, |iteratedDerivWithin k g (Icc (-R) R) s| ≤ M) →
      ∀ x ∈ Icc (-R) R, |g x| ≤ M * |x| ^ k / (Nat.factorial k : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro g _ _ hbd x hx
    simpa [iteratedDerivWithin_zero] using hbd x hx
  | succ k ih =>
    intro g hgk hzero hbd x hx
    have hud : UniqueDiffOn ℝ (Icc (-R) R) := uniqueDiffOn_Icc (by linarith)
    have hg1 : ContDiffOn ℝ (1 : WithTop ℕ∞) g (Icc (-R) R) :=
      hgk.of_le (by exact_mod_cast Nat.succ_pos k)
    have hgd : ContDiffOn ℝ (k : WithTop ℕ∞) (derivWithin g (Icc (-R) R)) (Icc (-R) R) := by
      have hsucc : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ∞) + 1 := by norm_cast
      rw [hsucc, contDiffOn_succ_iff_derivWithin hud] at hgk
      exact hgk.2.2
    have hiter_eq : ∀ j, iteratedDerivWithin j (derivWithin g (Icc (-R) R)) (Icc (-R) R) =
        iteratedDerivWithin (j + 1) g (Icc (-R) R) := fun j => by
      rw [iteratedDerivWithin_succ']
    have hderiv_bd : ∀ s ∈ Icc (-R) R,
        |derivWithin g (Icc (-R) R) s| ≤ M * |s| ^ k / (Nat.factorial k : ℝ) := by
      refine ih (derivWithin g (Icc (-R) R)) hgd (fun j hj => ?_) (fun s hs => ?_)
      · rw [hiter_eq]; exact hzero (j + 1) (Nat.succ_lt_succ hj)
      · rw [hiter_eq]; exact hbd s hs
    have hcont_d : ContinuousOn (derivWithin g (Icc (-R) R)) (Icc (-R) R) := hgd.continuousOn
    have hdiff_g : ∀ s ∈ Icc (-R) R, HasDerivWithinAt g (derivWithin g (Icc (-R) R) s) (Icc (-R) R) s := by
      intro s hs
      exact (hg1.differentiableOn one_ne_zero s hs).hasDerivWithinAt
    have h0mem : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
    have hg0 : g 0 = 0 := by simpa [iteratedDerivWithin_zero] using hzero 0 (Nat.succ_pos k)
    have hsub : uIcc 0 x ⊆ Icc (-R) R := uIcc_subset_Icc h0mem hx
    rcases le_total 0 x with hx0 | hx0
    · have hftc : g x = ∫ s in (0 : ℝ)..x, derivWithin g (Icc (-R) R) s := by
        have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0
          (hg1.continuousOn.mono (by rwa [← uIcc_of_le hx0]))
          (fun s hs => (hdiff_g s ⟨by linarith [hs.1], by linarith [hs.2, hx.2]⟩).hasDerivAt
            (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2, hx.2])))
          ((hcont_d.mono hsub).intervalIntegrable)
        linarith only [hres, hg0]
      rw [hftc, abs_of_nonneg hx0]
      have hint1 : IntervalIntegrable (derivWithin g (Icc (-R) R)) volume 0 x :=
        (hcont_d.mono hsub).intervalIntegrable
      have hint2 : IntervalIntegrable (fun s => M * s ^ k / (Nat.factorial k : ℝ)) volume 0 x :=
        (by fun_prop : Continuous fun s => M * s ^ k / (Nat.factorial k : ℝ)).intervalIntegrable 0 x
      calc |∫ s in (0 : ℝ)..x, derivWithin g (Icc (-R) R) s|
          ≤ ∫ s in (0 : ℝ)..x, |derivWithin g (Icc (-R) R) s| :=
            intervalIntegral.abs_integral_le_integral_abs hx0
        _ ≤ ∫ s in (0 : ℝ)..x, M * s ^ k / (Nat.factorial k : ℝ) := by
            refine intervalIntegral.integral_mono_on hx0 hint1.abs hint2 fun s hs => ?_
            have h1 := hderiv_bd s (hsub (by rwa [uIcc_of_le hx0]))
            rwa [abs_of_nonneg hs.1] at h1
        _ = M * x ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
            rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
            simp only [zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul,
              Nat.cast_add, Nat.cast_one]
            field_simp
    · have hftc : -g x = ∫ s in x..(0 : ℝ), derivWithin g (Icc (-R) R) s := by
        have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0
          (hg1.continuousOn.mono (by rwa [← uIcc_of_ge hx0]))
          (fun s hs => (hdiff_g s ⟨by linarith [hs.1, hx.1], by linarith [hs.2]⟩).hasDerivAt
            (Icc_mem_nhds (by linarith [hs.1, hx.1]) (by linarith [hs.2])))
          ((hcont_d.mono (by rw [Set.uIcc_comm]; exact hsub)).intervalIntegrable)
        linarith only [hres, hg0]
      rw [show |g x| = |-g x| from (abs_neg _).symm, hftc, abs_of_nonpos hx0]
      have hint1 : IntervalIntegrable (derivWithin g (Icc (-R) R)) volume x 0 :=
        (hcont_d.mono (by rw [Set.uIcc_comm]; exact hsub)).intervalIntegrable
      have hint2 : IntervalIntegrable (fun s => M * (-s) ^ k / (Nat.factorial k : ℝ)) volume x 0 :=
        (by fun_prop : Continuous fun s => M * (-s) ^ k / (Nat.factorial k : ℝ)).intervalIntegrable x 0
      calc |∫ s in x..(0 : ℝ), derivWithin g (Icc (-R) R) s|
          ≤ ∫ s in x..(0 : ℝ), |derivWithin g (Icc (-R) R) s| :=
            intervalIntegral.abs_integral_le_integral_abs hx0
        _ ≤ ∫ s in x..(0 : ℝ), M * (-s) ^ k / (Nat.factorial k : ℝ) := by
            refine intervalIntegral.integral_mono_on hx0 hint1.abs hint2 fun s hs => ?_
            have h1 := hderiv_bd s (hsub (by rwa [uIcc_of_ge hx0]))
            rwa [abs_of_nonpos hs.2] at h1
        _ = M * (-x) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
            rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
            have hneg_pow := intervalIntegral.integral_comp_neg (a := x) (b := (0 : ℝ)) (fun s => s ^ k)
            simp only [neg_zero] at hneg_pow
            rw [hneg_pow, integral_pow]
            simp only [zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul,
              Nat.cast_add, Nat.cast_one]
            field_simp

/-- Derivative of `taylorPolyAtZero` at `0`: `iteratedDerivWithin j (taylorPolyAtZero f R q) (Icc (-R) R) 0 = iteratedDerivWithin j f (Icc (-R) R) 0` for `j < q`, and `0` for `j = q`. -/
lemma iteratedDerivWithin_taylorPolyAtZero_zero {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (q : ℕ) :
    ∀ j ≤ q, iteratedDerivWithin j (taylorPolyAtZero f R q) (Icc (-R) R) 0 =
      if j < q then iteratedDerivWithin j f (Icc (-R) R) 0 else 0 := by
  intro j hj
  have hud : UniqueDiffOn ℝ (Icc (-R) R) := uniqueDiffOn_Icc (by linarith)
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  have hcd : ContDiff ℝ (j : WithTop ℕ∞) (taylorPolyAtZero f R q) := by
    unfold taylorPolyAtZero; fun_prop
  rw [iteratedDerivWithin_eq_iteratedDeriv hud hcd.contDiffAt h0]
  unfold taylorPolyAtZero
  rw [iteratedDeriv_fun_sum (fun n _ => by fun_prop)]
  have hterm : ∀ n ∈ range q,
      iteratedDeriv j (fun x => (iteratedDerivWithin n f (Icc (-R) R) 0 / (Nat.factorial n : ℝ)) * x ^ n) 0 =
        if n = j then iteratedDerivWithin j f (Icc (-R) R) 0 else 0 := by
    intro n _
    rw [iteratedDeriv_const_mul_field]
    rcases lt_trichotomy n j with hlt | rfl | hgt
    · rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp [hlt.ne]
    · rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      simp [hfac]
    · have hpow : iteratedDeriv j (fun x : ℝ => x ^ n) 0 = 0 := by
        rw [iteratedDeriv_pow]
        have hnz : n - j ≠ 0 := by omega
        simp [zero_pow hnz]
      rw [hpow]; simp [hgt.ne']
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_range]

private lemma iteratedDerivWithin_add_eq (f : ℝ → ℝ) (s : Set ℝ) (j i : ℕ) :
    iteratedDerivWithin j (iteratedDerivWithin i f s) s = iteratedDerivWithin (j + i) f s := by
  induction j with
  | zero => simp [iteratedDerivWithin_zero]
  | succ k ih =>
    rw [iteratedDerivWithin_succ, ih, show k + 1 + i = (k + i) + 1 by omega, iteratedDerivWithin_succ]

private lemma contDiffOn_iteratedDerivWithin_nat {f : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    ∀ (i m : ℕ), ContDiffOn ℝ ((m + i : ℕ) : WithTop ℕ∞) f s →
      ContDiffOn ℝ (m : WithTop ℕ∞) (iteratedDerivWithin i f s) s := by
  intro i
  induction i with
  | zero => intro m hf; simpa [iteratedDerivWithin_zero] using hf
  | succ k ih =>
    intro m hf
    have h1 : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (iteratedDerivWithin k f s) s :=
      ih (m + 1) (by convert hf using 2; omega)
    have hsucc : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ∞) + 1 := by norm_cast
    rw [hsucc, contDiffOn_succ_iff_derivWithin hs] at h1
    simpa [iteratedDerivWithin_succ] using h1.2.2

/-- **Taylor remainder derivative bounds**: if `f` is `C^q` on `Icc (-R) R` (`R > 0`) with
`|f^{(q)}| ≤ M` on `Icc (-R) R`, then for all `i ≤ q` and `x ∈ Icc (-R) R`,
`|iteratedDerivWithin i (taylorRemAtZero f R q) (Icc (-R) R) x| ≤ M * |x|^(q - i) / (q - i)!`. -/
theorem taylorRemAtZero_deriv_bound {f : ℝ → ℝ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) {q : ℕ}
    (hf : ContDiffOn ℝ (q : WithTop ℕ∞) f (Icc (-R) R))
    (hbd : ∀ s ∈ Icc (-R) R, |iteratedDerivWithin q f (Icc (-R) R) s| ≤ M)
    {i : ℕ} (hi : i ≤ q) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    |iteratedDerivWithin i (taylorRemAtZero f R q) (Icc (-R) R) x| ≤
      M * |x| ^ (q - i) / (Nat.factorial (q - i) : ℝ) := by
  have hud : UniqueDiffOn ℝ (Icc (-R) R) := uniqueDiffOn_Icc (by linarith)
  have hrem_cd : ContDiffOn ℝ (q : WithTop ℕ∞) (taylorRemAtZero f R q) (Icc (-R) R) :=
    taylorRemAtZero_contDiffOn hf
  have hgi_cd : ContDiffOn ℝ ((q - i : ℕ) : WithTop ℕ∞)
      (iteratedDerivWithin i (taylorRemAtZero f R q) (Icc (-R) R)) (Icc (-R) R) :=
    contDiffOn_iteratedDerivWithin_nat hud i (q - i) (by convert hrem_cd using 2; omega)
  have hiter_add : ∀ j, iteratedDerivWithin j (iteratedDerivWithin i (taylorRemAtZero f R q) (Icc (-R) R)) (Icc (-R) R) =
      iteratedDerivWithin (j + i) (taylorRemAtZero f R q) (Icc (-R) R) := fun j =>
    iteratedDerivWithin_add_eq (taylorRemAtZero f R q) (Icc (-R) R) j i
  have hsub_iter : ∀ m ≤ q, ∀ s ∈ Icc (-R) R,
      iteratedDerivWithin m (taylorRemAtZero f R q) (Icc (-R) R) s =
        iteratedDerivWithin m f (Icc (-R) R) s -
        iteratedDerivWithin m (taylorPolyAtZero f R q) (Icc (-R) R) s := by
    intro m hm s hs
    have hfm : ContDiffOn ℝ (m : WithTop ℕ∞) f (Icc (-R) R) := hf.of_le (by exact_mod_cast hm)
    have hpm : ContDiffOn ℝ (m : WithTop ℕ∞) (taylorPolyAtZero f R q) (Icc (-R) R) :=
      (by unfold taylorPolyAtZero; fun_prop : ContDiff ℝ (m : WithTop ℕ∞) _).contDiffOn
    exact iteratedDerivWithin_sub hs hud (hfm.contDiffWithinAt hs) (hpm.contDiffWithinAt hs)
  refine abs_le_of_iteratedDerivWithin_zero hR (q - i) _ hgi_cd ?_ ?_ x hx
  · intro j hj
    rw [hiter_add, hsub_iter (j + i) (by omega) 0 ⟨by linarith, hR.le⟩,
      iteratedDerivWithin_taylorPolyAtZero_zero hR q (j + i) (by omega)]
    simp [show j + i < q by omega]
  · intro s hs
    rw [hiter_add, show q - i + i = q by omega, hsub_iter q le_rfl s hs]
    have hpoly_q : iteratedDerivWithin q (taylorPolyAtZero f R q) (Icc (-R) R) s = 0 := by
      have hcd : ContDiff ℝ (q : WithTop ℕ∞) (taylorPolyAtZero f R q) := by
        unfold taylorPolyAtZero; fun_prop
      rw [iteratedDerivWithin_eq_iteratedDeriv hud hcd.contDiffAt hs]
      unfold taylorPolyAtZero
      rw [iteratedDeriv_fun_sum (fun n _ => by fun_prop)]
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn)]
      simp
    rw [hpoly_q, sub_zero]
    exact hbd s hs

end FormalResearch.JacobiEigenvectors.Charts
