module

public import FormalResearch.SignUncertainty.FctWg1Edge
public import FormalResearch.SignUncertainty.FctWg1CEAdmiss

/-!
# Origin values of the CE `g₁` multiplier (component (E), origin matching)

`fct:ce-band`, "Origin matching": the slope `s = (W̃_{g₁} 0).re - (W̃_{g₁} 1).re` of `d ↦ h_c(0) - ĥ_c(0)` is
`k(1 + O(c^{-5/6}))`.  Proved here: `ctWg1K .ce (-1) c 0` is the real number `k (1 + 1/c)^{-1/2}`
(`ctWg1K_ce_zero_re`), `W̃_{g₁}(1) = O(c^{-1})` (from `ctTg1_right_bdd_abs` at `τ = 0`; stronger than the paper's
`O(c^{-5/6})`), and so `k/2 ≤ s` and `(W̃_{g₁} 0).re ≤ k` for large `c` (`ceWg1_origin_slope`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

/-- The value of the CE `g₁` multiplier at `0`: `k (1 + 1/c)^{-1/2}` (real, `c > 0`). -/
lemma ctWg1K_ce_zero_re {c : ℝ} (hc : 0 < c) (ε : ℝ) :
    ctWg1K .ce ε c 0 = ((ceK * (1 / c + 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [ctWg1K_ce_eq]
  simp only [mul_zero, ctTg1_zero, ceR, ceGerm_zero, outerHbar_zero, neg_zero, Complex.exp_zero, one_mul, sub_zero]
  have hx : 0 ≤ 1 / c + 1 := by positivity
  have : ((((1 / c : ℝ) : ℂ) + 1)) = ((1 / c + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [this, show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hx]
  push_cast; ring

/-- `|W̃_{g₁}(1)| ≤ M c^{-1}` for large `c` (`ctTg1_right_bdd_abs`, `|g̃₁(c_s c^{1/3})| ≤ M c^{-3/2}`, and
`|R(1)| = |ĝerm(1) e^{-h(1)}| c^{1/2}`). -/
lemma ctWg1K_ce_one_bound : ∃ c₁ M : ℝ, 0 ≤ M ∧ ∀ {c : ℝ}, c₁ ≤ c → ∀ ε : ℝ, ‖ctWg1K .ce ε c 1‖ ≤ M * c⁻¹ := by
  obtain ⟨c₁, M, hc₁, hM, hF⟩ := ctTg1_right_bdd_abs
  set G : ℝ := ‖ceGerm 1 * Complex.exp (-outerHbar 1)‖ with hG
  refine ⟨c₁, M * G, mul_nonneg hM (norm_nonneg _), fun {c} hc ε => ?_⟩
  have hc0 : 0 < c := by linarith
  have h0 := (hF hc).2 0 (by norm_num) 0
  simp only [iteratedDeriv_zero, Complex.ofReal_zero, zero_mul, sub_zero, Complex.one_cpow, one_mul,
    mul_one] at h0
  rw [ctWg1K_ce_eq, mul_one, norm_mul]
  have hR : ‖ceR c 1‖ = G * c ^ (1 / 2 : ℝ) := by
    unfold ceR
    have : ((((1 / c : ℝ) : ℂ) + 1 - 1)) = ((1 / c : ℝ) : ℂ) := by ring
    rw [this, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp [hG, Real.inv_rpow hc0.le, Real.rpow_neg hc0.le]
  rw [hR]
  have hc2 : c ^ (-(3 / 2 : ℝ)) * c ^ (1 / 2 : ℝ) = c⁻¹ := by
    rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
  calc ‖ctTg1 (seedScale c : ℂ)‖ * (G * c ^ (1 / 2 : ℝ)) ≤ (M * c ^ (-(3 / 2 : ℝ))) * (G * c ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = M * G * c⁻¹ := by rw [← hc2]; ring

/-- **The `g₁`-slope at the origin** (`fct:ce-band`, origin matching; proved): for large `c`,
`k/2 ≤ (W̃_{g₁} 0).re - (W̃_{g₁} 1).re` and `(W̃_{g₁} 0).re ≤ k`. -/
theorem ceWg1_origin_slope : ∃ c₀ : ℝ, ∀ {c : ℝ}, c₀ ≤ c → ∀ ε : ℝ,
    ceK / 2 ≤ (ctWg1K .ce ε c 0).re - (ctWg1K .ce ε c 1).re ∧ (ctWg1K .ce ε c 0).re ≤ ceK ∧
      0 < (ctWg1K .ce ε c 0).re := by
  obtain ⟨c₁, M, hM, hb⟩ := ctWg1K_ce_one_bound
  have hk := ceK_pos
  refine ⟨max (max c₁ 2) (4 * M / ceK + 1), fun {c} hc ε => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  rw [ctWg1K_ce_zero_re hc0, Complex.ofReal_re]
  have hlo : (3 / 4 : ℝ) ≤ (1 / c + 1) ^ (-(1 / 2 : ℝ)) := by
    have h1 : (1 / c + 1) ≤ 16 / 9 := by
      have : 1 / c ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hc2
      linarith
    calc (3 / 4 : ℝ) = ((16 / 9 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num,
            ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
  have hhi : (1 / c + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    have h0 : 0 ≤ 1 / c := by positivity
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hre1 : (ctWg1K .ce ε c 1).re ≤ ceK / 4 := by
    have h1 := (Complex.re_le_norm _).trans (hb hc1 ε)
    have h2 : M * c⁻¹ ≤ ceK / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hc0]
      have : 4 * M / ceK < c := by linarith
      rw [div_lt_iff₀ hk] at this; linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · positivity
