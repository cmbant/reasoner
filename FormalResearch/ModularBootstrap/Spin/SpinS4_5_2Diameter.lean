module

public import FormalResearch.ModularBootstrap.Spin.SpinS4_5_2General
public import FormalResearch.ModularBootstrap.Spin.SpinS4_6_1_Disc

/-!
# Section 5.2, the full Langer diameter (`s4:5.2`, `spinning_s4.tex`, Proposition 5.2)

The proposition allows "the inverse image of the full real Langer diameter in Theorem 5.1".  In
the Lean formalisation of `s4:5.1` the real Langer chart is real and analytic on
`|u| ≤ AC² = 2 b_V² n^{2/3}` (`virasoroAC`, `r_d = 2 b_V²`), while the Airy envelope of `s4:5.1` is
stated on `|u| ≤ (cA n^{1/3})² = b_V² n^{2/3}`.  Both are windows `|u| ≤ L n^{2/3}` with
`0 < L ≤ AC(1)² = 2 b_V²`, and the interval of `b` is then the `n`-independent
`[√(3 Δ₁(L)), √(3 Δ₁(-L))]` (`Δ₁ = virasoroDeltaChart 1`).

* `SpinS4_5_2Diameter`, `spinS4_5_2_diameter`: the exact Jacobian identity and the bound
  `C_κ n^{-2/3} log n` on `u ∈ [-L n^{2/3}, L n^{2/3}]`, for every `L` up to and including the closed
  endpoint `L = AC(1)²`.
* `spinS4_5_2_closedChart`: the case `L = AC(1)²`, i.e. `u ∈ [-AC², AC²]`.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.Spin

open Real Complex MeasureTheory Filter Topology Set Metric
open scoped Real ENNReal Interval
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.ConcreteBootstrap

/-- **`s4:5.2` (Proposition 5.2), full Langer diameter.**  For `0 < L ≤ AC(1)²` the interval
`u ∈ [-L n^{2/3}, L n^{2/3}]` is the inverse image of the fixed `b`-interval
`[√(3Δ₁(L)), √(3Δ₁(-L))]`; the exact Jacobian identity holds and the integral is at most
`C_κ n^{-2/3} log n`. -/
def SpinS4_5_2Diameter : Prop :=
  ∀ {C₀ κ L : ℝ}, 0 < C₀ → 0 < κ → 0 < L → L ≤ virasoroAC 1 ^ 2 →
    ∃ (C_κ c₀ : ℝ), 0 < C_κ ∧ 40 ≤ c₀ ∧
      ∀ {c x₁ : ℝ}, c₀ ≤ c →
        let n := c - 1
        let a := n / 12
        let ε := n ^ (-(2 / 3 : ℝ))
        |x₁ - xiStar| ≤ C₀ * ε →
        ∀ {Φ : ℝ × ℝ → ℝ}, SpinSlackHyp c x₁ Φ →
          κ ≤ spinCalNorm c Φ →
          let I_b := Icc (Real.sqrt (3 * virasoroDeltaChart 1 L))
            (Real.sqrt (3 * virasoroDeltaChart 1 (-L)))
          (∫ u in Icc (-(L * n ^ (2 / 3 : ℝ))) (L * n ^ (2 / 3 : ℝ)),
              (spinPtilde c Φ (u : ℂ)).re) =
            (spinCalNorm c Φ)⁻¹ *
              ∫ b in I_b, a * Real.exp (n * spinL b) * (spinGcal a Φ (b : ℂ)).re ∧
          (∫ u in Icc (-(L * n ^ (2 / 3 : ℝ))) (L * n ^ (2 / 3 : ℝ)),
              (spinPtilde c Φ (u : ℂ)).re) ≤ C_κ * n ^ (-(2 / 3 : ℝ)) * Real.log n

lemma virasoroAC1_sq_pos : 0 < virasoroAC 1 ^ 2 := by
  rw [virasoroAC_sq 1 zero_le_one, Real.one_rpow, mul_one]
  have := virasoroBV_pos; positivity

lemma virasoroDeltaChart_lt_xiBar {L : ℝ} (hL : 0 < L) (hLa : L ≤ virasoroAC 1 ^ 2) :
    virasoroDeltaChart 1 L < xiBar := by
  have h0 : virasoroDeltaChart 1 0 = xiBar := by rw [virasoroDeltaChart_zero, mul_one]
  have hac := virasoroAC1_sq_pos
  rw [← h0]
  exact virasoroDeltaChart_strictAnti one_pos ⟨by linarith, hac.le⟩ ⟨by linarith, hLa⟩ hL

lemma xiBar_lt_virasoroDeltaChart_neg {L : ℝ} (hL : 0 < L) (hLa : L ≤ virasoroAC 1 ^ 2) :
    xiBar < virasoroDeltaChart 1 (-L) := by
  have h0 : virasoroDeltaChart 1 0 = xiBar := by rw [virasoroDeltaChart_zero, mul_one]
  have hac := virasoroAC1_sq_pos
  rw [← h0]
  exact virasoroDeltaChart_strictAnti one_pos ⟨by linarith, by linarith⟩ ⟨by linarith, hac.le⟩
    (by linarith)

lemma virasoroUChart_scaled_diameter {n L : ℝ} (hn : 0 < n) (hL : 0 ≤ L)
    (hLa : L ≤ virasoroAC 1 ^ 2) :
    virasoroUChart n (virasoroDeltaChart 1 L) = L * n ^ (2 / 3 : ℝ) := by
  have hAC : virasoroAC n ^ 2 = virasoroAC 1 ^ 2 * n ^ (2 / 3 : ℝ) := by
    rw [virasoroAC_sq n hn.le, virasoroAC_sq 1 zero_le_one, Real.one_rpow, mul_one]
  have hle : |L * n ^ (2 / 3 : ℝ)| ≤ virasoroAC n ^ 2 := by
    rw [abs_of_nonneg (by positivity), hAC]
    exact mul_le_mul_of_nonneg_right hLa (Real.rpow_nonneg hn.le _)
  rw [← virasoroDeltaChart_div_scale_eq' hn L]
  exact virasoroUChart_deltaChart hn hle

lemma virasoroUChart_scaled_diameter_neg {n L : ℝ} (hn : 0 < n) (hL : 0 ≤ L)
    (hLa : L ≤ virasoroAC 1 ^ 2) :
    virasoroUChart n (virasoroDeltaChart 1 (-L)) = -(L * n ^ (2 / 3 : ℝ)) := by
  have hAC : virasoroAC n ^ 2 = virasoroAC 1 ^ 2 * n ^ (2 / 3 : ℝ) := by
    rw [virasoroAC_sq n hn.le, virasoroAC_sq 1 zero_le_one, Real.one_rpow, mul_one]
  have hle : |-L * n ^ (2 / 3 : ℝ)| ≤ virasoroAC n ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hL, abs_of_nonneg (Real.rpow_nonneg hn.le _), hAC]
    exact mul_le_mul_of_nonneg_right hLa (Real.rpow_nonneg hn.le _)
  have := virasoroUChart_deltaChart hn hle
  rw [virasoroDeltaChart_div_scale_eq' hn (-L)] at this
  rw [this]; ring

/-- **`s4:5.2` (`spinning_s4.tex`, Proposition 5.2), full Langer diameter** (every window
`|u| ≤ L n^{2/3}` up to and including the closed chart endpoint `L = AC(1)²`). -/
theorem spinS4_5_2_diameter : SpinS4_5_2Diameter := by
  intro C₀ κ L hC₀ hκ hL hLa
  have hDp_pos : 0 < virasoroDeltaChart 1 L :=
    virasoroDeltaChart_pos one_pos (by rw [abs_of_pos hL]; exact hLa)
  have hDm_pos : 0 < virasoroDeltaChart 1 (-L) :=
    virasoroDeltaChart_pos one_pos (by rw [abs_neg, abs_of_pos hL]; exact hLa)
  have hDp_lt := virasoroDeltaChart_lt_xiBar hL hLa
  have hDm_gt := xiBar_lt_virasoroDeltaChart_neg hL hLa
  have hxb : xiBar = xiStar ^ 2 / 3 := rfl
  set bm := Real.sqrt (3 * virasoroDeltaChart 1 L) with hbm
  set bp := Real.sqrt (3 * virasoroDeltaChart 1 (-L)) with hbp
  have hbm_sq : bm ^ 2 = 3 * virasoroDeltaChart 1 L := Real.sq_sqrt (by linarith)
  have hbp_sq : bp ^ 2 = 3 * virasoroDeltaChart 1 (-L) := Real.sq_sqrt (by linarith)
  have hbm_pos : 0 < bm := Real.sqrt_pos.mpr (by linarith)
  have hbp_pos : 0 < bp := Real.sqrt_pos.mpr (by linarith)
  have hxs := xiStar_pos
  have hbm_lt : bm < xiStar := by nlinarith only [hbm_sq, hDp_lt, hxb, hbm_pos, hxs]
  have hbp_gt : xiStar < bp := by nlinarith only [hbp_sq, hDm_gt, hxb, hbp_pos, hxs]
  set rm := xiStar - bm with hrm
  set rp := bp - xiStar with hrp
  have hrm_pos : 0 < rm := by linarith
  have hrp_pos : 0 < rp := by linarith
  have hrl_pos : 0 < min rm rp := lt_min hrm_pos hrp_pos
  have hrl_lt : min rm rp < xiStar := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨C_κ, c₀, hC, hc₀, h⟩ := spinS4_5_2_general hC₀ hκ hrl_pos hrl_lt
  refine ⟨C_κ, c₀, hC, hc₀, ?_⟩
  intro c x₁ hc n a ε hx₁ Φ hS hB I_b
  have hn : 0 < n := by dsimp [n]; linarith
  have hsm : xiStar - rm = bm := by rw [hrm]; ring
  have hsp : xiStar + rp = bp := by rw [hrp]; ring
  have hlo : virasoroDeltaChart 1 (virasoroAC 1 ^ 2) ≤ (xiStar - rm) ^ 2 / 3 := by
    rw [hsm, hbm_sq]
    have := (virasoroDeltaChart_strictAnti (c' := 1) one_pos).antitoneOn
      (⟨by linarith [virasoroAC1_sq_pos], hLa⟩ : L ∈ Icc (-(virasoroAC 1 ^ 2)) (virasoroAC 1 ^ 2))
      (⟨by linarith [virasoroAC1_sq_pos], le_rfl⟩ :
        virasoroAC 1 ^ 2 ∈ Icc (-(virasoroAC 1 ^ 2)) (virasoroAC 1 ^ 2)) hLa
    linarith
  have hhi : (xiStar + rp) ^ 2 / 3 ≤ virasoroDeltaChart 1 (-(virasoroAC 1 ^ 2)) := by
    rw [hsp, hbp_sq]
    have := (virasoroDeltaChart_strictAnti (c' := 1) one_pos).antitoneOn
      (⟨le_rfl, by linarith [virasoroAC1_sq_pos]⟩ :
        -(virasoroAC 1 ^ 2) ∈ Icc (-(virasoroAC 1 ^ 2)) (virasoroAC 1 ^ 2))
      (⟨by linarith, by linarith [virasoroAC1_sq_pos]⟩ :
        -L ∈ Icc (-(virasoroAC 1 ^ 2)) (virasoroAC 1 ^ 2)) (by linarith)
    linarith
  have key := h hc hx₁ (min_le_left _ _) (by linarith) (min_le_right _ _) hlo hhi hS hB
  simp only [hsm, hsp] at key
  have hu_hi : virasoroUChart n (bm ^ 2 / 3) = L * n ^ (2 / 3 : ℝ) := by
    rw [hbm_sq, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    exact virasoroUChart_scaled_diameter hn hL.le hLa
  have hu_lo : virasoroUChart n (bp ^ 2 / 3) = -(L * n ^ (2 / 3 : ℝ)) := by
    rw [hbp_sq, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    exact virasoroUChart_scaled_diameter_neg hn hL.le hLa
  rw [hu_hi, hu_lo] at key
  exact key

/-- **`s4:5.2` (Proposition 5.2), the closed Langer chart `u ∈ [-AC², AC²]`**: the endpoint case
`L = AC(1)²` of `SpinS4_5_2Diameter`, with `AC = virasoroAC n`, `AC² = 2 b_V² n^{2/3}`. -/
def SpinS4_5_2ClosedChart : Prop :=
  ∀ {C₀ κ : ℝ}, 0 < C₀ → 0 < κ →
    ∃ (C_κ c₀ : ℝ), 0 < C_κ ∧ 40 ≤ c₀ ∧
      ∀ {c x₁ : ℝ}, c₀ ≤ c →
        let n := c - 1
        let a := n / 12
        let ε := n ^ (-(2 / 3 : ℝ))
        |x₁ - xiStar| ≤ C₀ * ε →
        ∀ {Φ : ℝ × ℝ → ℝ}, SpinSlackHyp c x₁ Φ →
          κ ≤ spinCalNorm c Φ →
          let I_b := Icc (Real.sqrt (3 * virasoroDeltaChart 1 (virasoroAC 1 ^ 2)))
            (Real.sqrt (3 * virasoroDeltaChart 1 (-(virasoroAC 1 ^ 2))))
          (∫ u in Icc (-(virasoroAC n ^ 2)) (virasoroAC n ^ 2), (spinPtilde c Φ (u : ℂ)).re) =
            (spinCalNorm c Φ)⁻¹ *
              ∫ b in I_b, a * Real.exp (n * spinL b) * (spinGcal a Φ (b : ℂ)).re ∧
          (∫ u in Icc (-(virasoroAC n ^ 2)) (virasoroAC n ^ 2), (spinPtilde c Φ (u : ℂ)).re) ≤
            C_κ * n ^ (-(2 / 3 : ℝ)) * Real.log n

/-- **`s4:5.2` (`spinning_s4.tex`, Proposition 5.2), closed chart `u ∈ [-AC², AC²]`.** -/
theorem spinS4_5_2_closedChart : SpinS4_5_2ClosedChart := by
  intro C₀ κ hC₀ hκ
  obtain ⟨C_κ, c₀, hC, hc₀, h⟩ :=
    spinS4_5_2_diameter hC₀ hκ virasoroAC1_sq_pos le_rfl
  refine ⟨C_κ, c₀, hC, hc₀, ?_⟩
  intro c x₁ hc n a ε hx₁ Φ hS hB I_b
  have hn : 0 < c - 1 := by linarith
  have hAC : virasoroAC (c - 1) ^ 2 = virasoroAC 1 ^ 2 * (c - 1) ^ (2 / 3 : ℝ) := by
    rw [virasoroAC_sq _ hn.le, virasoroAC_sq 1 zero_le_one, Real.one_rpow, mul_one]
  have key := h hc hx₁ hS hB
  simp only [← hAC] at key
  exact key

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinS4_5_2_diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinS4_5_2_diameter

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinS4_5_2_closedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinS4_5_2_closedChart

end FormalResearch.ModularBootstrap.Spin
