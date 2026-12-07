module

public import FormalResearch.Special.AiryCft2Ball
public import FormalResearch.Special.AiryRatioBounds

/-!
# FIVE-U package E8, part 15: Theorem D (Airy defect formula) with an angular-integral bound

`airy_defect_ball_int`: Paper I's `airy_defect_ball` (`Special/AiryCft2Ball.lean`) bounds the defect by `π R B` for a *supremum* bound `B`
of `‖f R_±‖` on the circle.  `E8 (iv)` needs the angular-integral form (the integrand `‖f R_±‖` is `O(1)` only in an `O(1/N)` neighbourhood
of the negative axis, `cts:Wtip-local`): `‖∑_{n ≤ N} f(a_n)/Ai'(a_n)² - ∫_{-R}^R f‖ ≤ (R/2)(B + B')` with `B, B'` bounds of
`∫_0^π ‖f R_+‖ dθ` and `∫_π^{2π} ‖f R_-‖ dθ` (`R_± = (Bi ∓ i Ai)/Ai` on the circle `|u| = R`).  The proof is that of `cft2_defect_ball`
with `norm_integral_le_integral_norm` in place of the constant bound.  Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special

/-- **Residue-defect bound, angular-integral form** (the proof of `cft2_defect_ball`). -/
theorem cft2_defect_ball_int {N M f : ℂ → ℂ} {c : ℕ → ℂ} {s : Finset ℕ} {R R' : ℝ}
    (hD : CftCircleData N c s R) (hM : Differentiable ℂ M) (hRR : R < R')
    (hf : DifferentiableOn ℂ f (ball 0 R')) {B B' : ℝ}
    (hp : ∫ θ in (0 : ℝ)..π, ‖f (circleMap 0 R θ) * (M (circleMap 0 R θ) / N (circleMap 0 R θ) - I)‖ ≤ B)
    (hm : ∫ θ in π..(2 * π), ‖f (circleMap 0 R θ) * (M (circleMap 0 R θ) / N (circleMap 0 R θ) + I)‖ ≤ B') :
    ‖(-(π : ℂ)) * (∑ i ∈ s, f (c i) * M (c i) / deriv N (c i)) - ∫ x in (-R)..R, f (x : ℂ)‖ ≤
      R / 2 * (B + B') := by
  have hR := hD.radius_pos
  have hN := hD.entire
  obtain ⟨F, hF0, hF⟩ := hf.isExactOn_ball.with_val_at 0 0
  have hF' : ∀ z ∈ ball (0 : ℂ) R', HasDerivAt F (f z) z := fun z hz => hF z hz
  set w : ℝ → ℂ := circleMap 0 R with hw
  have hwn : ∀ θ, ‖w θ‖ = R := fun θ => by
    rw [hw, norm_circleMap_zero, abs_of_pos hR]
  have hNw : ∀ θ, N (w θ) ≠ 0 := fun θ => hD.ne_zero_sphere (hwn θ)
  have hwc : Continuous w := continuous_circleMap 0 R
  have hfc : Continuous (fun θ : ℝ => f (w θ)) :=
    hf.continuousOn.comp_continuous hwc (fun θ => cft2_mem_ball hR hRR θ)
  set J : ℝ → ℂ := fun θ => (w θ * I) * f (w θ) with hJ
  have hJc : Continuous J := by rw [hJ]; exact (hwc.mul continuous_const).mul hfc
  set Rp : ℝ → ℂ := fun θ => M (w θ) / N (w θ) - I with hRp
  set Rm : ℝ → ℂ := fun θ => M (w θ) / N (w θ) + I with hRm
  have hMc : Continuous (fun θ => M (w θ)) := hM.continuous.comp hwc
  have hNc : Continuous (fun θ => N (w θ)) := hN.continuous.comp hwc
  have hQc : Continuous (fun θ => M (w θ) / N (w θ)) := hMc.div hNc hNw
  have hRpc : Continuous Rp := by rw [hRp]; exact hQc.sub continuous_const
  have hRmc : Continuous Rm := by rw [hRm]; exact hQc.add continuous_const
  have hcirc : ∮ z in C(0, R), f z * M z / N z =
      ∫ θ in (0 : ℝ)..(2 * π), J θ * (M (w θ) / N (w θ)) := by
    rw [circleIntegral]
    refine integral_congr fun θ _ => ?_
    simp only [deriv_circleMap, smul_eq_mul, hJ, hw]
    ring
  have hΦc : Continuous (fun θ => J θ * (M (w θ) / N (w θ))) := hJc.mul hQc
  have hup : ∫ θ in (0 : ℝ)..π, J θ * (M (w θ) / N (w θ)) =
      (∫ θ in (0 : ℝ)..π, J θ * Rp θ) + I * (∫ θ in (0 : ℝ)..π, J θ) := by
    have h1 : IntervalIntegrable (fun θ => J θ * Rp θ) volume 0 π := (hJc.mul hRpc).intervalIntegrable 0 π
    have h2 : IntervalIntegrable (fun θ => I * J θ) volume 0 π := (hJc.const_mul I).intervalIntegrable 0 π
    rw [← intervalIntegral.integral_const_mul, ← integral_add h1 h2]
    refine integral_congr fun θ _ => ?_
    simp only [hRp]
    ring
  have hlow : ∫ θ in π..(2 * π), J θ * (M (w θ) / N (w θ)) =
      (∫ θ in π..(2 * π), J θ * Rm θ) - I * (∫ θ in π..(2 * π), J θ) := by
    have h1 : IntervalIntegrable (fun θ => J θ * Rm θ) volume π (2 * π) :=
      (hJc.mul hRmc).intervalIntegrable π (2 * π)
    have h2 : IntervalIntegrable (fun θ => I * J θ) volume π (2 * π) :=
      (hJc.const_mul I).intervalIntegrable π (2 * π)
    rw [← intervalIntegral.integral_const_mul, ← integral_sub h1 h2]
    refine integral_congr fun θ _ => ?_
    simp only [hRm]
    ring
  have hJup : ∫ θ in (0 : ℝ)..π, J θ = F (-(R : ℂ)) - F R := by
    have := cft2_arc_ball hR hRR hF' hf 0 π
    rw [cftDef_circleMap_pi, cftDef_circleMap_zero] at this
    simpa using this
  have hJlow : ∫ θ in π..(2 * π), J θ = F R - F (-(R : ℂ)) := by
    have := cft2_arc_ball hR hRR hF' hf π (2 * π)
    rw [cftDef_circleMap_pi, cftDef_circleMap_two_pi] at this
    simpa using this
  have hdiam := cft2_diam_ball hR hRR hF' hf
  have hdiam' : ∫ x in (-R)..R, f (x : ℂ) = F R - F (-(R : ℂ)) := by simpa using hdiam
  have hres : ∮ z in C(0, R), f z * M z / N z =
      2 * π * I * ∑ i ∈ s, f (c i) * M (c i) / deriv N (c i) :=
    cft2_residue_ball hD hRR (H := fun z => f z * M z) (hf.mul hM.differentiableOn)
  rw [hcirc, ← integral_add_adjacent_intervals (hΦc.intervalIntegrable 0 π)
    (hΦc.intervalIntegrable π (2 * π)), hup, hlow, hJup, hJlow] at hres
  have hA1 : ‖∫ θ in (0 : ℝ)..π, J θ * Rp θ‖ ≤ R * B := by
    calc ‖∫ θ in (0 : ℝ)..π, J θ * Rp θ‖ ≤ ∫ θ in (0 : ℝ)..π, ‖J θ * Rp θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le
      _ = ∫ θ in (0 : ℝ)..π, R * ‖f (w θ) * (M (w θ) / N (w θ) - I)‖ := by
          refine intervalIntegral.integral_congr fun θ _ => ?_
          simp only [hJ, hRp]
          rw [norm_mul, norm_mul, norm_mul, hwn θ, Complex.norm_I, mul_one, mul_assoc, ← norm_mul]
      _ = R * ∫ θ in (0 : ℝ)..π, ‖f (w θ) * (M (w θ) / N (w θ) - I)‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ R * B := mul_le_mul_of_nonneg_left hp hR.le
  have hA2 : ‖∫ θ in π..(2 * π), J θ * Rm θ‖ ≤ R * B' := by
    calc ‖∫ θ in π..(2 * π), J θ * Rm θ‖ ≤ ∫ θ in π..(2 * π), ‖J θ * Rm θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
      _ = ∫ θ in π..(2 * π), R * ‖f (w θ) * (M (w θ) / N (w θ) + I)‖ := by
          refine intervalIntegral.integral_congr fun θ _ => ?_
          simp only [hJ, hRm]
          rw [norm_mul, norm_mul, norm_mul, hwn θ, Complex.norm_I, mul_one, mul_assoc, ← norm_mul]
      _ = R * ∫ θ in π..(2 * π), ‖f (w θ) * (M (w θ) / N (w θ) + I)‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ R * B' := mul_le_mul_of_nonneg_left hm hR.le
  obtain ⟨T, hTdef⟩ : ∃ T : ℂ, T = ∑ i ∈ s, f (c i) * M (c i) / deriv N (c i) := ⟨_, rfl⟩
  obtain ⟨A1, hA1def⟩ : ∃ A : ℂ, A = ∫ θ in (0 : ℝ)..π, J θ * Rp θ := ⟨_, rfl⟩
  obtain ⟨A2, hA2def⟩ : ∃ A : ℂ, A = ∫ θ in π..(2 * π), J θ * Rm θ := ⟨_, rfl⟩
  rw [← hTdef, ← hA1def, ← hA2def] at hres
  rw [← hA1def] at hA1
  rw [← hA2def] at hA2
  rw [← hTdef]
  have key : (-(π : ℂ)) * T - (∫ x in (-R)..R, f (x : ℂ)) = (I / 2) * (A1 + A2) := by
    rw [hdiam']
    have hI : I * I = -1 := Complex.I_mul_I
    linear_combination (-(I / 2)) * hres - ((π : ℂ) * T + (F R - F (-(R : ℂ)))) * hI
  rw [key, norm_mul]
  have h2 : ‖I / 2‖ = 1 / 2 := by simp
  rw [h2]
  have h3 : ‖A1 + A2‖ ≤ R * B + R * B' := (norm_add_le A1 A2).trans (add_le_add hA1 hA2)
  nlinarith only [h3]

/-- **Theorem D, integral form, for `f` holomorphic on a neighbourhood of the closed disc**: for a zero-free circle `|u| = R`
enclosing the zeros `a_1, …, a_N` of `Ai`: `‖Σ_{n≤N} f(a_n)/Ai'(a_n)² - ∫_{-R}^{R} f‖ ≤ (R/2)(B + B')` if the angular integrals
of `‖f R_±‖` over the upper and lower half circles are at most `B` and `B'`. -/
theorem airy_defect_ball_int {N : ℕ} {R R' : ℝ}
    (hD : CftCircleData airyAiC (fun n => (airyZero n : ℂ)) (Finset.Icc 1 N) R) (hRR : R < R')
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 R')) {B B' : ℝ}
    (hp : ∫ θ in (0 : ℝ)..π, ‖f (circleMap 0 R θ) *
        ((airyBiC (circleMap 0 R θ) - I * airyAiC (circleMap 0 R θ)) / airyAiC (circleMap 0 R θ))‖ ≤ B)
    (hm : ∫ θ in π..(2 * π), ‖f (circleMap 0 R θ) *
        ((airyBiC (circleMap 0 R θ) + I * airyAiC (circleMap 0 R θ)) / airyAiC (circleMap 0 R θ))‖ ≤ B') :
    ‖(∑ n ∈ Finset.Icc 1 N, f (airyZero n : ℂ) / (deriv airyAiC (airyZero n : ℂ)) ^ 2) -
        ∫ x in (-R)..R, f (x : ℂ)‖ ≤ R / 2 * (B + B') := by
  have h := cft2_defect_ball_int hD differentiable_airyBiC hRR hf (B := B) (B' := B')
    (by
      refine le_of_eq_of_le (intervalIntegral.integral_congr fun θ _ => ?_) hp
      have hA := hD.ne_zero_sphere (by rw [norm_circleMap_zero, abs_of_pos hD.radius_pos] : ‖circleMap 0 R θ‖ = R)
      have e : airyBiC (circleMap 0 R θ) / airyAiC (circleMap 0 R θ) - I =
          (airyBiC (circleMap 0 R θ) - I * airyAiC (circleMap 0 R θ)) / airyAiC (circleMap 0 R θ) := by
        field_simp
      simp only [e])
    (by
      refine le_of_eq_of_le (intervalIntegral.integral_congr fun θ _ => ?_) hm
      have hA := hD.ne_zero_sphere (by rw [norm_circleMap_zero, abs_of_pos hD.radius_pos] : ‖circleMap 0 R θ‖ = R)
      have e : airyBiC (circleMap 0 R θ) / airyAiC (circleMap 0 R θ) + I =
          (airyBiC (circleMap 0 R θ) + I * airyAiC (circleMap 0 R θ)) / airyAiC (circleMap 0 R θ) := by
        field_simp
      simp only [e])
  have hsum : (-(π : ℂ)) * (∑ n ∈ Finset.Icc 1 N, f (airyZero n : ℂ) * airyBiC (airyZero n : ℂ) /
      deriv airyAiC (airyZero n : ℂ)) =
      ∑ n ∈ Finset.Icc 1 N, f (airyZero n : ℂ) / (deriv airyAiC (airyZero n : ℂ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [cftDef_airyBiC_at_zero n]
    have hd := airyZero_deriv_ne_zero n
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [hsum] at h
  exact h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.airy_defect_ball_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_defect_ball_int

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
