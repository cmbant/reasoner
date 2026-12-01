module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Arc

/-!
# FIVE-U package E7, tail estimate part 1: value, derivative and log of the Airy tail on a disc

For the Airy product tail `T(u) = ∏_{k>f} ((u-u_k)²+ε_k²)/(u-a_k)²` (`airyProdTail`), suppose that on a closed disc
`D = closedBall u₀ r` (`0 < r`, `u₀ ∈ ℝ`) every factor satisfies `‖factor_{f+1+m}(z) - 1‖ ≤ b m` with
`∑_{m∈s} b m ≤ S` for all finite `s`, and `S ≤ 1/4`.  Then

* `|Re T(u₀) - 1| ≤ 2 S` (`airy_tail_cauchy`, first clause);
* `|d/du Re T(u₀)| ≤ 2 S / r` (Cauchy estimate on the disc, then the real part);
* `|log Re T(u₀)| + |d/du log Re T(u₀)| ≤ 4 S (1 + 1/r)`.

Class: proved (no hypothesis beyond those displayed; the factor bounds are the input).
-/

@[expose] public section

open Complex Metric Set Filter Topology
open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.Special
open FormalResearch.ModularBootstrap.FiveTerm.UpperE8 (airyProdTail_sub_one_le)

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- `|log y| ≤ 2 |y - 1|` for `y ≥ 1/2`. -/
lemma tail_abs_log_le {y : ℝ} (hy : 1 / 2 ≤ y) : |Real.log y| ≤ 2 * |y - 1| := by
  have hy0 : 0 < y := by linarith
  have h1 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
  have h2 : Real.log y⁻¹ ≤ y⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hy0)
  rw [Real.log_inv] at h2
  have hinv : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0.ne'
  have hinv_pos : 0 < y⁻¹ := inv_pos.2 hy0
  have hinv2 : y⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hy0]
    linarith
  have hA : y⁻¹ - 1 ≤ 2 * |y - 1| := by
    rcases le_total y 1 with h | h
    · have habs : |y - 1| = 1 - y := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [habs]
      nlinarith [mul_le_mul_of_nonneg_left hinv2 (by linarith : (0 : ℝ) ≤ 1 - y)]
    · have hle : y⁻¹ ≤ 1 := by nlinarith
      have : 0 ≤ 2 * |y - 1| := by positivity
      linarith
  have hup : Real.log y ≤ 2 * |y - 1| := by
    have := le_abs_self (y - 1)
    have := abs_nonneg (y - 1)
    linarith
  have hlo : -(2 * |y - 1|) ≤ Real.log y := by linarith
  exact abs_le.2 ⟨hlo, hup⟩

/-- **Airy tail on a disc.** Value, derivative and logarithmic-derivative bounds for the real part of the
Airy product tail, from a uniform factor bound on the closed disc `closedBall u₀ r`. -/
theorem airy_tail_cauchy {f : ℕ} {uSite epsU : ℕ → ℝ} (hH : AiryProdTailHypothesis f uSite epsU)
    (u₀ : ℝ) {r S : ℝ} (hr : 0 < r) (hS4 : S ≤ 1 / 4)
    (hdisc : ∀ z ∈ closedBall (u₀ : ℂ) r, ∀ k : ℕ, f < k → z ≠ (airyZero k : ℂ))
    {b : ℕ → ℝ}
    (hb : ∀ z ∈ closedBall (u₀ : ℂ) r, ∀ m : ℕ, ‖airyProdFactor uSite epsU (f + 1 + m) z - 1‖ ≤ b m)
    (hS : ∀ s : Finset ℕ, ∑ m ∈ s, b m ≤ S) :
    |(airyProdTail f uSite epsU u₀).re - 1| ≤ 2 * S ∧
      |deriv (fun u : ℝ => (airyProdTail f uSite epsU u).re) u₀| ≤ 2 * S / r ∧
      |Real.log (airyProdTail f uSite epsU u₀).re| +
          |deriv (fun u : ℝ => Real.log (airyProdTail f uSite epsU u).re) u₀| ≤
        4 * S * (1 + 1 / r) := by
  have hS0 : 0 ≤ S := by simpa using hS ∅
  have hSabs : |S| ≤ 1 := by rw [abs_of_nonneg hS0]; linarith
  -- uniform bound `‖T - 1‖ ≤ 2S` on the disc
  have hbound : ∀ z ∈ closedBall (u₀ : ℂ) r, ‖airyProdTail f uSite epsU z - 1‖ ≤ 2 * S := by
    intro z hz
    have h := airyProdTail_sub_one_le hH (fun k hk => hdisc z hz k hk) (hb z hz) hS
    have h2 := Real.abs_exp_sub_one_le hSabs
    rw [abs_of_nonneg hS0] at h2
    have h3 := le_abs_self (Real.exp S - 1)
    linarith
  have hsub : closedBall (u₀ : ℂ) r ⊆ {u : ℂ | ∀ k : ℕ, f < k → u ≠ (airyZero k : ℂ)} :=
    fun z hz k hk => hdisc z hz k hk
  have hdiff : DifferentiableOn ℂ (airyProdTail f uSite epsU) (closedBall (u₀ : ℂ) r) :=
    (differentiableOn_airyProdTail f uSite epsU hH).mono hsub
  have hdiffg : DifferentiableOn ℂ (fun z => airyProdTail f uSite epsU z - 1)
      (closedBall (u₀ : ℂ) r) := hdiff.sub_const 1
  have hcont : DiffContOnCl ℂ (fun z => airyProdTail f uSite epsU z - 1) (ball (u₀ : ℂ) r) :=
    (hdiffg.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  -- Cauchy estimate at the centre
  have hcauchy : ‖deriv (airyProdTail f uSite epsU) (u₀ : ℂ)‖ ≤ 2 * S / r := by
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (u₀ : ℂ)) (R := r) (C := 2 * S)
      hr hcont (fun z hz => hbound z (Metric.sphere_subset_closedBall hz))
    rwa [deriv_sub_const] at h
  have hmemC : (u₀ : ℂ) ∈ closedBall (u₀ : ℂ) r := Metric.mem_closedBall_self hr.le
  have hdiffpt : DifferentiableAt ℂ (airyProdTail f uSite epsU) (u₀ : ℂ) :=
    hdiff.differentiableAt (Metric.closedBall_mem_nhds (u₀ : ℂ) hr)
  -- real derivative of the real part
  have hreal : HasDerivAt (fun u : ℝ => (airyProdTail f uSite epsU u).re)
      (deriv (airyProdTail f uSite epsU) (u₀ : ℂ)).re u₀ :=
    hdiffpt.hasDerivAt.real_of_complex
  have hd_bd : |deriv (fun u : ℝ => (airyProdTail f uSite epsU u).re) u₀| ≤ 2 * S / r := by
    rw [hreal.deriv]
    exact (Complex.abs_re_le_norm _).trans hcauchy
  -- value bound
  have hval : |(airyProdTail f uSite epsU u₀).re - 1| ≤ 2 * S := by
    have h := Complex.abs_re_le_norm (airyProdTail f uSite epsU (u₀ : ℂ) - 1)
    rw [Complex.sub_re, Complex.one_re] at h
    exact h.trans (hbound _ hmemC)
  have hy : 1 / 2 ≤ (airyProdTail f uSite epsU u₀).re := by
    have := (abs_le.1 hval).1
    linarith
  have hpos : 0 < (airyProdTail f uSite epsU u₀).re := by linarith
  -- log of the real part
  have hlogd : HasDerivAt (fun u : ℝ => Real.log (airyProdTail f uSite epsU u).re)
      ((deriv (airyProdTail f uSite epsU) (u₀ : ℂ)).re / (airyProdTail f uSite epsU u₀).re) u₀ :=
    hreal.log hpos.ne'
  have hlog_d : |deriv (fun u : ℝ => Real.log (airyProdTail f uSite epsU u).re) u₀| ≤ 4 * S / r := by
    rw [hlogd.deriv, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hd := hd_bd
    rw [hreal.deriv] at hd
    have hmul : 4 * S / r * (1 / 2) ≤ 4 * S / r * (airyProdTail f uSite epsU u₀).re :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    have e : 2 * S / r = 4 * S / r * (1 / 2) := by ring
    rw [e] at hd
    exact hd.trans hmul
  have hlog_v : |Real.log (airyProdTail f uSite epsU u₀).re| ≤ 4 * S := by
    have h1 := tail_abs_log_le hy
    have h2 := abs_nonneg ((airyProdTail f uSite epsU u₀).re - 1)
    linarith
  have heq : 4 * S * (1 + 1 / r) = 4 * S + 4 * S / r := by ring
  refine ⟨hval, hd_bd, ?_⟩
  rw [heq]
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airy_tail_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_tail_cauchy

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
