module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpRemH

/-!
# S7: the remainder amplitude away from the singularity `s = -iσ`

C11 (2), `cts:regI-vdC`, remainders (input for the saddle regime `v > 2`).  **Proved.**  Where `‖s + iσ‖ ≥ ν > 0` and the cut is avoided (any sign of `Im s`, in
particular on discs `ball x (x/2)` around real `x`), `‖H‖` and `‖H'‖` are `≤ K_far ν^{-1/2}` with no cancellation needed
(`‖A‖ ≤ Λ²M_R + ΛM_Q`).  Cauchy's estimate then bounds `H''`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- The constant of `remH_bounds_far`. -/
def remHKfar (ϱ MR MQ Λ ν : ℝ) : ℝ :=
  (Λ ^ 2 * MR + Λ * MQ) + 2 * Λ * MR + 2 * Λ ^ 3 * MR / ϱ + MQ + 2 * Λ ^ 2 * MQ / ϱ + (Λ ^ 2 * MR + Λ * MQ) / (2 * ν)

/-- **Bounds away from the singularity.**  Class: proved. -/
theorem remH_bounds_far {σ ϱ MR MQ Λ ν : ℝ} {Rev Qodd : ℂ → ℂ} (hϱ : 0 < ϱ)
    (hRd : DifferentiableOn ℂ Rev (ball 0 (3 * ϱ))) (hQd : DifferentiableOn ℂ Qodd (ball 0 (3 * ϱ)))
    (hRb : ∀ q : ℂ, ‖q‖ ≤ 2 * ϱ → ‖Rev q‖ ≤ MR) (hQb : ∀ q : ℂ, ‖q‖ ≤ 2 * ϱ → ‖Qodd q‖ ≤ MQ)
    (hσ : 0 ≤ σ) (hν : 0 < ν) {s : ℂ} (hslit : (σ : ℂ) - Complex.I * s ∈ Complex.slitPlane)
    (hνN : ν ≤ ‖s + Complex.I * (σ : ℂ)‖) (hs2 : ‖s ^ 2‖ ≤ ϱ) (hΛ : ‖s‖ + σ ≤ Λ) :
    s ∈ remDom σ ϱ ∧ ‖remH σ Rev Qodd s‖ ≤ remHKfar ϱ MR MQ Λ ν * ν ^ (-(1 : ℝ) / 2) ∧
      ‖deriv (remH σ Rev Qodd) s‖ ≤ remHKfar ϱ MR MQ Λ ν * ν ^ (-(1 : ℝ) / 2) := by
  have hdom : s ∈ remDom σ ϱ := ⟨by show ‖s ^ 2‖ < 3 * ϱ; linarith only [hs2, hϱ], hslit⟩
  refine ⟨hdom, ?_⟩
  set N : ℝ := ‖s + Complex.I * (σ : ℂ)‖ with hN
  have hN0 : 0 < N := hν.trans_le hνN
  have hs_le : ‖s‖ ≤ Λ := by linarith only [hΛ, hσ]
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans hs_le
  have hMR : 0 ≤ MR := (norm_nonneg _).trans (hRb 0 (by simpa using by linarith only [hϱ]))
  have hMQ : 0 ≤ MQ := (norm_nonneg _).trans (hQb 0 (by simpa using by linarith only [hϱ]))
  have hq : ‖s ^ 2‖ ≤ 2 * ϱ := by linarith only [hs2, hϱ]
  have nR := hRb _ hq
  have nQ := hQb _ hq
  have dR := norm_deriv_le_cauchy hϱ hRd hRb hs2
  have dQ := norm_deriv_le_cauchy hϱ hQd hQb hs2
  have hg : ‖sqrtInvDown σ s‖ = N ^ (-(1 : ℝ) / 2) := by rw [norm_sqrtInvDown, norm_sigma_sub_I_mul]
  have hg' : ‖sqrtInvDownD σ s‖ = (1 / 2) * (N ^ (-(1 : ℝ) / 2) * N⁻¹) := by
    rw [norm_sqrtInvDownD, norm_sigma_sub_I_mul, ← Real.rpow_neg_one N, ← Real.rpow_add hN0]
    congr 2; norm_num
  have hu0 : 0 ≤ N ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hN0.le _
  have hu : N ^ (-(1 : ℝ) / 2) ≤ ν ^ (-(1 : ℝ) / 2) := Real.rpow_le_rpow_of_nonpos hν hνN (by norm_num)
  have hw0 : 0 ≤ ν ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hν.le _
  have hNi : N⁻¹ ≤ ν⁻¹ := inv_anti₀ hν hνN
  have hσs : ‖(σ : ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_of_nonneg hσ]
  have hfac : ‖s ^ 2 + (σ : ℂ) ^ 2‖ ≤ Λ ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow, hσs]
    nlinarith only [hΛ, hσ, norm_nonneg s]
  have hA : ‖(s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)‖ ≤ Λ ^ 2 * MR + Λ * MQ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul hfac nR (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul]; exact mul_le_mul hs_le nQ (norm_nonneg _) hΛ0
  have hKnn : 0 ≤ remHKfar ϱ MR MQ Λ ν := by unfold remHKfar; positivity
  refine ⟨?_, ?_⟩
  · unfold remH
    rw [norm_mul, hg]
    calc ‖(s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)‖ * N ^ (-(1 : ℝ) / 2)
        ≤ (Λ ^ 2 * MR + Λ * MQ) * ν ^ (-(1 : ℝ) / 2) := mul_le_mul hA hu hu0 (by positivity)
      _ ≤ remHKfar ϱ MR MQ Λ ν * ν ^ (-(1 : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hw0
          unfold remHKfar
          have a1 : 0 ≤ 2 * Λ * MR := by positivity
          have a2 : 0 ≤ 2 * Λ ^ 3 * MR / ϱ := by positivity
          have a3 : 0 ≤ 2 * Λ ^ 2 * MQ / ϱ := by positivity
          have a4 : 0 ≤ (Λ ^ 2 * MR + Λ * MQ) / (2 * ν) := by positivity
          linarith only [a1, a2, a3, a4, hMQ]
  · rw [deriv_remH hRd hQd hdom]
    unfold remHd
    have hd1 : ‖2 * s * Rev (s ^ 2) + (s ^ 2 + (σ : ℂ) ^ 2) * (deriv Rev (s ^ 2) * (2 * s)) + Complex.I * Qodd (s ^ 2) +
        Complex.I * s * (deriv Qodd (s ^ 2) * (2 * s))‖ ≤
        2 * Λ * MR + 2 * Λ ^ 3 * MR / ϱ + MQ + 2 * Λ ^ 2 * MQ / ϱ := by
      have t1 : ‖2 * s * Rev (s ^ 2)‖ ≤ 2 * Λ * MR := by
        rw [norm_mul, norm_mul]; simp only [Complex.norm_ofNat]
        exact mul_le_mul (by linarith only [hs_le]) nR (norm_nonneg _) (by positivity)
      have t2 : ‖(s ^ 2 + (σ : ℂ) ^ 2) * (deriv Rev (s ^ 2) * (2 * s))‖ ≤ 2 * Λ ^ 3 * MR / ϱ := by
        rw [norm_mul, norm_mul, norm_mul]; simp only [Complex.norm_ofNat]
        calc ‖s ^ 2 + (σ : ℂ) ^ 2‖ * (‖deriv Rev (s ^ 2)‖ * (2 * ‖s‖)) ≤ Λ ^ 2 * ((MR / ϱ) * (2 * Λ)) :=
              mul_le_mul hfac (mul_le_mul dR (by linarith only [hs_le]) (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = 2 * Λ ^ 3 * MR / ϱ := by ring
      have t3 : ‖Complex.I * Qodd (s ^ 2)‖ ≤ MQ := by rw [norm_mul, Complex.norm_I, one_mul]; exact nQ
      have t4 : ‖Complex.I * s * (deriv Qodd (s ^ 2) * (2 * s))‖ ≤ 2 * Λ ^ 2 * MQ / ϱ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]; simp only [Complex.norm_ofNat]
        calc ‖s‖ * (‖deriv Qodd (s ^ 2)‖ * (2 * ‖s‖)) ≤ Λ * ((MQ / ϱ) * (2 * Λ)) :=
              mul_le_mul hs_le (mul_le_mul dQ (by linarith only [hs_le]) (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = 2 * Λ ^ 2 * MQ / ϱ := by ring
      calc _ ≤ ‖2 * s * Rev (s ^ 2) + (s ^ 2 + (σ : ℂ) ^ 2) * (deriv Rev (s ^ 2) * (2 * s)) + Complex.I * Qodd (s ^ 2)‖ +
            ‖Complex.I * s * (deriv Qodd (s ^ 2) * (2 * s))‖ := norm_add_le _ _
        _ ≤ (‖2 * s * Rev (s ^ 2) + (s ^ 2 + (σ : ℂ) ^ 2) * (deriv Rev (s ^ 2) * (2 * s))‖ +
              ‖Complex.I * Qodd (s ^ 2)‖) + ‖Complex.I * s * (deriv Qodd (s ^ 2) * (2 * s))‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ((‖2 * s * Rev (s ^ 2)‖ + ‖(s ^ 2 + (σ : ℂ) ^ 2) * (deriv Rev (s ^ 2) * (2 * s))‖) +
              ‖Complex.I * Qodd (s ^ 2)‖) + ‖Complex.I * s * (deriv Qodd (s ^ 2) * (2 * s))‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ _ := by linarith only [t1, t2, t3, t4]
    calc ‖(2 * s * Rev (s ^ 2) + (s ^ 2 + (σ : ℂ) ^ 2) * (deriv Rev (s ^ 2) * (2 * s)) + Complex.I * Qodd (s ^ 2) +
          Complex.I * s * (deriv Qodd (s ^ 2) * (2 * s))) * sqrtInvDown σ s +
        ((s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)) * sqrtInvDownD σ s‖
        ≤ ‖(2 * s * Rev (s ^ 2) + (s ^ 2 + (σ : ℂ) ^ 2) * (deriv Rev (s ^ 2) * (2 * s)) + Complex.I * Qodd (s ^ 2) +
          Complex.I * s * (deriv Qodd (s ^ 2) * (2 * s))) * sqrtInvDown σ s‖ +
        ‖((s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)) * sqrtInvDownD σ s‖ := norm_add_le _ _
      _ ≤ (2 * Λ * MR + 2 * Λ ^ 3 * MR / ϱ + MQ + 2 * Λ ^ 2 * MQ / ϱ) * ν ^ (-(1 : ℝ) / 2) +
          (Λ ^ 2 * MR + Λ * MQ) / (2 * ν) * ν ^ (-(1 : ℝ) / 2) := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, hg]
            exact mul_le_mul hd1 hu hu0 (by positivity)
          · rw [norm_mul, hg']
            have hAm : 0 ≤ Λ ^ 2 * MR + Λ * MQ := by positivity
            calc ‖(s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)‖ *
                  (1 / 2 * (N ^ (-(1 : ℝ) / 2) * N⁻¹))
                ≤ (Λ ^ 2 * MR + Λ * MQ) * (1 / 2 * (ν ^ (-(1 : ℝ) / 2) * ν⁻¹)) :=
                  mul_le_mul hA (mul_le_mul_of_nonneg_left (mul_le_mul hu hNi (by positivity) hw0) (by norm_num))
                    (by positivity) hAm
              _ = (Λ ^ 2 * MR + Λ * MQ) / (2 * ν) * ν ^ (-(1 : ℝ) / 2) := by field_simp
      _ ≤ remHKfar ϱ MR MQ Λ ν * ν ^ (-(1 : ℝ) / 2) := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ hw0
          unfold remHKfar
          have a1 : 0 ≤ Λ ^ 2 * MR + Λ * MQ := by positivity
          linarith only [a1]

/-- Cauchy bound for `H'' = (H')'`: `H'` is holomorphic on `remDom`; on a disc `ball s ρ ⊆ remDom` where `‖H'‖ ≤ K` it gives `‖H''(s)‖ ≤ K/ρ`. -/
theorem norm_deriv_deriv_remH_le {σ ϱ : ℝ} {Rev Qodd : ℂ → ℂ} (hRd : DifferentiableOn ℂ Rev (ball 0 (3 * ϱ)))
    (hQd : DifferentiableOn ℂ Qodd (ball 0 (3 * ϱ))) {s : ℂ} {ρ K : ℝ} (hρ : 0 < ρ)
    (hball : closedBall s ρ ⊆ remDom σ ϱ) (hK : ∀ z ∈ sphere s ρ, ‖deriv (remH σ Rev Qodd) z‖ ≤ K) :
    ‖deriv (deriv (remH σ Rev Qodd)) s‖ ≤ K / ρ := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ ?_ hK
  have hd : DifferentiableOn ℂ (deriv (remH σ Rev Qodd)) (remDom σ ϱ) :=
    (differentiableOn_remH hRd hQd).deriv (isOpen_remDom σ ϱ)
  refine (hd.mono ?_).diffContOnCl
  rw [closure_ball s hρ.ne']
  exact hball

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.remH_bounds_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remH_bounds_far

end

end FormalResearch.ModularBootstrap.FiveTerm
