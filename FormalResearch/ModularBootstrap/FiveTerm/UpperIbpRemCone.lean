module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpRemFar

/-!
# S7 (saddle regime): the remainder amplitude in a cone about the real axis

C11 (2), `cts:regI-vdC`, remainders.  **Proved.**  `remH_bounds_cone`: if `‖s + iσ‖ ≥ ν > 0`, the cut is avoided, and `s`, `s - iσ` are both within `κ‖s + iσ‖` (true on `Im s ≥ 0` with `κ = 1`,
and on `|Im s| ≤ |Re s|` with `κ = 5`), then `‖H(s)‖, ‖H'(s)‖ ≤ K ν^{-1/2}`; the factor `s² + σ² = (s - iσ)(s + iσ)` removes two powers of `‖s + iσ‖`, uniformly in `σ`.
Consequences on the real axis: `‖H'(x)‖ ≤ K|x|^{-1/2}` and, by Cauchy on `ball x (|x|/10)`, `‖H''(x)‖ ≤ K'|x|^{-3/2}` (`remH_real_bounds`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- The constant of `remH_bounds_cone`. -/
def remHKc (ϱ MR MQ Λ κ : ℝ) : ℝ :=
  2 * (κ * Λ) * MR + 2 * κ ^ 2 * Λ ^ 3 * MR / ϱ + MQ + 2 * (κ * Λ) ^ 2 * MQ / ϱ + κ * (Λ * MR + MQ) / 2 +
    κ * Λ * (Λ * MR + MQ)

/-- **Cone bounds for the remainder amplitude.**  Class: proved. -/
theorem remH_bounds_cone {σ ϱ MR MQ Λ κ ν : ℝ} {Rev Qodd : ℂ → ℂ} (hϱ : 0 < ϱ)
    (hRd : DifferentiableOn ℂ Rev (ball 0 (3 * ϱ))) (hQd : DifferentiableOn ℂ Qodd (ball 0 (3 * ϱ)))
    (hRb : ∀ q : ℂ, ‖q‖ ≤ 2 * ϱ → ‖Rev q‖ ≤ MR) (hQb : ∀ q : ℂ, ‖q‖ ≤ 2 * ϱ → ‖Qodd q‖ ≤ MQ)
    (hκ : 1 ≤ κ) (hν : 0 < ν) {s : ℂ} (hslit : (σ : ℂ) - Complex.I * s ∈ Complex.slitPlane)
    (hνN : ν ≤ ‖s + Complex.I * (σ : ℂ)‖) (hs2 : ‖s ^ 2‖ ≤ ϱ) (hΛ : ‖s + Complex.I * (σ : ℂ)‖ ≤ Λ)
    (hsκ : ‖s‖ ≤ κ * ‖s + Complex.I * (σ : ℂ)‖) (hfκ : ‖s - Complex.I * (σ : ℂ)‖ ≤ κ * ‖s + Complex.I * (σ : ℂ)‖) :
    s ∈ remDom σ ϱ ∧ ‖remH σ Rev Qodd s‖ ≤ remHKc ϱ MR MQ Λ κ * ν ^ (-(1 : ℝ) / 2) ∧
      ‖deriv (remH σ Rev Qodd) s‖ ≤ remHKc ϱ MR MQ Λ κ * ν ^ (-(1 : ℝ) / 2) := by
  have hdom : s ∈ remDom σ ϱ := ⟨by show ‖s ^ 2‖ < 3 * ϱ; linarith only [hs2, hϱ], hslit⟩
  refine ⟨hdom, ?_⟩
  set N : ℝ := ‖s + Complex.I * (σ : ℂ)‖ with hN
  have hN0 : 0 < N := hν.trans_le hνN
  have hΛ0 : 0 ≤ Λ := hN0.le.trans hΛ
  have hκ0 : 0 ≤ κ := by linarith only [hκ]
  set L : ℝ := κ * Λ with hL
  have hL0 : 0 ≤ L := mul_nonneg hκ0 hΛ0
  have hs_le : ‖s‖ ≤ L := hsκ.trans (mul_le_mul_of_nonneg_left hΛ hκ0)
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
  have hfac : ‖s ^ 2 + (σ : ℂ) ^ 2‖ ≤ κ * N ^ 2 := by
    have : s ^ 2 + (σ : ℂ) ^ 2 = (s - Complex.I * (σ : ℂ)) * (s + Complex.I * (σ : ℂ)) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this, norm_mul, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hfκ hN0.le
  have hsN : ‖Complex.I * s‖ ≤ κ * N := by rw [norm_mul, Complex.norm_I, one_mul]; exact hsκ
  have hA : ‖(s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)‖ ≤ κ * N ^ 2 * MR + κ * N * MQ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul hfac nR (norm_nonneg _) (by positivity)
    · rw [norm_mul]; exact mul_le_mul hsN nQ (norm_nonneg _) (by positivity)
  have hK0 : κ * N ^ 2 * MR + κ * N * MQ ≤ κ * Λ * (Λ * MR + MQ) := by
    have h1 : N ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hN0.le hΛ 2
    nlinarith only [mul_le_mul_of_nonneg_right h1 hMR, mul_le_mul_of_nonneg_right hΛ hMQ, hκ0, mul_nonneg hκ0 hMR,
      mul_nonneg hκ0 hMQ, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hMR) hκ0,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΛ hMQ) hκ0]
  refine ⟨?_, ?_⟩
  · unfold remH
    rw [norm_mul, hg]
    calc ‖(s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)‖ * N ^ (-(1 : ℝ) / 2)
        ≤ (κ * Λ * (Λ * MR + MQ)) * ν ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (hA.trans hK0) hu hu0 (by positivity)
      _ ≤ remHKc ϱ MR MQ Λ κ * ν ^ (-(1 : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hw0
          unfold remHKc
          have a1 : 0 ≤ 2 * (κ * Λ) * MR := by positivity
          have a2 : 0 ≤ 2 * κ ^ 2 * Λ ^ 3 * MR / ϱ := by positivity
          have a3 : 0 ≤ 2 * (κ * Λ) ^ 2 * MQ / ϱ := by positivity
          have a4 : 0 ≤ κ * (Λ * MR + MQ) / 2 := by positivity
          linarith only [a1, a2, a3, a4, hMQ]
  · rw [deriv_remH hRd hQd hdom]
    unfold remHd
    have hd1 : ‖2 * s * Rev (s ^ 2) + (s ^ 2 + (σ : ℂ) ^ 2) * (deriv Rev (s ^ 2) * (2 * s)) + Complex.I * Qodd (s ^ 2) +
        Complex.I * s * (deriv Qodd (s ^ 2) * (2 * s))‖ ≤
        2 * (κ * Λ) * MR + 2 * κ ^ 2 * Λ ^ 3 * MR / ϱ + MQ + 2 * (κ * Λ) ^ 2 * MQ / ϱ := by
      have t1 : ‖2 * s * Rev (s ^ 2)‖ ≤ 2 * (κ * Λ) * MR := by
        rw [norm_mul, norm_mul]; simp only [Complex.norm_ofNat]
        exact mul_le_mul (by linarith only [hs_le]) nR (norm_nonneg _) (by positivity)
      have t2 : ‖(s ^ 2 + (σ : ℂ) ^ 2) * (deriv Rev (s ^ 2) * (2 * s))‖ ≤ 2 * κ ^ 2 * Λ ^ 3 * MR / ϱ := by
        rw [norm_mul, norm_mul, norm_mul]; simp only [Complex.norm_ofNat]
        have h1 : ‖s ^ 2 + (σ : ℂ) ^ 2‖ ≤ κ * Λ ^ 2 :=
          hfac.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0.le hΛ 2) hκ0)
        calc ‖s ^ 2 + (σ : ℂ) ^ 2‖ * (‖deriv Rev (s ^ 2)‖ * (2 * ‖s‖)) ≤ (κ * Λ ^ 2) * ((MR / ϱ) * (2 * (κ * Λ))) :=
              mul_le_mul h1 (mul_le_mul dR (by linarith only [hs_le]) (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = 2 * κ ^ 2 * Λ ^ 3 * MR / ϱ := by ring
      have t3 : ‖Complex.I * Qodd (s ^ 2)‖ ≤ MQ := by rw [norm_mul, Complex.norm_I, one_mul]; exact nQ
      have t4 : ‖Complex.I * s * (deriv Qodd (s ^ 2) * (2 * s))‖ ≤ 2 * (κ * Λ) ^ 2 * MQ / ϱ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]; simp only [Complex.norm_ofNat]
        calc ‖s‖ * (‖deriv Qodd (s ^ 2)‖ * (2 * ‖s‖)) ≤ (κ * Λ) * ((MQ / ϱ) * (2 * (κ * Λ))) :=
              mul_le_mul hs_le (mul_le_mul dQ (by linarith only [hs_le]) (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = 2 * (κ * Λ) ^ 2 * MQ / ϱ := by ring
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
      _ ≤ (2 * (κ * Λ) * MR + 2 * κ ^ 2 * Λ ^ 3 * MR / ϱ + MQ + 2 * (κ * Λ) ^ 2 * MQ / ϱ) * ν ^ (-(1 : ℝ) / 2) +
          κ * (Λ * MR + MQ) / 2 * ν ^ (-(1 : ℝ) / 2) := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, hg]
            exact mul_le_mul hd1 hu hu0 (by positivity)
          · rw [norm_mul, hg']
            have hAN : ‖(s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)‖ * N⁻¹ ≤ κ * (Λ * MR + MQ) := by
              rw [← div_eq_mul_inv, div_le_iff₀ hN0]
              have e : κ * N ^ 2 * MR + κ * N * MQ = κ * (N * MR + MQ) * N := by ring
              have h2 : (N * MR + MQ) ≤ Λ * MR + MQ := by nlinarith only [mul_le_mul_of_nonneg_right hΛ hMR]
              nlinarith only [hA, e, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hκ0) hN0.le]
            calc ‖(s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)‖ *
                  (1 / 2 * (N ^ (-(1 : ℝ) / 2) * N⁻¹))
                = (1 / 2) * (N ^ (-(1 : ℝ) / 2) *
                    (‖(s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)‖ * N⁻¹)) := by ring
              _ ≤ (1 / 2) * (ν ^ (-(1 : ℝ) / 2) * (κ * (Λ * MR + MQ))) := by
                  gcongr
              _ = κ * (Λ * MR + MQ) / 2 * ν ^ (-(1 : ℝ) / 2) := by ring
      _ ≤ remHKc ϱ MR MQ Λ κ * ν ^ (-(1 : ℝ) / 2) := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ hw0
          unfold remHKc
          have a1 : 0 ≤ κ * Λ * (Λ * MR + MQ) := by positivity
          linarith only [a1]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.remH_bounds_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remH_bounds_cone

/-- On the real axis, `‖x‖ ≤ ‖x + iσ‖` and `‖x - iσ‖ = ‖x + iσ‖`. -/
lemma real_cone_norms (σ x : ℝ) :
    ‖(x : ℂ)‖ ≤ 1 * ‖(x : ℂ) + Complex.I * (σ : ℂ)‖ ∧
      ‖(x : ℂ) - Complex.I * (σ : ℂ)‖ ≤ 1 * ‖(x : ℂ) + Complex.I * (σ : ℂ)‖ := by
  have h1 : ‖(x : ℂ) + Complex.I * (σ : ℂ)‖ ^ 2 = x ^ 2 + σ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : ‖(x : ℂ) - Complex.I * (σ : ℂ)‖ ^ 2 = x ^ 2 + σ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h3 : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  refine ⟨?_, ?_⟩
  · rw [one_mul]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by rw [h1, h3]; nlinarith only [sq_nonneg σ])
  · rw [one_mul]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by rw [h1, h2])

/-- Points of a thin cone `|Im z| ≤ |Re z| / 9` about the real axis: both `z` and `z - iσ` are within `5 ‖z + iσ‖`. -/
lemma cone_norms {σ : ℝ} (hσ : 0 ≤ σ) {z : ℂ} (hz : |z.im| ≤ |z.re| / 9) :
    ‖z‖ ≤ 5 * ‖z + Complex.I * (σ : ℂ)‖ ∧ ‖z - Complex.I * (σ : ℂ)‖ ≤ 5 * ‖z + Complex.I * (σ : ℂ)‖ := by
  set N : ℝ := ‖z + Complex.I * (σ : ℂ)‖ with hN
  have hre : |z.re| ≤ N := by
    have := Complex.abs_re_le_norm (z + Complex.I * (σ : ℂ))
    simpa using this
  have him : |z.im + σ| ≤ N := by
    have := Complex.abs_im_le_norm (z + Complex.I * (σ : ℂ))
    have e : (z + Complex.I * (σ : ℂ)).im = z.im + σ := by simp
    rwa [e] at this
  have hσN : σ ≤ 10 / 9 * N := by
    have h1 : σ - |z.im| ≤ |z.im + σ| := by
      have := abs_sub_abs_le_abs_sub σ (-z.im)
      rw [abs_neg, sub_neg_eq_add, abs_of_nonneg hσ, add_comm] at this
      exact this
    nlinarith only [h1, him, hz, hre, abs_nonneg z.re]
  have hzN : ‖z‖ ≤ ‖z + Complex.I * (σ : ℂ)‖ + σ := by
    have : ‖z‖ ≤ ‖z + Complex.I * (σ : ℂ)‖ + ‖Complex.I * (σ : ℂ)‖ := by
      calc ‖z‖ = ‖(z + Complex.I * (σ : ℂ)) - Complex.I * (σ : ℂ)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hσ] at this
  have hzN2 : ‖z - Complex.I * (σ : ℂ)‖ ≤ ‖z + Complex.I * (σ : ℂ)‖ + 2 * σ := by
    have : ‖z - Complex.I * (σ : ℂ)‖ ≤ ‖z + Complex.I * (σ : ℂ)‖ + ‖2 * (Complex.I * (σ : ℂ))‖ := by
      calc ‖z - Complex.I * (σ : ℂ)‖ = ‖(z + Complex.I * (σ : ℂ)) - 2 * (Complex.I * (σ : ℂ))‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rwa [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hσ, Complex.norm_ofNat,
      one_mul] at this
  constructor <;> nlinarith only [hzN, hzN2, hσN, hre, abs_nonneg z.re, norm_nonneg (z + Complex.I * (σ : ℂ))]

/-- **Real-axis regularity of `H'`.**  Class: proved.  For `σ > 0`, `0 < X`, `121 X²/100 ≤ ϱ`, `11X/10 + σ ≤ Λ`:
`G = H'` and `G₁ = H''` on the reals are continuous on `[-X,X]`, `G` has derivative `G₁`, and for `x ≠ 0`
`‖G(x)‖ ≤ K₁|x|^{-1/2}`, `‖G₁(x)‖ ≤ 20 K₅ |x|^{-3/2}` with `K_κ = remHKc ϱ M_R M_Q Λ κ`. -/
theorem remH_real_regular {σ ϱ MR MQ Λ X : ℝ} {Rev Qodd : ℂ → ℂ} (hϱ : 0 < ϱ)
    (hRd : DifferentiableOn ℂ Rev (ball 0 (3 * ϱ))) (hQd : DifferentiableOn ℂ Qodd (ball 0 (3 * ϱ)))
    (hRb : ∀ q : ℂ, ‖q‖ ≤ 2 * ϱ → ‖Rev q‖ ≤ MR) (hQb : ∀ q : ℂ, ‖q‖ ≤ 2 * ϱ → ‖Qodd q‖ ≤ MQ)
    (hσ : 0 < σ) (hX : 0 < X) (hXϱ : 121 / 100 * X ^ 2 ≤ ϱ) (hΛ : 11 / 10 * X + σ ≤ Λ) :
    ContinuousOn (fun x : ℝ => deriv (remH σ Rev Qodd) (x : ℂ)) (Icc (-X) X) ∧
    (∀ x ∈ Icc (-X) X, HasDerivAt (fun x : ℝ => deriv (remH σ Rev Qodd) (x : ℂ))
      (deriv (deriv (remH σ Rev Qodd)) (x : ℂ)) x) ∧
    ContinuousOn (fun x : ℝ => deriv (deriv (remH σ Rev Qodd)) (x : ℂ)) (Icc (-X) X) ∧
    (∀ x ∈ Icc (-X) X, x ≠ 0 → ‖deriv (remH σ Rev Qodd) (x : ℂ)‖ ≤ remHKc ϱ MR MQ Λ 1 * |x| ^ (-(1 : ℝ) / 2)) ∧
    (∀ x ∈ Icc (-X) X, x ≠ 0 →
      ‖deriv (deriv (remH σ Rev Qodd)) (x : ℂ)‖ ≤ 20 * remHKc ϱ MR MQ Λ 5 * |x| ^ (-(3 : ℝ) / 2)) := by
  have hdiff := differentiableOn_remH (σ := σ) hRd hQd
  have hopen := isOpen_remDom σ ϱ
  have hd1 : DifferentiableOn ℂ (deriv (remH σ Rev Qodd)) (remDom σ ϱ) := hdiff.deriv hopen
  have hd2 : DifferentiableOn ℂ (deriv (deriv (remH σ Rev Qodd))) (remDom σ ϱ) := hd1.deriv hopen
  have hXX : ∀ x : ℝ, x ∈ Icc (-X) X → x ^ 2 ≤ X ^ 2 := fun x hx => by
    nlinarith only [hx.1, hx.2, hX]
  have hreal : ∀ x : ℝ, x ∈ Icc (-X) X → (x : ℂ) ∈ remDom σ ϱ := by
    intro x hx
    refine ⟨?_, ?_⟩
    · show ‖(x : ℂ) ^ 2‖ < 3 * ϱ
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith only [hXX x hx, hXϱ, hϱ]
    · left
      show 0 < ((σ : ℂ) - Complex.I * (x : ℂ)).re
      simpa using hσ
  have hG : ContinuousOn (fun x : ℝ => deriv (remH σ Rev Qodd) (x : ℂ)) (Icc (-X) X) :=
    hd1.continuousOn.comp Complex.continuous_ofReal.continuousOn hreal
  have hG1 : ContinuousOn (fun x : ℝ => deriv (deriv (remH σ Rev Qodd)) (x : ℂ)) (Icc (-X) X) :=
    hd2.continuousOn.comp Complex.continuous_ofReal.continuousOn hreal
  refine ⟨hG, ?_, hG1, ?_, ?_⟩
  · intro x hx
    have := ((hd1.differentiableAt (hopen.mem_nhds (hreal x hx))).hasDerivAt).comp_ofReal
    exact this
  · intro x hx hx0
    have hx1 : |x| ≤ X := abs_le.mpr hx
    obtain ⟨hn1, hn2⟩ := real_cone_norms σ x
    have hslit : (σ : ℂ) - Complex.I * (x : ℂ) ∈ Complex.slitPlane := (hreal x hx).2
    have hN : |x| ≤ ‖(x : ℂ) + Complex.I * (σ : ℂ)‖ := by
      have := Complex.abs_re_le_norm ((x : ℂ) + Complex.I * (σ : ℂ)); simpa using this
    have hNΛ : ‖(x : ℂ) + Complex.I * (σ : ℂ)‖ ≤ Λ := by
      have : ‖(x : ℂ) + Complex.I * (σ : ℂ)‖ ≤ ‖(x : ℂ)‖ + ‖Complex.I * (σ : ℂ)‖ := norm_add_le _ _
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hσ.le] at this
      linarith only [this, hx1, hΛ, hX]
    have hs2 : ‖(x : ℂ) ^ 2‖ ≤ ϱ := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith only [hXX x hx, hXϱ]
    have := (remH_bounds_cone hϱ hRd hQd hRb hQb (le_refl 1) (abs_pos.mpr hx0) hslit hN hs2 hNΛ hn1 hn2).2.2
    exact this
  · intro x hx hx0
    have hx1 : |x| ≤ X := abs_le.mpr hx
    have hxp : 0 < |x| := abs_pos.mpr hx0
    have hdisc : closedBall (x : ℂ) (|x| / 10) ⊆ remDom σ ϱ := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have hre : |z.re - x| ≤ |x| / 10 := by
        have := Complex.abs_re_le_norm (z - (x : ℂ)); simp at this; exact this.trans hz
      have him : |z.im| ≤ |x| / 10 := by
        have := Complex.abs_im_le_norm (z - (x : ℂ)); simp at this; exact this.trans hz
      refine ⟨?_, ?_⟩
      · show ‖z ^ 2‖ < 3 * ϱ
        have hz1 : ‖z‖ ≤ 11 / 10 * |x| := by
          have : ‖z‖ ≤ ‖(x : ℂ)‖ + ‖z - (x : ℂ)‖ := by
            calc ‖z‖ = ‖(x : ℂ) + (z - (x : ℂ))‖ := by ring_nf
              _ ≤ _ := norm_add_le _ _
          rw [Complex.norm_real, Real.norm_eq_abs] at this; linarith only [this, hz]
        rw [norm_pow]
        have h2 : ‖z‖ ^ 2 ≤ (11 / 10 * |x|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz1 2
        have h3 : |x| ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx1 2
        nlinarith only [h2, h3, hXϱ, hϱ]
      · -- the cut: `Re (σ - I z) = σ + Im z`, `Im (σ - I z) = - Re z ≠ 0`
        right
        show ((σ : ℂ) - Complex.I * z).im ≠ 0
        have : ((σ : ℂ) - Complex.I * z).im = -z.re := by simp
        rw [this, neg_ne_zero]
        intro h0
        rw [h0] at hre
        simp only [zero_sub, abs_neg] at hre
        linarith only [hre, hxp]
    have hsph : ∀ z ∈ sphere (x : ℂ) (|x| / 10), ‖deriv (remH σ Rev Qodd) z‖ ≤
        remHKc ϱ MR MQ Λ 5 * (9 / 10 * |x|) ^ (-(1 : ℝ) / 2) := by
      intro z hz
      rw [mem_sphere, dist_eq_norm] at hz
      have hre : |z.re - x| ≤ |x| / 10 := by
        have := Complex.abs_re_le_norm (z - (x : ℂ)); simp at this; exact this.trans hz.le
      have him : |z.im| ≤ |x| / 10 := by
        have := Complex.abs_im_le_norm (z - (x : ℂ)); simp at this; exact this.trans hz.le
      have hzre : 9 / 10 * |x| ≤ |z.re| := by
        have := abs_sub_abs_le_abs_sub x z.re
        rw [abs_sub_comm] at this
        linarith only [this, hre]
      have hzim : |z.im| ≤ |z.re| / 9 := by nlinarith only [him, hzre]
      obtain ⟨hn1, hn2⟩ := cone_norms hσ.le hzim
      have hzmem := hdisc (sphere_subset_closedBall (mem_sphere.mpr (by rw [dist_eq_norm]; exact hz)))
      have hN : 9 / 10 * |x| ≤ ‖z + Complex.I * (σ : ℂ)‖ := by
        have := Complex.abs_re_le_norm (z + Complex.I * (σ : ℂ))
        simp at this; linarith only [this, hzre]
      have hz1 : ‖z‖ ≤ 11 / 10 * |x| := by
        have : ‖z‖ ≤ ‖(x : ℂ)‖ + ‖z - (x : ℂ)‖ := by
          calc ‖z‖ = ‖(x : ℂ) + (z - (x : ℂ))‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        rw [Complex.norm_real, Real.norm_eq_abs] at this; linarith only [this, hz]
      have hNΛ : ‖z + Complex.I * (σ : ℂ)‖ ≤ Λ := by
        have : ‖z + Complex.I * (σ : ℂ)‖ ≤ ‖z‖ + ‖Complex.I * (σ : ℂ)‖ := norm_add_le _ _
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le] at this
        linarith only [this, hz1, hx1, hΛ]
      have hs2 : ‖z ^ 2‖ ≤ ϱ := by
        rw [norm_pow]
        have h2 : ‖z‖ ^ 2 ≤ (11 / 10 * |x|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz1 2
        have h3 : |x| ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx1 2
        nlinarith only [h2, h3, hXϱ]
      exact (remH_bounds_cone hϱ hRd hQd hRb hQb (by norm_num : (1 : ℝ) ≤ 5) (by positivity) (hdisc (sphere_subset_closedBall
        (mem_sphere.mpr (by rw [dist_eq_norm]; exact hz)))).2 hN hs2 hNΛ hn1 hn2).2.2
    have hcau := norm_deriv_deriv_remH_le (σ := σ) hRd hQd (s := (x : ℂ)) (ρ := |x| / 10)
      (K := remHKc ϱ MR MQ Λ 5 * (9 / 10 * |x|) ^ (-(1 : ℝ) / 2)) (by positivity) hdisc hsph
    refine hcau.trans ?_
    have hKc : 0 ≤ remHKc ϱ MR MQ Λ 5 := by
      have hMR : 0 ≤ MR := (norm_nonneg _).trans (hRb 0 (by simpa using by linarith only [hϱ]))
      have hMQ : 0 ≤ MQ := (norm_nonneg _).trans (hQb 0 (by simpa using by linarith only [hϱ]))
      have hΛ0 : 0 ≤ Λ := by linarith only [hΛ, hσ, hX]
      unfold remHKc; positivity
    have e1 : (9 / 10 * |x|) ^ (-(1 : ℝ) / 2) = (9 / 10 : ℝ) ^ (-(1 : ℝ) / 2) * |x| ^ (-(1 : ℝ) / 2) :=
      Real.mul_rpow (by norm_num) hxp.le
    have e2 : (9 / 10 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 := by
      calc (9 / 10 : ℝ) ^ (-(1 : ℝ) / 2) ≤ (1 / 4 : ℝ) ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by
            have e : (-(1 : ℝ) / 2) = -(1 / 2) := by ring
            rw [e, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
            norm_num
    have e3 : |x| ^ (-(1 : ℝ) / 2) / (|x| / 10) = 10 * |x| ^ (-(3 : ℝ) / 2) := by
      have : |x| ^ (-(3 : ℝ) / 2) = |x| ^ (-(1 : ℝ) / 2) * (|x|)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hxp]; congr 1; norm_num
      rw [this]; field_simp
    rw [e1]
    have hr0 : 0 ≤ |x| ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hxp.le _
    calc remHKc ϱ MR MQ Λ 5 * ((9 / 10 : ℝ) ^ (-(1 : ℝ) / 2) * |x| ^ (-(1 : ℝ) / 2)) / (|x| / 10)
        ≤ remHKc ϱ MR MQ Λ 5 * (2 * |x| ^ (-(1 : ℝ) / 2)) / (|x| / 10) := by
          gcongr
      _ = 2 * remHKc ϱ MR MQ Λ 5 * (|x| ^ (-(1 : ℝ) / 2) / (|x| / 10)) := by ring
      _ = 20 * remHKc ϱ MR MQ Λ 5 * |x| ^ (-(3 : ℝ) / 2) := by rw [e3]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.remH_real_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remH_real_regular

end

end FormalResearch.ModularBootstrap.FiveTerm
