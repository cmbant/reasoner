module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpModel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpLineIbp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAmpHol

/-!
# S7: the remainder amplitude `H = [(s²+σ²)R_ev(s²) + i s Q_odd(s²)](s+iσ)^{-1/2}` and its derivative bound

C11 (2), `cts:regI-vdC`, remainders.  **Proved.**  `remAmp σ ψ â R Q s = (s² + â) · remH σ R Q s · e^{iψ s}` (`remAmp_eq`).  For `R, Q` holomorphic on `ball 0 (3ϱ)` with
`‖R‖ ≤ M_R`, `‖Q‖ ≤ M_Q` on `‖q‖ ≤ 2ϱ`, and `s` with `Im s ≥ h > 0`, `‖s²‖ ≤ ϱ`, `‖s‖ + σ ≤ Λ`, both `‖H(s)‖` and `‖H'(s)‖` are `≤ K h^{-1/2}`
(`remH_bounds`), where `(s² + σ²) = (s - iσ)(s + iσ)` removes two powers of `|s + iσ|` from the singularity of `(s+iσ)^{-1/2}`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- The amplitude `H = [(s²+σ²) R(s²) + i s Q(s²)] (s + iσ)^{-1/2}` (downward-cut root). -/
def remH (σ : ℝ) (Rev Qodd : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)) * sqrtInvDown σ s

lemma remAmp_eq (σ ψ : ℝ) (ah : ℂ) (Rev Qodd : ℂ → ℂ) (s : ℂ) :
    remAmp σ ψ ah Rev Qodd s = (s ^ 2 + ah) * remH σ Rev Qodd s * Complex.exp (Complex.I * (ψ : ℂ) * s) := by
  unfold remAmp remH; ring

/-- The derivative of `sqrtInvDown`: `e^{-iπ/4}·(-1/2)(σ - i s)^{-3/2}·(-i)`. -/
def sqrtInvDownD (σ : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * ((-(1 / 2 : ℂ)) * ((σ : ℂ) - Complex.I * s) ^ (-(1 / 2 : ℂ) - 1) *
    (-Complex.I))

lemma hasDerivAt_sqrtInvDown {σ : ℝ} {s : ℂ} (hs : (σ : ℂ) - Complex.I * s ∈ Complex.slitPlane) :
    HasDerivAt (sqrtInvDown σ) (sqrtInvDownD σ s) s := by
  have h1 : HasDerivAt (fun w : ℂ => (σ : ℂ) - Complex.I * w) (-Complex.I) s := by
    have := ((hasDerivAt_id s).const_mul Complex.I).const_sub (σ : ℂ)
    simpa using this
  have := (h1.cpow_const (c := (-(1 / 2 : ℂ))) hs).const_mul (Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))))
  unfold sqrtInvDown sqrtInvDownD
  exact this

lemma norm_sqrtInvDownD (σ : ℝ) (s : ℂ) :
    ‖sqrtInvDownD σ s‖ = (1 / 2) * ‖(σ : ℂ) - Complex.I * s‖ ^ (-(3 : ℝ) / 2) := by
  unfold sqrtInvDownD
  rw [norm_mul, Complex.norm_exp]
  have h1 : (-(Complex.I * ((π / 4 : ℝ) : ℂ))).re = 0 := by simp
  have h2 : (-(1 / 2 : ℂ) - 1) = ((-(3 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Real.exp_zero, one_mul, norm_mul, norm_mul, h2, Complex.norm_cpow_real]
  simp

lemma norm_sigma_sub_I_mul (σ : ℝ) (s : ℂ) : ‖(σ : ℂ) - Complex.I * s‖ = ‖s + Complex.I * (σ : ℂ)‖ := by
  have : (σ : ℂ) - Complex.I * s = -Complex.I * (s + Complex.I * (σ : ℂ)) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [this, norm_mul, norm_neg, Complex.norm_I, one_mul]

/-- Cauchy estimate: `‖R'(q)‖ ≤ M/ϱ` for `‖q‖ ≤ ϱ` if `R` is holomorphic on `ball 0 (3ϱ)` with `‖R‖ ≤ M` on `‖·‖ ≤ 2ϱ`. -/
lemma norm_deriv_le_cauchy {R : ℂ → ℂ} {ϱ M : ℝ} (hϱ : 0 < ϱ) (hd : DifferentiableOn ℂ R (ball 0 (3 * ϱ)))
    (hb : ∀ q : ℂ, ‖q‖ ≤ 2 * ϱ → ‖R q‖ ≤ M) {q : ℂ} (hq : ‖q‖ ≤ ϱ) : ‖deriv R q‖ ≤ M / ϱ := by
  have hcl : ∀ z : ℂ, z ∈ closedBall q ϱ → ‖z‖ ≤ 2 * ϱ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have := norm_le_insert' z q
    have h2 : ‖z‖ ≤ ‖z - q‖ + ‖q‖ := by
      calc ‖z‖ = ‖(z - q) + q‖ := by ring_nf
        _ ≤ ‖z - q‖ + ‖q‖ := norm_add_le _ _
    linarith only [h2, hz, hq]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hϱ ?_ (fun z hz => hb z (hcl z (sphere_subset_closedBall hz)))
  refine (hd.mono ?_).diffContOnCl
  rw [closure_ball q hϱ.ne']
  intro z hz
  rw [mem_ball_zero_iff]
  linarith only [hcl z hz, hϱ]

/-- The explicit derivative of `remH`. -/
def remHd (σ : ℝ) (Rev Qodd : ℂ → ℂ) (s : ℂ) : ℂ :=
  (2 * s * Rev (s ^ 2) + (s ^ 2 + (σ : ℂ) ^ 2) * (deriv Rev (s ^ 2) * (2 * s)) + Complex.I * Qodd (s ^ 2) +
      Complex.I * s * (deriv Qodd (s ^ 2) * (2 * s))) * sqrtInvDown σ s +
    ((s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)) * sqrtInvDownD σ s

lemma hasDerivAt_remH {σ : ℝ} {Rev Qodd : ℂ → ℂ} {s : ℂ} (hR : DifferentiableAt ℂ Rev (s ^ 2))
    (hQ : DifferentiableAt ℂ Qodd (s ^ 2)) (hs : (σ : ℂ) - Complex.I * s ∈ Complex.slitPlane) :
    HasDerivAt (remH σ Rev Qodd) (remHd σ Rev Qodd s) s := by
  have hsq : HasDerivAt (fun s : ℂ => s ^ 2) (2 * s) s := by
    have := hasDerivAt_pow 2 s
    refine this.congr_deriv ?_
    simp
  have hR' : HasDerivAt (fun s : ℂ => Rev (s ^ 2)) (deriv Rev (s ^ 2) * (2 * s)) s := by
    have h0 : HasDerivAt Rev (deriv Rev (s ^ 2)) ((fun s : ℂ => s ^ 2) s) := hR.hasDerivAt
    exact HasDerivAt.comp (h := fun s : ℂ => s ^ 2) s h0 hsq
  have hQ' : HasDerivAt (fun s : ℂ => Qodd (s ^ 2)) (deriv Qodd (s ^ 2) * (2 * s)) s := by
    have h0 : HasDerivAt Qodd (deriv Qodd (s ^ 2)) ((fun s : ℂ => s ^ 2) s) := hQ.hasDerivAt
    exact HasDerivAt.comp (h := fun s : ℂ => s ^ 2) s h0 hsq
  have hA1 := (hsq.add_const ((σ : ℂ) ^ 2)).mul hR'
  have hA2 := (((hasDerivAt_id s).const_mul Complex.I)).mul hQ'
  have hA := (hA1.add hA2).mul (hasDerivAt_sqrtInvDown hs)
  have e : remH σ Rev Qodd = (((fun x : ℂ => x ^ 2 + (σ : ℂ) ^ 2) * fun s => Rev (s ^ 2)) +
      (fun y : ℂ => Complex.I * id y) * fun s => Qodd (s ^ 2)) * sqrtInvDown σ := by
    funext t; simp [remH, Pi.mul_apply, Pi.add_apply]
  rw [e]
  refine hA.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, id, remHd]
  ring

/-- A holomorphy set for `remH`: `‖s²‖ < 3ϱ` and the cut avoided. -/
def remDom (σ ϱ : ℝ) : Set ℂ := {s : ℂ | ‖s ^ 2‖ < 3 * ϱ} ∩ {s : ℂ | (σ : ℂ) - Complex.I * s ∈ Complex.slitPlane}

lemma isOpen_remDom (σ ϱ : ℝ) : IsOpen (remDom σ ϱ) := by
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact Complex.isOpen_slitPlane.preimage (by fun_prop)

lemma differentiableOn_remH {σ ϱ : ℝ} {Rev Qodd : ℂ → ℂ} (hRd : DifferentiableOn ℂ Rev (ball 0 (3 * ϱ)))
    (hQd : DifferentiableOn ℂ Qodd (ball 0 (3 * ϱ))) : DifferentiableOn ℂ (remH σ Rev Qodd) (remDom σ ϱ) := by
  intro s hs
  have hmem : s ^ 2 ∈ ball (0 : ℂ) (3 * ϱ) := by rw [mem_ball_zero_iff]; exact hs.1
  have hR := hRd.differentiableAt (isOpen_ball.mem_nhds hmem)
  have hQ := hQd.differentiableAt (isOpen_ball.mem_nhds hmem)
  exact (hasDerivAt_remH hR hQ hs.2).differentiableAt.differentiableWithinAt

lemma deriv_remH {σ ϱ : ℝ} {Rev Qodd : ℂ → ℂ} (hRd : DifferentiableOn ℂ Rev (ball 0 (3 * ϱ)))
    (hQd : DifferentiableOn ℂ Qodd (ball 0 (3 * ϱ))) {s : ℂ} (hs : s ∈ remDom σ ϱ) :
    deriv (remH σ Rev Qodd) s = remHd σ Rev Qodd s := by
  have hmem : s ^ 2 ∈ ball (0 : ℂ) (3 * ϱ) := by rw [mem_ball_zero_iff]; exact hs.1
  exact (hasDerivAt_remH (hRd.differentiableAt (isOpen_ball.mem_nhds hmem))
    (hQd.differentiableAt (isOpen_ball.mem_nhds hmem)) hs.2).deriv

/-- The constant of `remH_bounds`. -/
def remHK (ϱ MR MQ Λ : ℝ) : ℝ :=
  2 * Λ * MR + 2 * Λ ^ 3 * MR / ϱ + MQ + 2 * Λ ^ 2 * MQ / ϱ + (Λ * MR + MQ) / 2 + Λ * (Λ * MR + MQ)

lemma norm_le_norm_add_I_mul {σ : ℝ} (hσ : 0 ≤ σ) {s : ℂ} (hs : 0 ≤ s.im) :
    ‖s‖ ≤ ‖s + Complex.I * (σ : ℂ)‖ ∧ ‖s - Complex.I * (σ : ℂ)‖ ≤ ‖s + Complex.I * (σ : ℂ)‖ := by
  have h1 : ‖s + Complex.I * (σ : ℂ)‖ ^ 2 = s.re ^ 2 + (s.im + σ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : ‖s - Complex.I * (σ : ℂ)‖ ^ 2 = s.re ^ 2 + (s.im - σ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h3 : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hσs : 0 ≤ s.im * σ := mul_nonneg hs hσ
  refine ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_,
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_⟩
  · rw [h1, h3]; nlinarith only [hσs, sq_nonneg σ]
  · rw [h1, h2]; nlinarith only [hσs]

/-- **Bounds for the remainder amplitude and its derivative** on `Im s ≥ h`.  Class: proved. -/
theorem remH_bounds {σ ϱ MR MQ Λ h : ℝ} {Rev Qodd : ℂ → ℂ} (hϱ : 0 < ϱ)
    (hRd : DifferentiableOn ℂ Rev (ball 0 (3 * ϱ))) (hQd : DifferentiableOn ℂ Qodd (ball 0 (3 * ϱ)))
    (hRb : ∀ q : ℂ, ‖q‖ ≤ 2 * ϱ → ‖Rev q‖ ≤ MR) (hQb : ∀ q : ℂ, ‖q‖ ≤ 2 * ϱ → ‖Qodd q‖ ≤ MQ)
    (hσ : 0 ≤ σ) (hh : 0 < h) {s : ℂ} (hs : h ≤ s.im) (hs2 : ‖s ^ 2‖ ≤ ϱ) (hΛ : ‖s‖ + σ ≤ Λ) :
    s ∈ remDom σ ϱ ∧ ‖remH σ Rev Qodd s‖ ≤ remHK ϱ MR MQ Λ * h ^ (-(1 : ℝ) / 2) ∧
      ‖deriv (remH σ Rev Qodd) s‖ ≤ remHK ϱ MR MQ Λ * h ^ (-(1 : ℝ) / 2) := by
  have hslit : (σ : ℂ) - Complex.I * s ∈ Complex.slitPlane := by
    left
    have : ((σ : ℂ) - Complex.I * s).re = σ + s.im := by simp
    rw [this]; linarith only [hσ, hs, hh]
  have hdom : s ∈ remDom σ ϱ := ⟨by show ‖s ^ 2‖ < 3 * ϱ; linarith only [hs2, hϱ], hslit⟩
  refine ⟨hdom, ?_⟩
  set N : ℝ := ‖s + Complex.I * (σ : ℂ)‖ with hN
  have him : 0 ≤ s.im := hh.le.trans hs
  obtain ⟨hNs, hNs'⟩ := norm_le_norm_add_I_mul hσ him
  have hNh : h ≤ N := by
    have := Complex.abs_im_le_norm (s + Complex.I * (σ : ℂ))
    have e : (s + Complex.I * (σ : ℂ)).im = s.im + σ := by simp
    rw [e, abs_of_nonneg (by linarith only [him, hσ])] at this
    linarith only [this, hs, hσ]
  have hNΛ : N ≤ Λ := by
    have : N ≤ ‖s‖ + ‖Complex.I * (σ : ℂ)‖ := norm_add_le _ _
    have e : ‖Complex.I * (σ : ℂ)‖ = σ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hσ]
    linarith only [this, e, hΛ]
  have hN0 : 0 < N := hh.trans_le hNh
  have hs_le : ‖s‖ ≤ Λ := hNs.trans hNΛ
  have hMR : 0 ≤ MR := (norm_nonneg _).trans (hRb 0 (by simpa using by linarith only [hϱ]))
  have hMQ : 0 ≤ MQ := (norm_nonneg _).trans (hQb 0 (by simpa using by linarith only [hϱ]))
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans hs_le
  have hq : ‖s ^ 2‖ ≤ 2 * ϱ := by linarith only [hs2, hϱ]
  have nR := hRb _ hq
  have nQ := hQb _ hq
  have dR := norm_deriv_le_cauchy hϱ hRd hRb hs2
  have dQ := norm_deriv_le_cauchy hϱ hQd hQb hs2
  -- the modulus identities
  have hg : ‖sqrtInvDown σ s‖ = N ^ (-(1 : ℝ) / 2) := by rw [norm_sqrtInvDown, norm_sigma_sub_I_mul]
  have hg' : ‖sqrtInvDownD σ s‖ = (1 / 2) * (N ^ (-(1 : ℝ) / 2) * N⁻¹) := by
    rw [norm_sqrtInvDownD, norm_sigma_sub_I_mul, ← Real.rpow_neg_one N, ← Real.rpow_add hN0]
    congr 2; norm_num
  have hu0 : 0 ≤ N ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hN0.le _
  have hu : N ^ (-(1 : ℝ) / 2) ≤ h ^ (-(1 : ℝ) / 2) := Real.rpow_le_rpow_of_nonpos hh hNh (by norm_num)
  have hw0 : 0 ≤ h ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hh.le _
  -- `s² + σ² = (s - iσ)(s + iσ)`
  have hfac : ‖s ^ 2 + (σ : ℂ) ^ 2‖ ≤ N ^ 2 := by
    have : s ^ 2 + (σ : ℂ) ^ 2 = (s - Complex.I * (σ : ℂ)) * (s + Complex.I * (σ : ℂ)) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this, norm_mul, sq]
    exact mul_le_mul hNs' le_rfl (norm_nonneg _) hN0.le
  have hsN : ‖Complex.I * s‖ ≤ N := by rw [norm_mul, Complex.norm_I, one_mul]; exact hNs
  -- the amplitude `A`
  have hA : ‖(s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)‖ ≤ N ^ 2 * MR + N * MQ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul hfac nR (norm_nonneg _) (by positivity)
    · rw [norm_mul]; exact mul_le_mul hsN nQ (norm_nonneg _) hN0.le
  have hK0 : N ^ 2 * MR + N * MQ ≤ Λ * (Λ * MR + MQ) := by
    have h1 : N ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hN0.le hNΛ 2
    nlinarith only [mul_le_mul_of_nonneg_right h1 hMR, mul_le_mul_of_nonneg_right hNΛ hMQ]
  refine ⟨?_, ?_⟩
  · -- the value
    unfold remH
    rw [norm_mul, hg]
    calc ‖(s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)‖ * N ^ (-(1 : ℝ) / 2)
        ≤ (Λ * (Λ * MR + MQ)) * h ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (hA.trans hK0) hu hu0 (by positivity)
      _ ≤ remHK ϱ MR MQ Λ * h ^ (-(1 : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hw0
          unfold remHK
          have a1 : 0 ≤ 2 * Λ * MR := by positivity
          have a2 : 0 ≤ 2 * Λ ^ 3 * MR / ϱ := by positivity
          have a3 : 0 ≤ 2 * Λ ^ 2 * MQ / ϱ := by positivity
          have a4 : 0 ≤ (Λ * MR + MQ) / 2 := by positivity
          linarith only [a1, a2, a3, a4, hMQ]
  · -- the derivative
    rw [deriv_remH hRd hQd hdom]
    unfold remHd
    have hd1 : ‖2 * s * Rev (s ^ 2) + (s ^ 2 + (σ : ℂ) ^ 2) * (deriv Rev (s ^ 2) * (2 * s)) + Complex.I * Qodd (s ^ 2) +
        Complex.I * s * (deriv Qodd (s ^ 2) * (2 * s))‖ ≤
        2 * Λ * MR + 2 * Λ ^ 3 * MR / ϱ + MQ + 2 * Λ ^ 2 * MQ / ϱ := by
      have t1 : ‖2 * s * Rev (s ^ 2)‖ ≤ 2 * Λ * MR := by
        rw [norm_mul, norm_mul]; simp only [Complex.norm_ofNat]
        exact mul_le_mul (by linarith only [hs_le]) nR (norm_nonneg _) (by positivity)
      have t2 : ‖(s ^ 2 + (σ : ℂ) ^ 2) * (deriv Rev (s ^ 2) * (2 * s))‖ ≤ 2 * Λ ^ 3 * MR / ϱ := by
        rw [norm_mul, norm_mul, norm_mul]; simp only [Complex.norm_ofNat]
        have h1 : ‖s ^ 2 + (σ : ℂ) ^ 2‖ ≤ Λ ^ 2 := hfac.trans (pow_le_pow_left₀ hN0.le hNΛ 2)
        calc ‖s ^ 2 + (σ : ℂ) ^ 2‖ * (‖deriv Rev (s ^ 2)‖ * (2 * ‖s‖)) ≤ Λ ^ 2 * ((MR / ϱ) * (2 * Λ)) :=
              mul_le_mul h1 (mul_le_mul dR (by linarith only [hs_le]) (by positivity) (by positivity))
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
      _ ≤ (2 * Λ * MR + 2 * Λ ^ 3 * MR / ϱ + MQ + 2 * Λ ^ 2 * MQ / ϱ) * h ^ (-(1 : ℝ) / 2) +
          (Λ * MR + MQ) / 2 * h ^ (-(1 : ℝ) / 2) := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, hg]
            exact mul_le_mul hd1 hu hu0 (by positivity)
          · rw [norm_mul, hg']
            have hAN : ‖(s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)‖ * N⁻¹ ≤ Λ * MR + MQ := by
              rw [← div_eq_mul_inv, div_le_iff₀ hN0]
              have : N ^ 2 * MR + N * MQ = (N * MR + MQ) * N := by ring
              have h2 : (N * MR + MQ) ≤ Λ * MR + MQ := by nlinarith only [mul_le_mul_of_nonneg_right hNΛ hMR]
              nlinarith only [hA, this, mul_le_mul_of_nonneg_right h2 hN0.le]
            calc ‖(s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)‖ *
                  (1 / 2 * (N ^ (-(1 : ℝ) / 2) * N⁻¹))
                = (1 / 2) * (N ^ (-(1 : ℝ) / 2) *
                    (‖(s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * Qodd (s ^ 2)‖ * N⁻¹)) := by ring
              _ ≤ (1 / 2) * (h ^ (-(1 : ℝ) / 2) * (Λ * MR + MQ)) := by
                  gcongr
              _ = (Λ * MR + MQ) / 2 * h ^ (-(1 : ℝ) / 2) := by ring
      _ ≤ remHK ϱ MR MQ Λ * h ^ (-(1 : ℝ) / 2) := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ hw0
          unfold remHK
          have a1 : 0 ≤ Λ * (Λ * MR + MQ) := by positivity
          linarith only [a1]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.remH_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remH_bounds

end

end FormalResearch.ModularBootstrap.FiveTerm
