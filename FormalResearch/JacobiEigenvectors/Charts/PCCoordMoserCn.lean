module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTJointC
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordFlowCn
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordMoser

/-!
# Paper J, WP4: Arbitrary-Order `JointC ... n` Soft-Edge Moser Coordinate (`thm:smo-MPS`)

Upgrades `exists_moser_pc_coord` (`Charts/PCCoordMoser.lean`) from `C^3` to arbitrary order `n ≥ 3`
with full `JointC (KP ×ˢ Icc (-α1) α1) (-R1) R1 n` regularity (joint continuity of all `t`-derivatives
up to order `n`), using:
1. `wt_transport_solve_JointC` (`Charts/PCCoordWTJointC.lean`) at `λ = 3` and order `n` (`q = n + 2`);
2. `flow1D_time1_JointC` (`Charts/PCCoordFlowCn.lean`) for `Φ(1, ·) ∈ JointC ... n`;
3. `JointC.inv1D` (`Charts/PCCoordAnalytic.lean`) for `φ = Φ(1, ·)⁻¹ ∈ JointC ... n`;
4. rescaling `ζ = √(2 Kbar) * φ`, `μ₀ = α * Kbar / 2`, and the exact Moser conservation law.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FormalResearch.JacobiEigenvectors.Charts

/-- Moser conservation law along a non-turning-point trajectory:
`√|Φ(1)^2 - α| * K(Φ(1)) * J(1) = √|y0^2 - α| * Kbar`. -/
private lemma moser_conservation_off_turn' {r0 α Kbar : ℝ} (hr0 : 0 < r0)
    {K b : ℝ → ℝ} {Φ : ℝ → ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hK_cd : ContDiffOn ℝ 1 K (Icc (-r0) r0))
    (hb_cd : ContDiffOn ℝ 1 b (Icc (-r0) r0))
    (hD_pos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r0) r0, 0 < (1 - s) * Kbar + s * K y)
    (hb_ode : ∀ y ∈ Icc (-r0) r0, (y ^ 2 - α) * derivWithin b (Icc (-r0) r0) y + 3 * y * b y = Kbar - K y)
    (hΦ_mem : ∀ s ∈ Icc (0 : ℝ) 1, Φ s ∈ Icc (-r0) r0)
    (hΦ_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ
      ((Φ s ^ 2 - α) * b (Φ s) / ((1 - s) * Kbar + s * K (Φ s))) (Icc 0 1) s)
    (hv1_cont : ContinuousOn (fun τ => derivWithin (fun y => (y ^ 2 - α) * b y / ((1 - τ) * Kbar + τ * K y))
      (Icc (-r0) r0) (Φ τ)) (Icc 0 1))
    (hσ_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < σ * (Φ s ^ 2 - α)) :
    Real.sqrt |Φ 1 ^ 2 - α| * K (Φ 1) *
        Real.exp (∫ τ in (0 : ℝ)..1, derivWithin (fun y => (y ^ 2 - α) * b y / ((1 - τ) * Kbar + τ * K y))
          (Icc (-r0) r0) (Φ τ)) =
      Real.sqrt |Φ 0 ^ 2 - α| * Kbar := by
  have hudr0 : UniqueDiffOn ℝ (Icc (-r0) r0) := uniqueDiffOn_Icc (by linarith only [hr0])
  set D : ℝ → ℝ → ℝ := fun s y => (1 - s) * Kbar + s * K y
  set v : ℝ → ℝ → ℝ := fun s y => (y ^ 2 - α) * b y / D s y
  set J : ℝ → ℝ := fun s => Real.exp (∫ τ in (0 : ℝ)..s, derivWithin (v τ) (Icc (-r0) r0) (Φ τ))
  set M_fn : ℝ → ℝ := fun s => Real.sqrt (σ * (Φ s ^ 2 - α)) * D s (Φ s) * J s
  have hM_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt M_fn 0 (Icc 0 1) s := by
    intro s hs
    set y := Φ s
    have hy_r0 : y ∈ Icc (-r0) r0 := hΦ_mem s hs
    have hDs_pos : D s y ≠ 0 := (hD_pos s hs y hy_r0).ne'
    have hpos_s : 0 < σ * (y ^ 2 - α) := hσ_pos s hs
    have hΦs_d := hΦ_d s hs
    have hrad_d : HasDerivWithinAt (fun t => Real.sqrt (σ * (Φ t ^ 2 - α)))
        (σ * (2 * y * v s y) / (2 * Real.sqrt (σ * (y ^ 2 - α)))) (Icc 0 1) s := by
      have h1 := ((hΦs_d.pow 2).sub_const α).const_mul σ
      have h2 := (Real.hasDerivAt_sqrt hpos_s.ne').comp_hasDerivWithinAt s h1
      refine h2.congr_deriv ?_
      rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one]; ring
    have hKs_d : HasDerivWithinAt (fun t => K (Φ t)) (derivWithin K (Icc (-r0) r0) y * v s y) (Icc 0 1) s :=
      (hK_cd.differentiableOn one_ne_zero y hy_r0).hasDerivWithinAt.comp s hΦs_d hΦ_mem
    have hD_d : HasDerivWithinAt (fun t => D t (Φ t))
        (K y - Kbar + s * (derivWithin K (Icc (-r0) r0) y * v s y)) (Icc 0 1) s := by
      have h1 := ((hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (1 : ℝ)).sub (hasDerivWithinAt_id s (Icc (0 : ℝ) 1))).mul_const Kbar
      have h2 := (hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).mul hKs_d
      exact (h1.add h2).congr_deriv (by dsimp only [id_eq, y]; ring)
    have hJ_d : HasDerivWithinAt J (derivWithin (v s) (Icc (-r0) r0) y * J s) (Icc 0 1) s :=
      (hasDerivWithinAt_integral_right_Icc (left_mem_Icc.mpr zero_le_one) hv1_cont hs).exp.congr_deriv (by ring)
    have hdv_id : D s y * derivWithin (v s) (Icc (-r0) r0) y + s * derivWithin K (Icc (-r0) r0) y * v s y =
        2 * y * b y + (y ^ 2 - α) * derivWithin b (Icc (-r0) r0) y := by
      have hbd := (hb_cd.differentiableOn one_ne_zero y hy_r0).hasDerivWithinAt
      have hqd : HasDerivWithinAt (fun w : ℝ => w ^ 2 - α) (2 * y) (Icc (-r0) r0) y := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using ((hasDerivAt_pow 2 y).sub_const α).hasDerivWithinAt (s := Icc (-r0) r0)
      have hKd := (hK_cd.differentiableOn one_ne_zero y hy_r0).hasDerivWithinAt
      have hDd : HasDerivWithinAt (D s) (s * derivWithin K (Icc (-r0) r0) y) (Icc (-r0) r0) y :=
        (hKd.const_mul s).const_add ((1 - s) * Kbar)
      have hvd : HasDerivWithinAt (v s)
          (((2 * y * b y + (y ^ 2 - α) * derivWithin b (Icc (-r0) r0) y) * D s y -
            ((y ^ 2 - α) * b y) * (s * derivWithin K (Icc (-r0) r0) y)) / D s y ^ 2) (Icc (-r0) r0) y :=
        (hqd.mul hbd).div hDd hDs_pos
      rw [hvd.derivWithin (hudr0 y hy_r0)]
      dsimp only [v]; field_simp [hDs_pos]; ring
    have hode := hb_ode y hy_r0
    refine ((hrad_d.mul hD_d).mul hJ_d).congr_deriv ?_
    have hrt_pos : 0 < Real.sqrt (σ * (y ^ 2 - α)) := Real.sqrt_pos.mpr hpos_s
    have hrt_sq : Real.sqrt (σ * (y ^ 2 - α)) ^ 2 = σ * (y ^ 2 - α) := Real.sq_sqrt hpos_s.le
    have hvy : v s y * D s y = (y ^ 2 - α) * b y := div_mul_cancel₀ _ hDs_pos
    have hgoal_num :
        σ * (2 * y * v s y) * D s y +
        2 * (σ * (y ^ 2 - α)) * (K y - Kbar + s * (derivWithin K (Icc (-r0) r0) y * v s y)) +
        2 * (σ * (y ^ 2 - α)) * (D s y * derivWithin (v s) (Icc (-r0) r0) y) = 0 := by
      have h1 : σ * (2 * y * v s y) * D s y = 2 * σ * (y ^ 2 - α) * (y * b y) := by
        calc σ * (2 * y * v s y) * D s y = 2 * σ * y * (v s y * D s y) := by ring
          _ = 2 * σ * y * ((y ^ 2 - α) * b y) := by rw [hvy]
          _ = 2 * σ * (y ^ 2 - α) * (y * b y) := by ring
      rw [h1]
      have h2 : K y - Kbar + s * (derivWithin K (Icc (-r0) r0) y * v s y) +
          D s y * derivWithin (v s) (Icc (-r0) r0) y + y * b y = 0 := by
        linarith only [hdv_id, hode]
      have hfac : 2 * σ * (y ^ 2 - α) * (y * b y) +
          2 * (σ * (y ^ 2 - α)) * (K y - Kbar + s * (derivWithin K (Icc (-r0) r0) y * v s y)) +
          2 * (σ * (y ^ 2 - α)) * (D s y * derivWithin (v s) (Icc (-r0) r0) y) =
          2 * σ * (y ^ 2 - α) * (K y - Kbar + s * (derivWithin K (Icc (-r0) r0) y * v s y) +
            D s y * derivWithin (v s) (Icc (-r0) r0) y + y * b y) := by ring
      rw [hfac, h2, mul_zero]
    have hstep :
        (σ * (2 * y * v s y) * D s y +
          2 * Real.sqrt (σ * (y ^ 2 - α)) ^ 2 *
            (K y - Kbar + s * (derivWithin K (Icc (-r0) r0) y * v s y)) +
          2 * Real.sqrt (σ * (y ^ 2 - α)) ^ 2 * (D s y * derivWithin (v s) (Icc (-r0) r0) y)) = 0 := by
      rw [hrt_sq]; exact hgoal_num
    dsimp only [Pi.mul_apply]
    field_simp [hrt_pos.ne']
    have hstep' :
        J s * (σ * y * v s y * D s y +
          Real.sqrt (σ * (y ^ 2 - α)) * Real.sqrt (σ * (y ^ 2 - α)) *
            (K y - Kbar + v s y * s * derivWithin K (Icc (-r0) r0) y) +
          Real.sqrt (σ * (y ^ 2 - α)) * (Real.sqrt (σ * (y ^ 2 - α)) * D s y) *
            derivWithin (v s) (Icc (-r0) r0) y) = 0 := by
      have hhalf :
          2 * (σ * y * v s y * D s y +
            Real.sqrt (σ * (y ^ 2 - α)) * Real.sqrt (σ * (y ^ 2 - α)) *
              (K y - Kbar + v s y * s * derivWithin K (Icc (-r0) r0) y) +
            Real.sqrt (σ * (y ^ 2 - α)) * (Real.sqrt (σ * (y ^ 2 - α)) * D s y) *
              derivWithin (v s) (Icc (-r0) r0) y) =
          σ * (2 * y * v s y) * D s y +
            2 * Real.sqrt (σ * (y ^ 2 - α)) ^ 2 *
              (K y - Kbar + s * (derivWithin K (Icc (-r0) r0) y * v s y)) +
            2 * Real.sqrt (σ * (y ^ 2 - α)) ^ 2 * (D s y * derivWithin (v s) (Icc (-r0) r0) y) := by ring
      have hzero :
          σ * y * v s y * D s y +
            Real.sqrt (σ * (y ^ 2 - α)) * Real.sqrt (σ * (y ^ 2 - α)) *
              (K y - Kbar + v s y * s * derivWithin K (Icc (-r0) r0) y) +
            Real.sqrt (σ * (y ^ 2 - α)) * (Real.sqrt (σ * (y ^ 2 - α)) * D s y) *
              derivWithin (v s) (Icc (-r0) r0) y = 0 := by linarith only [hhalf, hstep]
      rw [hzero, mul_zero]
    rw [mul_zero]; convert hstep' using 1; ring
  have hconst : M_fn 1 = M_fn 0 :=
    Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (0 : ℝ) 1)
      (fun s hs => (hM_d s hs).differentiableWithinAt)
      (fun s hs => by
        have := (hM_d s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
        simpa using this)
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have hσ_abs : ∀ s ∈ Icc (0 : ℝ) 1, σ * (Φ s ^ 2 - α) = |Φ s ^ 2 - α| := by
    intro s hs
    have hpos := hσ_pos s hs
    rcases hσ with rfl | rfl
    · rw [one_mul] at hpos ⊢; exact (abs_of_pos hpos).symm
    · rw [neg_one_mul] at hpos ⊢; rw [abs_of_neg (by linarith only [hpos])]
  have h1 := hσ_abs 1 (right_mem_Icc.mpr zero_le_one)
  have h0 := hσ_abs 0 (left_mem_Icc.mpr zero_le_one)
  dsimp only [M_fn, D, J] at hconst
  rw [h1, h0, intervalIntegral.integral_same, Real.exp_zero, mul_one] at hconst
  simpa only [sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero] using hconst

set_option maxHeartbeats 800000 in
/-- **Soft-Edge Moser Parabolic-Cylinder Coordinate (`thm:smo-MPS`) at arbitrary order `n ≥ 3`
with full `JointC ... n` regularity**:
from a compact parameter set `KP` and a positive weight `K ∈ JointC (KP ×ˢ Icc (-α0) α0) (-R0) R0 (n + 2)`
with `α`-derivative `Kα`, constructs `(μ₀, ζ)` with `ζ ∈ JointC (KP ×ˢ Icc (-α1) α1) (-R1) R1 n`,
all bounds and exact pullback / sign / turning-point identities. -/
theorem exists_moser_pc_coord_JointC {P : Type*} [TopologicalSpace P] {KP : Set P} (hKP : IsCompact KP)
    {R0 α0 k_lo M Mα : ℝ} (hR0 : 0 < R0) (hα0 : 0 < α0) (hk_lo : 0 < k_lo) (hM : 0 ≤ M) (hMα : 0 ≤ Mα)
    (h4α0 : 4 * α0 ≤ R0 ^ 2) {n : ℕ} (hn3 : 3 ≤ n) {K Kα : P → ℝ → ℝ → ℝ}
    (hK_lo : ∀ μ ∈ KP, ∀ α ∈ Icc (-α0) α0, ∀ t ∈ Icc (-R0) R0, k_lo ≤ K μ α t)
    (hK_J : JointC (KP ×ˢ Icc (-α0) α0) (-R0) R0 (n + 2) (fun p t => K p.1 p.2 t))
    (hK_bd : ∀ μ ∈ KP, ∀ α ∈ Icc (-α0) α0, ∀ j ≤ n + 2, ∀ t ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (K μ α) (Icc (-R0) R0) t| ≤ M)
    (hKα_cd : ∀ μ ∈ KP, ∀ α ∈ Icc (-α0) α0, ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Kα μ α) (Icc (-R0) R0))
    (hKα_bd : ∀ μ ∈ KP, ∀ α ∈ Icc (-α0) α0, ∀ j ≤ n + 2, ∀ t ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (Kα μ α) (Icc (-R0) R0) t| ≤ Mα)
    (hKα_cont : ContinuousOn (fun p : P × ℝ × ℝ => Kα p.1 p.2.1 p.2.2) (KP ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hK_dα : ∀ μ ∈ KP, ∀ α ∈ Icc (-α0) α0, ∀ t ∈ Icc (-R0) R0,
      HasDerivWithinAt (fun β => K μ β t) (Kα μ α t) (Icc (-α0) α0) α)
    (hK0_dα : ∀ μ ∈ KP, ∀ j < n + 2, ∀ α ∈ Icc (-α0) α0,
      HasDerivWithinAt (fun β => iteratedDerivWithin j (K μ β) (Icc (-R0) R0) 0)
        (iteratedDerivWithin j (Kα μ α) (Icc (-R0) R0) 0) (Icc (-α0) α0) α)
    (hKα0_cont : ∀ j < n + 2, ContinuousOn (fun p : P × ℝ => iteratedDerivWithin j (Kα p.1 p.2) (Icc (-R0) R0) 0)
      (KP ×ˢ Icc (-α0) α0)) :
    ∃ (R1 α1 c_lo C_ζ C_Z C_μ C_μ' : ℝ) (μ₀ : P → ℝ → ℝ) (ζ : P → ℝ → ℝ → ℝ),
      0 < R1 ∧ R1 ≤ R0 ∧ 0 < α1 ∧ α1 ≤ α0 ∧ 8 * α1 ≤ R1 ^ 2 ∧
      0 < c_lo ∧ 0 ≤ C_ζ ∧ 0 < C_Z ∧ 0 ≤ C_μ ∧ 0 ≤ C_μ' ∧
      (∀ μ ∈ KP, μ₀ μ 0 = 0) ∧
      (∀ μ ∈ KP, ContDiffOn ℝ 1 (μ₀ μ) (Icc (-α1) α1)) ∧
      (∀ μ ∈ KP, derivWithin (μ₀ μ) (Icc (-α1) α1) 0 = K μ 0 0 / 2) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, k_lo / 4 ≤ derivWithin (μ₀ μ) (Icc (-α1) α1) α) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, |μ₀ μ α| ≤ C_μ ∧ |derivWithin (μ₀ μ) (Icc (-α1) α1) α| ≤ C_μ') ∧
      ContinuousOn (fun p : P × ℝ => μ₀ p.1 p.2) (KP ×ˢ Icc (-α1) α1) ∧
      JointC (KP ×ˢ Icc (-α1) α1) (-R1) R1 n (fun p t => ζ p.1 p.2 t) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ t ∈ Icc (-R1) R1, c_lo ≤ derivWithin (ζ μ α) (Icc (-R1) R1) t) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ i ≤ n, ∀ t ∈ Icc (-R1) R1,
        |iteratedDerivWithin i (ζ μ α) (Icc (-R1) R1) t| ≤ C_ζ) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, |ζ μ α 0| ≤ C_Z * |α|) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ t ∈ Icc (-R1) R1,
        (1 / 2) * Real.sqrt |ζ μ α t ^ 2 - 4 * μ₀ μ α| * derivWithin (ζ μ α) (Icc (-R1) R1) t =
          Real.sqrt |t ^ 2 - α| * K μ α t) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ t ∈ Icc (-R1) R1,
        0 ≤ (ζ μ α t ^ 2 - 4 * μ₀ μ α) * (t ^ 2 - α) ∧ (ζ μ α t ^ 2 = 4 * μ₀ μ α ↔ t ^ 2 = α)) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc 0 α1,
        ζ μ α (Real.sqrt α) = 2 * Real.sqrt (μ₀ μ α) ∧
        ζ μ α (-Real.sqrt α) = -2 * Real.sqrt (μ₀ μ α)) ∧
      (∀ μ α, μ₀ μ α = -(α / 2) * wtObs 3 R0 (n + 2) (fun y => -K μ α y) α) := by
  have hR0_lt : -R0 < R0 := by linarith only [hR0]
  -- Step 1: Solve `λ = 3` weighted transport for `g = -K` via `wt_transport_solve_JointC`
  obtain ⟨c, b, Cc, Cc', Cb, hCc_nn, hCc'_nn, hCb_nn, hb_J, hc_C1, hb_ode, hc_bd, hc'_bd, hb_bd, hc_cont, hc0, hc_eq⟩ :=
    wt_transport_solve_JointC (lam := 3) (R0 := R0) (α0 := α0) (M := M) (Mα := Mα)
      (by norm_num) hR0 hα0 hM hMα h4α0 (m := n) (by omega)
      (g := fun μ α => -(K μ α)) (gα := fun μ α => -(Kα μ α))
      (hK_J.neg hR0_lt)
      (fun μ hμ α hα j hj t ht => by
        change |iteratedDerivWithin j (fun y => -K μ α y) (Icc (-R0) R0) t| ≤ M
        rw [iteratedDerivWithin_fun_neg, abs_neg]; exact hK_bd μ hμ α hα j hj t ht)
      (fun μ hμ α hα => (hKα_cd μ hμ α hα).neg)
      (fun μ hμ α hα j hj t ht => by
        change |iteratedDerivWithin j (fun y => -Kα μ α y) (Icc (-R0) R0) t| ≤ Mα
        rw [iteratedDerivWithin_fun_neg, abs_neg]; exact hKα_bd μ hμ α hα j hj t ht)
      hKα_cont.neg
      (fun μ hμ α hα t ht => (hK_dα μ hμ α hα t ht).neg)
      (fun μ hμ j hj α hα => by
        have h1 := (hK0_dα μ hμ j hj α hα).neg
        have heq : (fun β => iteratedDerivWithin j (-(K μ β)) (Icc (-R0) R0) 0) =
            fun β => -iteratedDerivWithin j (K μ β) (Icc (-R0) R0) 0 := by
          ext β
          change iteratedDerivWithin j (fun z => -K μ β z) (Icc (-R0) R0) 0 = _
          exact iteratedDerivWithin_fun_neg (K μ β)
        have heqα : iteratedDerivWithin j (-(Kα μ α)) (Icc (-R0) R0) 0 =
            -iteratedDerivWithin j (Kα μ α) (Icc (-R0) R0) 0 := by
          change iteratedDerivWithin j (fun z => -Kα μ α z) (Icc (-R0) R0) 0 = _
          exact iteratedDerivWithin_fun_neg (Kα μ α)
        rw [heq, heqα]
        exact h1)
      (fun j hj => (hKα0_cont j hj).neg.congr fun p _ => by
        dsimp only [Pi.neg_apply]
        change iteratedDerivWithin j (fun z => -Kα p.1 p.2 z) (Icc (-R0) R0) 0 = _
        exact iteratedDerivWithin_fun_neg (Kα p.1 p.2))
  set Kbar : P → ℝ → ℝ := fun μ α => -c μ α
  set r0 : ℝ := min R0 (min 1 (k_lo / (32 * (Cb + 1))))
  have hr0 : 0 < r0 := lt_min hR0 (lt_min one_pos (by positivity))
  have hr0_lt : -r0 < r0 := by linarith only [hr0]
  have hr0_R0 : r0 ≤ R0 := min_le_left _ _
  have hr0_k : r0 ≤ k_lo / (32 * (Cb + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  set r : ℝ := r0 / 2
  set R1 : ℝ := r0 / 4
  have hr : 0 < r := by dsimp only [r]; linarith only [hr0]
  have hr_lt : -r < r := by linarith only [hr]
  have hR1 : 0 < R1 := by dsimp only [R1]; linarith only [hr0]
  have hR1_lt : -R1 < R1 := by linarith only [hR1]
  have hR1_R0 : R1 ≤ R0 := by dsimp only [R1]; linarith only [hr0, hr0_R0]
  set α1 : ℝ := min α0 (min (k_lo / (4 * (Cc' + 1))) (r0 ^ 2 / 128))
  have hα1 : 0 < α1 := lt_min hα0 (lt_min (by positivity) (by positivity))
  have hα1_α0 : α1 ≤ α0 := min_le_left _ _
  have hα1_k : α1 ≤ k_lo / (4 * (Cc' + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hα1_r0 : α1 ≤ r0 ^ 2 / 128 := (min_le_right _ _).trans (min_le_right _ _)
  have h8α1 : 8 * α1 ≤ R1 ^ 2 := by dsimp only [R1]; nlinarith only [hα1_r0]
  have hsubR : Icc (-r0) r0 ⊆ Icc (-R0) R0 := Icc_subset_Icc (by linarith only [hr0_R0]) hr0_R0
  have hsubα : Icc (-α1) α1 ⊆ Icc (-α0) α0 := Icc_subset_Icc (by linarith only [hα1_α0]) hα1_α0
  have hudα1 : UniqueDiffOn ℝ (Icc (-α1) α1) := uniqueDiffOn_Icc (by linarith only [hα1])
  set KP1 := KP ×ˢ Icc (-α1) α1
  have hKP1_comp : IsCompact KP1 := hKP.prod isCompact_Icc
  have hKP1_sub : KP1 ⊆ KP ×ˢ Icc (-α0) α0 := Set.prod_mono subset_rfl hsubα
  have hKbar_0 : ∀ μ ∈ KP, Kbar μ 0 = K μ 0 0 := fun μ hμ => by
    dsimp only [Kbar]; rw [hc0 μ hμ]; simp
  have hKbar_d : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, |derivWithin (Kbar μ) (Icc (-α1) α1) α| ≤ Cc' := by
    intro μ hμ α hα
    have hd := ((hc_C1 μ hμ).differentiableOn one_ne_zero α (hsubα hα)).hasDerivWithinAt.neg.mono hsubα
    change |derivWithin (-c μ) (Icc (-α1) α1) α| ≤ Cc'
    rw [hd.derivWithin (hudα1 α hα), abs_neg]; exact hc'_bd μ hμ α (hsubα hα)
  have hKbar_lo : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, 3 * k_lo / 4 ≤ Kbar μ α := by
    intro μ hμ α hα
    have hK0_lo : k_lo ≤ Kbar μ 0 := by
      rw [hKbar_0 μ hμ]; exact hK_lo μ hμ 0 ⟨by linarith only [hα0], hα0.le⟩ 0 ⟨by linarith only [hR0], hR0.le⟩
    have hlip := lipschitzOnWith_Icc_of_hasDerivWithinAt_le hCc'_nn
      (fun β hβ => (((hc_C1 μ hμ).mono hsubα).neg.differentiableOn one_ne_zero β hβ).hasDerivWithinAt)
      (fun β hβ => hKbar_d μ hμ β hβ)
    have hdist := hlip.dist_le_mul α hα 0 ⟨by linarith only [hα1], hα1.le⟩
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hdist
    have hCc'_le : Cc' * |α| ≤ k_lo / 4 := by
      have hpos : 0 < Cc' + 1 := by linarith only [hCc'_nn]
      have h1 : Cc' * |α| ≤ (Cc' + 1) * α1 := by nlinarith only [hCc'_nn, abs_le.mpr hα, abs_nonneg α]
      have h2 : (Cc' + 1) * α1 ≤ k_lo / 4 := by
        have := mul_le_mul_of_nonneg_left hα1_k hpos.le
        field_simp [hpos.ne'] at this; linarith only [this]
      linarith only [h1, h2]
    have habs := abs_le.mp (hdist.trans hCc'_le)
    linarith only [hK0_lo, habs.1]
  have hKbar_hi : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, |Kbar μ α| ≤ Cc := fun μ hμ α hα => by
    dsimp only [Kbar]; rw [abs_neg]; exact hc_bd μ hμ α (hsubα hα)
  set μ₀ : P → ℝ → ℝ := fun μ α => α * Kbar μ α / 2
  have hμ₀_d : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1,
      HasDerivWithinAt (μ₀ μ) ((Kbar μ α + α * derivWithin (Kbar μ) (Icc (-α1) α1) α) / 2) (Icc (-α1) α1) α := by
    intro μ hμ α hα
    have hKbd := (((hc_C1 μ hμ).mono hsubα).neg.differentiableOn one_ne_zero α hα).hasDerivWithinAt
    exact (((hasDerivWithinAt_id α (Icc (-α1) α1)).mul hKbd).div_const 2).congr_deriv (by dsimp only [id_eq]; ring)
  -- Step 2: Moser vector field `v` as `JointC (KP1 ×ˢ Icc 0 1) (-r0) r0 n`
  set D : P → ℝ → ℝ → ℝ → ℝ := fun μ α s y => (1 - s) * Kbar μ α + s * K μ α y
  set v : P → ℝ → ℝ → ℝ → ℝ := fun μ α s y => (y ^ 2 - α) * b μ α y / D μ α s y
  have hD_lo : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r0) r0,
      k_lo / 2 ≤ D μ α s y := fun μ hμ α hα s hs y hy => by
    have h1 : k_lo / 2 ≤ Kbar μ α := by linarith only [hKbar_lo μ hμ α hα, hk_lo]
    have h2 : k_lo / 2 ≤ K μ α y := by linarith only [hK_lo μ hμ α (hsubα hα) y (hsubR hy), hk_lo]
    dsimp only [D]; nlinarith only [h1, h2, hs.1, hs.2]
  have hD_hi : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r0) r0,
      D μ α s y ≤ max Cc M + 1 := fun μ hμ α hα s hs y hy => by
    have h1 : Kbar μ α ≤ max Cc M := (le_abs_self _).trans ((hKbar_hi μ hμ α hα).trans (le_max_left _ _))
    have h2' : |K μ α y| ≤ M := by
      simpa [iteratedDerivWithin_zero] using hK_bd μ hμ α (hsubα hα) 0 (Nat.zero_le _) y (hsubR hy)
    have h2 : K μ α y ≤ max Cc M := (le_abs_self _).trans (h2'.trans (le_max_right _ _))
    dsimp only [D]; nlinarith only [h1, h2, hs.1, hs.2]
  set Q := KP1 ×ˢ Icc (0 : ℝ) 1
  have hQ_comp : IsCompact Q := hKP1_comp.prod isCompact_Icc
  have hK_Q : JointC Q (-r0) r0 n (fun q y => K q.1.1 q.1.2 y) :=
    ((hK_J.of_le (by omega)).subinterval hr0_lt (by linarith only [hr0_R0]) hr0_R0).comp_param
      (continuousOn_fst (s := Q)) (fun q hq => hKP1_sub hq.1)
  have hb_Q : JointC Q (-r0) r0 n (fun q y => b q.1.1 q.1.2 y) :=
    (hb_J.subinterval hr0_lt (by linarith only [hr0_R0]) hr0_R0).comp_param
      (continuousOn_fst (s := Q)) (fun q hq => hKP1_sub hq.1)
  have hD_Q : JointC Q (-r0) r0 n (fun q y => D q.1.1 q.1.2 q.2 y) := by
    have hKbar_c : ContinuousOn (fun q : (P × ℝ) × ℝ => (1 - q.2) * Kbar q.1.1 q.1.2) Q :=
      (continuousOn_const.sub continuousOn_snd).mul
        (hc_cont.neg.comp (continuousOn_fst (s := Q)) (fun q hq => hKP1_sub hq.1))
    exact (JointC.const hr0_lt n hKbar_c).add hr0_lt ((JointC.const hr0_lt n continuousOn_snd).mul hr0_lt hK_Q)
  have hDinv_Q : JointC Q (-r0) r0 n (fun q y => (D q.1.1 q.1.2 q.2 y)⁻¹) := by
    have hlo_lt : k_lo / 2 < max Cc M + 1 + k_lo := by
      have : 0 ≤ max Cc M := le_trans hCc_nn (le_max_left _ _)
      linarith only [this, hk_lo]
    have hinv_cd : ContDiffOn ℝ (n : WithTop ℕ∞) (fun z : ℝ => z⁻¹) (Icc (k_lo / 2) (max Cc M + 1 + k_lo)) :=
      contDiffOn_id.inv fun z hz => by dsimp only [id]; linarith only [hz.1, hk_lo]
    exact JointC.comp_fixed hr0_lt hlo_lt hinv_cd hD_Q (fun q hq y hy =>
      ⟨hD_lo q.1.1 hq.1.1 q.1.2 hq.1.2 q.2 hq.2 y hy,
       by linarith only [hD_hi q.1.1 hq.1.1 q.1.2 hq.1.2 q.2 hq.2 y hy, hk_lo]⟩)
  have hv_Q : JointC Q (-r0) r0 n (fun q y => v q.1.1 q.1.2 q.2 y) := by
    have hquad : JointC Q (-r0) r0 n (fun q y => y ^ 2 - q.1.2) :=
      (JointC.pow hr0_lt (JointC.id hr0_lt n) 2).sub hr0_lt
        (JointC.const hr0_lt n (continuous_snd.comp continuous_fst).continuousOn)
    exact ((hquad.mul hr0_lt hb_Q).mul hr0_lt hDinv_Q).congr fun q _ y _ => by
      dsimp only [v]; rw [div_eq_mul_inv]
  obtain ⟨Mv, hMv_nn, hv_unif⟩ := hv_Q.exists_uniform_bound hQ_comp hr0_lt.le
  -- Bound `|v| ≤ L := r0 / 8`:
  set L : ℝ := r0 / 8
  have hL_nn : 0 ≤ L := by dsimp only [L]; linarith only [hr0]
  have hv_L : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r0) r0, |v μ α s y| ≤ L := by
    intro μ hμ α hα s hs y hy
    have hy2 : |y ^ 2 - α| ≤ 2 * r0 ^ 2 := by
      have h1 : y ^ 2 ≤ r0 ^ 2 := sq_le_sq' hy.1 hy.2
      have h2 : |α| ≤ r0 ^ 2 := (abs_le.mpr hα).trans (by nlinarith only [hα1_r0, hr0])
      calc |y ^ 2 - α| ≤ |y ^ 2| + |α| := abs_sub _ _
        _ = y ^ 2 + |α| := by rw [abs_of_nonneg (sq_nonneg y)]
        _ ≤ r0 ^ 2 + r0 ^ 2 := add_le_add h1 h2
        _ = 2 * r0 ^ 2 := by ring
    have hb0 : |b μ α y| ≤ Cb := by
      simpa only [iteratedDerivWithin_zero] using hb_bd μ hμ α (hsubα hα) 0 (Nat.zero_le _) y (hsubR hy)
    have hDpos : 0 < D μ α s y := lt_of_lt_of_le (half_pos hk_lo) (hD_lo μ hμ α hα s hs y hy)
    dsimp only [v]; rw [abs_div, abs_mul, abs_of_pos hDpos]
    have hnum : |y ^ 2 - α| * |b μ α y| ≤ 2 * r0 ^ 2 * Cb := mul_le_mul hy2 hb0 (abs_nonneg _) (by positivity)
    have hdiv := div_le_div₀ (by positivity) hnum (half_pos hk_lo) (hD_lo μ hμ α hα s hs y hy)
    have hpos : 0 < 32 * (Cb + 1) := by positivity
    have hr0_mul : 32 * (Cb + 1) * r0 ≤ k_lo := by
      have := mul_le_mul_of_nonneg_left hr0_k hpos.le
      field_simp [hpos.ne'] at this; linarith only [this]
    have hr0_1 : 4 * r0 ^ 2 * Cb ≤ r0 * k_lo / 8 := by nlinarith only [hr0_mul, hr0, hCb_nn]
    have : 2 * r0 ^ 2 * Cb / (k_lo / 2) ≤ r0 / 8 := by
      rw [div_le_iff₀ (half_pos hk_lo)]; linarith only [hr0_1]
    exact hdiv.trans this
  -- Step 3: Build the 1D flow `Φ` via `flow1D_exists` and upgrade to `JointC KP1 (-r) r n` via `flow1D_time1_JointC`
  have hΦ_ex : ∀ p : P × ℝ, ∃ Φp : ℝ → ℝ → ℝ, p ∈ KP1 →
      (∀ y ∈ Icc (-r) r, Φp 0 y = y) ∧
      (∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, |Φp s y - y| ≤ L * s) ∧
      (∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, Φp s y ∈ Icc (-r0) r0) ∧
      (∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => Φp t y) (v p.1 p.2 s (Φp s y)) (Icc 0 1) s) ∧
      (∀ y₁ ∈ Icc (-r) r, ∀ y₂ ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, |Φp s y₁ - Φp s y₂| ≤ Real.exp (Mv * s) * |y₁ - y₂|) := by
    intro p
    by_cases hp : p ∈ KP1
    · obtain ⟨Φp, h1, h2, h3, h4, h5⟩ := flow1D_exists hr0 hr hL_nn hMv_nn (by dsimp only [L, r]; linarith only [hr0])
        (v := v p.1 p.2)
        (fun s hs => lipschitzOnWith_Icc_of_hasDerivWithinAt_le hMv_nn
          (fun y hy => (((hv_Q.1 (p, s) ⟨hp, hs⟩).of_le (by exact_mod_cast (by omega : 1 ≤ n))).differentiableOn one_ne_zero y hy).hasDerivWithinAt)
          (fun y hy => by simpa only [iteratedDerivWithin_one] using hv_unif (p, s) ⟨hp, hs⟩ 1 (by omega) y hy))
        (fun y hy => hv_Q.continuousOn.comp ((continuousOn_const.prodMk continuousOn_id).prodMk continuousOn_const)
          (fun s hs => ⟨⟨hp, hs⟩, hy⟩))
        (fun s hs y hy => hv_L p.1 hp.1 p.2 hp.2 s hs y hy)
      exact ⟨Φp, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨fun _ y => y, fun h => absurd h hp⟩
  choose Φp hΦp using hΦ_ex
  set Φ : P → ℝ → ℝ → ℝ → ℝ := fun μ α => Φp (μ, α)
  have hΦ0 : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ y ∈ Icc (-r) r, Φ μ α 0 y = y := fun μ hμ α hα => (hΦp (μ, α) ⟨hμ, hα⟩).1
  have hΦ_diff : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, |Φ μ α s y - y| ≤ L * s :=
    fun μ hμ α hα => (hΦp (μ, α) ⟨hμ, hα⟩).2.1
  have hΦ_mem : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, Φ μ α s y ∈ Icc (-r0) r0 :=
    fun μ hμ α hα => (hΦp (μ, α) ⟨hμ, hα⟩).2.2.1
  have hΦ_d : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => Φ μ α t y) (v μ α s (Φ μ α s y)) (Icc 0 1) s :=
    fun μ hμ α hα => (hΦp (μ, α) ⟨hμ, hα⟩).2.2.2.1
  have hΦ_lip : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ y₁ ∈ Icc (-r) r, ∀ y₂ ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
      |Φ μ α s y₁ - Φ μ α s y₂| ≤ Real.exp (Mv * s) * |y₁ - y₂| :=
    fun μ hμ α hα => (hΦp (μ, α) ⟨hμ, hα⟩).2.2.2.2
  have hΦ1_J : JointC KP1 (-r) r n (fun p y => Φ p.1 p.2 1 y) :=
    flow1D_time1_JointC (KP := KP1) hr0 hr hL_nn hMv_nn hn3 (v := fun p => v p.1 p.2) (Φ := fun p => Φ p.1 p.2)
      hv_Q (fun p hp s hs y hy => hv_L p.1 hp.1 p.2 hp.2 s hs y hy)
      (fun p hp j hj s hs y hy => hv_unif (p, s) ⟨hp, hs⟩ j (hj.2.trans hn3) y hy)
      (fun p hp => hΦ0 p.1 hp.1 p.2 hp.2) (fun p hp => hΦ_mem p.1 hp.1 p.2 hp.2)
      (fun p hp => hΦ_d p.1 hp.1 p.2 hp.2) (fun p hp => hΦ_lip p.1 hp.1 p.2 hp.2)
  have hΦ_C3 : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1,
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r,
        HasDerivWithinAt (fun z => Φ μ α s z)
          (Real.exp (∫ τ in (0 : ℝ)..s, derivWithin (v μ α τ) (Icc (-r0) r0) (Φ μ α τ y))) (Icc (-r) r) y) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 3 (fun z => Φ μ α s z) (Icc (-r) r)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r, Real.exp (-Mv) ≤ derivWithin (fun z => Φ μ α s z) (Icc (-r) r) y) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r,
        |iteratedDerivWithin 1 (fun z => Φ μ α s z) (Icc (-r) r) y| ≤ Real.exp Mv ∧
        |iteratedDerivWithin 2 (fun z => Φ μ α s z) (Icc (-r) r) y| ≤ Mv * Real.exp Mv ^ 2 ∧
        |iteratedDerivWithin 3 (fun z => Φ μ α s z) (Icc (-r) r) y| ≤ Mv * Real.exp Mv ^ 3 + 2 * Mv ^ 2 * Real.exp Mv ^ 3) :=
    fun μ hμ α hα => flow1D_C3 hr0 hr hMv_nn
      (fun s hs => (hv_Q.1 ((μ, α), s) ⟨⟨hμ, hα⟩, hs⟩).of_le (by exact_mod_cast hn3))
      (fun j hj => (hv_Q.2 j (hj.trans hn3)).comp
        ((continuousOn_const (c := (μ, α)).prodMk (continuousOn_fst (s := Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0))).prodMk continuousOn_snd)
        (fun w hw => ⟨⟨⟨hμ, hα⟩, hw.1⟩, hw.2⟩))
      (fun j hj s hs y hy => hv_unif ((μ, α), s) ⟨⟨hμ, hα⟩, hs⟩ j (hj.2.trans hn3) y hy)
      (hΦ0 μ hμ α hα) (hΦ_mem μ hμ α hα) (hΦ_d μ hμ α hα) (hΦ_lip μ hμ α hα)
  -- Step 4: Invert `Φ(1, ·)` on `[-r, r] → [-R1, R1]` with `JointC.inv1D`!
  have hΦ_strictMono : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ s ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun y => Φ μ α s y) (Icc (-r) r) := by
    intro μ hμ α hα s hs y₁ hy₁ y₂ hy₂ hlt
    have hsub : Icc y₁ y₂ ⊆ Icc (-r) r := Icc_subset_Icc hy₁.1 hy₂.2
    obtain ⟨c0, hc0', hcmvt⟩ := exists_hasDerivAt_eq_slope (fun y => Φ μ α s y)
      (derivWithin (fun y => Φ μ α s y) (Icc (-r) r)) hlt
      (((hΦ_C3 μ hμ α hα).2.1 s hs).continuousOn.mono hsub) (fun z hz =>
        ((((hΦ_C3 μ hμ α hα).2.1 s hs).of_le (by norm_num)).differentiableOn one_ne_zero z
          (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt hy₁.1 hz.1) (lt_of_lt_of_le hz.2 hy₂.2)))
    have hpos : 0 < derivWithin (fun y => Φ μ α s y) (Icc (-r) r) c0 :=
      lt_of_lt_of_le (Real.exp_pos _) ((hΦ_C3 μ hμ α hα).2.2.1 s hs c0 (hsub ⟨hc0'.1.le, hc0'.2.le⟩))
    rw [hcmvt] at hpos
    have hdiff := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hpos
    dsimp only at hdiff ⊢; linarith only [hdiff]
  have hΦ1_diff_lb : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ y₁ ∈ Icc (-r) r, ∀ y₂ ∈ Icc (-r) r, y₁ ≤ y₂ →
      Real.exp (-Mv) * (y₂ - y₁) ≤ Φ μ α 1 y₂ - Φ μ α 1 y₁ := by
    intro μ hμ α hα y₁ hy₁ y₂ hy₂ hle
    rcases hle.eq_or_lt with rfl | hlt
    · simp
    have hsub : Icc y₁ y₂ ⊆ Icc (-r) r := Icc_subset_Icc hy₁.1 hy₂.2
    obtain ⟨c0, hc0', hcmvt⟩ := exists_hasDerivAt_eq_slope (fun y => Φ μ α 1 y)
      (derivWithin (fun y => Φ μ α 1 y) (Icc (-r) r)) hlt
      (((hΦ_C3 μ hμ α hα).2.1 1 (right_mem_Icc.mpr zero_le_one)).continuousOn.mono hsub) (fun z hz =>
        ((((hΦ_C3 μ hμ α hα).2.1 1 (right_mem_Icc.mpr zero_le_one)).of_le (by norm_num)).differentiableOn one_ne_zero z
          (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt hy₁.1 hz.1) (lt_of_lt_of_le hz.2 hy₂.2)))
    have hlb := (hΦ_C3 μ hμ α hα).2.2.1 1 (right_mem_Icc.mpr zero_le_one) c0 (hsub ⟨hc0'.1.le, hc0'.2.le⟩)
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hcmvt
    nlinarith only [hlb, hcmvt, hlt]
  have hφ_ex : ∀ p : P × ℝ, ∀ t : ℝ, ∃ y : ℝ, (p ∈ KP1 ∧ t ∈ Icc (-R1) R1) → y ∈ Ioo (-r) r ∧ Φ p.1 p.2 1 y = t := by
    intro p t
    by_cases h : p ∈ KP1 ∧ t ∈ Icc (-R1) R1
    · rcases h with ⟨hp, ht⟩
      have hlo : Φ p.1 p.2 1 (-r) < -R1 := by
        have hd := hΦ_diff p.1 hp.1 p.2 hp.2 (-r) (left_mem_Icc.mpr hr_lt.le) 1 (right_mem_Icc.mpr zero_le_one)
        have := (abs_le.mp hd).2; dsimp only [L, r, R1] at this ⊢; linarith only [this, hr0]
      have hhi : R1 < Φ p.1 p.2 1 r := by
        have hd := hΦ_diff p.1 hp.1 p.2 hp.2 r (right_mem_Icc.mpr hr_lt.le) 1 (right_mem_Icc.mpr zero_le_one)
        have := (abs_le.mp hd).1; dsimp only [L, r, R1] at this ⊢; linarith only [this, hr0]
      obtain ⟨y, hy, hFy⟩ := intermediate_value_Icc hr_lt.le (hΦ1_J.1 p hp).continuousOn
        (show t ∈ Icc (Φ p.1 p.2 1 (-r)) (Φ p.1 p.2 1 r) from
          ⟨by linarith only [hlo, ht.1], by linarith only [hhi, ht.2]⟩)
      dsimp only at hFy
      refine ⟨y, fun _ => ⟨⟨lt_of_le_of_ne hy.1 (fun he => by rw [← he] at hFy; linarith only [hlo, ht.1, hFy]),
        lt_of_le_of_ne hy.2 (fun he => by rw [he] at hFy; linarith only [hhi, ht.2, hFy])⟩, hFy⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose φ hφ_spec using hφ_ex
  have hφ_mem : ∀ p ∈ KP1, ∀ t ∈ Icc (-R1) R1, φ p t ∈ Ioo (-r) r := fun p hp t ht => (hφ_spec p t ⟨hp, ht⟩).1
  have hΦφ : ∀ p ∈ KP1, ∀ t ∈ Icc (-R1) R1, Φ p.1 p.2 1 (φ p t) = t := fun p hp t ht => (hφ_spec p t ⟨hp, ht⟩).2
  have hφΦ : ∀ p ∈ KP1, ∀ y ∈ Icc (-r) r, Φ p.1 p.2 1 y ∈ Icc (-R1) R1 → φ p (Φ p.1 p.2 1 y) = y := by
    intro p hp y hy hFy
    exact (hΦ_strictMono p.1 hp.1 p.2 hp.2 1 (right_mem_Icc.mpr zero_le_one)).injOn
      ⟨(hφ_mem p hp _ hFy).1.le, (hφ_mem p hp _ hFy).2.le⟩ hy (hΦφ p hp _ hFy)
  have hφ_cont : ContinuousOn (fun q : (P × ℝ) × ℝ => φ q.1 q.2) (KP1 ×ˢ Icc (-R1) R1) := by
    intro ⟨p0, t0⟩ ⟨hp0, ht0⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hcF := hΦ1_J.continuousOn (p0, φ p0 t0) ⟨hp0, (hφ_mem p0 hp0 t0 ht0).1.le, (hφ_mem p0 hp0 t0 ht0).2.le⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhds] at hcF
    have hmem := hcF (Real.exp (-Mv) * ε / 2) (by positivity)
    rw [nhdsWithin_prod_eq, Filter.Eventually, Filter.mem_prod_iff] at hmem
    obtain ⟨U, hU, V, hV, hUV⟩ := hmem
    have hV0 : φ p0 t0 ∈ V :=
      mem_of_mem_nhdsWithin (s := Icc (-r) r) ⟨(hφ_mem p0 hp0 t0 ht0).1.le, (hφ_mem p0 hp0 t0 ht0).2.le⟩ hV
    have hW : Metric.ball t0 (Real.exp (-Mv) * ε / 2) ∈ 𝓝 t0 := Metric.ball_mem_nhds t0 (by positivity)
    have hprod_mem : U ×ˢ Metric.ball t0 (Real.exp (-Mv) * ε / 2) ∈ 𝓝[KP1 ×ˢ Icc (-R1) R1] (p0, t0) := by
      rw [nhdsWithin_prod_eq]; exact Filter.prod_mem_prod hU (nhdsWithin_le_nhds hW)
    filter_upwards [hprod_mem, self_mem_nhdsWithin] with ⟨p, t⟩ ⟨hpU, htW⟩ ⟨hp, ht⟩
    have h1 : |Φ p.1 p.2 1 (φ p0 t0) - t0| < Real.exp (-Mv) * ε / 2 := by
      have h1' : dist (Φ p.1 p.2 1 (φ p0 t0)) (Φ p0.1 p0.2 1 (φ p0 t0)) < Real.exp (-Mv) * ε / 2 :=
        hUV (Set.mk_mem_prod hpU hV0)
      rwa [hΦφ p0 hp0 t0 ht0, Real.dist_eq] at h1'
    have h2 : |t - t0| < Real.exp (-Mv) * ε / 2 := by simpa only [Metric.mem_ball, Real.dist_eq] using htW
    have htri : |Φ p.1 p.2 1 (φ p t) - Φ p.1 p.2 1 (φ p0 t0)| < Real.exp (-Mv) * ε := by
      rw [hΦφ p hp t ht]
      calc |t - Φ p.1 p.2 1 (φ p0 t0)| = |(t - t0) - (Φ p.1 p.2 1 (φ p0 t0) - t0)| := by ring_nf
        _ ≤ |t - t0| + |Φ p.1 p.2 1 (φ p0 t0) - t0| := abs_sub _ _
        _ < Real.exp (-Mv) * ε / 2 + Real.exp (-Mv) * ε / 2 := add_lt_add h2 h1
        _ = Real.exp (-Mv) * ε := by ring
    have hlb : Real.exp (-Mv) * |φ p t - φ p0 t0| ≤ |Φ p.1 p.2 1 (φ p t) - Φ p.1 p.2 1 (φ p0 t0)| := by
      have hy1 : φ p t ∈ Icc (-r) r := ⟨(hφ_mem p hp t ht).1.le, (hφ_mem p hp t ht).2.le⟩
      have hy2 : φ p0 t0 ∈ Icc (-r) r := ⟨(hφ_mem p0 hp0 t0 ht0).1.le, (hφ_mem p0 hp0 t0 ht0).2.le⟩
      rcases le_total (φ p0 t0) (φ p t) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (hΦ1_diff_lb p.1 hp.1 p.2 hp.2 _ hy2 _ hy1 hle).trans (le_abs_self _)
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have h := hΦ1_diff_lb p.1 hp.1 p.2 hp.2 _ hy1 _ hy2 hle
        rw [abs_sub_comm]; exact h.trans (le_abs_self _)
    rw [Real.dist_eq]
    have hexp_pos : 0 < Real.exp (-Mv) := Real.exp_pos _
    nlinarith only [hlb, htri, hexp_pos]
  obtain ⟨hφ_J, hφ_d⟩ := JointC.inv1D hr_lt hR1_lt (by omega : 1 ≤ n) hΦ1_J
    (fun p hp y hy => lt_of_lt_of_le (Real.exp_pos _) ((hΦ_C3 p.1 hp.1 p.2 hp.2).2.2.1 1 (right_mem_Icc.mpr zero_le_one) y hy))
    hφ_mem hΦφ hφ_cont
  -- Step 5: Fixed points and Moser conservation law
  have hΦ_fix : ∀ μ ∈ KP, ∀ α ∈ Icc 0 α1, ∀ σ : ℝ, σ ^ 2 = 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      Φ μ α s (σ * Real.sqrt α) = σ * Real.sqrt α := by
    intro μ hμ α hα σ hσ s hs
    have hαI : α ∈ Icc (-α1) α1 := ⟨by linarith only [hα.1, hα1], hα.2⟩
    have hrt_le : Real.sqrt α ≤ r := by
      have : α ≤ r ^ 2 := by dsimp only [r]; nlinarith only [hα.2, hα1_r0, hr0]
      nlinarith only [Real.sq_sqrt hα.1, this, Real.sqrt_nonneg α, hr]
    have hσ_abs : |σ| = 1 := by
      have := congrArg Real.sqrt hσ; simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_one] using this
    have hpt_r : σ * Real.sqrt α ∈ Icc (-r) r :=
      abs_le.mp (by rw [abs_mul, hσ_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hrt_le)
    have hpt_r0 : σ * Real.sqrt α ∈ Icc (-r0) r0 := Icc_subset_Icc (by dsimp only [r]; linarith only [hr0])
      (by dsimp only [r]; linarith only [hr0]) hpt_r
    have hv0 : ∀ t ∈ Icc (0 : ℝ) 1, v μ α t (σ * Real.sqrt α) = 0 := fun t _ => by
      have hsq : (σ * Real.sqrt α) ^ 2 - α = 0 := by rw [mul_pow, hσ, one_mul, Real.sq_sqrt hα.1, sub_self]
      show ((σ * Real.sqrt α) ^ 2 - α) * b μ α (σ * Real.sqrt α) / D μ α t (σ * Real.sqrt α) = 0
      rw [hsq, zero_mul, zero_div]
    have hlip : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith ⟨Mv, hMv_nn⟩ (v μ α t) (Icc (-r0) r0) := fun t ht =>
      lipschitzOnWith_Icc_of_hasDerivWithinAt_le hMv_nn
        (fun y hy => (((hv_Q.1 ((μ, α), t) ⟨⟨hμ, hαI⟩, ht⟩).of_le (by exact_mod_cast (by omega : 1 ≤ n))).differentiableOn one_ne_zero y hy).hasDerivWithinAt)
        (fun y hy => by simpa only [iteratedDerivWithin_one] using hv_unif ((μ, α), t) ⟨⟨hμ, hαI⟩, ht⟩ 1 (by omega) y hy)
    exact flow1D_unique hMv_nn hlip (hΦ0 μ hμ α hαI _ hpt_r) (hΦ_mem μ hμ α hαI _ hpt_r) (fun _ _ => hpt_r0)
      (hΦ_d μ hμ α hαI _ hpt_r) (fun t ht => by rw [hv0 t ht]; exact hasDerivWithinAt_const t (Icc (0 : ℝ) 1) _) s hs
  have hMoser_id : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ y0 ∈ Icc (-r) r,
      Real.sqrt |Φ μ α 1 y0 ^ 2 - α| * K μ α (Φ μ α 1 y0) * derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0 =
        Real.sqrt |y0 ^ 2 - α| * Kbar μ α := by
    intro μ hμ α hα y0 hy0
    by_cases hturn : y0 ^ 2 = α
    · have hα_nn : 0 ≤ α := by nlinarith only [hturn]
      have hsq : |y0| = Real.sqrt α := by rw [← Real.sqrt_sq_eq_abs, hturn]
      have hfix : Φ μ α 1 y0 = y0 := by
        rcases le_or_gt 0 y0 with hy0_nn | hy0_neg
        · have heq : y0 = 1 * Real.sqrt α := by rw [one_mul, ← hsq, abs_of_nonneg hy0_nn]
          rw [heq]; exact hΦ_fix μ hμ α ⟨hα_nn, hα.2⟩ 1 (by norm_num) 1 (right_mem_Icc.mpr zero_le_one)
        · have heq : y0 = (-1) * Real.sqrt α := by rw [← hsq, abs_of_neg hy0_neg]; ring
          rw [heq]; exact hΦ_fix μ hμ α ⟨hα_nn, hα.2⟩ (-1) (by norm_num) 1 (right_mem_Icc.mpr zero_le_one)
      rw [hfix, hturn, sub_self, abs_zero, Real.sqrt_zero, zero_mul, zero_mul, zero_mul]
    · have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, 0 < σ * (Φ μ α s y0 ^ 2 - α) := by
        by_cases hpos : 0 < y0 ^ 2 - α
        · refine ⟨1, Or.inl rfl, fun s hs => ?_⟩
          rw [one_mul]
          by_cases hα_nn : 0 ≤ α
          · have hrt_le : Real.sqrt α ≤ r := by
              have : α ≤ r ^ 2 := by dsimp only [r]; nlinarith only [hα.2, hα1_r0, hr0]
              nlinarith only [Real.sq_sqrt hα_nn, this, Real.sqrt_nonneg α, hr]
            have habs_gt : Real.sqrt α < |y0| := by
              nlinarith only [Real.sq_sqrt hα_nn, sq_abs y0, hpos, Real.sqrt_nonneg α, abs_nonneg y0]
            have hy0_ne : y0 ≠ 0 := fun h0 => by subst h0; simp at habs_gt; linarith only [habs_gt, Real.sqrt_nonneg α]
            rcases lt_or_gt_of_ne hy0_ne with hneg | hgt
            · rw [abs_of_neg hneg] at habs_gt
              have hlt := hΦ_strictMono μ hμ α hα s hs hy0 (b := -Real.sqrt α)
                ⟨by linarith only [hrt_le], by linarith only [hrt_le, Real.sqrt_nonneg α]⟩ (by linarith only [habs_gt])
              have hfx := hΦ_fix μ hμ α ⟨hα_nn, hα.2⟩ (-1) (by norm_num) s hs
              rw [show (-1 : ℝ) * Real.sqrt α = -Real.sqrt α by ring] at hfx
              dsimp only at hlt; rw [hfx] at hlt; nlinarith only [hlt, Real.sq_sqrt hα_nn, Real.sqrt_nonneg α]
            · rw [abs_of_pos hgt] at habs_gt
              have hlt := hΦ_strictMono μ hμ α hα s hs (a := Real.sqrt α)
                ⟨by linarith only [hrt_le, Real.sqrt_nonneg α], hrt_le⟩ hy0 habs_gt
              have hfx := hΦ_fix μ hμ α ⟨hα_nn, hα.2⟩ 1 (by norm_num) s hs
              rw [one_mul] at hfx
              dsimp only at hlt; rw [hfx] at hlt; nlinarith only [hlt, Real.sq_sqrt hα_nn, Real.sqrt_nonneg α]
          · linarith only [sq_nonneg (Φ μ α s y0), hα_nn]
        · have hneg : y0 ^ 2 - α < 0 := lt_of_le_of_ne (not_lt.mp hpos) (sub_ne_zero.mpr hturn)
          have hα_nn : 0 ≤ α := by nlinarith only [hneg, sq_nonneg y0]
          have hrt_le : Real.sqrt α ≤ r := by
            have : α ≤ r ^ 2 := by dsimp only [r]; nlinarith only [hα.2, hα1_r0, hr0]
            nlinarith only [Real.sq_sqrt hα_nn, this, Real.sqrt_nonneg α, hr]
          have habs_lt : |y0| < Real.sqrt α := by
            nlinarith only [Real.sq_sqrt hα_nn, sq_abs y0, hneg, Real.sqrt_nonneg α, abs_nonneg y0]
          refine ⟨-1, Or.inr rfl, fun s hs => ?_⟩
          have hlo := hΦ_strictMono μ hμ α hα s hs (a := -Real.sqrt α)
            ⟨by linarith only [hrt_le], by linarith only [hrt_le, Real.sqrt_nonneg α]⟩ hy0 (by linarith only [(abs_lt.mp habs_lt).1])
          have hhi := hΦ_strictMono μ hμ α hα s hs hy0 (b := Real.sqrt α)
            ⟨by linarith only [hrt_le, Real.sqrt_nonneg α], hrt_le⟩ (abs_lt.mp habs_lt).2
          have hfx1 := hΦ_fix μ hμ α ⟨hα_nn, hα.2⟩ (-1) (by norm_num) s hs
          have hfx2 := hΦ_fix μ hμ α ⟨hα_nn, hα.2⟩ 1 (by norm_num) s hs
          rw [show (-1 : ℝ) * Real.sqrt α = -Real.sqrt α by ring] at hfx1; rw [one_mul] at hfx2
          dsimp only at hlo hhi; rw [hfx1] at hlo; rw [hfx2] at hhi
          nlinarith only [hlo, hhi, Real.sq_sqrt hα_nn]
      obtain ⟨σ, hσ, hσ_pos⟩ := hsign
      have hv1c : ContinuousOn (fun τ => derivWithin (v μ α τ) (Icc (-r0) r0) (Φ μ α τ y0)) (Icc 0 1) := by
        have hc1 : ContinuousOn (fun q : ℝ × ℝ => derivWithin (v μ α q.1) (Icc (-r0) r0) q.2)
            (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) :=
          ((hv_Q.2 1 (by omega)).comp
            ((continuousOn_const (c := (μ, α)).prodMk (continuousOn_fst (s := Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0))).prodMk continuousOn_snd)
            (fun w hw => ⟨⟨⟨hμ, hα⟩, hw.1⟩, hw.2⟩)).congr (fun _ _ => by simp only [Function.comp_apply, iteratedDerivWithin_one])
        exact hc1.comp (continuousOn_id.prodMk (HasDerivWithinAt.continuousOn (hΦ_d μ hμ α hα y0 hy0)))
          (fun τ hτ => ⟨hτ, hΦ_mem μ hμ α hα y0 hy0 τ hτ⟩)
      have hode_r0 : ∀ y ∈ Icc (-r0) r0,
          (y ^ 2 - α) * derivWithin (b μ α) (Icc (-r0) r0) y + 3 * y * b μ α y = Kbar μ α - K μ α y := by
        intro y hy
        have hdeq : derivWithin (b μ α) (Icc (-r0) r0) y = derivWithin (b μ α) (Icc (-R0) R0) y := by
          simpa only [iteratedDerivWithin_one] using
            iteratedDerivWithin_Icc_subset (n := 1) hr0_lt hR0_lt hsubR
              ((hb_J.1 (μ, α) ⟨hμ, hsubα hα⟩).of_le (by exact_mod_cast (by omega : 1 ≤ n))) hy
        rw [hdeq]
        have h1 := hb_ode μ hμ α (hsubα hα) y (hsubR hy)
        dsimp only [Kbar, Pi.neg_apply] at h1 ⊢; linarith only [h1]
      have hcons := moser_conservation_off_turn' hr0 hσ
        (((hK_J.1 (μ, α) ⟨hμ, hsubα hα⟩).of_le (by exact_mod_cast (by omega : 1 ≤ n + 2))).mono hsubR)
        (((hb_J.1 (μ, α) ⟨hμ, hsubα hα⟩).of_le (by exact_mod_cast (by omega : 1 ≤ n))).mono hsubR)
        (fun s hs y hy => lt_of_lt_of_le (half_pos hk_lo) (hD_lo μ hμ α hα s hs y hy))
        hode_r0 (hΦ_mem μ hμ α hα y0 hy0) (hΦ_d μ hμ α hα y0 hy0) hv1c hσ_pos
      rw [hΦ0 μ hμ α hα y0 hy0] at hcons
      rw [((hΦ_C3 μ hμ α hα).1 1 (right_mem_Icc.mpr zero_le_one) y0 hy0).derivWithin
        (uniqueDiffOn_Icc hr_lt y0 hy0)]
      exact hcons
  -- Step 6: Rescale `ζ μ α t := √(2 * Kbar μ α) * φ (μ, α) t`
  set Cfac : P → ℝ → ℝ := fun μ α => Real.sqrt (2 * Kbar μ α)
  set ζ : P → ℝ → ℝ → ℝ := fun μ α t => Cfac μ α * φ (μ, α) t
  have hCfac_cont : ContinuousOn (fun p : P × ℝ => Cfac p.1 p.2) KP1 :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (hc_cont.neg.mono hKP1_sub))
  have hζ_J : JointC KP1 (-R1) R1 n (fun p t => ζ p.1 p.2 t) :=
    (JointC.const hR1_lt n hCfac_cont).mul hR1_lt hφ_J
  obtain ⟨C_ζ, hC_ζ_nn, hζ_bd⟩ := hζ_J.exists_uniform_bound hKP1_comp hR1_lt.le
  set c_lo : ℝ := Real.sqrt k_lo * (Real.exp Mv)⁻¹
  set C_Z : ℝ := C_ζ * ((2 * Cb / k_lo) * Real.exp Mv) + 1
  set C_μ : ℝ := α1 * Cc / 2
  set C_μ' : ℝ := (Cc + α1 * Cc') / 2
  have hc_lo_pos : 0 < c_lo := by positivity
  have hC_Z_pos : 0 < C_Z := by positivity
  have hC_μ_nn : 0 ≤ C_μ := by positivity
  have hC_μ'_nn : 0 ≤ C_μ' := by positivity
  have hCfac_lo : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, Real.sqrt k_lo ≤ Cfac μ α := fun μ hμ α hα =>
    Real.sqrt_le_sqrt (by linarith only [hKbar_lo μ hμ α hα, hk_lo])
  refine ⟨R1, α1, c_lo, C_ζ, C_Z, C_μ, C_μ', μ₀, ζ,
    hR1, hR1_R0, hα1, hα1_α0, h8α1, hc_lo_pos, hC_ζ_nn, hC_Z_pos, hC_μ_nn, hC_μ'_nn,
    ?_, ?_, ?_, ?_, ?_, ?_, hζ_J, ?_, fun μ hμ α hα i hi t ht => hζ_bd (μ, α) ⟨hμ, hα⟩ i hi t ht, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ _; dsimp only [μ₀]; ring
  · intro μ hμ; exact (contDiffOn_id.mul (((hc_C1 μ hμ).mono hsubα).neg)).div_const 2
  · intro μ hμ
    rw [(hμ₀_d μ hμ 0 ⟨by linarith only [hα1], hα1.le⟩).derivWithin (hudα1 0 ⟨by linarith only [hα1], hα1.le⟩),
      zero_mul, add_zero, hKbar_0 μ hμ]
  · intro μ hμ α hα
    rw [(hμ₀_d μ hμ α hα).derivWithin (hudα1 α hα)]
    have h1 := hKbar_lo μ hμ α hα
    have h2 : |α * derivWithin (Kbar μ) (Icc (-α1) α1) α| ≤ k_lo / 4 := by
      rw [abs_mul]
      have hpos : 0 < Cc' + 1 := by linarith only [hCc'_nn]
      have hle : |α| * |derivWithin (Kbar μ) (Icc (-α1) α1) α| ≤ α1 * (Cc' + 1) :=
        mul_le_mul (abs_le.mpr hα) ((hKbar_d μ hμ α hα).trans (by linarith only)) (abs_nonneg _) hα1.le
      have hle2 : α1 * (Cc' + 1) ≤ k_lo / 4 := by
        have := mul_le_mul_of_nonneg_right hα1_k hpos.le
        field_simp [hpos.ne'] at this; linarith only [this]
      exact hle.trans hle2
    linarith only [h1, (abs_le.mp h2).1]
  · intro μ hμ α hα
    refine ⟨?_, ?_⟩
    · dsimp only [μ₀, C_μ]; rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (mul_le_mul (abs_le.mpr hα) (hKbar_hi μ hμ α hα) (abs_nonneg _) hα1.le) (by norm_num)
    · rw [(hμ₀_d μ hμ α hα).derivWithin (hudα1 α hα), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |Kbar μ α + α * derivWithin (Kbar μ) (Icc (-α1) α1) α| ≤ Cc + α1 * Cc' := by
        refine (abs_add_le _ _).trans (add_le_add (hKbar_hi μ hμ α hα) ?_)
        rw [abs_mul]; exact mul_le_mul (abs_le.mpr hα) (hKbar_d μ hμ α hα) (abs_nonneg _) hα1.le
      exact div_le_div_of_nonneg_right h1 (by norm_num)
  · exact (continuousOn_snd.mul (hc_cont.neg.mono hKP1_sub)).div_const 2
  · intro μ hμ α hα t ht
    have hd : derivWithin (ζ μ α) (Icc (-R1) R1) t = Cfac μ α * derivWithin (φ (μ, α)) (Icc (-R1) R1) t :=
      ((((hφ_J.1 (μ, α) ⟨hμ, hα⟩).of_le (by exact_mod_cast (by omega : 1 ≤ n))).differentiableOn one_ne_zero t ht).hasDerivWithinAt.const_mul
        (Cfac μ α)).derivWithin (uniqueDiffOn_Icc hR1_lt t ht)
    rw [hd, hφ_d (μ, α) ⟨hμ, hα⟩ t ht]
    have hF1_le : derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) (φ (μ, α) t) ≤ Real.exp Mv := by
      have h1 := ((hΦ_C3 μ hμ α hα).2.2.2 1 (right_mem_Icc.mpr zero_le_one) (φ (μ, α) t)
        ⟨(hφ_mem (μ, α) ⟨hμ, hα⟩ t ht).1.le, (hφ_mem (μ, α) ⟨hμ, hα⟩ t ht).2.le⟩).1
      rw [iteratedDerivWithin_one] at h1; exact (le_abs_self _).trans h1
    have hF1_pos : 0 < derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) (φ (μ, α) t) :=
      lt_of_lt_of_le (Real.exp_pos _) ((hΦ_C3 μ hμ α hα).2.2.1 1 (right_mem_Icc.mpr zero_le_one) (φ (μ, α) t)
        ⟨(hφ_mem (μ, α) ⟨hμ, hα⟩ t ht).1.le, (hφ_mem (μ, α) ⟨hμ, hα⟩ t ht).2.le⟩)
    exact mul_le_mul (hCfac_lo μ hμ α hα) (inv_anti₀ hF1_pos hF1_le) (by positivity) (Real.sqrt_nonneg _)
  · -- `|ζ μ α 0| ≤ C_Z * |α|`
    intro μ hμ α hα
    have h0r : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith only [hr], hr.le⟩
    have h0r0 : (0 : ℝ) ∈ Icc (-r0) r0 := ⟨by linarith only [hr0], hr0.le⟩
    have h0R1 : (0 : ℝ) ∈ Icc (-R1) R1 := ⟨by linarith only [hR1], hR1.le⟩
    have hlip_v : ∀ s ∈ Icc (0 : ℝ) 1, LipschitzOnWith ⟨Mv, hMv_nn⟩ (v μ α s) (Icc (-r0) r0) := fun s hs =>
      lipschitzOnWith_Icc_of_hasDerivWithinAt_le hMv_nn
        (fun y hy => (((hv_Q.1 ((μ, α), s) ⟨⟨hμ, hα⟩, hs⟩).of_le (by exact_mod_cast (by omega : 1 ≤ n))).differentiableOn one_ne_zero y hy).hasDerivWithinAt)
        (fun y hy => by simpa only [iteratedDerivWithin_one] using hv_unif ((μ, α), s) ⟨⟨hμ, hα⟩, hs⟩ 1 (by omega) y hy)
    have hv0_bd : ∀ s ∈ Icc (0 : ℝ) 1, |v μ α s 0| ≤ (2 * Cb / k_lo) * |α| := fun s hs => by
      have hDpos : 0 < D μ α s 0 := lt_of_lt_of_le (half_pos hk_lo) (hD_lo μ hμ α hα s hs 0 h0r0)
      have hb0 : |b μ α 0| ≤ Cb := by
        simpa only [iteratedDerivWithin_zero] using hb_bd μ hμ α (hsubα hα) 0 (Nat.zero_le _) 0 (hsubR h0r0)
      dsimp only [v]; rw [zero_pow two_ne_zero, zero_sub, abs_div, abs_mul, abs_neg, abs_of_pos hDpos]
      have h1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hb0 (abs_nonneg α))
        (half_pos hk_lo) (hD_lo μ hμ α hα s hs 0 h0r0)
      linarith only [h1, show |α| * Cb / (k_lo / 2) = 2 * Cb / k_lo * |α| by ring]
    have hgron := dist_le_of_approx_trajectories_ODE_of_mem (a := (0 : ℝ)) (b := 1)
      (v := v μ α) (K := ⟨Mv, hMv_nn⟩) (s := fun _ => Icc (-r0) r0)
      (f := fun s => Φ μ α s 0) (f' := fun s => v μ α s (Φ μ α s 0))
      (g := fun _ => (0 : ℝ)) (g' := fun _ => (0 : ℝ))
      (εf := 0) (εg := (2 * Cb / k_lo) * |α|) (δ := 0)
      (fun t ht => hlip_v t ⟨ht.1, ht.2.le⟩)
      (HasDerivWithinAt.continuousOn (hΦ_d μ hμ α hα 0 h0r))
      (fun t ht => (hΦ_d μ hμ α hα 0 h0r t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, fun _ ⟨hx1, hx2⟩ => ⟨ht.1.trans hx2, hx1.le⟩⟩))
      (fun _ _ => by simp)
      (fun t ht => hΦ_mem μ hμ α hα 0 h0r t ⟨ht.1, ht.2.le⟩)
      continuousOn_const
      (fun t _ => hasDerivWithinAt_const t (Ici t) (0 : ℝ))
      (fun t ht => by rw [Real.dist_eq, zero_sub, abs_neg]; exact hv0_bd t ⟨ht.1, ht.2.le⟩)
      (fun _ _ => h0r0)
      (by simp [hΦ0 μ hμ α hα 0 h0r])
      1 (right_mem_Icc.mpr zero_le_one)
    have hΦ1_0 : |Φ μ α 1 0| ≤ (2 * Cb / k_lo) * |α| * Real.exp Mv := by
      rw [Real.dist_eq, sub_zero] at hgron
      have hgb : gronwallBound 0 Mv (0 + 2 * Cb / k_lo * |α|) (1 - 0) ≤ (2 * Cb / k_lo) * |α| * Real.exp Mv := by
        rw [zero_add, sub_zero]
        unfold gronwallBound
        split_ifs with hMv0
        · simp only [hMv0, Real.exp_zero, mul_one, zero_add]; exact le_rfl
        · have hMv_pos : 0 < Mv := lt_of_le_of_ne hMv_nn (Ne.symm hMv0)
          have h1 : (Real.exp (Mv * 1) - 1) / Mv ≤ Real.exp Mv := by
            rw [mul_one, div_le_iff₀ hMv_pos]
            have := Real.add_one_le_exp (-Mv)
            have hmul := mul_le_mul_of_nonneg_left this (Real.exp_pos Mv).le
            rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
            nlinarith only [hmul, Real.exp_pos Mv]
          rw [zero_mul, zero_add, div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      exact hgron.trans hgb
    have hΦ1_in : Φ μ α 1 0 ∈ Icc (-R1) R1 := by
      have hd := hΦ_diff μ hμ α hα 0 h0r 1 (right_mem_Icc.mpr zero_le_one)
      rw [sub_zero, mul_one] at hd; exact abs_le.mp (hd.trans (by dsimp only [L, R1]; linarith only [hr0]))
    have hζ_zero_at : ζ μ α (Φ μ α 1 0) = 0 := by
      dsimp only [ζ]; rw [hφΦ (μ, α) ⟨hμ, hα⟩ 0 h0r hΦ1_in, mul_zero]
    have hlip_ζ := lipschitzOnWith_Icc_of_hasDerivWithinAt_le hC_ζ_nn
      (fun t ht => (((hζ_J.1 (μ, α) ⟨hμ, hα⟩).of_le (by exact_mod_cast (by omega : 1 ≤ n))).differentiableOn one_ne_zero t ht).hasDerivWithinAt)
      (fun t ht => by simpa only [iteratedDerivWithin_one] using hζ_bd (μ, α) ⟨hμ, hα⟩ 1 (by omega) t ht)
    have hd_ζ := hlip_ζ.dist_le_mul 0 h0R1 (Φ μ α 1 0) hΦ1_in
    dsimp only at hd_ζ
    rw [hζ_zero_at, Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg] at hd_ζ
    calc |ζ μ α 0| ≤ C_ζ * |Φ μ α 1 0| := hd_ζ
      _ ≤ C_ζ * ((2 * Cb / k_lo) * |α| * Real.exp Mv) := mul_le_mul_of_nonneg_left hΦ1_0 hC_ζ_nn
      _ = (C_ζ * ((2 * Cb / k_lo) * Real.exp Mv)) * |α| := by ring
      _ ≤ C_Z * |α| := by dsimp only [C_Z]; nlinarith only [abs_nonneg α]
  · -- Exact Moser pullback identity
    intro μ hμ α hα t ht
    set y0 := φ (μ, α) t
    have hy0_r : y0 ∈ Icc (-r) r := ⟨(hφ_mem (μ, α) ⟨hμ, hα⟩ t ht).1.le, (hφ_mem (μ, α) ⟨hμ, hα⟩ t ht).2.le⟩
    have hΦy : Φ μ α 1 y0 = t := hΦφ (μ, α) ⟨hμ, hα⟩ t ht
    have hcons := hMoser_id μ hμ α hα y0 hy0_r
    rw [hΦy] at hcons
    have hKbar_pos : 0 < Kbar μ α := by linarith only [hKbar_lo μ hμ α hα, hk_lo]
    have hCfac_sq : Cfac μ α ^ 2 = 2 * Kbar μ α := Real.sq_sqrt (by linarith only [hKbar_pos])
    have hζ_sq : ζ μ α t ^ 2 - 4 * μ₀ μ α = 2 * Kbar μ α * (y0 ^ 2 - α) := by
      dsimp only [ζ, μ₀]; rw [mul_pow, hCfac_sq]; ring
    have hrad : Real.sqrt |ζ μ α t ^ 2 - 4 * μ₀ μ α| = Cfac μ α * Real.sqrt |y0 ^ 2 - α| := by
      rw [hζ_sq, abs_mul, abs_of_pos (by linarith only [hKbar_pos]), Real.sqrt_mul (by linarith only [hKbar_pos])]
    have hd_ζ : derivWithin (ζ μ α) (Icc (-R1) R1) t = Cfac μ α * (derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0)⁻¹ := by
      have hd1 : derivWithin (ζ μ α) (Icc (-R1) R1) t = Cfac μ α * derivWithin (φ (μ, α)) (Icc (-R1) R1) t :=
        ((((hφ_J.1 (μ, α) ⟨hμ, hα⟩).of_le (by exact_mod_cast (by omega : 1 ≤ n))).differentiableOn one_ne_zero t ht).hasDerivWithinAt.const_mul
          (Cfac μ α)).derivWithin (uniqueDiffOn_Icc hR1_lt t ht)
      rw [hd1, hφ_d (μ, α) ⟨hμ, hα⟩ t ht]
    have hF1_pos : 0 < derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0 :=
      lt_of_lt_of_le (Real.exp_pos _) ((hΦ_C3 μ hμ α hα).2.2.1 1 (right_mem_Icc.mpr zero_le_one) y0 hy0_r)
    rw [hrad, hd_ζ]
    have hmul : (1 / 2 : ℝ) * (Cfac μ α * Real.sqrt |y0 ^ 2 - α|) *
        (Cfac μ α * (derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0)⁻¹) =
        Real.sqrt |y0 ^ 2 - α| * Kbar μ α * (derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0)⁻¹ := by
      have : (1 / 2 : ℝ) * (Cfac μ α * Cfac μ α) = Kbar μ α := by rw [← sq, hCfac_sq]; ring
      calc _ = ((1 / 2 : ℝ) * (Cfac μ α * Cfac μ α)) * Real.sqrt |y0 ^ 2 - α| *
            (derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0)⁻¹ := by ring
        _ = Kbar μ α * Real.sqrt |y0 ^ 2 - α| * (derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0)⁻¹ := by rw [this]
        _ = _ := by ring
    rw [hmul, ← hcons, mul_assoc, mul_inv_cancel₀ hF1_pos.ne', mul_one]
  · -- Sign matching
    intro μ hμ α hα t ht
    set y0 := φ (μ, α) t
    have hy0_r : y0 ∈ Icc (-r) r := ⟨(hφ_mem (μ, α) ⟨hμ, hα⟩ t ht).1.le, (hφ_mem (μ, α) ⟨hμ, hα⟩ t ht).2.le⟩
    have hΦy : Φ μ α 1 y0 = t := hΦφ (μ, α) ⟨hμ, hα⟩ t ht
    have hKbar_pos : 0 < Kbar μ α := by linarith only [hKbar_lo μ hμ α hα, hk_lo]
    have hCfac_sq : Cfac μ α ^ 2 = 2 * Kbar μ α := Real.sq_sqrt (by linarith only [hKbar_pos])
    have hζ_sq : ζ μ α t ^ 2 - 4 * μ₀ μ α = 2 * Kbar μ α * (y0 ^ 2 - α) := by
      dsimp only [ζ, μ₀]; rw [mul_pow, hCfac_sq]; ring
    have hcons := hMoser_id μ hμ α hα y0 hy0_r
    rw [hΦy] at hcons
    have hK_pos : 0 < K μ α t := lt_of_lt_of_le hk_lo (hK_lo μ hμ α (hsubα hα) t (Icc_subset_Icc (by linarith only [hR1_R0]) hR1_R0 ht))
    have hF1_pos : 0 < derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0 :=
      lt_of_lt_of_le (Real.exp_pos _) ((hΦ_C3 μ hμ α hα).2.2.1 1 (right_mem_Icc.mpr zero_le_one) y0 hy0_r)
    have hzero_iff : y0 ^ 2 = α ↔ t ^ 2 = α := by
      constructor <;> intro heq
      · have h1 : Real.sqrt |t ^ 2 - α| * K μ α t * derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0 = 0 := by
          rw [hcons, heq, sub_self, abs_zero, Real.sqrt_zero, zero_mul]
        have h2 : Real.sqrt |t ^ 2 - α| = 0 := by
          rcases mul_eq_zero.mp h1 with h1' | hF0
          · rcases mul_eq_zero.mp h1' with hrt | hK0
            · exact hrt
            · exact absurd hK0 hK_pos.ne'
          · exact absurd hF0 hF1_pos.ne'
        have h3 := congrArg (· ^ 2) h2
        rw [Real.sq_sqrt (abs_nonneg _), zero_pow two_ne_zero, abs_eq_zero, sub_eq_zero] at h3
        exact h3
      · have h1 : Real.sqrt |y0 ^ 2 - α| * Kbar μ α = 0 := by
          rw [← hcons, heq, sub_self, abs_zero, Real.sqrt_zero, zero_mul, zero_mul]
        have h2 : Real.sqrt |y0 ^ 2 - α| = 0 := (mul_eq_zero.mp h1).resolve_right hKbar_pos.ne'
        have h3 := congrArg (· ^ 2) h2
        rw [Real.sq_sqrt (abs_nonneg _), zero_pow two_ne_zero, abs_eq_zero, sub_eq_zero] at h3
        exact h3
    refine ⟨?_, ?_⟩
    · rw [hζ_sq]
      by_cases hα_nn : 0 ≤ α
      · have hrt_le : Real.sqrt α ≤ r := by
          have : α ≤ r ^ 2 := by dsimp only [r]; nlinarith only [hα.2, hα1_r0, hr0]
          nlinarith only [Real.sq_sqrt hα_nn, this, Real.sqrt_nonneg α, hr]
        have hfix_p := hΦ_fix μ hμ α ⟨hα_nn, hα.2⟩ 1 (by norm_num) 1 (right_mem_Icc.mpr zero_le_one)
        have hfix_m := hΦ_fix μ hμ α ⟨hα_nn, hα.2⟩ (-1) (by norm_num) 1 (right_mem_Icc.mpr zero_le_one)
        rw [one_mul] at hfix_p; rw [show (-1 : ℝ) * Real.sqrt α = -Real.sqrt α by ring] at hfix_m
        have hsm := hΦ_strictMono μ hμ α hα 1 (right_mem_Icc.mpr zero_le_one)
        have hcmp : ∀ a b : ℝ, a ∈ Icc (-r) r → b ∈ Icc (-r) r → (a < b ↔ Φ μ α 1 a < Φ μ α 1 b) := fun a b ha hb =>
          ⟨fun h => hsm ha hb h, fun h => by
            rcases lt_trichotomy a b with h1 | rfl | h1
            · exact h1
            · exact (lt_irrefl _ h).elim
            · exact (lt_asymm h (hsm hb ha h1)).elim⟩
        have hrt_p_in : Real.sqrt α ∈ Icc (-r) r := ⟨by linarith only [hrt_le, Real.sqrt_nonneg α], hrt_le⟩
        have hrt_m_in : -Real.sqrt α ∈ Icc (-r) r := ⟨by linarith only [hrt_le], by linarith only [hrt_le, Real.sqrt_nonneg α]⟩
        have h1 : y0 < -Real.sqrt α ↔ t < -Real.sqrt α := by
          have h := hcmp y0 (-Real.sqrt α) hy0_r hrt_m_in; rwa [hΦy, hfix_m] at h
        have h2 : Real.sqrt α < y0 ↔ Real.sqrt α < t := by
          have h := hcmp (Real.sqrt α) y0 hrt_p_in hy0_r; rwa [hΦy, hfix_p] at h
        have h3 : -Real.sqrt α < y0 ↔ -Real.sqrt α < t := by
          have h := hcmp (-Real.sqrt α) y0 hrt_m_in hy0_r; rwa [hΦy, hfix_m] at h
        have h4 : y0 < Real.sqrt α ↔ t < Real.sqrt α := by
          have h := hcmp y0 (Real.sqrt α) hy0_r hrt_p_in; rwa [hΦy, hfix_p] at h
        have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_nn
        rcases lt_trichotomy (y0 ^ 2) α with hlt | heq | hgt
        · have hy_in : -Real.sqrt α < y0 ∧ y0 < Real.sqrt α := ⟨by nlinarith only [hlt, hsq, Real.sqrt_nonneg α], by nlinarith only [hlt, hsq, Real.sqrt_nonneg α]⟩
          have ht_in : -Real.sqrt α < t ∧ t < Real.sqrt α := ⟨h3.mp hy_in.1, h4.mp hy_in.2⟩
          have ht_lt : t ^ 2 < α := by nlinarith only [ht_in.1, ht_in.2, hsq]
          have hprod_nn : 0 ≤ (y0 ^ 2 - α) * (t ^ 2 - α) :=
            mul_nonneg_of_nonpos_of_nonpos (by linarith only [hlt]) (by linarith only [ht_lt])
          rw [mul_assoc]; positivity
        · rw [heq, sub_self, mul_zero, zero_mul]
        · have hy_out : y0 < -Real.sqrt α ∨ Real.sqrt α < y0 := by
            rcases le_or_gt 0 y0 with hnn | hneg
            · right; nlinarith only [hgt, hsq, hnn, Real.sqrt_nonneg α]
            · left; nlinarith only [hgt, hsq, hneg, Real.sqrt_nonneg α]
          have ht_gt : α < t ^ 2 := by
            rcases hy_out with hyl | hyr
            · have := h1.mp hyl; nlinarith only [this, hsq, Real.sqrt_nonneg α]
            · have := h2.mp hyr; nlinarith only [this, hsq, Real.sqrt_nonneg α]
          have h1 : 0 < y0 ^ 2 - α := by linarith only [hgt]
          have h2 : 0 < t ^ 2 - α := by linarith only [ht_gt]
          positivity
      · have hα_neg : α < 0 := not_le.mp hα_nn
        have h1 : 0 < y0 ^ 2 - α := by nlinarith only [sq_nonneg y0, hα_neg]
        have h2 : 0 < t ^ 2 - α := by nlinarith only [sq_nonneg t, hα_neg]
        positivity
    · constructor <;> intro h
      · have h0 : 2 * Kbar μ α * (y0 ^ 2 - α) = 0 := by linarith only [hζ_sq, h]
        have hy0_eq : y0 ^ 2 = α := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by linarith only [hKbar_pos]))
        exact hzero_iff.mp hy0_eq
      · have hy0_eq := hzero_iff.mpr h
        rw [hy0_eq, sub_self, mul_zero] at hζ_sq
        linarith only [hζ_sq]
  · -- Turning-point matching for `0 ≤ α ≤ α1`
    intro μ hμ α hα
    have hαI : α ∈ Icc (-α1) α1 := ⟨by linarith only [hα.1, hα1], hα.2⟩
    have hrt_R1 : Real.sqrt α ≤ R1 := by
      have : α ≤ R1 ^ 2 := by nlinarith only [h8α1, hα.2]
      nlinarith only [Real.sq_sqrt hα.1, this, Real.sqrt_nonneg α, hR1]
    have hrt_r : Real.sqrt α ≤ r := by dsimp only [r, R1] at hrt_R1 ⊢; linarith only [hrt_R1, hr0]
    have hKbar_pos : 0 < Kbar μ α := by linarith only [hKbar_lo μ hμ α hαI, hk_lo]
    have hfix_p : Φ μ α 1 (Real.sqrt α) = Real.sqrt α := by
      simpa only [one_mul] using hΦ_fix μ hμ α hα 1 (by norm_num) 1 (right_mem_Icc.mpr zero_le_one)
    have hfix_m : Φ μ α 1 (-Real.sqrt α) = -Real.sqrt α := by
      simpa only [neg_one_mul] using hΦ_fix μ hμ α hα (-1) (by norm_num) 1 (right_mem_Icc.mpr zero_le_one)
    have hφ_p : φ (μ, α) (Real.sqrt α) = Real.sqrt α := by
      have h := hφΦ (μ, α) ⟨hμ, hαI⟩ (Real.sqrt α) ⟨by linarith only [hrt_r, Real.sqrt_nonneg α], hrt_r⟩
        (by rw [hfix_p]; exact ⟨by linarith only [hrt_R1, Real.sqrt_nonneg α], hrt_R1⟩)
      rwa [hfix_p] at h
    have hφ_m : φ (μ, α) (-Real.sqrt α) = -Real.sqrt α := by
      have h := hφΦ (μ, α) ⟨hμ, hαI⟩ (-Real.sqrt α) ⟨by linarith only [hrt_r], by linarith only [hrt_r, Real.sqrt_nonneg α]⟩
        (by rw [hfix_m]; exact ⟨by linarith only [hrt_R1], by linarith only [hrt_R1, Real.sqrt_nonneg α]⟩)
      rwa [hfix_m] at h
    have hprod : Cfac μ α * Real.sqrt α = 2 * Real.sqrt (μ₀ μ α) := by
      dsimp only [Cfac, μ₀]
      rw [← Real.sqrt_mul (by linarith only [hKbar_pos]), show (2 : ℝ) = Real.sqrt 4 by norm_num,
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1; ring
    constructor
    · dsimp only [ζ]; rw [hφ_p, hprod]
    · dsimp only [ζ]; rw [hφ_m, mul_neg, hprod]; ring
  · intro μ α
    dsimp only [μ₀, Kbar]
    rw [hc_eq μ α]
    change α * -wtObs 3 R0 (n + 2) (fun y => -K μ α y) α / 2 = _
    ring

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_moser_pc_coord_JointC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_moser_pc_coord_JointC

end FormalResearch.JacobiEigenvectors.Charts
