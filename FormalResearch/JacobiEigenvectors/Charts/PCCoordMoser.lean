module

public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWT
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordFlow

/-!
# Paper J, WP4: Soft-Edge Moser Parabolic-Cylinder Coordinate (`thm:smo-MPS`)

Constructs the jointly continuous, `C^3`-in-`t` soft-edge Moser coordinate `ζ(μ, α, t)` and
barrier parameter `μ₀(μ, α)` (`thm:smo-MPS`, Paper J `app_smooth.tex`) from a positive `C^5`
weight `K(μ, α, t) ≥ k_lo > 0` by:
1. solving the `λ = 3` weighted transport equation `(t^2 - α) b' + 3 t b = -K - (-Kbar)` via
   `wt_transport_solve_C3` (`PCCoordWT`);
2. flowing the Moser vector field `v_s(y) = (y^2 - α) b(y) / ((1 - s) Kbar + s K(y))` via
   `flow1D_exists`, `flow1D_joint_cont`, `flow1D_C3` (`PCCoordFlow`);
3. inverting `Φ_1` via `inv1D_C3` and rescaling `ζ = √(2 Kbar) * φ`, `μ₀ = α * Kbar / 2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FormalResearch.JacobiEigenvectors.Charts

/-! ### 1. Helpers: `C^3` Derivatives, Quotient Bounds, Numerator Bounds, Conservation Law -/

/-- Extract the 1st, 2nd, 3rd `HasDerivWithinAt` and `ContinuousOn` of the 3rd derivative from
`ContDiffOn ℝ 3 f (Icc (-r0) r0)`. -/
private lemma contDiffOn3_derivs {r0 : ℝ} (hr0 : 0 < r0) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc (-r0) r0)) :
    (∀ y ∈ Icc (-r0) r0, HasDerivWithinAt f (derivWithin f (Icc (-r0) r0) y) (Icc (-r0) r0) y) ∧
    (∀ y ∈ Icc (-r0) r0, HasDerivWithinAt (derivWithin f (Icc (-r0) r0))
      (iteratedDerivWithin 2 f (Icc (-r0) r0) y) (Icc (-r0) r0) y) ∧
    (∀ y ∈ Icc (-r0) r0, HasDerivWithinAt (iteratedDerivWithin 2 f (Icc (-r0) r0))
      (iteratedDerivWithin 3 f (Icc (-r0) r0) y) (Icc (-r0) r0) y) ∧
    ContinuousOn (iteratedDerivWithin 3 f (Icc (-r0) r0)) (Icc (-r0) r0) := by
  have hud : UniqueDiffOn ℝ (Icc (-r0) r0) := uniqueDiffOn_Icc (by linarith only [hr0])
  have h2 : ContDiffOn ℝ 2 (derivWithin f (Icc (-r0) r0)) (Icc (-r0) r0) :=
    ((contDiffOn_succ_iff_derivWithin hud (n := (2 : ℕ∞))).mp hf).2.2
  have h1' : ContDiffOn ℝ 1 (derivWithin (derivWithin f (Icc (-r0) r0)) (Icc (-r0) r0)) (Icc (-r0) r0) :=
    ((contDiffOn_succ_iff_derivWithin hud (n := (1 : ℕ∞))).mp h2).2.2
  have heq2 : iteratedDerivWithin 2 f (Icc (-r0) r0) =
      derivWithin (derivWithin f (Icc (-r0) r0)) (Icc (-r0) r0) := by
    ext y; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have h1 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 f (Icc (-r0) r0)) (Icc (-r0) r0) := by
    rwa [heq2]
  have h0' : ContDiffOn ℝ 0 (derivWithin (iteratedDerivWithin 2 f (Icc (-r0) r0)) (Icc (-r0) r0)) (Icc (-r0) r0) :=
    ((contDiffOn_succ_iff_derivWithin hud (n := (0 : ℕ∞))).mp h1).2.2
  have heq3 : iteratedDerivWithin 3 f (Icc (-r0) r0) =
      derivWithin (iteratedDerivWithin 2 f (Icc (-r0) r0)) (Icc (-r0) r0) :=
    iteratedDerivWithin_succ
  refine ⟨fun y hy => ((hf.of_le (by norm_num)).differentiableOn one_ne_zero y hy).hasDerivWithinAt,
    fun y hy => ?_, fun y hy => ?_, ?_⟩
  · have hd := ((h2.of_le (by norm_num)).differentiableOn one_ne_zero y hy).hasDerivWithinAt
    rwa [← congrFun heq2 y] at hd
  · have hd := (h1.differentiableOn one_ne_zero y hy).hasDerivWithinAt
    rwa [← congrFun heq3 y] at hd
  · rw [heq3]; exact contDiffOn_zero.mp h0'

/-- Explicit `C^3` regularity, joint continuity of `y`-derivatives up to order 3, and uniform
derivative bounds for a quotient `v(s, y) = N(y) / D(s, y)` where `D(s, y) = (1 - s) A + s B(y) ≥ d_lo > 0`. -/
private lemma moser_vf_C3 {r0 d_lo MN MD : ℝ} (hr0 : 0 < r0) (hd_lo : 0 < d_lo) (hMN : 0 ≤ MN) (hMD : 0 ≤ MD)
    {A : ℝ} {N B : ℝ → ℝ}
    (hN_cd : ContDiffOn ℝ 3 N (Icc (-r0) r0))
    (hB_cd : ContDiffOn ℝ 3 B (Icc (-r0) r0))
    (hN_bd : ∀ j ≤ 3, ∀ y ∈ Icc (-r0) r0, |iteratedDerivWithin j N (Icc (-r0) r0) y| ≤ MN)
    (hB_bd : ∀ j ≤ 3, ∀ y ∈ Icc (-r0) r0, |iteratedDerivWithin j B (Icc (-r0) r0) y| ≤ MD)
    (hA_bd : |A| ≤ MD)
    (hD_lo : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r0) r0, d_lo ≤ (1 - s) * A + s * B y) :
    let v : ℝ → ℝ → ℝ := fun s y => N y / ((1 - s) * A + s * B y)
    let Mv : ℝ := max (2 * MN * MD / d_lo ^ 2)
      (max (6 * MN * MD ^ 2 / d_lo ^ 3) (26 * MN * MD ^ 3 / d_lo ^ 4))
    0 ≤ Mv ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 3 (v s) (Icc (-r0) r0)) ∧
    (∀ j ≤ 3, ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin j (v p.1) (Icc (-r0) r0) p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0)) ∧
    (∀ j ∈ Icc 1 3, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r0) r0,
      |iteratedDerivWithin j (v s) (Icc (-r0) r0) y| ≤ Mv) := by
  intro v Mv
  have hud : UniqueDiffOn ℝ (Icc (-r0) r0) := uniqueDiffOn_Icc (by linarith only [hr0])
  have hMv_nn : 0 ≤ Mv := le_trans (by positivity) (le_max_left _ _)
  set D : ℝ → ℝ → ℝ := fun s y => (1 - s) * A + s * B y
  have hD_cd : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 3 (D s) (Icc (-r0) r0) := fun s _ =>
    contDiffOn_const.add (contDiffOn_const.mul hB_cd)
  have hD_ne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r0) r0, D s y ≠ 0 :=
    fun s hs y hy => (lt_of_lt_of_le hd_lo (hD_lo s hs y hy)).ne'
  have hv_cd : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 3 (v s) (Icc (-r0) r0) :=
    fun s hs => hN_cd.div (hD_cd s hs) (hD_ne s hs)
  obtain ⟨hN_d, hN1_d, hN2_d, hN3_c⟩ := contDiffOn3_derivs hr0 hN_cd
  obtain ⟨hB_d, hB1_d, hB2_d, hB3_c⟩ := contDiffOn3_derivs hr0 hB_cd
  set N1 := derivWithin N (Icc (-r0) r0)
  set N2 := iteratedDerivWithin 2 N (Icc (-r0) r0)
  set N3 := iteratedDerivWithin 3 N (Icc (-r0) r0)
  set B1 := derivWithin B (Icc (-r0) r0)
  set B2 := iteratedDerivWithin 2 B (Icc (-r0) r0)
  set B3 := iteratedDerivWithin 3 B (Icc (-r0) r0)
  set D1 : ℝ → ℝ → ℝ := fun s y => s * B1 y
  set D2 : ℝ → ℝ → ℝ := fun s y => s * B2 y
  set D3 : ℝ → ℝ → ℝ := fun s y => s * B3 y
  set V1 : ℝ → ℝ → ℝ := fun s y => (N1 y * D s y - N y * D1 s y) / D s y ^ 2
  set V2 : ℝ → ℝ → ℝ := fun s y =>
    (N2 y * D s y ^ 2 - 2 * N1 y * D1 s y * D s y - N y * D2 s y * D s y + 2 * N y * D1 s y ^ 2) / D s y ^ 3
  set V3 : ℝ → ℝ → ℝ := fun s y =>
    (N3 y * D s y ^ 3 - 3 * N2 y * D1 s y * D s y ^ 2 - 3 * N1 y * D2 s y * D s y ^ 2 +
      6 * N1 y * D1 s y ^ 2 * D s y - N y * D3 s y * D s y ^ 2 +
      6 * N y * D1 s y * D2 s y * D s y - 6 * N y * D1 s y ^ 3) / D s y ^ 4
  have hD_d : ∀ s, ∀ y ∈ Icc (-r0) r0, HasDerivWithinAt (D s) (D1 s y) (Icc (-r0) r0) y :=
    fun s y hy => ((hB_d y hy).const_mul s).const_add ((1 - s) * A)
  have hD1_d : ∀ s, ∀ y ∈ Icc (-r0) r0, HasDerivWithinAt (D1 s) (D2 s y) (Icc (-r0) r0) y :=
    fun s y hy => (hB1_d y hy).const_mul s
  have hD2_d : ∀ s, ∀ y ∈ Icc (-r0) r0, HasDerivWithinAt (D2 s) (D3 s y) (Icc (-r0) r0) y :=
    fun s y hy => (hB2_d y hy).const_mul s
  have hv_d1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r0) r0, HasDerivWithinAt (v s) (V1 s y) (Icc (-r0) r0) y :=
    fun s hs y hy => (hN_d y hy).div (hD_d s y hy) (hD_ne s hs y hy)
  have hv_d2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r0) r0, HasDerivWithinAt (V1 s) (V2 s y) (Icc (-r0) r0) y := by
    intro s hs y hy
    have hne := hD_ne s hs y hy
    have hd := (((hN1_d y hy).mul (hD_d s y hy)).sub ((hN_d y hy).mul (hD1_d s y hy))).div
      ((hD_d s y hy).pow 2) (pow_ne_zero 2 hne)
    refine hd.congr_deriv ?_
    dsimp only [V2, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one]; field_simp [hne]; ring
  have hv_d3 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r0) r0, HasDerivWithinAt (V2 s) (V3 s y) (Icc (-r0) r0) y := by
    intro s hs y hy
    have hne := hD_ne s hs y hy
    have h1 := (hN2_d y hy).mul ((hD_d s y hy).pow 2)
    have h2 := (((hN1_d y hy).const_mul 2).mul (hD1_d s y hy)).mul (hD_d s y hy)
    have h3 := ((hN_d y hy).mul (hD2_d s y hy)).mul (hD_d s y hy)
    have h4 := ((hN_d y hy).const_mul 2).mul ((hD1_d s y hy).pow 2)
    have hd := (((h1.sub h2).sub h3).add h4).div ((hD_d s y hy).pow 3) (pow_ne_zero 3 hne)
    refine hd.congr_deriv ?_
    dsimp only [V3, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    rw [show (3 - 1 : ℕ) = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl, pow_one]
    field_simp [hne]; ring
  have heq1 : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (derivWithin (v s) (Icc (-r0) r0)) (V1 s) (Icc (-r0) r0) :=
    fun s hs y hy => (hv_d1 s hs y hy).derivWithin (hud y hy)
  have heq2 : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (iteratedDerivWithin 2 (v s) (Icc (-r0) r0)) (V2 s) (Icc (-r0) r0) :=
    fun s hs y hy => by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr (heq1 s hs) (heq1 s hs hy)]
      exact (hv_d2 s hs y hy).derivWithin (hud y hy)
  have heq3 : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (iteratedDerivWithin 3 (v s) (Icc (-r0) r0)) (V3 s) (Icc (-r0) r0) :=
    fun s hs y hy => by
      rw [iteratedDerivWithin_succ, derivWithin_congr (heq2 s hs) (heq2 s hs hy)]
      exact (hv_d3 s hs y hy).derivWithin (hud y hy)
  have hDc : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) :=
    ((continuousOn_const.sub continuousOn_fst).mul continuousOn_const).add
      (continuousOn_fst.mul (hB_cd.continuousOn.comp continuousOn_snd (fun p hp => hp.2)))
  have hD1c : ContinuousOn (fun p : ℝ × ℝ => D1 p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) :=
    continuousOn_fst.mul ((HasDerivWithinAt.continuousOn hB1_d).comp continuousOn_snd (fun p hp => hp.2))
  have hD2c : ContinuousOn (fun p : ℝ × ℝ => D2 p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) :=
    continuousOn_fst.mul ((HasDerivWithinAt.continuousOn hB2_d).comp continuousOn_snd (fun p hp => hp.2))
  have hD3c : ContinuousOn (fun p : ℝ × ℝ => D3 p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) :=
    continuousOn_fst.mul (hB3_c.comp continuousOn_snd (fun p hp => hp.2))
  have hNc : ContinuousOn (fun p : ℝ × ℝ => N p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) :=
    hN_cd.continuousOn.comp continuousOn_snd (fun p hp => hp.2)
  have hN1c : ContinuousOn (fun p : ℝ × ℝ => N1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) :=
    (HasDerivWithinAt.continuousOn hN1_d).comp continuousOn_snd (fun p hp => hp.2)
  have hN2c : ContinuousOn (fun p : ℝ × ℝ => N2 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) :=
    (HasDerivWithinAt.continuousOn hN2_d).comp continuousOn_snd (fun p hp => hp.2)
  have hN3c : ContinuousOn (fun p : ℝ × ℝ => N3 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) :=
    hN3_c.comp continuousOn_snd (fun p hp => hp.2)
  refine ⟨hMv_nn, hv_cd, ?_, ?_⟩
  · intro j hj
    rcases Nat.le_succ_iff.mp hj with hj2 | rfl
    · rcases Nat.le_succ_iff.mp hj2 with hj1 | rfl
      · rcases Nat.le_succ_iff.mp hj1 with hj0 | rfl
        · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj0
          have h0 := hNc.div hDc (fun p hp => hD_ne p.1 hp.1 p.2 hp.2)
          exact h0.congr fun p _ => by simp only [iteratedDerivWithin_zero, v, Pi.div_apply]; rfl
        · have h1 := ((hN1c.mul hDc).sub (hNc.mul hD1c)).div (hDc.pow 2)
            (fun p hp => pow_ne_zero 2 (hD_ne p.1 hp.1 p.2 hp.2))
          exact h1.congr fun p hp => by rw [iteratedDerivWithin_one]; exact heq1 p.1 hp.1 hp.2
      · have h2 : ContinuousOn (fun p : ℝ × ℝ => V2 p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) :=
          ((((hN2c.mul (hDc.pow 2)).sub (((continuousOn_const (c := (2 : ℝ)).mul hN1c).mul hD1c).mul hDc)).sub
            ((hNc.mul hD2c).mul hDc)).add ((continuousOn_const (c := (2 : ℝ)).mul hNc).mul (hD1c.pow 2))).div (hDc.pow 3)
            (fun p hp => pow_ne_zero 3 (hD_ne p.1 hp.1 p.2 hp.2))
        exact h2.congr fun p hp => heq2 p.1 hp.1 hp.2
    · have h3_num : ContinuousOn (fun p : ℝ × ℝ =>
          N3 p.2 * D p.1 p.2 ^ 3 - 3 * N2 p.2 * D1 p.1 p.2 * D p.1 p.2 ^ 2 -
            3 * N1 p.2 * D2 p.1 p.2 * D p.1 p.2 ^ 2 + 6 * N1 p.2 * D1 p.1 p.2 ^ 2 * D p.1 p.2 -
            N p.2 * D3 p.1 p.2 * D p.1 p.2 ^ 2 + 6 * N p.2 * D1 p.1 p.2 * D2 p.1 p.2 * D p.1 p.2 -
            6 * N p.2 * D1 p.1 p.2 ^ 3) (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) :=
        ((((((hN3c.mul (hDc.pow 3)).sub (((continuousOn_const.mul hN2c).mul hD1c).mul (hDc.pow 2))).sub
          (((continuousOn_const.mul hN1c).mul hD2c).mul (hDc.pow 2))).add
          (((continuousOn_const.mul hN1c).mul (hD1c.pow 2)).mul hDc)).sub
          ((hNc.mul hD3c).mul (hDc.pow 2))).add
          ((((continuousOn_const.mul hNc).mul hD1c).mul hD2c).mul hDc)).sub
          ((continuousOn_const.mul hNc).mul (hD1c.pow 3))
      have h3 := h3_num.div (hDc.pow 4) (fun p hp => pow_ne_zero 4 (hD_ne p.1 hp.1 p.2 hp.2))
      exact h3.congr fun p hp => heq3 p.1 hp.1 hp.2
  · intro j hj s hs y hy
    have hD_pos : 0 < D s y := lt_of_lt_of_le hd_lo (hD_lo s hs y hy)
    have hD_hi : |D s y| ≤ MD := by
      have h1 : |(1 - s) * A| ≤ (1 - s) * MD := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        exact mul_le_mul_of_nonneg_left hA_bd (sub_nonneg.mpr hs.2)
      have h2 : |s * B y| ≤ s * MD := by
        rw [abs_mul, abs_of_nonneg hs.1]
        have hB0 : |B y| ≤ MD := by simpa only [iteratedDerivWithin_zero] using hB_bd 0 (Nat.zero_le 3) y hy
        exact mul_le_mul_of_nonneg_left hB0 hs.1
      exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans (by linarith only)
    have hD1_hi : |D1 s y| ≤ MD := by
      dsimp only [D1]; rw [abs_mul, abs_of_nonneg hs.1]
      have h1 : |B1 y| ≤ MD := by simpa only [B1, iteratedDerivWithin_one] using hB_bd 1 (by omega) y hy
      exact (mul_le_mul_of_nonneg_left h1 hs.1).trans (mul_le_of_le_one_left hMD hs.2)
    have hD2_hi : |D2 s y| ≤ MD := by
      dsimp only [D2]; rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_left (hB_bd 2 (by omega) y hy) hs.1).trans (mul_le_of_le_one_left hMD hs.2)
    have hD3_hi : |D3 s y| ≤ MD := by
      dsimp only [D3]; rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_left (hB_bd 3 le_rfl y hy) hs.1).trans (mul_le_of_le_one_left hMD hs.2)
    have hN0_hi : |N y| ≤ MN := by simpa only [iteratedDerivWithin_zero] using hN_bd 0 (Nat.zero_le 3) y hy
    have hN1_hi : |N1 y| ≤ MN := by simpa only [N1, iteratedDerivWithin_one] using hN_bd 1 (by omega) y hy
    have hN2_hi : |N2 y| ≤ MN := hN_bd 2 (by omega) y hy
    have hN3_hi : |N3 y| ≤ MN := hN_bd 3 le_rfl y hy
    have hmul2 : ∀ a b : ℝ, |a| ≤ MN → |b| ≤ MD → |a * b| ≤ MN * MD :=
      fun a b ha hb => by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hMN
    have hmul3 : ∀ a b c : ℝ, |a| ≤ MN → |b| ≤ MD → |c| ≤ MD → |a * b * c| ≤ MN * MD ^ 2 :=
      fun a b c ha hb hc => by
        rw [abs_mul, abs_mul]
        calc |a| * |b| * |c| ≤ MN * MD * MD :=
              mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hMN) hc (abs_nonneg _) (by positivity)
          _ = MN * MD ^ 2 := by ring
    have hmul4 : ∀ a b c d : ℝ, |a| ≤ MN → |b| ≤ MD → |c| ≤ MD → |d| ≤ MD → |a * b * c * d| ≤ MN * MD ^ 3 :=
      fun a b c d ha hb hc hd => by
        rw [abs_mul, abs_mul, abs_mul]
        calc |a| * |b| * |c| * |d| ≤ MN * MD * MD * MD :=
              mul_le_mul (mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hMN) hc (abs_nonneg _) (by positivity))
                hd (abs_nonneg _) (by positivity)
          _ = MN * MD ^ 3 := by ring
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by have := hj.1; have := hj.2; omega
    rcases hj_cases with rfl | rfl | rfl
    · rw [iteratedDerivWithin_one, heq1 s hs hy]; dsimp only [V1]
      rw [abs_div, abs_pow, abs_of_pos hD_pos]
      have hnum : |N1 y * D s y - N y * D1 s y| ≤ 2 * MN * MD := by
        have h1 := hmul2 _ _ hN1_hi hD_hi; have h2 := hmul2 _ _ hN0_hi hD1_hi
        have := (abs_sub _ _).trans (add_le_add h1 h2); linarith only [this]
      exact (div_le_div₀ (by positivity) hnum (pow_pos hd_lo 2) (pow_le_pow_left₀ hd_lo.le (hD_lo s hs y hy) 2)).trans
        (le_max_left _ _)
    · rw [heq2 s hs hy]; dsimp only [V2]
      rw [abs_div, abs_pow, abs_of_pos hD_pos]
      have hnum : |N2 y * D s y ^ 2 - 2 * N1 y * D1 s y * D s y - N y * D2 s y * D s y + 2 * N y * D1 s y ^ 2| ≤
          6 * MN * MD ^ 2 := by
        have h1 : |N2 y * D s y ^ 2| ≤ MN * MD ^ 2 := by
          rw [sq, ← mul_assoc]; exact hmul3 _ _ _ hN2_hi hD_hi hD_hi
        have h2 : |2 * N1 y * D1 s y * D s y| ≤ 2 * (MN * MD ^ 2) := by
          rw [show 2 * N1 y * D1 s y * D s y = 2 * (N1 y * D1 s y * D s y) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left (hmul3 _ _ _ hN1_hi hD1_hi hD_hi) (by norm_num)
        have h3 : |N y * D2 s y * D s y| ≤ MN * MD ^ 2 := hmul3 _ _ _ hN0_hi hD2_hi hD_hi
        have h4 : |2 * N y * D1 s y ^ 2| ≤ 2 * (MN * MD ^ 2) := by
          rw [show 2 * N y * D1 s y ^ 2 = 2 * (N y * D1 s y * D1 s y) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left (hmul3 _ _ _ hN0_hi hD1_hi hD1_hi) (by norm_num)
        have htri := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add h1 h2)) h3)) h4)
        linarith only [htri]
      exact ((div_le_div₀ (by positivity) hnum (pow_pos hd_lo 3) (pow_le_pow_left₀ hd_lo.le (hD_lo s hs y hy) 3)).trans
        (le_max_left _ _)).trans (le_max_right _ _)
    · rw [heq3 s hs hy]; dsimp only [V3]
      rw [abs_div, abs_pow, abs_of_pos hD_pos]
      have hnum : |N3 y * D s y ^ 3 - 3 * N2 y * D1 s y * D s y ^ 2 - 3 * N1 y * D2 s y * D s y ^ 2 +
          6 * N1 y * D1 s y ^ 2 * D s y - N y * D3 s y * D s y ^ 2 +
          6 * N y * D1 s y * D2 s y * D s y - 6 * N y * D1 s y ^ 3| ≤ 26 * MN * MD ^ 3 := by
        have h1 : |N3 y * D s y ^ 3| ≤ MN * MD ^ 3 := by
          rw [show N3 y * D s y ^ 3 = N3 y * D s y * D s y * D s y by ring]; exact hmul4 _ _ _ _ hN3_hi hD_hi hD_hi hD_hi
        have h2 : |3 * N2 y * D1 s y * D s y ^ 2| ≤ 3 * (MN * MD ^ 3) := by
          rw [show 3 * N2 y * D1 s y * D s y ^ 2 = 3 * (N2 y * D1 s y * D s y * D s y) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          exact mul_le_mul_of_nonneg_left (hmul4 _ _ _ _ hN2_hi hD1_hi hD_hi hD_hi) (by norm_num)
        have h3 : |3 * N1 y * D2 s y * D s y ^ 2| ≤ 3 * (MN * MD ^ 3) := by
          rw [show 3 * N1 y * D2 s y * D s y ^ 2 = 3 * (N1 y * D2 s y * D s y * D s y) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          exact mul_le_mul_of_nonneg_left (hmul4 _ _ _ _ hN1_hi hD2_hi hD_hi hD_hi) (by norm_num)
        have h4 : |6 * N1 y * D1 s y ^ 2 * D s y| ≤ 6 * (MN * MD ^ 3) := by
          rw [show 6 * N1 y * D1 s y ^ 2 * D s y = 6 * (N1 y * D1 s y * D1 s y * D s y) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 6)]
          exact mul_le_mul_of_nonneg_left (hmul4 _ _ _ _ hN1_hi hD1_hi hD1_hi hD_hi) (by norm_num)
        have h5 : |N y * D3 s y * D s y ^ 2| ≤ MN * MD ^ 3 := by
          rw [show N y * D3 s y * D s y ^ 2 = N y * D3 s y * D s y * D s y by ring]
          exact hmul4 _ _ _ _ hN0_hi hD3_hi hD_hi hD_hi
        have h6 : |6 * N y * D1 s y * D2 s y * D s y| ≤ 6 * (MN * MD ^ 3) := by
          rw [show 6 * N y * D1 s y * D2 s y * D s y = 6 * (N y * D1 s y * D2 s y * D s y) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 6)]
          exact mul_le_mul_of_nonneg_left (hmul4 _ _ _ _ hN0_hi hD1_hi hD2_hi hD_hi) (by norm_num)
        have h7 : |6 * N y * D1 s y ^ 3| ≤ 6 * (MN * MD ^ 3) := by
          rw [show 6 * N y * D1 s y ^ 3 = 6 * (N y * D1 s y * D1 s y * D1 s y) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 6)]
          exact mul_le_mul_of_nonneg_left (hmul4 _ _ _ _ hN0_hi hD1_hi hD1_hi hD1_hi) (by norm_num)
        have htri := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)) h4)) h5)) h6)) h7)
        linarith only [htri]
      exact ((div_le_div₀ (by positivity) hnum (pow_pos hd_lo 4) (pow_le_pow_left₀ hd_lo.le (hD_lo s hs y hy) 4)).trans
        (le_max_right _ _)).trans (le_max_right _ _)

/-- Explicit `C^3` bounds for the numerator `N(y) = (y^2 - α) * b(y)` on `[-r0, r0]`. -/
private lemma moser_num_C3 {r0 α α1 Cb : ℝ} (hr0 : 0 < r0) (hα1 : 0 < α1) (hCb : 0 ≤ Cb)
    (hα : α ∈ Icc (-α1) α1) {b : ℝ → ℝ}
    (hb3 : ContDiffOn ℝ 3 b (Icc (-r0) r0))
    (hb_bd : ∀ i ≤ 3, ∀ y ∈ Icc (-r0) r0, |iteratedDerivWithin i b (Icc (-r0) r0) y| ≤ Cb) :
    ContDiffOn ℝ 3 (fun y => (y ^ 2 - α) * b y) (Icc (-r0) r0) ∧
    ∀ j ≤ 3, ∀ y ∈ Icc (-r0) r0,
      |iteratedDerivWithin j (fun z => (z ^ 2 - α) * b z) (Icc (-r0) r0) y| ≤
        (r0 ^ 2 + α1 + 6 * r0 + 6) * Cb := by
  have hudr0 : UniqueDiffOn ℝ (Icc (-r0) r0) := uniqueDiffOn_Icc (by linarith only [hr0])
  have hq3 : ContDiffOn ℝ 3 (fun y : ℝ => y ^ 2 - α) (Icc (-r0) r0) := by fun_prop
  obtain ⟨hb_d, hb1_d, hb2_d, _⟩ := contDiffOn3_derivs hr0 hb3
  set b1 := derivWithin b (Icc (-r0) r0)
  set b2 := iteratedDerivWithin 2 b (Icc (-r0) r0)
  set b3 := iteratedDerivWithin 3 b (Icc (-r0) r0)
  have hq_d : ∀ z, HasDerivWithinAt (fun w : ℝ => w ^ 2 - α) (2 * z) (Icc (-r0) r0) z := fun z => by
    have h1 := ((hasDerivAt_pow 2 z).sub_const α).hasDerivWithinAt (s := Icc (-r0) r0)
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h1
  have h1_d : ∀ z ∈ Icc (-r0) r0,
      HasDerivWithinAt (fun w => (w ^ 2 - α) * b w) (2 * z * b z + (z ^ 2 - α) * b1 z) (Icc (-r0) r0) z :=
    fun z hz => (hq_d z).mul (hb_d z hz)
  have h2_d : ∀ z ∈ Icc (-r0) r0,
      HasDerivWithinAt (fun w => 2 * w * b w + (w ^ 2 - α) * b1 w)
        (2 * b z + 4 * z * b1 z + (z ^ 2 - α) * b2 z) (Icc (-r0) r0) z := fun z hz => by
    have hd1 := ((hasDerivWithinAt_id z (Icc (-r0) r0)).const_mul 2).mul (hb_d z hz)
    have hd2 := (hq_d z).mul (hb1_d z hz)
    exact (hd1.add hd2).congr_deriv (by dsimp only [id_eq]; ring)
  have h3_d : ∀ z ∈ Icc (-r0) r0,
      HasDerivWithinAt (fun w => 2 * b w + 4 * w * b1 w + (w ^ 2 - α) * b2 w)
        (6 * b1 z + 6 * z * b2 z + (z ^ 2 - α) * b3 z) (Icc (-r0) r0) z := fun z hz => by
    have hd1 := (hb_d z hz).const_mul 2
    have hd2 := ((hasDerivWithinAt_id z (Icc (-r0) r0)).const_mul 4).mul (hb1_d z hz)
    have hd3 := (hq_d z).mul (hb2_d z hz)
    exact ((hd1.add hd2).add hd3).congr_deriv (by dsimp only [id_eq]; ring)
  have he1 : EqOn (derivWithin (fun w => (w ^ 2 - α) * b w) (Icc (-r0) r0))
      (fun z => 2 * z * b z + (z ^ 2 - α) * b1 z) (Icc (-r0) r0) :=
    fun z hz => (h1_d z hz).derivWithin (hudr0 z hz)
  have he2 : EqOn (iteratedDerivWithin 2 (fun w => (w ^ 2 - α) * b w) (Icc (-r0) r0))
      (fun z => 2 * b z + 4 * z * b1 z + (z ^ 2 - α) * b2 z) (Icc (-r0) r0) := fun z hz => by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr he1 (he1 hz)]
    exact (h2_d z hz).derivWithin (hudr0 z hz)
  have he3 : EqOn (iteratedDerivWithin 3 (fun w => (w ^ 2 - α) * b w) (Icc (-r0) r0))
      (fun z => 6 * b1 z + 6 * z * b2 z + (z ^ 2 - α) * b3 z) (Icc (-r0) r0) := fun z hz => by
    rw [iteratedDerivWithin_succ, derivWithin_congr he2 (he2 hz)]
    exact (h3_d z hz).derivWithin (hudr0 z hz)
  refine ⟨hq3.mul hb3, fun j hj y hy => ?_⟩
  have hq_bd : |y ^ 2 - α| ≤ r0 ^ 2 + α1 := by
    have hy2 : |y ^ 2| ≤ r0 ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hy) 2
    exact (abs_sub _ _).trans (add_le_add hy2 (abs_le.mpr hα))
  have hy_bd : |y| ≤ r0 := abs_le.mpr hy
  have hb0 : |b y| ≤ Cb := by simpa only [iteratedDerivWithin_zero] using hb_bd 0 (by omega) y hy
  have hb1 : |b1 y| ≤ Cb := by simpa only [b1, iteratedDerivWithin_one] using hb_bd 1 (by omega) y hy
  have hb2 : |b2 y| ≤ Cb := hb_bd 2 (by omega) y hy
  have hb3' : |b3 y| ≤ Cb := hb_bd 3 le_rfl y hy
  rcases Nat.le_succ_iff.mp hj with hj2 | rfl
  · rcases Nat.le_succ_iff.mp hj2 with hj1 | rfl
    · rcases Nat.le_succ_iff.mp hj1 with hj0 | rfl
      · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj0
        rw [iteratedDerivWithin_zero, abs_mul]
        have := mul_le_mul hq_bd hb0 (abs_nonneg _) (by positivity)
        nlinarith only [this, hr0, hα1, hCb]
      · rw [iteratedDerivWithin_one, he1 hy]
        have h1 : |2 * y * b y| ≤ 2 * r0 * Cb := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have := mul_le_mul hy_bd hb0 (abs_nonneg _) hr0.le; linarith only [this]
        have h2 : |(y ^ 2 - α) * b1 y| ≤ (r0 ^ 2 + α1) * Cb := by
          rw [abs_mul]; exact mul_le_mul hq_bd hb1 (abs_nonneg _) (by positivity)
        have := (abs_add_le _ _).trans (add_le_add h1 h2)
        nlinarith only [this, hr0, hα1, hCb]
    · rw [he2 hy]
      have h1 : |2 * b y| ≤ 2 * Cb := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hb0]
      have h2 : |4 * y * b1 y| ≤ 4 * r0 * Cb := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have := mul_le_mul hy_bd hb1 (abs_nonneg _) hr0.le; linarith only [this]
      have h3 : |(y ^ 2 - α) * b2 y| ≤ (r0 ^ 2 + α1) * Cb := by
        rw [abs_mul]; exact mul_le_mul hq_bd hb2 (abs_nonneg _) (by positivity)
      have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
      nlinarith only [this, hr0, hα1, hCb]
  · rw [he3 hy]
    have h1 : |6 * b1 y| ≤ 6 * Cb := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith only [hb1]
    have h2 : |6 * y * b2 y| ≤ 6 * r0 * Cb := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have := mul_le_mul hy_bd hb2 (abs_nonneg _) hr0.le; linarith only [this]
    have h3 : |(y ^ 2 - α) * b3 y| ≤ (r0 ^ 2 + α1) * Cb := by
      rw [abs_mul]; exact mul_le_mul hq_bd hb3' (abs_nonneg _) (by positivity)
    have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    nlinarith only [this, hr0, hα1, hCb]

/-- Moser conservation law along a non-turning-point trajectory:
`√|Φ(1)^2 - α| * K(Φ(1)) * J(1) = √|y0^2 - α| * Kbar`. -/
private lemma moser_conservation_off_turn {r0 α Kbar : ℝ} (hr0 : 0 < r0)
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
          2 * Real.sqrt (σ * (y ^ 2 - α)) ^ 2 *
            (D s y * derivWithin (v s) (Icc (-r0) r0) y)) * J s = 0 := by
      rw [hrt_sq, hgoal_num, zero_mul]
    dsimp only [y, Pi.mul_apply] at hstep hrt_pos ⊢
    have hrew : (σ * (2 * Φ s * v s (Φ s)) / (2 * Real.sqrt (σ * (Φ s ^ 2 - α))) * D s (Φ s) +
          Real.sqrt (σ * (Φ s ^ 2 - α)) * (K (Φ s) - Kbar + s * (derivWithin K (Icc (-r0) r0) (Φ s) * v s (Φ s)))) * J s +
        Real.sqrt (σ * (Φ s ^ 2 - α)) * D s (Φ s) * (derivWithin (v s) (Icc (-r0) r0) (Φ s) * J s) =
        ((σ * (2 * Φ s * v s (Φ s)) * D s (Φ s) +
          2 * Real.sqrt (σ * (Φ s ^ 2 - α)) ^ 2 *
            (K (Φ s) - Kbar + s * (derivWithin K (Icc (-r0) r0) (Φ s) * v s (Φ s))) +
          2 * Real.sqrt (σ * (Φ s ^ 2 - α)) ^ 2 *
            (D s (Φ s) * derivWithin (v s) (Icc (-r0) r0) (Φ s))) * J s) /
        (2 * Real.sqrt (σ * (Φ s ^ 2 - α))) := by
      field_simp [hrt_pos.ne']
    rw [hrew, hstep, zero_div]
  have hM_const : M_fn 1 = M_fn 0 :=
    Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (0 : ℝ) 1)
      (fun s hs => (hM_d s hs).differentiableWithinAt)
      (fun s hs => by
        have := (hM_d s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
        simpa using this)
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have habs1 : |Φ 1 ^ 2 - α| = σ * (Φ 1 ^ 2 - α) := by
    have hpos1 := hσ_pos 1 (right_mem_Icc.mpr zero_le_one)
    rcases hσ with rfl | rfl
    · rw [one_mul] at hpos1 ⊢; exact abs_of_pos hpos1
    · rw [abs_of_neg (by linarith only [hpos1])]; ring
  have habs0 : |Φ 0 ^ 2 - α| = σ * (Φ 0 ^ 2 - α) := by
    have hpos0 := hσ_pos 0 (left_mem_Icc.mpr zero_le_one)
    rcases hσ with rfl | rfl
    · rw [one_mul] at hpos0 ⊢; exact abs_of_pos hpos0
    · rw [abs_of_neg (by linarith only [hpos0])]; ring
  dsimp only [M_fn] at hM_const
  have hD1 : D 1 (Φ 1) = K (Φ 1) := by dsimp only [D]; ring
  have hD0 : D 0 (Φ 0) = Kbar := by dsimp only [D]; ring
  have hJ0 : J 0 = 1 := by dsimp only [J]; rw [intervalIntegral.integral_same, Real.exp_zero]
  rw [hD1, hD0, hJ0, mul_one, ← habs1, ← habs0] at hM_const
  exact hM_const

/-! ### 2. Headline Theorem: Soft-Edge Moser Parabolic-Cylinder Coordinate (`thm:smo-MPS`) -/

set_option maxHeartbeats 600000 in
/-- **Soft-edge Moser parabolic-cylinder coordinate (`thm:smo-MPS`, Paper J `app_smooth.tex`)**:
given a positive `C^5` weight `K(μ, α, t) ≥ k_lo > 0` on `KP × [-α0, α0] × [-R0, R0]` that is
`C^1` in `α` with `C^5` `α`-derivative `Kα`, there exist `R1, α1 > 0` (`8 α1 ≤ R1^2`), a
barrier parameter `μ₀(μ, α)` (`C^1` in `α`, jointly continuous, `μ₀(μ, 0) = 0`, `∂_α μ₀(μ, 0) = K(μ, 0, 0)/2`),
and a coordinate `ζ(μ, α, t)` (`C^3` in `t` with uniform derivative bounds and positive lower slope,
jointly continuous) satisfying the exact Moser pullback identity
`(1 / 2) √|ζ^2 - 4 μ₀| ∂_t ζ = √|t^2 - α| K(μ, α, t)`,
sign matching `(ζ^2 - 4 μ₀)(t^2 - α) ≥ 0`, and turning-point matching `ζ(±√α) = ±2 √μ₀` for `α ≥ 0`. -/
theorem exists_moser_pc_coord {P : Type*} [TopologicalSpace P] {KP : Set P}
    {R0 α0 k_lo M Mα : ℝ} (hR0 : 0 < R0) (hα0 : 0 < α0) (hk_lo : 0 < k_lo) (hM : 0 ≤ M) (hMα : 0 ≤ Mα)
    (h4α0 : 4 * α0 ≤ R0 ^ 2) {K Kα : P → ℝ → ℝ → ℝ}
    (hK_lo : ∀ μ ∈ KP, ∀ α ∈ Icc (-α0) α0, ∀ t ∈ Icc (-R0) R0, k_lo ≤ K μ α t)
    (hK_cd : ∀ μ ∈ KP, ∀ α ∈ Icc (-α0) α0, ContDiffOn ℝ 5 (K μ α) (Icc (-R0) R0))
    (hK_bd : ∀ μ ∈ KP, ∀ α ∈ Icc (-α0) α0, ∀ j ≤ 5, ∀ t ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (K μ α) (Icc (-R0) R0) t| ≤ M)
    (hK_cont : ContinuousOn (fun p : P × ℝ × ℝ => K p.1 p.2.1 p.2.2) (KP ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hKx_cont : ContinuousOn (fun p : P × ℝ × ℝ => derivWithin (K p.1 p.2.1) (Icc (-R0) R0) p.2.2)
      (KP ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hK0_cont : ∀ j < 5, ContinuousOn (fun p : P × ℝ => iteratedDerivWithin j (K p.1 p.2) (Icc (-R0) R0) 0)
      (KP ×ˢ Icc (-α0) α0))
    (hKα_cd : ∀ μ ∈ KP, ∀ α ∈ Icc (-α0) α0, ContDiffOn ℝ 5 (Kα μ α) (Icc (-R0) R0))
    (hKα_bd : ∀ μ ∈ KP, ∀ α ∈ Icc (-α0) α0, ∀ j ≤ 5, ∀ t ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (Kα μ α) (Icc (-R0) R0) t| ≤ Mα)
    (hKα_cont : ContinuousOn (fun p : P × ℝ × ℝ => Kα p.1 p.2.1 p.2.2) (KP ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hK_dα : ∀ μ ∈ KP, ∀ α ∈ Icc (-α0) α0, ∀ t ∈ Icc (-R0) R0,
      HasDerivWithinAt (fun β => K μ β t) (Kα μ α t) (Icc (-α0) α0) α)
    (hK0_dα : ∀ μ ∈ KP, ∀ j < 5, ∀ α ∈ Icc (-α0) α0,
      HasDerivWithinAt (fun β => iteratedDerivWithin j (K μ β) (Icc (-R0) R0) 0)
        (iteratedDerivWithin j (Kα μ α) (Icc (-R0) R0) 0) (Icc (-α0) α0) α)
    (hKα0_cont : ∀ j < 5, ContinuousOn (fun p : P × ℝ => iteratedDerivWithin j (Kα p.1 p.2) (Icc (-R0) R0) 0)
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
      ContinuousOn (fun p : P × ℝ × ℝ => ζ p.1 p.2.1 p.2.2) (KP ×ˢ Icc (-α1) α1 ×ˢ Icc (-R1) R1) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ContDiffOn ℝ 3 (ζ μ α) (Icc (-R1) R1)) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ t ∈ Icc (-R1) R1, c_lo ≤ derivWithin (ζ μ α) (Icc (-R1) R1) t) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ i ≤ 3, ∀ t ∈ Icc (-R1) R1,
        |iteratedDerivWithin i (ζ μ α) (Icc (-R1) R1) t| ≤ C_ζ) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, |ζ μ α 0| ≤ C_Z * |α|) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ t ∈ Icc (-R1) R1,
        (1 / 2) * Real.sqrt |ζ μ α t ^ 2 - 4 * μ₀ μ α| * derivWithin (ζ μ α) (Icc (-R1) R1) t =
          Real.sqrt |t ^ 2 - α| * K μ α t) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ t ∈ Icc (-R1) R1,
        0 ≤ (ζ μ α t ^ 2 - 4 * μ₀ μ α) * (t ^ 2 - α) ∧ (ζ μ α t ^ 2 = 4 * μ₀ μ α ↔ t ^ 2 = α)) ∧
      (∀ μ ∈ KP, ∀ α ∈ Icc 0 α1,
        ζ μ α (Real.sqrt α) = 2 * Real.sqrt (μ₀ μ α) ∧
        ζ μ α (-Real.sqrt α) = -2 * Real.sqrt (μ₀ μ α)) := by
  have hudR0 : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
  -- Step 1: Solve the `λ = 3` weighted transport equation for `g = -K`:
  obtain ⟨c, b, Cc, Cc', Cb, hCc_nn, hCc'_nn, hCb_nn, hb_cd, hc_C1, hb_ode, hc_bd, hc'_bd, hb_bd,
      hc_cont, hb_cont, hc0, _⟩ :=
    wt_transport_solve_C3 (lam := 3) (R0 := R0) (α0 := α0) (M := M) (Mα := Mα)
      (by norm_num) hR0 hα0 hM hMα h4α0 (g := fun μ α => -(K μ α)) (gα := fun μ α => -(Kα μ α))
      (fun μ hμ α hα => (hK_cd μ hμ α hα).neg)
      (fun μ hμ α hα j hj t ht => by
        rw [iteratedDerivWithin_neg, abs_neg]; exact hK_bd μ hμ α hα j hj t ht)
      hK_cont.neg
      (by
        refine hKx_cont.neg.congr fun p hp => ?_
        have hd := (((hK_cd p.1 hp.1 p.2.1 hp.2.1).of_le (by norm_num)).differentiableOn one_ne_zero p.2.2 hp.2.2).hasDerivWithinAt
        exact hd.neg.derivWithin (hudR0 p.2.2 hp.2.2))
      (fun j hj => (hK0_cont j hj).neg.congr fun p _ => by
        dsimp only [Pi.neg_apply]; rw [iteratedDerivWithin_neg])
      (fun μ hμ α hα => (hKα_cd μ hμ α hα).neg)
      (fun μ hμ α hα j hj t ht => by
        rw [iteratedDerivWithin_neg, abs_neg]; exact hKα_bd μ hμ α hα j hj t ht)
      hKα_cont.neg
      (fun μ hμ α hα t ht => (hK_dα μ hμ α hα t ht).neg)
      (fun μ hμ j hj α hα => by
        have h1 := (hK0_dα μ hμ j hj α hα).neg
        have heq : (fun β => iteratedDerivWithin j (-(K μ β)) (Icc (-R0) R0) 0) =
            fun β => -iteratedDerivWithin j (K μ β) (Icc (-R0) R0) 0 := by
          ext β; rw [iteratedDerivWithin_neg]
        rw [heq, iteratedDerivWithin_neg]; exact h1)
      (fun j hj => (hKα0_cont j hj).neg.congr fun p _ => by
        dsimp only [Pi.neg_apply]; rw [iteratedDerivWithin_neg])
  set Kbar : P → ℝ → ℝ := fun μ α => -c μ α
  -- Choose shrunk radii `r0, r, R1, α1`:
  set r0 : ℝ := min R0 (min 1 (k_lo / (16 * (Cb + 1))))
  have hr0 : 0 < r0 := lt_min hR0 (lt_min one_pos (by positivity))
  have hr0_R0 : r0 ≤ R0 := min_le_left _ _
  have hr0_k : r0 ≤ k_lo / (16 * (Cb + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  set r : ℝ := r0 / 2
  set R1 : ℝ := r0 / 4
  have hr : 0 < r := by dsimp only [r]; linarith only [hr0]
  have hR1 : 0 < R1 := by dsimp only [R1]; linarith only [hr0]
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
  -- Lower bound `Kbar μ α ≥ 3 * k_lo / 4 ≥ k_lo / 2` on `[-α1, α1]`:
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
  -- Define `μ₀ μ α := α * Kbar μ α / 2`:
  set μ₀ : P → ℝ → ℝ := fun μ α => α * Kbar μ α / 2
  have hμ₀_d : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1,
      HasDerivWithinAt (μ₀ μ) ((Kbar μ α + α * derivWithin (Kbar μ) (Icc (-α1) α1) α) / 2) (Icc (-α1) α1) α := by
    intro μ hμ α hα
    have hKbd := (((hc_C1 μ hμ).mono hsubα).neg.differentiableOn one_ne_zero α hα).hasDerivWithinAt
    exact (((hasDerivWithinAt_id α (Icc (-α1) α1)).mul hKbd).div_const 2).congr_deriv (by dsimp only [id_eq]; ring)
  -- Step 2: Moser vector field `v μ α s y = (y^2 - α) * b μ α y / ((1 - s) Kbar + s K)` on `[-r0, r0]`:
  set D : P → ℝ → ℝ → ℝ → ℝ := fun μ α s y => (1 - s) * Kbar μ α + s * K μ α y
  set v : P → ℝ → ℝ → ℝ → ℝ := fun μ α s y => (y ^ 2 - α) * b μ α y / D μ α s y
  have hD_lo : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r0) r0,
      k_lo / 2 ≤ D μ α s y := fun μ hμ α hα s hs y hy => by
    have h1 : k_lo / 2 ≤ Kbar μ α := by linarith only [hKbar_lo μ hμ α hα, hk_lo]
    have h2 : k_lo / 2 ≤ K μ α y := by linarith only [hK_lo μ hμ α (hsubα hα) y (hsubR hy), hk_lo]
    dsimp only [D]; nlinarith only [h1, h2, hs.1, hs.2]
  set MN : ℝ := (r0 ^ 2 + α1 + 6 * r0 + 6) * Cb
  set MD : ℝ := max Cc M
  have hMN_nn : 0 ≤ MN := by positivity
  have hMD_nn : 0 ≤ MD := le_trans hCc_nn (le_max_left _ _)
  set Mv : ℝ := max (2 * MN * MD / (k_lo / 2) ^ 2)
    (max (6 * MN * MD ^ 2 / (k_lo / 2) ^ 3) (26 * MN * MD ^ 3 / (k_lo / 2) ^ 4))
  have hv_C3 : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, 0 ≤ Mv ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 3 (v μ α s) (Icc (-r0) r0)) ∧
      (∀ j ≤ 3, ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin j (v μ α p.1) (Icc (-r0) r0) p.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0)) ∧
      (∀ j ∈ Icc 1 3, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r0) r0,
        |iteratedDerivWithin j (v μ α s) (Icc (-r0) r0) y| ≤ Mv) := by
    intro μ hμ α hα
    have hN := moser_num_C3 hr0 hα1 hCb_nn hα ((hb_cd μ hμ α (hsubα hα)).mono hsubR)
      (fun i hi y hy => by
        rw [iteratedDerivWithin_Icc_subset (by linarith only [hr0]) (by linarith only [hR0]) hsubR
          ((hb_cd μ hμ α (hsubα hα)).of_le (by exact_mod_cast hi)) hy]
        exact hb_bd μ hμ α (hsubα hα) i hi y (hsubR hy))
    exact moser_vf_C3 hr0 (half_pos hk_lo) hMN_nn hMD_nn hN.1
      (((hK_cd μ hμ α (hsubα hα)).of_le (by norm_num)).mono hsubR) hN.2
      (fun j hj y hy => by
        rw [iteratedDerivWithin_Icc_subset (by linarith only [hr0]) (by linarith only [hR0]) hsubR
          ((hK_cd μ hμ α (hsubα hα)).of_le (by exact_mod_cast (by omega : j ≤ 5))) hy]
        exact (hK_bd μ hμ α (hsubα hα) j (by omega) y (hsubR hy)).trans (le_max_right _ _))
      ((hKbar_hi μ hμ α hα).trans (le_max_left _ _))
      (hD_lo μ hμ α hα)
  have hMv_nn : 0 ≤ Mv := le_trans (by positivity) (le_max_left _ _)
  -- Step 3: Uniform bound `|v| ≤ L := r0 / 4` and 1D flow `Φ`:
  set L : ℝ := r0 / 4
  have hL_nn : 0 ≤ L := by dsimp only [L]; linarith only [hr0]
  have hv_bd : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r0) r0, |v μ α s y| ≤ L := by
    intro μ hμ α hα s hs y hy
    have hDpos : 0 < D μ α s y := lt_of_lt_of_le (half_pos hk_lo) (hD_lo μ hμ α hα s hs y hy)
    have hq : |y ^ 2 - α| ≤ 2 * r0 ^ 2 := by
      have hy2 : |y ^ 2| ≤ r0 ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hy) 2
      have hα_le : |α| ≤ r0 ^ 2 := (abs_le.mpr hα).trans (by nlinarith only [hα1_r0, hr0])
      exact (abs_sub _ _).trans (by linarith only [hy2, hα_le])
    have hb0 : |b μ α y| ≤ Cb := by
      simpa only [iteratedDerivWithin_zero] using hb_bd μ hμ α (hsubα hα) 0 (by omega) y (hsubR hy)
    dsimp only [v]; rw [abs_div, abs_mul, abs_of_pos hDpos]
    have h1 : |y ^ 2 - α| * |b μ α y| / D μ α s y ≤ 2 * r0 ^ 2 * Cb / (k_lo / 2) :=
      div_le_div₀ (by positivity) (mul_le_mul hq hb0 (abs_nonneg _) (by positivity))
        (half_pos hk_lo) (hD_lo μ hμ α hα s hs y hy)
    have h2 : 2 * r0 ^ 2 * Cb / (k_lo / 2) ≤ r0 / 4 := by
      rw [div_le_iff₀ (half_pos hk_lo)]
      have hpos : 0 < 16 * (Cb + 1) := by positivity
      have hr0' : 16 * (Cb + 1) * r0 ≤ k_lo := by
        have := mul_le_mul_of_nonneg_left hr0_k hpos.le
        field_simp [hpos.ne'] at this; linarith only [this]
      nlinarith only [hr0', hr0, hCb_nn]
    exact h1.trans h2
  have hΦ_ex : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∃ Φ : ℝ → ℝ → ℝ,
      (∀ y ∈ Icc (-r) r, Φ 0 y = y) ∧
      (∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, |Φ s y - y| ≤ L * s) ∧
      (∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, Φ s y ∈ Icc (-r0) r0) ∧
      (∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => Φ t y) (v μ α s (Φ s y)) (Icc 0 1) s) ∧
      (∀ y₁ ∈ Icc (-r) r, ∀ y₂ ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
        |Φ s y₁ - Φ s y₂| ≤ Real.exp (Mv * s) * |y₁ - y₂|) := by
    intro μ hμ α hα
    have hlip : ∀ s ∈ Icc (0 : ℝ) 1, LipschitzOnWith ⟨Mv, hMv_nn⟩ (v μ α s) (Icc (-r0) r0) := fun s hs =>
      lipschitzOnWith_Icc_of_hasDerivWithinAt_le hMv_nn
        (fun y hy => (((hv_C3 μ hμ α hα).2.1 s hs).of_le (by norm_num) |>.differentiableOn one_ne_zero y hy).hasDerivWithinAt)
        (fun y hy => by simpa only [iteratedDerivWithin_one] using (hv_C3 μ hμ α hα).2.2.2 1 ⟨le_rfl, by omega⟩ s hs y hy)
    have hcont : ∀ y ∈ Icc (-r0) r0, ContinuousOn (fun s => v μ α s y) (Icc 0 1) := fun y hy => by
      have hc0 : ContinuousOn (fun p : ℝ × ℝ => v μ α p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) := by
        simpa only [iteratedDerivWithin_zero] using (hv_C3 μ hμ α hα).2.2.1 0 (Nat.zero_le 3)
      exact hc0.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hy⟩)
    exact flow1D_exists hr0 hr hL_nn hMv_nn (by dsimp only [L, r]; linarith only [hr0]) hlip hcont (hv_bd μ hμ α hα)
  classical
  obtain ⟨Φ, hΦ0, hΦ_diff, hΦ_mem, hΦ_d, hΦ_lip⟩ :
      ∃ Φ : P → ℝ → ℝ → ℝ → ℝ,
        (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ y ∈ Icc (-r) r, Φ μ α 0 y = y) ∧
        (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, |Φ μ α s y - y| ≤ L * s) ∧
        (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, Φ μ α s y ∈ Icc (-r0) r0) ∧
        (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun t => Φ μ α t y) (v μ α s (Φ μ α s y)) (Icc 0 1) s) ∧
        (∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ y₁ ∈ Icc (-r) r, ∀ y₂ ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
          |Φ μ α s y₁ - Φ μ α s y₂| ≤ Real.exp (Mv * s) * |y₁ - y₂|) := by
    refine ⟨fun μ α s y => if h : μ ∈ KP ∧ α ∈ Icc (-α1) α1 then (hΦ_ex μ h.1 α h.2).choose s y else 0,
      fun μ hμ α hα y hy => by simp only [hμ, hα, and_self, ↓reduceDIte]; exact (hΦ_ex μ hμ α hα).choose_spec.1 y hy,
      fun μ hμ α hα y hy s hs => by simp only [hμ, hα, and_self, ↓reduceDIte]; exact (hΦ_ex μ hμ α hα).choose_spec.2.1 y hy s hs,
      fun μ hμ α hα y hy s hs => by simp only [hμ, hα, and_self, ↓reduceDIte]; exact (hΦ_ex μ hμ α hα).choose_spec.2.2.1 y hy s hs,
      fun μ hμ α hα y hy s hs => by
        have h1 := (hΦ_ex μ hμ α hα).choose_spec.2.2.2.1 y hy s hs
        have heq : ∀ t, (if h : μ ∈ KP ∧ α ∈ Icc (-α1) α1 then (hΦ_ex μ h.1 α h.2).choose t y else 0) =
            (hΦ_ex μ hμ α hα).choose t y := fun t => by simp only [hμ, hα, and_self, ↓reduceDIte]
        exact (h1.congr (fun t _ => heq t) (heq s)).congr_deriv (by dsimp only; rw [heq s]),
      fun μ hμ α hα y₁ hy₁ y₂ hy₂ s hs => by
        simp only [hμ, hα, and_self, ↓reduceDIte]; exact (hΦ_ex μ hμ α hα).choose_spec.2.2.2.2 y₁ hy₁ y₂ hy₂ s hs⟩
  -- Joint continuity of `v` and `Φ`:
  have hv_joint : ContinuousOn (fun q : (P × ℝ) × ℝ × ℝ => v q.1.1 q.1.2 q.2.1 q.2.2)
      ((KP ×ˢ Icc (-α1) α1) ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) := by
    have hnum : ContinuousOn (fun q : (P × ℝ) × ℝ × ℝ => (q.2.2 ^ 2 - q.1.2) * b q.1.1 q.1.2 q.2.2)
        ((KP ×ˢ Icc (-α1) α1) ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) :=
      ((by fun_prop : Continuous fun q : (P × ℝ) × ℝ × ℝ => q.2.2 ^ 2 - q.1.2).continuousOn).mul
        (hb_cont.comp (by fun_prop : Continuous fun q : (P × ℝ) × ℝ × ℝ => (q.1.1, q.1.2, q.2.2)).continuousOn
          (fun (q : (P × ℝ) × ℝ × ℝ) (hq : q ∈ (KP ×ˢ Icc (-α1) α1) ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) =>
            ⟨hq.1.1, hsubα hq.1.2, hsubR hq.2.2⟩))
    have hden : ContinuousOn (fun q : (P × ℝ) × ℝ × ℝ => D q.1.1 q.1.2 q.2.1 q.2.2)
        ((KP ×ˢ Icc (-α1) α1) ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) :=
      (((by fun_prop : Continuous fun q : (P × ℝ) × ℝ × ℝ => 1 - q.2.1).continuousOn).mul
        (hc_cont.neg.comp (by fun_prop : Continuous fun q : (P × ℝ) × ℝ × ℝ => (q.1.1, q.1.2)).continuousOn
          (fun (q : (P × ℝ) × ℝ × ℝ) (hq : q ∈ (KP ×ˢ Icc (-α1) α1) ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) =>
            ⟨hq.1.1, hsubα hq.1.2⟩))).add
        (((by fun_prop : Continuous fun q : (P × ℝ) × ℝ × ℝ => q.2.1).continuousOn).mul
          (hK_cont.comp (by fun_prop : Continuous fun q : (P × ℝ) × ℝ × ℝ => (q.1.1, q.1.2, q.2.2)).continuousOn
            (fun (q : (P × ℝ) × ℝ × ℝ) (hq : q ∈ (KP ×ˢ Icc (-α1) α1) ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) =>
              ⟨hq.1.1, hsubα hq.1.2, hsubR hq.2.2⟩)))
    exact hnum.div hden (fun q hq => (lt_of_lt_of_le (half_pos hk_lo) (hD_lo q.1.1 hq.1.1 q.1.2 hq.1.2 q.2.1 hq.2.1 q.2.2 hq.2.2)).ne')
  have hΦ_joint : ContinuousOn (fun q : (P × ℝ) × ℝ × ℝ => Φ q.1.1 q.1.2 q.2.1 q.2.2)
      ((KP ×ˢ Icc (-α1) α1) ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) :=
    flow1D_joint_cont (P := P × ℝ) (KP := KP ×ˢ Icc (-α1) α1) (R0 := r0) (r := r) (L := L) (K := Mv)
      hL_nn hMv_nn (v := fun p => v p.1 p.2) (Φ := fun p => Φ p.1 p.2) hv_joint
      (fun p hp s hs => lipschitzOnWith_Icc_of_hasDerivWithinAt_le hMv_nn
        (fun y hy => (((hv_C3 p.1 hp.1 p.2 hp.2).2.1 s hs).of_le (by norm_num) |>.differentiableOn one_ne_zero y hy).hasDerivWithinAt)
        (fun y hy => by simpa only [iteratedDerivWithin_one] using (hv_C3 p.1 hp.1 p.2 hp.2).2.2.2 1 ⟨le_rfl, by omega⟩ s hs y hy))
      (fun p hp s hs y hy => hv_bd p.1 hp.1 p.2 hp.2 s hs y hy)
      (fun p hp y hy => hΦ0 p.1 hp.1 p.2 hp.2 y hy)
      (fun p hp y hy s hs => hΦ_mem p.1 hp.1 p.2 hp.2 y hy s hs)
      (fun p hp y hy s hs => hΦ_d p.1 hp.1 p.2 hp.2 y hy s hs)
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
    fun μ hμ α hα => flow1D_C3 hr0 hr hMv_nn (hv_C3 μ hμ α hα).2.1 (hv_C3 μ hμ α hα).2.2.1
      (hv_C3 μ hμ α hα).2.2.2 (hΦ0 μ hμ α hα) (hΦ_mem μ hμ α hα) (hΦ_d μ hμ α hα) (hΦ_lip μ hμ α hα)
  -- Step 4: Invert `F(μ, α, y) := Φ μ α 1 y` on `[-r, r] → [-R1, R1]` via `inv1D_C3`:
  set MF : ℝ := max (Real.exp Mv) (max (Mv * Real.exp Mv ^ 2) (Mv * Real.exp Mv ^ 3 + 2 * Mv ^ 2 * Real.exp Mv ^ 3))
  have hMF_nn : 0 ≤ MF := le_trans (Real.exp_pos _).le (le_max_left _ _)
  obtain ⟨φ, Mφ, hMφ_nn, hφ_mem, hΦφ, hφΦ, hφ_cont, hφ_cd, hφ_d, hφ_bd⟩ :=
    inv1D_C3 (P := P × ℝ) (KP := KP ×ˢ Icc (-α1) α1) (r := r) (r2 := R1) (c0 := Real.exp (-Mv)) (MF := MF)
      hr hR1 (Real.exp_pos _) hMF_nn (F := fun p y => Φ p.1 p.2 1 y)
      (hΦ_joint.comp (by fun_prop : Continuous fun q : (P × ℝ) × ℝ => (q.1, (1 : ℝ), q.2)).continuousOn
        (fun q hq => ⟨hq.1, right_mem_Icc.mpr zero_le_one, hq.2⟩))
      (fun p hp => (hΦ_C3 p.1 hp.1 p.2 hp.2).2.1 1 (right_mem_Icc.mpr zero_le_one))
      (fun p hp y hy => (hΦ_C3 p.1 hp.1 p.2 hp.2).2.2.1 1 (right_mem_Icc.mpr zero_le_one) y hy)
      (fun p hp i hi y hy => by
        have hb := (hΦ_C3 p.1 hp.1 p.2 hp.2).2.2.2 1 (right_mem_Icc.mpr zero_le_one) y hy
        have hcases : i = 1 ∨ i = 2 ∨ i = 3 := by have := hi.1; have := hi.2; omega
        rcases hcases with rfl | rfl | rfl
        · exact hb.1.trans (le_max_left _ _)
        · exact (hb.2.1.trans (le_max_left _ _)).trans (le_max_right _ _)
        · exact (hb.2.2.trans (le_max_right _ _)).trans (le_max_right _ _))
      (fun p hp => by
        have hd := hΦ_diff p.1 hp.1 p.2 hp.2 (-r) (left_mem_Icc.mpr (by linarith only [hr])) 1 (right_mem_Icc.mpr zero_le_one)
        have := (abs_le.mp hd).2; dsimp only [L, r, R1] at this ⊢; linarith only [this])
      (fun p hp => by
        have hd := hΦ_diff p.1 hp.1 p.2 hp.2 r (right_mem_Icc.mpr (by linarith only [hr])) 1 (right_mem_Icc.mpr zero_le_one)
        have := (abs_le.mp hd).1; dsimp only [L, r, R1] at this ⊢; linarith only [this])
  -- Step 5: Fixed points `Φ μ α s (±√α) = ±√α` and strict monotonicity of `Φ μ α s`:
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
        (fun y hy => (((hv_C3 μ hμ α hαI).2.1 t ht).of_le (by norm_num) |>.differentiableOn one_ne_zero y hy).hasDerivWithinAt)
        (fun y hy => by simpa only [iteratedDerivWithin_one] using (hv_C3 μ hμ α hαI).2.2.2 1 ⟨le_rfl, by omega⟩ t ht y hy)
    exact flow1D_unique hMv_nn hlip (hΦ0 μ hμ α hαI _ hpt_r) (hΦ_mem μ hμ α hαI _ hpt_r) (fun _ _ => hpt_r0)
      (hΦ_d μ hμ α hαI _ hpt_r) (fun t ht => by rw [hv0 t ht]; exact hasDerivWithinAt_const t (Icc (0 : ℝ) 1) _) s hs
  have hΦ_strictMono : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, ∀ s ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun y => Φ μ α s y) (Icc (-r) r) := by
    intro μ hμ α hα s hs y₁ hy₁ y₂ hy₂ hlt
    have hsub : Icc y₁ y₂ ⊆ Icc (-r) r := Icc_subset_Icc hy₁.1 hy₂.2
    obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope (fun y => Φ μ α s y)
      (derivWithin (fun y => Φ μ α s y) (Icc (-r) r)) hlt
      (((hΦ_C3 μ hμ α hα).2.1 s hs).continuousOn.mono hsub) (fun z hz =>
        ((((hΦ_C3 μ hμ α hα).2.1 s hs).of_le (by norm_num)).differentiableOn one_ne_zero z
          (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt hy₁.1 hz.1) (lt_of_lt_of_le hz.2 hy₂.2)))
    have hpos : 0 < derivWithin (fun y => Φ μ α s y) (Icc (-r) r) c :=
      lt_of_lt_of_le (Real.exp_pos _) ((hΦ_C3 μ hμ α hα).2.2.1 s hs c (hsub ⟨hc.1.le, hc.2.le⟩))
    rw [hcmvt] at hpos
    have hdiff := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hpos
    dsimp only at hdiff ⊢
    linarith only [hdiff]
  -- Step 6: Moser conservation law for all `y0 ∈ [-r, r]`:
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
        have hc1 : ContinuousOn (fun p : ℝ × ℝ => derivWithin (v μ α p.1) (Icc (-r0) r0) p.2)
            (Icc (0 : ℝ) 1 ×ˢ Icc (-r0) r0) := by
          simpa only [iteratedDerivWithin_one] using (hv_C3 μ hμ α hα).2.2.1 1 (by omega)
        have hpair : ContinuousOn (fun τ : ℝ => (τ, Φ μ α τ y0)) (Icc (0 : ℝ) 1) :=
          continuousOn_id.prodMk (HasDerivWithinAt.continuousOn (hΦ_d μ hμ α hα y0 hy0))
        exact hc1.comp hpair (fun (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) => ⟨hτ, hΦ_mem μ hμ α hα y0 hy0 τ hτ⟩)
      have hode_r0 : ∀ y ∈ Icc (-r0) r0,
          (y ^ 2 - α) * derivWithin (b μ α) (Icc (-r0) r0) y + 3 * y * b μ α y = Kbar μ α - K μ α y := by
        intro y hy
        have hdeq : derivWithin (b μ α) (Icc (-r0) r0) y = derivWithin (b μ α) (Icc (-R0) R0) y := by
          simpa only [iteratedDerivWithin_one] using
            iteratedDerivWithin_Icc_subset (n := 1) (by linarith only [hr0]) (by linarith only [hR0]) hsubR
              ((hb_cd μ hμ α (hsubα hα)).of_le (by norm_num)) hy
        rw [hdeq]
        have h1 := hb_ode μ hμ α (hsubα hα) y (hsubR hy)
        dsimp only [Kbar, Pi.neg_apply] at h1 ⊢; linarith only [h1]
      have hcons := moser_conservation_off_turn hr0 hσ
        (((hK_cd μ hμ α (hsubα hα)).of_le (by norm_num)).mono hsubR)
        (((hb_cd μ hμ α (hsubα hα)).of_le (by norm_num)).mono hsubR)
        (fun s hs y hy => lt_of_lt_of_le (half_pos hk_lo) (hD_lo μ hμ α hα s hs y hy))
        hode_r0 (hΦ_mem μ hμ α hα y0 hy0) (hΦ_d μ hμ α hα y0 hy0) hv1c hσ_pos
      rw [hΦ0 μ hμ α hα y0 hy0] at hcons
      rw [((hΦ_C3 μ hμ α hα).1 1 (right_mem_Icc.mpr zero_le_one) y0 hy0).derivWithin
        (uniqueDiffOn_Icc (by linarith only [hr]) y0 hy0)]
      exact hcons
  -- Step 7: Rescale `ζ μ α t := √(2 * Kbar μ α) * φ (μ, α) t` and package all conclusions:
  set Cfac : P → ℝ → ℝ := fun μ α => Real.sqrt (2 * Kbar μ α)
  set ζ : P → ℝ → ℝ → ℝ := fun μ α t => Cfac μ α * φ (μ, α) t
  set c_lo : ℝ := Real.sqrt k_lo * (Real.exp Mv)⁻¹
  set C_ζ : ℝ := Real.sqrt (2 * Cc) * Mφ
  set C_Z : ℝ := C_ζ * ((2 * Cb / k_lo) * Real.exp Mv) + 1
  set C_μ : ℝ := α1 * Cc / 2
  set C_μ' : ℝ := (Cc + α1 * Cc') / 2
  have hc_lo_pos : 0 < c_lo := by positivity
  have hC_ζ_nn : 0 ≤ C_ζ := by positivity
  have hC_Z_pos : 0 < C_Z := by positivity
  have hC_μ_nn : 0 ≤ C_μ := by positivity
  have hC_μ'_nn : 0 ≤ C_μ' := by positivity
  have hCfac_lo : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, Real.sqrt k_lo ≤ Cfac μ α := fun μ hμ α hα =>
    Real.sqrt_le_sqrt (by linarith only [hKbar_lo μ hμ α hα, hk_lo])
  have hCfac_hi : ∀ μ ∈ KP, ∀ α ∈ Icc (-α1) α1, Cfac μ α ≤ Real.sqrt (2 * Cc) := fun μ hμ α hα =>
    Real.sqrt_le_sqrt (by have := (abs_le.mp (hKbar_hi μ hμ α hα)).2; linarith only [this])
  refine ⟨R1, α1, c_lo, C_ζ, C_Z, C_μ, C_μ', μ₀, ζ,
    hR1, hR1_R0, hα1, hα1_α0, h8α1, hc_lo_pos, hC_ζ_nn, hC_Z_pos, hC_μ_nn, hC_μ'_nn,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · exact (continuousOn_snd.mul (hc_cont.neg.mono (prod_subset_prod_right hsubα))).div_const 2
  · have hCfac_c : ContinuousOn (fun p : P × ℝ × ℝ => Cfac p.1 p.2.1) (KP ×ˢ Icc (-α1) α1 ×ˢ Icc (-R1) R1) :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul
        ((hc_cont.neg.mono (prod_subset_prod_right hsubα)).comp
          (by fun_prop : Continuous fun p : P × ℝ × ℝ => (p.1, p.2.1)).continuousOn
          (fun (p : P × ℝ × ℝ) (hp : p ∈ KP ×ˢ Icc (-α1) α1 ×ˢ Icc (-R1) R1) => ⟨hp.1, hp.2.1⟩)))
    have hφ_c : ContinuousOn (fun p : P × ℝ × ℝ => φ (p.1, p.2.1) p.2.2) (KP ×ˢ Icc (-α1) α1 ×ˢ Icc (-R1) R1) :=
      hφ_cont.comp (by fun_prop : Continuous fun p : P × ℝ × ℝ => ((p.1, p.2.1), p.2.2)).continuousOn
        (fun (p : P × ℝ × ℝ) (hp : p ∈ KP ×ˢ Icc (-α1) α1 ×ˢ Icc (-R1) R1) => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    exact hCfac_c.mul hφ_c
  · intro μ hμ α hα; exact contDiffOn_const.mul (hφ_cd (μ, α) ⟨hμ, hα⟩)
  · intro μ hμ α hα t ht
    have hd : derivWithin (ζ μ α) (Icc (-R1) R1) t = Cfac μ α * derivWithin (φ (μ, α)) (Icc (-R1) R1) t :=
      ((((hφ_cd (μ, α) ⟨hμ, hα⟩).of_le (by norm_num)).differentiableOn one_ne_zero t ht).hasDerivWithinAt.const_mul
        (Cfac μ α)).derivWithin (uniqueDiffOn_Icc (by linarith only [hR1]) t ht)
    rw [hd, hφ_d (μ, α) ⟨hμ, hα⟩ t ht]
    have hF1_le : derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) (φ (μ, α) t) ≤ Real.exp Mv := by
      have h1 := ((hΦ_C3 μ hμ α hα).2.2.2 1 (right_mem_Icc.mpr zero_le_one) (φ (μ, α) t) (hφ_mem (μ, α) ⟨hμ, hα⟩ t ht)).1
      rw [iteratedDerivWithin_one] at h1; exact (le_abs_self _).trans h1
    have hF1_pos : 0 < derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) (φ (μ, α) t) :=
      lt_of_lt_of_le (Real.exp_pos _) ((hΦ_C3 μ hμ α hα).2.2.1 1 (right_mem_Icc.mpr zero_le_one) (φ (μ, α) t) (hφ_mem (μ, α) ⟨hμ, hα⟩ t ht))
    exact mul_le_mul (hCfac_lo μ hμ α hα) (inv_anti₀ hF1_pos hF1_le) (by positivity) (Real.sqrt_nonneg _)
  · intro μ hμ α hα i hi t ht
    rw [show ζ μ α = fun s => Cfac μ α * φ (μ, α) s from rfl, iteratedDerivWithin_const_mul_field,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (hCfac_hi μ hμ α hα) (hφ_bd (μ, α) ⟨hμ, hα⟩ i hi t ht) (abs_nonneg _) (Real.sqrt_nonneg _)
  · -- `|ζ μ α 0| ≤ C_Z * |α|` via Gronwall on `Φ μ α s 0`:
    intro μ hμ α hα
    have h0r : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith only [hr], hr.le⟩
    have h0r0 : (0 : ℝ) ∈ Icc (-r0) r0 := ⟨by linarith only [hr0], hr0.le⟩
    have h0R1 : (0 : ℝ) ∈ Icc (-R1) R1 := ⟨by linarith only [hR1], hR1.le⟩
    have hlip_v : ∀ s ∈ Icc (0 : ℝ) 1, LipschitzOnWith ⟨Mv, hMv_nn⟩ (v μ α s) (Icc (-r0) r0) := fun s hs =>
      lipschitzOnWith_Icc_of_hasDerivWithinAt_le hMv_nn
        (fun y hy => (((hv_C3 μ hμ α hα).2.1 s hs).of_le (by norm_num) |>.differentiableOn one_ne_zero y hy).hasDerivWithinAt)
        (fun y hy => by simpa only [iteratedDerivWithin_one] using (hv_C3 μ hμ α hα).2.2.2 1 ⟨le_rfl, by omega⟩ s hs y hy)
    have hv0_bd : ∀ s ∈ Icc (0 : ℝ) 1, |v μ α s 0| ≤ (2 * Cb / k_lo) * |α| := fun s hs => by
      have hDpos : 0 < D μ α s 0 := lt_of_lt_of_le (half_pos hk_lo) (hD_lo μ hμ α hα s hs 0 h0r0)
      have hb0 : |b μ α 0| ≤ Cb := by
        simpa only [iteratedDerivWithin_zero] using hb_bd μ hμ α (hsubα hα) 0 (by omega) 0 (hsubR h0r0)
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
      (fun _ _ => by simp) (fun t ht => hΦ_mem μ hμ α hα 0 h0r t ⟨ht.1, ht.2.le⟩)
      continuousOn_const (fun t _ => hasDerivWithinAt_const t (Ici t) (0 : ℝ))
      (fun t ht => by
        rw [Real.dist_eq, zero_sub, abs_neg]; exact hv0_bd t ⟨ht.1, ht.2.le⟩)
      (fun _ _ => h0r0) (by rw [hΦ0 μ hμ α hα 0 h0r, dist_self]) 1 (right_mem_Icc.mpr zero_le_one)
    have hΦ10_bd : |Φ μ α 1 0| ≤ (2 * Cb / k_lo) * |α| * Real.exp Mv := by
      rw [Real.dist_eq, sub_zero, zero_add, sub_zero] at hgron
      have hgb : gronwallBound 0 Mv ((2 * Cb / k_lo) * |α|) 1 ≤ (2 * Cb / k_lo) * |α| * Real.exp Mv := by
        unfold gronwallBound
        split_ifs with hM0
        · rw [hM0, Real.exp_zero, mul_one, zero_add]
        · have hMpos : 0 < Mv := lt_of_le_of_ne hMv_nn (Ne.symm hM0)
          have hsub : Real.exp Mv - 1 ≤ Mv * Real.exp Mv := by
            have h := Real.add_one_le_exp (-Mv)
            have hmul : (-Mv + 1) * Real.exp Mv ≤ 1 := by
              calc (-Mv + 1) * Real.exp Mv ≤ Real.exp (-Mv) * Real.exp Mv :=
                    mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
                _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            linarith only [hmul]
          rw [zero_mul, zero_add, mul_one, div_mul_eq_mul_div, div_le_iff₀ hMpos]
          calc (2 * Cb / k_lo) * |α| * (Real.exp Mv - 1) ≤ (2 * Cb / k_lo) * |α| * (Mv * Real.exp Mv) :=
                mul_le_mul_of_nonneg_left hsub (by positivity)
            _ = (2 * Cb / k_lo) * |α| * Real.exp Mv * Mv := by ring
      exact hgron.trans hgb
    have hΦ10_R1 : Φ μ α 1 0 ∈ Icc (-R1) R1 := by
      have hd := hΦ_diff μ hμ α hα 0 h0r 1 (right_mem_Icc.mpr zero_le_one)
      rw [sub_zero, mul_one] at hd; exact abs_le.mp hd
    have hφΦ0 : φ (μ, α) (Φ μ α 1 0) = 0 := hφΦ (μ, α) ⟨hμ, hα⟩ 0 h0r hΦ10_R1
    have hφ_lip := lipschitzOnWith_Icc_of_hasDerivWithinAt_le hMφ_nn
      (fun s hs => (((hφ_cd (μ, α) ⟨hμ, hα⟩).of_le (by norm_num)).differentiableOn one_ne_zero s hs).hasDerivWithinAt)
      (fun s hs => by simpa only [iteratedDerivWithin_one] using hφ_bd (μ, α) ⟨hμ, hα⟩ 1 (by omega) s hs)
    have hφ0_bd : |φ (μ, α) 0| ≤ Mφ * |Φ μ α 1 0| := by
      have hd := hφ_lip.dist_le_mul 0 h0R1 (Φ μ α 1 0) hΦ10_R1
      rw [hφΦ0, Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg] at hd
      exact hd
    dsimp only [ζ]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : Cfac μ α * |φ (μ, α) 0| ≤ C_ζ * ((2 * Cb / k_lo) * Real.exp Mv) * |α| := by
      calc Cfac μ α * |φ (μ, α) 0| ≤ Real.sqrt (2 * Cc) * (Mφ * |Φ μ α 1 0|) :=
            mul_le_mul (hCfac_hi μ hμ α hα) hφ0_bd (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = C_ζ * |Φ μ α 1 0| := by dsimp only [C_ζ]; ring
        _ ≤ C_ζ * ((2 * Cb / k_lo) * |α| * Real.exp Mv) := mul_le_mul_of_nonneg_left hΦ10_bd hC_ζ_nn
        _ = C_ζ * ((2 * Cb / k_lo) * Real.exp Mv) * |α| := by ring
    dsimp only [C_Z]; nlinarith only [h1, abs_nonneg α]
  · intro μ hμ α hα t ht
    set y0 := φ (μ, α) t
    have hy0 : y0 ∈ Icc (-r) r := hφ_mem (μ, α) ⟨hμ, hα⟩ t ht
    have hΦ1 : Φ μ α 1 y0 = t := hΦφ (μ, α) ⟨hμ, hα⟩ t ht
    have hKbar_pos : 0 < Kbar μ α := by linarith only [hKbar_lo μ hμ α hα, hk_lo]
    have hζ_sq : ζ μ α t ^ 2 - 4 * μ₀ μ α = 2 * Kbar μ α * (y0 ^ 2 - α) := by
      dsimp only [ζ, Cfac, μ₀]; rw [mul_pow, Real.sq_sqrt (by linarith only [hKbar_pos])]; ring
    have hζ_d : derivWithin (ζ μ α) (Icc (-R1) R1) t =
        Real.sqrt (2 * Kbar μ α) * (derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0)⁻¹ := by
      have h1 := (((hφ_cd (μ, α) ⟨hμ, hα⟩).of_le (by norm_num)).differentiableOn one_ne_zero t ht).hasDerivWithinAt.const_mul (Cfac μ α)
      rw [h1.derivWithin (uniqueDiffOn_Icc (by linarith only [hR1]) t ht), hφ_d (μ, α) ⟨hμ, hα⟩ t ht]
    have hJ_pos : 0 < derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0 :=
      lt_of_lt_of_le (Real.exp_pos _) ((hΦ_C3 μ hμ α hα).2.2.1 1 (right_mem_Icc.mpr zero_le_one) y0 hy0)
    have hM := hMoser_id μ hμ α hα y0 hy0; rw [hΦ1] at hM
    rw [hζ_sq, abs_mul, abs_of_pos (by linarith only [hKbar_pos] : 0 < 2 * Kbar μ α),
      Real.sqrt_mul (by linarith only [hKbar_pos]), hζ_d]
    have hsq2 : Real.sqrt (2 * Kbar μ α) * Real.sqrt (2 * Kbar μ α) = 2 * Kbar μ α :=
      Real.mul_self_sqrt (by linarith only [hKbar_pos])
    calc (1 / 2) * (Real.sqrt (2 * Kbar μ α) * Real.sqrt |y0 ^ 2 - α|) *
          (Real.sqrt (2 * Kbar μ α) * (derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0)⁻¹)
      _ = (1 / 2) * (Real.sqrt (2 * Kbar μ α) * Real.sqrt (2 * Kbar μ α)) *
          Real.sqrt |y0 ^ 2 - α| * (derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0)⁻¹ := by ring
      _ = (Real.sqrt |y0 ^ 2 - α| * Kbar μ α) * (derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0)⁻¹ := by rw [hsq2]; ring
      _ = (Real.sqrt |t ^ 2 - α| * K μ α t * derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0) *
          (derivWithin (fun z => Φ μ α 1 z) (Icc (-r) r) y0)⁻¹ := by rw [← hM]
      _ = Real.sqrt |t ^ 2 - α| * K μ α t := mul_inv_cancel_right₀ hJ_pos.ne' _
  · intro μ hμ α hα t ht
    set y0 := φ (μ, α) t
    have hy0 : y0 ∈ Icc (-r) r := hφ_mem (μ, α) ⟨hμ, hα⟩ t ht
    have hΦ1 : Φ μ α 1 y0 = t := hΦφ (μ, α) ⟨hμ, hα⟩ t ht
    have hKbar_pos : 0 < Kbar μ α := by linarith only [hKbar_lo μ hμ α hα, hk_lo]
    have hζ_sq : ζ μ α t ^ 2 - 4 * μ₀ μ α = 2 * Kbar μ α * (y0 ^ 2 - α) := by
      dsimp only [ζ, Cfac, μ₀]; rw [mul_pow, Real.sq_sqrt (by linarith only [hKbar_pos])]; ring
    have hsame_sign : 0 ≤ (y0 ^ 2 - α) * (t ^ 2 - α) ∧ (y0 ^ 2 = α ↔ t ^ 2 = α) := by
      by_cases hα_nn : 0 ≤ α
      · have hrt_le : Real.sqrt α ≤ r := by
          have : α ≤ r ^ 2 := by dsimp only [r]; nlinarith only [hα.2, hα1_r0, hr0]
          nlinarith only [Real.sq_sqrt hα_nn, this, Real.sqrt_nonneg α, hr]
        have hfx1 := hΦ_fix μ hμ α ⟨hα_nn, hα.2⟩ (-1) (by norm_num) 1 (right_mem_Icc.mpr zero_le_one)
        have hfx2 := hΦ_fix μ hμ α ⟨hα_nn, hα.2⟩ 1 (by norm_num) 1 (right_mem_Icc.mpr zero_le_one)
        rw [show (-1 : ℝ) * Real.sqrt α = -Real.sqrt α by ring] at hfx1; rw [one_mul] at hfx2
        have hmono := hΦ_strictMono μ hμ α hα 1 (right_mem_Icc.mpr zero_le_one)
        have hmem_neg : -Real.sqrt α ∈ Icc (-r) r := ⟨by linarith only [hrt_le], by linarith only [hrt_le, Real.sqrt_nonneg α]⟩
        have hmem_pos : Real.sqrt α ∈ Icc (-r) r := ⟨by linarith only [hrt_le, Real.sqrt_nonneg α], hrt_le⟩
        have hcmp_pos : y0 < Real.sqrt α ↔ t < Real.sqrt α := by
          have h := (hmono.lt_iff_lt hy0 hmem_pos).symm; rwa [hΦ1, hfx2] at h
        have hcmp_neg : -Real.sqrt α < y0 ↔ -Real.sqrt α < t := by
          have h := (hmono.lt_iff_lt hmem_neg hy0).symm; rwa [hΦ1, hfx1] at h
        have heq_pos : y0 = Real.sqrt α ↔ t = Real.sqrt α := by
          have h := (hmono.injOn.eq_iff hy0 hmem_pos).symm; rwa [hΦ1, hfx2] at h
        have heq_neg : y0 = -Real.sqrt α ↔ t = -Real.sqrt α := by
          have h := (hmono.injOn.eq_iff hy0 hmem_neg).symm; rwa [hΦ1, hfx1] at h
        have hsq_eq : y0 ^ 2 = α ↔ t ^ 2 = α := by
          rw [← Real.sq_sqrt hα_nn, sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg, heq_pos, heq_neg]
        refine ⟨?_, hsq_eq⟩
        by_cases h1 : y0 < -Real.sqrt α
        · have ht1 : t < -Real.sqrt α := by
            by_contra h; push Not at h
            rcases eq_or_lt_of_le h with h_eq | hlt
            · exact h1.ne (heq_neg.mpr h_eq.symm)
            · exact (not_lt_of_gt h1) (hcmp_neg.mpr hlt)
          have hy : 0 ≤ y0 ^ 2 - α := by nlinarith only [h1, Real.sq_sqrt hα_nn, Real.sqrt_nonneg α]
          have ht' : 0 ≤ t ^ 2 - α := by nlinarith only [ht1, Real.sq_sqrt hα_nn, Real.sqrt_nonneg α]
          exact mul_nonneg hy ht'
        · by_cases h2 : Real.sqrt α < y0
          · have ht2 : Real.sqrt α < t := by
              by_contra h; push Not at h
              rcases eq_or_lt_of_le h with h_eq | hlt
              · exact h2.ne' (heq_pos.mpr h_eq)
              · exact (not_lt_of_gt h2) (hcmp_pos.mpr hlt)
            have hy : 0 ≤ y0 ^ 2 - α := by nlinarith only [h2, Real.sq_sqrt hα_nn, Real.sqrt_nonneg α]
            have ht' : 0 ≤ t ^ 2 - α := by nlinarith only [ht2, Real.sq_sqrt hα_nn, Real.sqrt_nonneg α]
            exact mul_nonneg hy ht'
          · push Not at h1 h2
            have ht1 : -Real.sqrt α ≤ t := by
              rcases eq_or_lt_of_le h1 with h_eq | hlt
              · exact (heq_neg.mp h_eq.symm).ge
              · exact (hcmp_neg.mp hlt).le
            have ht2 : t ≤ Real.sqrt α := by
              rcases eq_or_lt_of_le h2 with h_eq | hlt
              · exact (heq_pos.mp h_eq).le
              · exact (hcmp_pos.mp hlt).le
            have hy : y0 ^ 2 - α ≤ 0 := by nlinarith only [h1, h2, Real.sq_sqrt hα_nn]
            have ht' : t ^ 2 - α ≤ 0 := by nlinarith only [ht1, ht2, Real.sq_sqrt hα_nn]
            exact mul_nonneg_of_nonpos_of_nonpos hy ht'
      · refine ⟨by nlinarith only [sq_nonneg y0, sq_nonneg t, hα_nn],
          ⟨fun h => by linarith only [sq_nonneg y0, h, hα_nn], fun h => by linarith only [sq_nonneg t, h, hα_nn]⟩⟩
    rw [hζ_sq]
    refine ⟨by nlinarith only [hsame_sign.1, hKbar_pos], ?_⟩
    have hsub : 2 * Kbar μ α * (y0 ^ 2 - α) = 0 ↔ y0 ^ 2 = α := by
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h0 | h0
        · exfalso; linarith only [h0, hKbar_pos]
        · exact sub_eq_zero.mp h0
      · intro h; rw [h, sub_self, mul_zero]
    rw [← sub_eq_zero, hζ_sq, hsub, hsame_sign.2]
  · intro μ hμ α hα
    have hαI : α ∈ Icc (-α1) α1 := ⟨by linarith only [hα.1, hα1], hα.2⟩
    have hKbar_pos : 0 < Kbar μ α := by linarith only [hKbar_lo μ hμ α hαI, hk_lo]
    have hrt_R1 : Real.sqrt α ≤ R1 := by
      have : α ≤ R1 ^ 2 := by nlinarith only [hα.2, h8α1, hα1]
      nlinarith only [Real.sq_sqrt hα.1, this, Real.sqrt_nonneg α, hR1]
    have hrt_r : Real.sqrt α ≤ r := by dsimp only [r, R1] at hrt_R1 ⊢; linarith only [hrt_R1, hr0]
    have hfix_pos : Φ μ α 1 (Real.sqrt α) = Real.sqrt α := by
      simpa only [one_mul] using hΦ_fix μ hμ α hα 1 (by norm_num) 1 (right_mem_Icc.mpr zero_le_one)
    have hfix_neg : Φ μ α 1 (-Real.sqrt α) = -Real.sqrt α := by
      simpa only [neg_mul, one_mul] using hΦ_fix μ hμ α hα (-1) (by norm_num) 1 (right_mem_Icc.mpr zero_le_one)
    have hφ_pos : φ (μ, α) (Real.sqrt α) = Real.sqrt α := by
      have := hφΦ (μ, α) ⟨hμ, hαI⟩ (Real.sqrt α) ⟨by linarith only [hrt_r, Real.sqrt_nonneg α], hrt_r⟩
        (by rw [hfix_pos]; exact ⟨by linarith only [hrt_R1, Real.sqrt_nonneg α], hrt_R1⟩)
      rwa [hfix_pos] at this
    have hφ_neg : φ (μ, α) (-Real.sqrt α) = -Real.sqrt α := by
      have := hφΦ (μ, α) ⟨hμ, hαI⟩ (-Real.sqrt α) ⟨by linarith only [hrt_r], by linarith only [hrt_r, Real.sqrt_nonneg α]⟩
        (by rw [hfix_neg]; exact ⟨by linarith only [hrt_R1], by linarith only [hrt_R1, Real.sqrt_nonneg α]⟩)
      rwa [hfix_neg] at this
    have hmul_rt : Real.sqrt (2 * Kbar μ α) * Real.sqrt α = 2 * Real.sqrt (μ₀ μ α) := by
      rw [← Real.sqrt_mul (by linarith only [hKbar_pos]), show 2 * Kbar μ α * α = 4 * μ₀ μ α by dsimp only [μ₀]; ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    refine ⟨?_, ?_⟩
    · dsimp only [ζ, Cfac]; rw [hφ_pos, hmul_rt]
    · dsimp only [ζ, Cfac]; rw [hφ_neg, mul_neg, hmul_rt]; ring

/-! ### 3. Axiom guard -/

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_moser_pc_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_moser_pc_coord

end FormalResearch.JacobiEigenvectors.Charts
