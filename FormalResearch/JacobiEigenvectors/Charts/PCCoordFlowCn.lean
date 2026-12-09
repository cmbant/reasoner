module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordFlow
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordAnalytic

/-!
# Paper J, WP4: Arbitrary-Order `JointC ... n` Regularity of 1D Scalar ODE Flows

Upgrades `flow1D_C3` (`Charts/PCCoordFlow.lean`) to arbitrary order `n ≥ 3` with full `JointC`
regularity (joint continuity of all `y`-derivatives up to order `n` on `(KP ×ˢ [0, 1]) ×ˢ [-r, r]`),
by induction on `k ≤ n` using the exact 1D variational formula
`∂_y Φ(p, s, y) = exp(∫_0^s v_y(p, τ, Φ(p, τ, y)) dτ)` exported by `flow1D_C3`.

* `flow1D_JointC`: `JointC (KP ×ˢ Icc 0 1) (-r) r n` for the 1D flow `Φ` when `v` is `JointC ... n`.
* `flow1D_time1_JointC`: specialization at `s = 1` giving `JointC KP (-r) r n (fun p y => Φ p 1 y)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FormalResearch.JacobiEigenvectors.Charts

/-- Pullback of `JointC` along a continuous map `g : Q → P` mapping `S` into `K`. -/
lemma JointC.comp_param {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {K : Set P} {S : Set Q} {a b : ℝ} {n : ℕ} {f : P → ℝ → ℝ} {g : Q → P}
    (hf : JointC K a b n f) (hg : ContinuousOn g S) (hmaps : MapsTo g S K) :
    JointC S a b n (fun q x => f (g q) x) :=
  ⟨fun q hq => hf.1 (g q) (hmaps hq), fun i hi =>
    (hf.2 i hi).comp (hg.prodMap continuousOn_id) (fun w hw => ⟨hmaps hw.1, hw.2⟩)⟩

/-- Substitution `∫ τ in 0..s, f τ = s * ∫ u in 0..1, f (s * u)` for all `s : ℝ`. -/
private lemma integral_zero_to_s_eq_mul_unit (s : ℝ) (f : ℝ → ℝ) :
    ∫ τ in (0 : ℝ)..s, f τ = s * ∫ u in (0 : ℝ)..1, f (s * u) := by
  by_cases hs : s = 0
  · simp [hs]
  · have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f hs
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    have hmul := congrArg (s * ·) h
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul] at hmul
    exact hmul.symm

/-- **Arbitrary-order `JointC ... n` regularity of 1D scalar ODE flows (`3 ≤ n`)**:
given `v ∈ JointC (KP ×ˢ Icc 0 1) (-R0) R0 n` with uniform bounds `|v| ≤ L`, `|∂_y^j v| ≤ Mv`
(`1 ≤ j ≤ 3`), any flow `Φ` solving `∂_s Φ = v(s, Φ)`, `Φ(0, y) = y` in `[-R0, R0]` belongs to
`JointC (KP ×ˢ Icc 0 1) (-r) r n`. -/
theorem flow1D_JointC {P : Type*} [TopologicalSpace P] {KP : Set P}
    {R0 r L Mv : ℝ} (hR0 : 0 < R0) (hr : 0 < r) (hL : 0 ≤ L) (hMv : 0 ≤ Mv)
    {n : ℕ} (hn3 : 3 ≤ n) {v Φ : P → ℝ → ℝ → ℝ}
    (hv_J : JointC (KP ×ˢ Icc (0 : ℝ) 1) (-R0) R0 n (fun q y => v q.1 q.2 y))
    (hv_L : ∀ p ∈ KP, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-R0) R0, |v p s y| ≤ L)
    (hv_bd : ∀ p ∈ KP, ∀ j ∈ Icc 1 3, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (v p s) (Icc (-R0) R0) y| ≤ Mv)
    (hΦ0 : ∀ p ∈ KP, ∀ y ∈ Icc (-r) r, Φ p 0 y = y)
    (hΦ_mem : ∀ p ∈ KP, ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, Φ p s y ∈ Icc (-R0) R0)
    (hΦ_d : ∀ p ∈ KP, ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => Φ p t y) (v p s (Φ p s y)) (Icc 0 1) s)
    (hΦ_lip : ∀ p ∈ KP, ∀ y₁ ∈ Icc (-r) r, ∀ y₂ ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
      |Φ p s y₁ - Φ p s y₂| ≤ Real.exp (Mv * s) * |y₁ - y₂|) :
    JointC (KP ×ˢ Icc (0 : ℝ) 1) (-r) r n (fun q y => Φ q.1 q.2 y) := by
  have hR0_lt : -R0 < R0 := by linarith only [hR0]
  have hr_lt : -r < r := by linarith only [hr]
  have hudr : UniqueDiffOn ℝ (Icc (-r) r) := uniqueDiffOn_Icc hr_lt
  -- Joint continuity of `Φ` (order `0`) via `flow1D_joint_cont`:
  have hΦ_cont0 : ContinuousOn (fun w : (P × ℝ) × ℝ => Φ w.1.1 w.1.2 w.2)
      ((KP ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (-r) r) := by
    have hv0_cont : ContinuousOn (fun w : P × ℝ × ℝ => v w.1 w.2.1 w.2.2)
        (KP ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0) :=
      hv_J.continuousOn.comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)).continuousOn
        (fun w hw => ⟨⟨hw.1, hw.2.1⟩, hw.2.2⟩)
    have hv_lip : ∀ p ∈ KP, ∀ s ∈ Icc (0 : ℝ) 1, LipschitzOnWith ⟨Mv, hMv⟩ (v p s) (Icc (-R0) R0) := by
      intro p hp s hs
      refine lipschitzOnWith_Icc_of_hasDerivWithinAt_le hMv
        (fun z hz => (((hv_J.1 (p, s) ⟨hp, hs⟩).of_le (by exact_mod_cast (by omega : 1 ≤ n))).differentiableOn one_ne_zero z hz).hasDerivWithinAt)
        (fun z hz => by
          simpa only [iteratedDerivWithin_one] using hv_bd p hp 1 ⟨le_rfl, by norm_num⟩ s hs z hz)
    have hjc := flow1D_joint_cont hL hMv hv0_cont hv_lip hv_L hΦ0 hΦ_mem hΦ_d
    exact hjc.comp
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
      (fun w hw => ⟨hw.1.1, hw.1.2, hw.2⟩)
  -- Exact variational derivative formula from `flow1D_C3`:
  have hΦ_dy : ∀ p ∈ KP, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r,
      HasDerivWithinAt (fun z => Φ p s z)
        (Real.exp (∫ τ in (0 : ℝ)..s, derivWithin (v p τ) (Icc (-R0) R0) (Φ p τ y))) (Icc (-r) r) y := by
    intro p hp s hs y hy
    have hC3 := flow1D_C3 hR0 hr hMv (v := v p) (Φ := Φ p)
      (fun τ hτ => (hv_J.1 (p, τ) ⟨hp, hτ⟩).of_le (by exact_mod_cast hn3))
      (fun j hj => (hv_J.2 j (hj.trans hn3)).comp
        ((continuousOn_const.prodMk (continuousOn_fst (s := Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0))).prodMk continuousOn_snd)
        (fun w hw => ⟨⟨hp, hw.1⟩, hw.2⟩))
      (fun j hj τ hτ z hz => hv_bd p hp j hj τ hτ z hz)
      (hΦ0 p hp) (hΦ_mem p hp) (hΦ_d p hp) (hΦ_lip p hp)
    exact hC3.1 s hs y hy
  -- Induction on `k ≤ n`:
  have hind : ∀ k : ℕ, k ≤ n → JointC (KP ×ˢ Icc (0 : ℝ) 1) (-r) r k (fun q y => Φ q.1 q.2 y) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun q hq => contDiffOn_zero.mpr (hΦ_cont0.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hq, hy⟩)),
        fun i hi => ?_⟩
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      simpa only [iteratedDerivWithin_zero] using hΦ_cont0
    | succ k ihk =>
      intro hkn
      have hΦ_k : JointC (KP ×ˢ Icc (0 : ℝ) 1) (-r) r k (fun q y => Φ q.1 q.2 y) := ihk (Nat.le_of_succ_le hkn)
      have hv1_k : JointC (KP ×ˢ Icc (0 : ℝ) 1) (-R0) R0 k (fun q z => derivWithin (v q.1 q.2) (Icc (-R0) R0) z) :=
        (hv_J.of_le hkn).deriv' hR0_lt
      -- Pull back along `(p, s, u) ↦ (p, s * u)` on `(KP ×ˢ Icc 0 1) ×ˢ Icc 0 1`:
      set Q := (KP ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1
      let gmap : (P × ℝ) × ℝ → P × ℝ := fun w => (w.1.1, w.1.2 * w.2)
      have hg_cont : ContinuousOn gmap Q :=
        ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).mul continuous_snd)).continuousOn
      have hg_maps : MapsTo gmap Q (KP ×ˢ Icc (0 : ℝ) 1) := by
        rintro ⟨⟨p, s⟩, u⟩ ⟨⟨hp, hs⟩, hu⟩
        exact ⟨hp, mul_nonneg hs.1 hu.1, mul_le_one₀ hs.2 hu.1 hu.2⟩
      have hv1_Q : JointC Q (-R0) R0 k (fun w z => derivWithin (v w.1.1 (w.1.2 * w.2)) (Icc (-R0) R0) z) :=
        hv1_k.comp_param hg_cont hg_maps
      have hΦ_Q : JointC Q (-r) r k (fun w y => Φ w.1.1 (w.1.2 * w.2) y) :=
        hΦ_k.comp_param hg_cont hg_maps
      have hcomp_Q : JointC Q (-r) r k (fun w y => derivWithin (v w.1.1 (w.1.2 * w.2)) (Icc (-R0) R0) (Φ w.1.1 (w.1.2 * w.2) y)) :=
        JointC.comp hr_lt hR0_lt hv1_Q hΦ_Q (fun w hw y hy => by
          have hmem := hg_maps hw
          exact hΦ_mem w.1.1 hmem.1 y hy (w.1.2 * w.2) hmem.2)
      have hint_unit : JointC (KP ×ˢ Icc (0 : ℝ) 1) (-r) r k
          (fun q y => ∫ u in (0 : ℝ)..1, derivWithin (v q.1 (q.2 * u)) (Icc (-R0) R0) (Φ q.1 (q.2 * u) y)) :=
        JointC.integral_unit hr_lt hcomp_Q
      have hint_s : JointC (KP ×ˢ Icc (0 : ℝ) 1) (-r) r k
          (fun q y => ∫ τ in (0 : ℝ)..q.2, derivWithin (v q.1 τ) (Icc (-R0) R0) (Φ q.1 τ y)) :=
        ((JointC.const hr_lt k (continuousOn_snd (s := KP ×ˢ Icc (0 : ℝ) 1))).mul hr_lt hint_unit).congr
          fun q _ y _ => integral_zero_to_s_eq_mul_unit q.2 (fun τ => derivWithin (v q.1 τ) (Icc (-R0) R0) (Φ q.1 τ y))
      have hexp_J : JointC (KP ×ˢ Icc (0 : ℝ) 1) (-r) r k
          (fun q y => Real.exp (∫ τ in (0 : ℝ)..q.2, derivWithin (v q.1 τ) (Icc (-R0) R0) (Φ q.1 τ y))) := by
        have hM_lt : -(Mv + 1) < Mv + 1 := by linarith only [hMv]
        refine JointC.comp_fixed hr_lt hM_lt (Real.contDiff_exp.contDiffOn.of_le le_top) hint_s ?_
        intro q hq y hy
        have hbd_int : |∫ τ in (0 : ℝ)..q.2, derivWithin (v q.1 τ) (Icc (-R0) R0) (Φ q.1 τ y)| ≤ Mv := by
          have hpt : ∀ τ ∈ uIoc (0 : ℝ) q.2, ‖derivWithin (v q.1 τ) (Icc (-R0) R0) (Φ q.1 τ y)‖ ≤ Mv := by
            intro τ hτ
            rw [uIoc_of_le hq.2.1] at hτ
            have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans hq.2.2⟩
            rw [Real.norm_eq_abs]
            simpa only [iteratedDerivWithin_one] using
              hv_bd q.1 hq.1 1 ⟨le_rfl, by norm_num⟩ τ hτI (Φ q.1 τ y) (hΦ_mem q.1 hq.1 y hy τ hτI)
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hq.2.1] at hle
          exact hle.trans (mul_le_of_le_one_right hMv hq.2.2)
        have habs := abs_le.mp hbd_int
        exact ⟨by linarith only [habs.1], by linarith only [habs.2]⟩
      have hd_eq : ∀ q ∈ KP ×ˢ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r,
          derivWithin (fun z => Φ q.1 q.2 z) (Icc (-r) r) y =
            Real.exp (∫ τ in (0 : ℝ)..q.2, derivWithin (v q.1 τ) (Icc (-R0) R0) (Φ q.1 τ y)) :=
        fun q hq y hy => (hΦ_dy q.1 hq.1 q.2 hq.2 y hy).derivWithin (hudr y hy)
      have hcd_next : ∀ q ∈ KP ×ˢ Icc (0 : ℝ) 1, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun z => Φ q.1 q.2 z) (Icc (-r) r) := by
        intro q hq
        have hsucc : ((k + 1 : ℕ) : WithTop ℕ∞) = ((k : ℕ∞) : WithTop ℕ∞) + 1 := by norm_cast
        rw [hsucc, contDiffOn_succ_iff_derivWithin hudr]
        exact ⟨fun y hy => (hΦ_dy q.1 hq.1 q.2 hq.2 y hy).differentiableWithinAt, by simp,
          (hexp_J.1 q hq).congr (hd_eq q hq)⟩
      exact JointC.of_deriv hcd_next hΦ_cont0 (hexp_J.congr hd_eq)
  exact hind n le_rfl

/-- Specialization of `flow1D_JointC` at time `s = 1`. -/
theorem flow1D_time1_JointC {P : Type*} [TopologicalSpace P] {KP : Set P}
    {R0 r L Mv : ℝ} (hR0 : 0 < R0) (hr : 0 < r) (hL : 0 ≤ L) (hMv : 0 ≤ Mv)
    {n : ℕ} (hn3 : 3 ≤ n) {v Φ : P → ℝ → ℝ → ℝ}
    (hv_J : JointC (KP ×ˢ Icc (0 : ℝ) 1) (-R0) R0 n (fun q y => v q.1 q.2 y))
    (hv_L : ∀ p ∈ KP, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-R0) R0, |v p s y| ≤ L)
    (hv_bd : ∀ p ∈ KP, ∀ j ∈ Icc 1 3, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (v p s) (Icc (-R0) R0) y| ≤ Mv)
    (hΦ0 : ∀ p ∈ KP, ∀ y ∈ Icc (-r) r, Φ p 0 y = y)
    (hΦ_mem : ∀ p ∈ KP, ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, Φ p s y ∈ Icc (-R0) R0)
    (hΦ_d : ∀ p ∈ KP, ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => Φ p t y) (v p s (Φ p s y)) (Icc 0 1) s)
    (hΦ_lip : ∀ p ∈ KP, ∀ y₁ ∈ Icc (-r) r, ∀ y₂ ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
      |Φ p s y₁ - Φ p s y₂| ≤ Real.exp (Mv * s) * |y₁ - y₂|) :
    JointC KP (-r) r n (fun p y => Φ p 1 y) := by
  have h := flow1D_JointC hR0 hr hL hMv hn3 hv_J hv_L hv_bd hΦ0 hΦ_mem hΦ_d hΦ_lip
  exact h.comp_param (continuousOn_id.prodMk continuousOn_const) (fun p hp => ⟨hp, zero_le_one, le_rfl⟩)

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.flow1D_JointC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flow1D_JointC

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.flow1D_time1_JointC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flow1D_time1_JointC

end FormalResearch.JacobiEigenvectors.Charts
