module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTGreen

/-!
# Paper J, Phase II (WP4): weighted transport — regularity, ODEs, and uniqueness

Source: Paper J `app_smooth.tex` Section `sec:smo-wt` (`thm:smo-WT2`).

Proves:
- `wtGreenR_contDiffOn`: `C^k` regularity of `wtGreenR` on `Icc c R0` (`-a < c < R0`).
- `wtGreenPos_ode`, `wtGreenNeg_ode`, `wtGreenZero_ode_ne`: exact ODE `(x^2 - α) b' + λ x b = F`
  in all three regimes (`α > 0`, `α < 0`, `α = 0` off `0`).
- `wt_unique_pos`: uniqueness of continuous solutions `(b, c)` on `α ≥ 0`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory

/-! ### 1. Fundamental theorem of calculus within a closed interval `Icc a b` -/

/-- If `g` is continuous on `Icc a b` (`a ≤ c ≤ b`), then `y ↦ ∫ s in c..y, g s` has derivative
`g x` within `Icc a b` at every `x ∈ Icc a b` (including endpoints, without `FTCFilter`). -/
lemma hasDerivWithinAt_integral_right_Icc {a b c : ℝ} {g : ℝ → ℝ}
    (hc : c ∈ Icc a b) (hg : ContinuousOn g (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y => ∫ s in c..y, g s) (g x) (Icc a b) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hg.continuousWithinAt hx) (ε / 2) (half_pos hε)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ), self_mem_nhdsWithin] with y hy hys
  have hyne : y - x ≠ 0 := sub_ne_zero.mpr hys.2
  have hint_cy : IntervalIntegrable g volume c y := (hg.mono (uIcc_subset_Icc hc hys.1)).intervalIntegrable
  have hint_cx : IntervalIntegrable g volume c x := (hg.mono (uIcc_subset_Icc hc hx)).intervalIntegrable
  have hint_xy : IntervalIntegrable g volume x y := (hg.mono (uIcc_subset_Icc hx hys.1)).intervalIntegrable
  have hsub : (∫ s in c..y, g s) - (∫ s in c..x, g s) = ∫ s in x..y, g s := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hint_cx hint_xy]
  rw [slope_def_field, Real.dist_eq, hsub]
  have hconst : g x = (∫ _ in x..y, g x) / (y - x) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hyne]
  have hsub2 : (∫ s in x..y, g s) - (∫ _ in x..y, g x) = ∫ s in x..y, (g s - g x) :=
    (intervalIntegral.integral_sub hint_xy intervalIntegrable_const).symm
  rw [hconst, ← sub_div, hsub2, abs_div, div_lt_iff₀ (abs_pos.mpr hyne)]
  have hpt : ∀ s ∈ uIoc x y, ‖g s - g x‖ ≤ ε / 2 := by
    intro s hs
    have hs_mem : s ∈ uIcc x y := uIoc_subset_uIcc hs
    have hs_Icc : s ∈ Icc a b := uIcc_subset_Icc hx hys.1 hs_mem
    have hs_dist : dist s x < δ := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rw [Real.dist_eq]
      rcases le_total x y with hxy | hyx
      · rw [uIcc_of_le hxy] at hs_mem
        rw [abs_of_nonneg (by linarith [hs_mem.1])]
        rw [abs_of_nonneg (by linarith)] at hy; linarith [hs_mem.2]
      · rw [uIcc_of_ge hyx] at hs_mem
        rw [abs_of_nonpos (by linarith [hs_mem.2])]
        rw [abs_of_nonpos (by linarith)] at hy; linarith [hs_mem.1]
    have h1 := hball hs_Icc hs_dist
    simpa [Real.norm_eq_abs, Real.dist_eq] using h1.le
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hle
  have hpos : 0 < |y - x| := abs_pos.mpr hyne
  nlinarith only [hle, hε, hpos]

/-! ### 2. `C^k` regularity of `wtGreenR` and ODE for `wtGreenPos` -/

/-- `wtGreenR` is `C^k` on `Icc c R0` whenever `-a < c < R0` and `F` is `C^k` on `Icc c R0`. -/
lemma wtGreenR_contDiffOn {lam a c R0 : ℝ} (hlam : 1 ≤ lam) (ha : 0 < a) (hca : -a < c) (hcR : c < R0)
    (haR : a ≤ R0) (hca_le : c ≤ a) {k : ℕ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ (k : WithTop ℕ∞) F (Icc c R0)) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (wtGreenR lam a F) (Icc c R0) := by
  unfold wtGreenR
  have hpre : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => 2 * (x + a) ^ (-lam / 2)) (Icc c R0) := by
    refine contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne (contDiffOn_id.add contDiffOn_const) fun x hx => ?_)
    linarith only [hx.1, hca]
  refine hpre.mul ?_
  set K : ℝ → ℝ → ℝ := fun x u =>
    u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a))
  have hmap : ∀ x ∈ Icc c R0, ∀ u ∈ Icc (0 : ℝ) 1, a + u ^ 2 * (x - a) ∈ Icc c R0 := by
    intro x hx u hu
    have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith only [hu.1, hu.2]⟩
    exact ⟨by nlinarith only [hu2.1, hu2.2, hx.1, hca_le], by nlinarith only [hu2.1, hu2.2, hx.2, haR]⟩
  have h2a_pos : ∀ x ∈ Icc c R0, ∀ u ∈ Icc (0 : ℝ) 1, 0 < 2 * a + u ^ 2 * (x - a) := by
    intro x hx u hu
    have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith only [hu.1, hu.2]⟩
    rcases le_total a x with hax | hax <;> nlinarith only [hu2.1, hu2.2, hx.1, hca, ha, hax]
  have hK_cd : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => K x u) (Icc c R0) := by
    intro u hu
    have h1 : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1)) (Icc c R0) :=
      ContDiffOn.rpow_const_of_ne (by fun_prop) fun x hx => (h2a_pos x hx u hu).ne'
    have h2 : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => F (a + u ^ 2 * (x - a))) (Icc c R0) :=
      hF.comp (by fun_prop) (fun x hx => hmap x hx u hu)
    exact (contDiffOn_const.mul h1).mul h2
  have hK_cont : ∀ i ≤ k, ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin i (fun x => K x p.2) (Icc c R0) p.1)
      (Icc c R0 ×ˢ Icc 0 1) := by
    intro i hi
    set K1 : ℝ × ℝ → ℝ := fun p => (2 * a + p.2 ^ 2 * (p.1 - a)) ^ (lam / 2 - 1) * F (a + p.2 ^ 2 * (p.1 - a))
    have hK1_cd : ContDiffOn ℝ (k : WithTop ℕ∞) K1 (Icc c R0 ×ˢ Icc 0 1) := by
      have h1 : ContDiffOn ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ => (2 * a + p.2 ^ 2 * (p.1 - a)) ^ (lam / 2 - 1))
          (Icc c R0 ×ˢ Icc 0 1) :=
        ContDiffOn.rpow_const_of_ne (by fun_prop) fun p hp => (h2a_pos p.1 hp.1 p.2 hp.2).ne'
      have h2 : ContDiffOn ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ => F (a + p.2 ^ 2 * (p.1 - a)))
          (Icc c R0 ×ˢ Icc 0 1) :=
        hF.comp (by fun_prop) (fun p hp => hmap p.1 hp.1 p.2 hp.2)
      exact h1.mul h2
    have hK1_iter_cont : ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin i (fun x => K1 (x, p.2)) (Icc c R0) p.1)
        (Icc c R0 ×ˢ Icc 0 1) := by
      have hud1 : UniqueDiffOn ℝ (Icc c R0) := uniqueDiffOn_Icc hcR
      have hud2 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
      have hprod_ud : UniqueDiffOn ℝ (Icc c R0 ×ˢ Icc (0 : ℝ) 1) := hud1.prod hud2
      have hcont_fd : ContinuousOn (fun p : ℝ × ℝ => iteratedFDerivWithin ℝ i K1 (Icc c R0 ×ˢ Icc 0 1) p (fun _ => ((1 : ℝ), (0 : ℝ))))
          (Icc c R0 ×ˢ Icc 0 1) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => ℝ × ℝ) ℝ (fun _ => ((1 : ℝ), (0 : ℝ)))).continuous.comp_continuousOn
          (hK1_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) hprod_ud)
      refine hcont_fd.congr fun p hp => ?_
      have haux : ∀ (j : ℕ), j ≤ k → ∀ (q : ℝ × ℝ), q ∈ Icc c R0 ×ˢ Icc (0 : ℝ) 1 →
          iteratedDerivWithin j (fun x => K1 (x, q.2)) (Icc c R0) q.1 =
            iteratedFDerivWithin ℝ j K1 (Icc c R0 ×ˢ Icc 0 1) q (fun _ => ((1 : ℝ), (0 : ℝ))) := by
        intro j hj
        induction j with
        | zero =>
          intro q _; simp [iteratedDerivWithin_zero, iteratedFDerivWithin_zero_apply]
        | succ m ihm =>
          intro q hq
          rw [iteratedDerivWithin_succ]
          have hfm_cd : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) K1 (Icc c R0 ×ˢ Icc 0 1) :=
            hK1_cd.of_le (by exact_mod_cast hj)
          have hdiff_m : DifferentiableWithinAt ℝ
              (fun r => iteratedFDerivWithin ℝ m K1 (Icc c R0 ×ˢ Icc 0 1) r)
              (Icc c R0 ×ˢ Icc 0 1) q :=
            (hfm_cd.differentiableOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_succ_self m) hprod_ud) q hq
          have hfd_eval : HasFDerivWithinAt
              (fun r => iteratedFDerivWithin ℝ m K1 (Icc c R0 ×ˢ Icc 0 1) r (fun _ => ((1 : ℝ), (0 : ℝ))))
              ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ × ℝ) ℝ (fun _ => ((1 : ℝ), (0 : ℝ)))).comp
                (fderivWithin ℝ (iteratedFDerivWithin ℝ m K1 (Icc c R0 ×ˢ Icc 0 1)) (Icc c R0 ×ˢ Icc 0 1) q))
              (Icc c R0 ×ˢ Icc 0 1) q :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ × ℝ) ℝ (fun _ => ((1 : ℝ), (0 : ℝ)))).hasFDerivAt.comp_hasFDerivWithinAt
              q hdiff_m.hasFDerivWithinAt
          have hslice : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) (Icc c R0) q.1 :=
            (hasDerivWithinAt_id q.1 (Icc c R0)).prodMk (hasDerivWithinAt_const q.1 (Icc c R0) q.2)
          have hcomp := hfd_eval.comp_hasDerivWithinAt q.1 hslice (fun x hx => Set.mem_prod.mpr ⟨hx, hq.2⟩)
          have hcongr : HasDerivWithinAt (fun x => iteratedDerivWithin m (fun y => K1 (y, q.2)) (Icc c R0) x)
              (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ × ℝ) ℝ (fun _ => ((1 : ℝ), (0 : ℝ)))).comp
                (fderivWithin ℝ (iteratedFDerivWithin ℝ m K1 (Icc c R0 ×ˢ Icc 0 1)) (Icc c R0 ×ˢ Icc 0 1) q)) ((1 : ℝ), (0 : ℝ)))
              (Icc c R0) q.1 :=
            hcomp.congr (fun x hx => ihm (by omega) (x, q.2) ⟨hx, hq.2⟩) (ihm (by omega) q hq)
          rw [hcongr.derivWithin (hud1 q.1 hq.1), iteratedFDerivWithin_succ_apply_left]
          rfl
      exact haux i hi p hp
    have hsin : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ (lam - 1)) (Icc c R0 ×ˢ Icc 0 1) :=
      fun p _ => (continuousAt_snd.rpow_const (Or.inr (by linarith))).continuousWithinAt
    refine (hsin.mul hK1_iter_cont).congr fun p _ => ?_
    have hK_eq : (fun x => K x p.2) = fun x => p.2 ^ (lam - 1) * K1 (x, p.2) := by
      ext x; simp [K, K1, mul_assoc]
    rw [hK_eq, iteratedDerivWithin_const_mul_field]
    rfl
  exact (contDiffOn_integral_Icc hcR k K hK_cd hK_cont).1

/-- **`wtGreenPos` ODE**: on `Icc (-R0) R0` with `0 < a ≤ R0 / 2`, if `F` is `C^1` on `Icc (-R0) R0`
and `wtMean lam F (a^2) = 0`, then `wtGreenPos lam a F` is `C^1` on `Icc (-R0) R0` and satisfies
`(x^2 - a^2) derivWithin b (Icc (-R0) R0) x + lam * x * b x = F x` for all `x ∈ Icc (-R0) R0`. -/
theorem wtGreenPos_ode {lam a R0 : ℝ} (hlam : 1 ≤ lam) (ha : 0 < a) (haR : 2 * a ≤ R0)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Icc (-R0) R0)) (hmean : wtMean lam F (a ^ 2) = 0) :
    ContDiffOn ℝ 1 (wtGreenPos lam a F) (Icc (-R0) R0) ∧
    ∀ x ∈ Icc (-R0) R0,
      (x ^ 2 - a ^ 2) * derivWithin (wtGreenPos lam a F) (Icc (-R0) R0) x +
        lam * x * wtGreenPos lam a F x = F x := by
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith)
  have hFc : ContinuousOn F (Icc (-R0) R0) := hF.continuousOn
  have heqR : EqOn (wtGreenPos lam a F) (wtGreenR lam a F) (Icc (-(a / 2)) R0) := by
    intro x hx
    unfold wtGreenPos
    split_ifs with hx0
    · rfl
    · exact (wtGreenR_eq_wtGreenL hlam ha (by linarith [hx.1]) (by linarith)
        (hFc.mono (Icc_subset_Icc (by linarith) (by linarith))) hmean).symm
  have heqL : EqOn (wtGreenPos lam a F) (wtGreenL lam a F) (Icc (-R0) (a / 2)) := by
    intro x hx
    unfold wtGreenPos
    split_ifs with hx0
    · exact wtGreenR_eq_wtGreenL hlam ha (by linarith) (by linarith [hx.2])
        (hFc.mono (Icc_subset_Icc (by linarith) (by linarith))) hmean
    · rfl
  have hcdR : ContDiffOn ℝ 1 (wtGreenR lam a F) (Icc (-(a / 2)) R0) :=
    wtGreenR_contDiffOn hlam ha (by linarith) (by linarith) (by linarith) (by linarith)
      (hF.mono (Icc_subset_Icc (by linarith) le_rfl))
  have hcdL : ContDiffOn ℝ 1 (wtGreenL lam a F) (Icc (-R0) (a / 2)) := by
    unfold wtGreenL
    have hFn : ContDiffOn ℝ 1 (fun s => F (-s)) (Icc (-(a / 2)) R0) :=
      hF.comp (s := Icc (-(a / 2)) R0) contDiff_neg.contDiffOn (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, haR]⟩)
    have hR' := wtGreenR_contDiffOn hlam ha (by linarith) (by linarith) (by linarith) (by linarith) hFn
    exact (hR'.comp (s := Icc (-R0) (a / 2)) contDiff_neg.contDiffOn (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)).neg
  have hcd_all : ContDiffOn ℝ 1 (wtGreenPos lam a F) (Icc (-R0) R0) := by
    intro x hx
    rcases le_total 0 x with hx0 | hx0
    · have hmem : Icc (-(a / 2)) R0 ∈ 𝓝[Icc (-R0) R0] x := by
        rw [mem_nhdsWithin]
        exact ⟨Ioi (-(a / 2)), isOpen_Ioi, Set.mem_Ioi.mpr (by linarith), fun y hy => ⟨hy.1.le, hy.2.2⟩⟩
      exact ((hcdR.congr heqR) x ⟨by linarith, hx.2⟩).mono_of_mem_nhdsWithin hmem
    · have hmem : Icc (-R0) (a / 2) ∈ 𝓝[Icc (-R0) R0] x := by
        rw [mem_nhdsWithin]
        exact ⟨Iio (a / 2), isOpen_Iio, Set.mem_Iio.mpr (by linarith), fun y hy => ⟨hy.2.1, hy.1.le⟩⟩
      exact ((hcdL.congr heqL) x ⟨hx.1, by linarith⟩).mono_of_mem_nhdsWithin hmem
  refine ⟨hcd_all, ?_⟩
  set res : ℝ → ℝ := fun x =>
    (x ^ 2 - a ^ 2) * derivWithin (wtGreenPos lam a F) (Icc (-R0) R0) x + lam * x * wtGreenPos lam a F x - F x
  have hres_cont : ContinuousOn res (Icc (-R0) R0) := by
    have hd_cont : ContinuousOn (derivWithin (wtGreenPos lam a F) (Icc (-R0) R0)) (Icc (-R0) R0) := by
      rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hcd_all
      exact hcd_all.2.2.continuousOn
    exact (((by fun_prop : ContinuousOn (fun x => x ^ 2 - a ^ 2) (Icc (-R0) R0)).mul hd_cont).add
      ((by fun_prop : ContinuousOn (fun x => lam * x) (Icc (-R0) R0)).mul hcd_all.continuousOn)).sub hFc
  have hres_zero_off : ∀ x ∈ Ioo (-R0) R0, x ≠ a → x ≠ -a → res x = 0 := by
    intro x hx hxa hxna
    have hdiff_b : HasDerivAt (wtGreenPos lam a F) (derivWithin (wtGreenPos lam a F) (Icc (-R0) R0) x) x :=
      ((hcd_all.differentiableOn one_ne_zero x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    rcases lt_or_gt_of_ne hxa with hlt | hgt
    · rcases lt_or_gt_of_ne hxna with hlt2 | hgt2
      · -- `x ∈ (-R0, -a)`
        have h_ev : (fun y => (y ^ 2 - a ^ 2) ^ (lam / 2) * wtGreenPos lam a F y) =ᶠ[𝓝 x]
            fun y => -(∫ s in a..(-y), (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F (-s)) := by
          filter_upwards [Ioo_mem_nhds hx.1 hlt2] with y hy
          rw [heqL ⟨hy.1.le, by linarith [hy.2]⟩]
          unfold wtGreenL
          have hFn : ContinuousOn (fun s => F (-s)) (Icc a (-y)) :=
            hFc.comp continuous_neg.continuousOn (fun s hs => ⟨by linarith [hs.2, hy.1], by linarith [hs.1, haR]⟩)
          have h1 := wtGreenR_mul_rpow_of_gt hlam ha (x := -y) (by linarith [hy.2]) hFn
          simp only [neg_sq] at h1
          linarith only [h1]
        have hpos : 0 < x ^ 2 - a ^ 2 := by nlinarith only [hlt2, ha]
        have hLHS_d : HasDerivAt (fun y => (y ^ 2 - a ^ 2) ^ (lam / 2) * wtGreenPos lam a F y)
            ((x ^ 2 - a ^ 2) ^ (lam / 2 - 1) *
              ((x ^ 2 - a ^ 2) * derivWithin (wtGreenPos lam a F) (Icc (-R0) R0) x + lam * x * wtGreenPos lam a F x)) x := by
          have hd1 : HasDerivAt (fun y => (y ^ 2 - a ^ 2) ^ (lam / 2))
              (lam * x * (x ^ 2 - a ^ 2) ^ (lam / 2 - 1)) x := by
            have h := HasDerivAt.rpow_const (p := lam / 2) ((hasDerivAt_pow 2 x).sub_const (a ^ 2)) (Or.inl hpos.ne')
            refine h.congr_deriv ?_; ring
          refine (hd1.mul hdiff_b).congr_deriv ?_
          have hp : (x ^ 2 - a ^ 2) ^ (lam / 2) = (x ^ 2 - a ^ 2) ^ (lam / 2 - 1) * (x ^ 2 - a ^ 2) := by
            conv_lhs => rw [show lam / 2 = (lam / 2 - 1) + 1 by ring]
            exact Real.rpow_add_one hpos.ne' (lam / 2 - 1)
          rw [hp]; ring
        set y0 := (a + (-x)) / 2 with hy0_def
        have hy0_gt : a < y0 := by linarith
        have hy0_lt : y0 < -x := by linarith
        have hcont_seg : ContinuousOn (fun s => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F (-s)) (Icc y0 R0) := by
          have h1 : ContinuousOn (fun s : ℝ => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1)) (Icc y0 R0) :=
            fun s hs => ((by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2 - a ^ 2) s).rpow_const
              (Or.inl (by nlinarith only [hs.1, hy0_gt, ha]))).continuousWithinAt
          exact h1.mul (hFc.comp continuous_neg.continuousOn (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, haR]⟩))
        have hd_prim : HasDerivAt (fun z => ∫ s in y0..z, (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F (-s))
            (((-x) ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F (-(-x))) (-x) :=
          (hasDerivWithinAt_integral_right_Icc ⟨le_rfl, by linarith [hx.1]⟩ hcont_seg
            ⟨hy0_lt.le, by linarith [hx.1]⟩).hasDerivAt (Icc_mem_nhds hy0_lt (by linarith [hx.1]))
        have hcomp := (hd_prim.comp x (hasDerivAt_neg x)).neg
        have hRHS_d : HasDerivAt (fun y => -(∫ s in a..(-y), (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F (-s)))
            ((x ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F x) x := by
          have hint1 : IntervalIntegrable (fun s => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F (-s)) volume a y0 :=
            intervalIntegrable_sub_sq_mul hlam ha hy0_gt
              (hFc.comp continuous_neg.continuousOn (fun s hs => ⟨by linarith [hs.2, hx.1], by linarith [hs.1, haR]⟩))
          have h_ev2 : (fun y => -(∫ s in a..(-y), (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F (-s))) =ᶠ[𝓝 x]
              fun y => -(∫ s in a..y0, (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F (-s)) +
                -(∫ s in y0..(-y), (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F (-s)) := by
            filter_upwards [Ioo_mem_nhds hx.1 (by linarith : x < -y0)] with y hy
            have hint2 : IntervalIntegrable (fun s => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F (-s)) volume y0 (-y) :=
              (hcont_seg.mono (uIcc_subset_Icc ⟨le_rfl, by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩)).intervalIntegrable
            rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; ring
          refine ((hasDerivAt_const x _).add hcomp).congr_of_eventuallyEq h_ev2 |>.congr_deriv ?_
          simp only [neg_sq, neg_neg]; ring
        have heq_d := hLHS_d.unique (hRHS_d.congr_of_eventuallyEq h_ev)
        have hpow_pos : 0 < (x ^ 2 - a ^ 2) ^ (lam / 2 - 1) := Real.rpow_pos_of_pos hpos _
        have : (x ^ 2 - a ^ 2) * derivWithin (wtGreenPos lam a F) (Icc (-R0) R0) x + lam * x * wtGreenPos lam a F x = F x :=
          mul_left_cancel₀ hpow_pos.ne' heq_d
        dsimp only [res]; linarith only [this]
      · -- `x ∈ (-a, a)`
        have hpos : 0 < a ^ 2 - x ^ 2 := by nlinarith only [hlt, hgt2]
        have h_ev : (fun y => (a ^ 2 - y ^ 2) ^ (lam / 2) * wtGreenPos lam a F y) =ᶠ[𝓝 x]
            fun y => ∫ s in y..a, (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s := by
          filter_upwards [Ioo_mem_nhds hgt2 hlt] with y hy
          have hy_eq : wtGreenPos lam a F y = wtGreenR lam a F y := by
            unfold wtGreenPos
            split_ifs with hy0
            · rfl
            · exact (wtGreenR_eq_wtGreenL hlam ha hy.1 hy.2
                (hFc.mono (Icc_subset_Icc (by linarith) (by linarith))) hmean).symm
          rw [hy_eq]
          exact wtGreenR_mul_rpow_of_lt hlam hy.1 hy.2 (hFc.mono (Icc_subset_Icc (by linarith [hy.1]) (by linarith)))
        have hLHS_d : HasDerivAt (fun y => (a ^ 2 - y ^ 2) ^ (lam / 2) * wtGreenPos lam a F y)
            (-((a ^ 2 - x ^ 2) ^ (lam / 2 - 1) *
              ((x ^ 2 - a ^ 2) * derivWithin (wtGreenPos lam a F) (Icc (-R0) R0) x + lam * x * wtGreenPos lam a F x))) x := by
          have hd1 : HasDerivAt (fun y => (a ^ 2 - y ^ 2) ^ (lam / 2))
              (-lam * x * (a ^ 2 - x ^ 2) ^ (lam / 2 - 1)) x := by
            have hsub : HasDerivAt (fun y : ℝ => a ^ 2 - y ^ 2) (-2 * x) x :=
              ((hasDerivAt_const x (a ^ 2)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
            exact (HasDerivAt.rpow_const (p := lam / 2) hsub (Or.inl hpos.ne')).congr_deriv (by ring)
          refine (hd1.mul hdiff_b).congr_deriv ?_
          have hp : (a ^ 2 - x ^ 2) ^ (lam / 2) = (a ^ 2 - x ^ 2) ^ (lam / 2 - 1) * (a ^ 2 - x ^ 2) := by
            conv_lhs => rw [show lam / 2 = (lam / 2 - 1) + 1 by ring]
            exact Real.rpow_add_one hpos.ne' (lam / 2 - 1)
          rw [hp]; ring
        set y0 := (x + a) / 2 with hy0_def
        have hy0_gt : x < y0 := by linarith
        have hy0_lt : y0 < a := by linarith
        set x0 := (-a + x) / 2 with hx0_def
        have hx0_gt : -a < x0 := by linarith
        have hx0_lt : x0 < x := by linarith
        have hcont_seg : ContinuousOn (fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) (Icc x0 y0) := by
          have h1 : ContinuousOn (fun s : ℝ => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1)) (Icc x0 y0) :=
            fun s hs => ((by fun_prop : ContinuousAt (fun t : ℝ => a ^ 2 - t ^ 2) s).rpow_const
              (Or.inl (by nlinarith only [hs.1, hs.2, hx0_gt, hy0_lt]))).continuousWithinAt
          exact h1.mul (hFc.mono (Icc_subset_Icc (by linarith) (by linarith)))
        have hd_prim : HasDerivAt (fun y => -(∫ s in y0..y, (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s))
            (-((a ^ 2 - x ^ 2) ^ (lam / 2 - 1) * F x)) x :=
          ((hasDerivWithinAt_integral_right_Icc ⟨by linarith, le_rfl⟩ hcont_seg
            ⟨hx0_lt.le, hy0_gt.le⟩).hasDerivAt (Icc_mem_nhds hx0_lt hy0_gt)).neg
        have hRHS_d : HasDerivAt (fun y => ∫ s in y..a, (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s)
            (-((a ^ 2 - x ^ 2) ^ (lam / 2 - 1) * F x)) x := by
          have hint2 : IntervalIntegrable (fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) volume y0 a :=
            intervalIntegrable_sq_sub_mul hlam (by linarith) hy0_lt (hFc.mono (Icc_subset_Icc (by linarith) (by linarith)))
          have h_ev2 : (fun y => ∫ s in y..a, (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) =ᶠ[𝓝 x]
              fun y => (∫ s in y0..a, (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) +
                -(∫ s in y0..y, (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) := by
            filter_upwards [Ioo_mem_nhds hx0_lt hy0_gt] with y hy
            have hint1 : IntervalIntegrable (fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) volume y y0 :=
              (hcont_seg.mono (uIcc_subset_Icc ⟨hy.1.le, hy.2.le⟩ ⟨by linarith, le_rfl⟩)).intervalIntegrable
            rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
              intervalIntegral.integral_symm y0 y]; ring
          exact ((hasDerivAt_const x _).add hd_prim).congr_of_eventuallyEq h_ev2 |>.congr_deriv (by ring)
        have heq_d := hLHS_d.unique (hRHS_d.congr_of_eventuallyEq h_ev)
        have hpow_pos : 0 < (a ^ 2 - x ^ 2) ^ (lam / 2 - 1) := Real.rpow_pos_of_pos hpos _
        have : (x ^ 2 - a ^ 2) * derivWithin (wtGreenPos lam a F) (Icc (-R0) R0) x + lam * x * wtGreenPos lam a F x = F x :=
          mul_left_cancel₀ hpow_pos.ne' (by linarith only [heq_d])
        dsimp only [res]; linarith only [this]
    · -- `x ∈ (a, R0)`
      have hpos : 0 < x ^ 2 - a ^ 2 := by nlinarith only [hgt, ha]
      have h_ev : (fun y => (y ^ 2 - a ^ 2) ^ (lam / 2) * wtGreenPos lam a F y) =ᶠ[𝓝 x]
          fun y => ∫ s in a..y, (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s := by
        filter_upwards [Ioo_mem_nhds hgt hx.2] with y hy
        rw [heqR ⟨by linarith [hy.1], hy.2.le⟩]
        exact wtGreenR_mul_rpow_of_gt hlam ha hy.1 (hFc.mono (Icc_subset_Icc (by linarith) hy.2.le))
      have hLHS_d : HasDerivAt (fun y => (y ^ 2 - a ^ 2) ^ (lam / 2) * wtGreenPos lam a F y)
          ((x ^ 2 - a ^ 2) ^ (lam / 2 - 1) *
            ((x ^ 2 - a ^ 2) * derivWithin (wtGreenPos lam a F) (Icc (-R0) R0) x + lam * x * wtGreenPos lam a F x)) x := by
        have hd1 : HasDerivAt (fun y => (y ^ 2 - a ^ 2) ^ (lam / 2))
            (lam * x * (x ^ 2 - a ^ 2) ^ (lam / 2 - 1)) x := by
          have h := HasDerivAt.rpow_const (p := lam / 2) ((hasDerivAt_pow 2 x).sub_const (a ^ 2)) (Or.inl hpos.ne')
          refine h.congr_deriv ?_; ring
        refine (hd1.mul hdiff_b).congr_deriv ?_
        have hp : (x ^ 2 - a ^ 2) ^ (lam / 2) = (x ^ 2 - a ^ 2) ^ (lam / 2 - 1) * (x ^ 2 - a ^ 2) := by
          conv_lhs => rw [show lam / 2 = (lam / 2 - 1) + 1 by ring]
          exact Real.rpow_add_one hpos.ne' (lam / 2 - 1)
        rw [hp]; ring
      set y0 := (a + x) / 2 with hy0_def
      have hy0_gt : a < y0 := by linarith
      have hy0_lt : y0 < x := by linarith
      have hcont_seg : ContinuousOn (fun s => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s) (Icc y0 R0) := by
        have h1 : ContinuousOn (fun s : ℝ => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1)) (Icc y0 R0) :=
          fun s hs => ((by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2 - a ^ 2) s).rpow_const
            (Or.inl (by nlinarith only [hs.1, hy0_gt, ha]))).continuousWithinAt
        exact h1.mul (hFc.mono (Icc_subset_Icc (by linarith) le_rfl))
      have hd_prim : HasDerivAt (fun y => ∫ s in y0..y, (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s)
          ((x ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F x) x :=
        (hasDerivWithinAt_integral_right_Icc ⟨le_rfl, by linarith [hx.2]⟩ hcont_seg
          ⟨hy0_lt.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hy0_lt hx.2)
      have hRHS_d : HasDerivAt (fun y => ∫ s in a..y, (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s)
          ((x ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F x) x := by
        have hint1 : IntervalIntegrable (fun s => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s) volume a y0 :=
          intervalIntegrable_sub_sq_mul hlam ha hy0_gt (hFc.mono (Icc_subset_Icc (by linarith) (by linarith [hx.2])))
        have h_ev2 : (fun y => ∫ s in a..y, (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s) =ᶠ[𝓝 x]
            fun y => (∫ s in a..y0, (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s) +
              (∫ s in y0..y, (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s) := by
          filter_upwards [Ioo_mem_nhds hy0_lt hx.2] with y hy
          have hint2 : IntervalIntegrable (fun s => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s) volume y0 y :=
            (hcont_seg.mono (uIcc_subset_Icc ⟨le_rfl, by linarith [hx.2]⟩ ⟨hy.1.le, hy.2.le⟩)).intervalIntegrable
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        exact ((hasDerivAt_const x _).add hd_prim).congr_of_eventuallyEq h_ev2 |>.congr_deriv (by ring)
      have heq_d := hLHS_d.unique (hRHS_d.congr_of_eventuallyEq h_ev)
      have hpow_pos : 0 < (x ^ 2 - a ^ 2) ^ (lam / 2 - 1) := Real.rpow_pos_of_pos hpos _
      have : (x ^ 2 - a ^ 2) * derivWithin (wtGreenPos lam a F) (Icc (-R0) R0) x + lam * x * wtGreenPos lam a F x = F x :=
        mul_left_cancel₀ hpow_pos.ne' heq_d
      dsimp only [res]; linarith only [this]
  intro x hx
  have hR0 : 0 < R0 := by linarith
  have hcl : x ∈ closure ({y ∈ Ioo (-R0) R0 | y ≠ a ∧ y ≠ -a}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ := min (ε / 2) (min (a / 4) (R0 / 4))
    have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ a / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ3 : δ ≤ R0 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    rcases le_total x 0 with hx0 | hx0
    · by_cases h1 : x + δ / 2 = -a
      · refine ⟨x + δ / 3, ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith, by linarith⟩, ?_⟩
        rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
      · refine ⟨x + δ / 2, ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith, h1⟩, ?_⟩
        rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
    · by_cases h1 : x - δ / 2 = a
      · refine ⟨x - δ / 3, ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith, by linarith⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
      · refine ⟨x - δ / 2, ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, h1, by linarith⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have hzero : res x = 0 := by
    by_contra hne
    have hpos : 0 < |res x| := abs_pos.mpr hne
    have hev : ∀ᶠ y in 𝓝[Icc (-R0) R0] x, 0 < |res y| :=
      Filter.Tendsto.eventually_const_lt hpos (hres_cont.continuousWithinAt hx).abs
    rw [eventually_iff, mem_nhdsWithin] at hev
    obtain ⟨U, hUo, hxU, hsubU⟩ := hev
    rw [_root_.mem_closure_iff] at hcl
    obtain ⟨y, hyU, hyS⟩ := hcl U hUo hxU
    have hy0 := hres_zero_off y hyS.1 hyS.2.1 hyS.2.2
    have hgt : 0 < |res y| := hsubU ⟨hyU, ⟨hyS.1.1.le, hyS.1.2.le⟩⟩
    rw [hy0, abs_zero] at hgt
    exact lt_irrefl 0 hgt
  dsimp only [res] at hzero
  linarith only [hzero]

/-! ### 3. ODEs for `wtGreenNeg` and `wtGreenZero` -/

/-- **`wtGreenNeg` ODE**: for `σ > 0` and continuous `R` on `Icc (-R0) R0`, `wtGreenNeg lam σ R`
satisfies `(x^2 + σ) b' + λ x b = R x` on `Icc (-R0) R0`. -/
theorem wtGreenNeg_ode {lam σ R0 : ℝ} (hσ : 0 < σ) (hR0 : 0 < R0)
    {R : ℝ → ℝ} (hR : ContinuousOn R (Icc (-R0) R0)) :
    ∀ x ∈ Icc (-R0) R0,
      HasDerivWithinAt (wtGreenNeg lam σ R)
        ((R x - lam * x * wtGreenNeg lam σ R x) / (x ^ 2 + σ)) (Icc (-R0) R0) x := by
  intro x hx
  have hpos : 0 < x ^ 2 + σ := by positivity
  set g : ℝ → ℝ := fun s => (s ^ 2 + σ) ^ (lam / 2 - 1) * R s
  have hpow_c : ContinuousOn (fun s : ℝ => (s ^ 2 + σ) ^ (lam / 2 - 1)) (Icc (-R0) R0) :=
    fun s _ => ((by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2 + σ) s).rpow_const (Or.inl (by positivity))).continuousWithinAt
  have hg_cont : ContinuousOn g (Icc (-R0) R0) := hpow_c.mul hR
  have hd_pre : HasDerivWithinAt (fun y => (y ^ 2 + σ) ^ (-lam / 2))
      (-lam * x * (x ^ 2 + σ) ^ (-lam / 2 - 1)) (Icc (-R0) R0) x := by
    have h := HasDerivAt.rpow_const (p := -lam / 2) ((hasDerivAt_pow 2 x).add_const σ) (Or.inl hpos.ne')
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  have hd_int : HasDerivWithinAt (fun y => ∫ s in (0 : ℝ)..y, g s) (g x) (Icc (-R0) R0) x :=
    hasDerivWithinAt_integral_right_Icc ⟨by linarith, hR0.le⟩ hg_cont hx
  unfold wtGreenNeg
  refine (hd_pre.mul hd_int).congr_deriv ?_
  have hp1 : (x ^ 2 + σ) ^ (-lam / 2) * (x ^ 2 + σ) ^ (lam / 2 - 1) = (x ^ 2 + σ)⁻¹ := by
    rw [← Real.rpow_add hpos, show -lam / 2 + (lam / 2 - 1) = -1 by ring, Real.rpow_neg_one]
  have hp2 : (x ^ 2 + σ) ^ (-lam / 2 - 1) = (x ^ 2 + σ) ^ (-lam / 2) * (x ^ 2 + σ)⁻¹ := by
    rw [Real.rpow_sub_one hpos.ne', div_eq_mul_inv]
  dsimp only [g]
  rw [hp2]
  have hcalc : (-lam * x * ((x ^ 2 + σ) ^ (-lam / 2) * (x ^ 2 + σ)⁻¹)) *
        (∫ s in (0 : ℝ)..x, (s ^ 2 + σ) ^ (lam / 2 - 1) * R s) +
      (x ^ 2 + σ) ^ (-lam / 2) * ((x ^ 2 + σ) ^ (lam / 2 - 1) * R x) =
      (R x - lam * x * ((x ^ 2 + σ) ^ (-lam / 2) * ∫ s in (0 : ℝ)..x, (s ^ 2 + σ) ^ (lam / 2 - 1) * R s)) / (x ^ 2 + σ) := by
    calc (-lam * x * ((x ^ 2 + σ) ^ (-lam / 2) * (x ^ 2 + σ)⁻¹)) *
            (∫ s in (0 : ℝ)..x, (s ^ 2 + σ) ^ (lam / 2 - 1) * R s) +
          (x ^ 2 + σ) ^ (-lam / 2) * ((x ^ 2 + σ) ^ (lam / 2 - 1) * R x)
        = ((x ^ 2 + σ) ^ (-lam / 2) * (x ^ 2 + σ) ^ (lam / 2 - 1)) * R x -
          lam * x * ((x ^ 2 + σ) ^ (-lam / 2) * ∫ s in (0 : ℝ)..x, (s ^ 2 + σ) ^ (lam / 2 - 1) * R s) * (x ^ 2 + σ)⁻¹ := by ring
      _ = (R x - lam * x * ((x ^ 2 + σ) ^ (-lam / 2) * ∫ s in (0 : ℝ)..x, (s ^ 2 + σ) ^ (lam / 2 - 1) * R s)) / (x ^ 2 + σ) := by
        rw [hp1]; field_simp [hpos.ne']
  exact hcalc

/-- **`wtGreenZero` ODE** off `0`: for `x ≠ 0` in `Icc (-R0) R0` and continuous `R` with
`|R s| ≤ M |s|^3`, `x^2 b'(x) + λ x b(x) = R(x)`. -/
theorem wtGreenZero_ode_ne {lam R0 M : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0)
    {R : ℝ → ℝ} (hR : ContinuousOn R (Icc (-R0) R0))
    (hRbd : ∀ s ∈ Icc (-R0) R0, |R s| ≤ M * |s| ^ 3)
    {x : ℝ} (hx : x ∈ Icc (-R0) R0) (hx0 : x ≠ 0) :
    HasDerivWithinAt (wtGreenZero lam R)
      ((R x - lam * x * wtGreenZero lam R x) / x ^ 2) (Icc (-R0) R0) x := by
  set g : ℝ → ℝ := fun s => |s| ^ (lam - 2) * R s
  have hg_cont : ContinuousOn g (Icc (-R0) R0) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have hg0 : g 0 = 0 := by
        dsimp only [g]
        have hR0' : R 0 = 0 := abs_nonpos_iff.mp (by simpa using hRbd 0 ⟨by linarith, hR0.le⟩)
        rw [hR0', mul_zero]
      rw [ContinuousWithinAt, hg0, Metric.tendsto_nhds]
      intro ε hε
      have hM_nn : 0 ≤ max M 1 := by positivity
      set δ := min 1 (ε / (max M 1))
      have hδ : 0 < δ := by positivity
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin] with t ht hts
      rw [Real.dist_eq, sub_zero]
      by_cases ht0 : t = 0
      · subst ht0; simpa [hg0] using hε
      · have hta : 0 < |t| := abs_pos.mpr ht0
        have htd : |t| < δ := by simpa [Real.dist_eq] using ht
        have ht1 : |t| ≤ 1 := htd.le.trans (min_le_left _ _)
        dsimp only [g]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hta.le _)]
        have hpow : |t| ^ (lam - 2) * |t| ^ 3 = |t| ^ (lam + 1) := by
          rw [← Real.rpow_natCast |t| 3, ← Real.rpow_add hta]; congr 1; norm_num; ring
        have hle1 : |t| ^ (lam + 1) ≤ |t| := by
          have := Real.rpow_le_rpow_of_exponent_ge hta ht1 (by linarith : (1 : ℝ) ≤ lam + 1)
          simpa using this
        calc |t| ^ (lam - 2) * |R t|
            ≤ |t| ^ (lam - 2) * (M * |t| ^ 3) := mul_le_mul_of_nonneg_left (hRbd t hts) (Real.rpow_nonneg hta.le _)
          _ ≤ |t| ^ (lam - 2) * (max M 1 * |t| ^ 3) := by gcongr; exact le_max_left _ _
          _ = max M 1 * (|t| ^ (lam - 2) * |t| ^ 3) := by ring
          _ ≤ max M 1 * |t| := by rw [hpow]; exact mul_le_mul_of_nonneg_left hle1 hM_nn
          _ < max M 1 * δ := mul_lt_mul_of_pos_left htd (by positivity)
          _ ≤ max M 1 * (ε / max M 1) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nn
          _ = ε := mul_div_cancel₀ ε (by positivity)
    · have h1 : ContinuousAt (fun s : ℝ => |s| ^ (lam - 2)) s :=
        continuous_abs.continuousAt.rpow_const (Or.inl (abs_pos.mpr hs0).ne')
      exact h1.continuousWithinAt.mul (hR.continuousWithinAt hs)
  have hxa : 0 < |x| := abs_pos.mpr hx0
  have hd_int : HasDerivWithinAt (fun y => ∫ s in (0 : ℝ)..y, g s) (g x) (Icc (-R0) R0) x :=
    hasDerivWithinAt_integral_right_Icc ⟨by linarith, hR0.le⟩ hg_cont hx
  have h_ev : wtGreenZero lam R =ᶠ[𝓝[Icc (-R0) R0] x] fun y => |y| ^ (-lam) * ∫ s in (0 : ℝ)..y, g s := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0)] with y hy
    simp [wtGreenZero, hy, g]
  have hd_pre : HasDerivWithinAt (fun y => |y| ^ (-lam)) (-lam * x * |x| ^ (-lam) / x ^ 2) (Icc (-R0) R0) x := by
    have habs_d : HasDerivAt (fun y : ℝ => |y|) (if 0 < x then 1 else -1) x := by
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · simp only [not_lt.mpr hlt.le, ↓reduceIte]
        exact (hasDerivAt_id x).neg.congr_of_eventuallyEq (by filter_upwards [Iio_mem_nhds hlt] with y hy using abs_of_neg hy)
      · simp only [hgt, ↓reduceIte]
        exact (hasDerivAt_id x).congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds hgt] with y hy using abs_of_pos hy)
    have h1 := HasDerivAt.rpow_const (p := -lam) habs_d (Or.inl hxa.ne')
    refine h1.hasDerivWithinAt.congr_deriv ?_
    have hp : |x| ^ (-lam - 1) = |x| ^ (-lam) / |x| := by
      rw [Real.rpow_sub_one hxa.ne', div_eq_mul_inv]
    rw [hp]
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · simp only [not_lt.mpr hlt.le, ↓reduceIte, abs_of_neg hlt]; field_simp [hx0]
    · simp only [hgt, ↓reduceIte, abs_of_pos hgt]; field_simp [hx0]
  have hprod := (hd_pre.mul hd_int).congr_of_eventuallyEq h_ev (by simp [wtGreenZero, hx0, g])
  refine hprod.congr_deriv ?_
  have hp2 : |x| ^ (-lam) * |x| ^ (lam - 2) = (x ^ 2)⁻¹ := by
    rw [← Real.rpow_add hxa, show -lam + (lam - 2) = -2 by ring, Real.rpow_neg hxa.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  simp only [wtGreenZero, hx0, ↓reduceIte, g]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  calc -lam * x * |x| ^ (-lam) / x ^ 2 * (∫ s in (0 : ℝ)..x, |s| ^ (lam - 2) * R s) +
        |x| ^ (-lam) * (|x| ^ (lam - 2) * R x)
      = (|x| ^ (-lam) * |x| ^ (lam - 2)) * R x -
        lam * x * (|x| ^ (-lam) * ∫ s in (0 : ℝ)..x, |s| ^ (lam - 2) * R s) / x ^ 2 := by ring
    _ = (R x - lam * x * (|x| ^ (-lam) * ∫ s in (0 : ℝ)..x, |s| ^ (lam - 2) * R s)) / x ^ 2 := by
      rw [hp2]; field_simp [hx2]

end FormalResearch.JacobiEigenvectors.Charts
