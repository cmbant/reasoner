module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTAlg

/-!
# Paper J, Phase II (WP4): weighted transport — exact Green formulas and overlap agreement

Source: Paper J `app_smooth.tex` Section `sec:smo-wt` (`eq:smo-WT.6`--`eq:smo-WT.9`, `thm:smo-WT2`).

Defines the exact Green solutions `wtGreenR`, `wtGreenL`, `wtGreenPos`, `wtGreenNeg`, `wtGreenZero`
and unified `wtSolR` / `wtObsR` for `λ ≥ 1`, and proves:
- `contDiffOn_integral_Icc`: `C^k` differentiation under the integral sign on `[0, 1]`.
- `intervalIntegrable_sub_sq_mul`, `intervalIntegrable_sq_sub_mul`: integrability of the Green kernels.
- `wtGreenR_mul_rpow_of_gt`, `wtGreenR_mul_rpow_of_lt`: exact integral representations.
- `integral_well_eq_wtMean`: well integral in terms of `wtMean`.
- `wtGreenR_eq_wtGreenL`: overlap agreement on `(-a, a)` when `wtMean lam F (a^2) = 0`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory

/-! ### 1. Parametric differentiation under the integral sign on `[0, 1]` -/

/-- Continuity of `x ↦ ∫ u in 0..1, K x u` on `Icc a b` when `K` is jointly continuous on `Icc a b × [0, 1]`. -/
lemma continuousOn_integral_Icc {a b : ℝ} {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc a b ×ˢ Icc 0 1)) :
    ContinuousOn (fun x => ∫ u in (0 : ℝ)..1, K x u) (Icc a b) := by
  have hcomp : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc a b ×ˢ Icc 0 1) :=
    hcomp.uniformContinuousOn_of_continuous hK
  rw [Metric.uniformContinuousOn_iff] at huc
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / 2) (half_pos hε)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ), self_mem_nhdsWithin] with y hy hys
  rw [Real.dist_eq]
  have hKy : IntervalIntegrable (fun u => K y u) volume 0 1 :=
    (hK.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨hys, hu⟩)).intervalIntegrable_of_Icc zero_le_one
  have hKx : IntervalIntegrable (fun u => K x u) volume 0 1 :=
    (hK.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨hx, hu⟩)).intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_sub hKy hKx]
  have hle : |∫ u in (0 : ℝ)..1, (K y u - K x u)| ≤ ε / 2 * |1 - 0| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun u => K y u - K x u) (C := ε / 2)
      (fun u hu => by
        rw [uIoc_of_le zero_le_one] at hu
        have hd : dist (y, u) (x, u) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hy
        have h1 := hδ_spec (y, u) ⟨hys, ⟨hu.1.le, hu.2⟩⟩ (x, u) ⟨hx, ⟨hu.1.le, hu.2⟩⟩ hd
        simpa [Real.norm_eq_abs, Real.dist_eq] using h1.le)
    simpa [Real.norm_eq_abs] using this
  simp only [sub_zero, abs_one, mul_one] at hle
  linarith only [hle, hε]

/-- If `K : ℝ → ℝ → ℝ` has continuous `x`-derivative `K'` on `Icc a b × [0, 1]`,
then `x ↦ ∫ u in 0..1, K x u` has derivative `∫ u in 0..1, K' x u` within `Icc a b`. -/
lemma hasDerivWithinAt_integral_Icc {a b : ℝ} {K K' : ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc a b ×ˢ Icc 0 1))
    (hK'_cont : ContinuousOn (fun p : ℝ × ℝ => K' p.1 p.2) (Icc a b ×ˢ Icc 0 1))
    (hderiv : ∀ x ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y => K y u) (K' x u) (Icc a b) x)
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y => ∫ u in (0 : ℝ)..1, K y u)
      (∫ u in (0 : ℝ)..1, K' x u) (Icc a b) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hcomp : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => K' p.1 p.2) (Icc a b ×ˢ Icc 0 1) :=
    hcomp.uniformContinuousOn_of_continuous hK'_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / 2) (half_pos hε)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ), self_mem_nhdsWithin] with y hy hys
  have hyne : y - x ≠ 0 := sub_ne_zero.mpr hys.2
  have hKy_int : IntervalIntegrable (fun u => K y u) volume 0 1 :=
    (hK_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨hys.1, hu⟩)).intervalIntegrable_of_Icc zero_le_one
  have hKx_int : IntervalIntegrable (fun u => K x u) volume 0 1 :=
    (hK_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨hx, hu⟩)).intervalIntegrable_of_Icc zero_le_one
  have hK'x_int : IntervalIntegrable (fun u => K' x u) volume 0 1 :=
    (hK'_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨hx, hu⟩)).intervalIntegrable_of_Icc zero_le_one
  rw [slope_def_field, Real.dist_eq]
  have hsub_int : ((∫ u in (0 : ℝ)..1, K y u) - (∫ u in (0 : ℝ)..1, K x u)) / (y - x) -
      (∫ u in (0 : ℝ)..1, K' x u) =
      ∫ u in (0 : ℝ)..1, ((K y u - K x u) / (y - x) - K' x u) := by
    rw [← intervalIntegral.integral_sub hKy_int hKx_int, ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_sub ((hKy_int.sub hKx_int).div_const _) hK'x_int]
  rw [hsub_int]
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, |(K y u - K x u) / (y - x) - K' x u| ≤ ε / 2 := by
    intro u hu
    have hsub_xy : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hys.1
    have hcont_mm : ContinuousOn (fun t => K t u) (Icc (min x y) (max x y)) :=
      (hK_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hu⟩)).mono hsub_xy
    have hdiff_u : ∀ t ∈ Ioo (min x y) (max x y),
        HasDerivAt (fun s => K s u) (K' t u) t := by
      intro t ht
      have htab : t ∈ Icc a b := hsub_xy ⟨ht.1.le, ht.2.le⟩
      have hlo : a < t := lt_of_le_of_lt (le_min hx.1 hys.1.1) ht.1
      have hhi : t < b := lt_of_lt_of_le ht.2 (max_le hx.2 hys.1.2)
      exact (hderiv t htab u hu).hasDerivAt (Icc_mem_nhds hlo hhi)
    have hlt : min x y < max x y := by
      rcases lt_or_gt_of_ne hys.2 with h | h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope (fun t => K t u) (fun t => K' t u) hlt hcont_mm hdiff_u
    have hslope_eq : (K y u - K x u) / (y - x) = K' c u := by
      rcases lt_or_gt_of_ne hys.2 with h | h
      · rw [min_eq_right h.le, max_eq_left h.le] at hcmvt
        rw [hcmvt]; field_simp [hyne, (by linarith : x - y ≠ 0)]; ring
      · rw [min_eq_left h.le, max_eq_right h.le] at hcmvt
        exact hcmvt.symm
    rw [hslope_eq]
    have hc_mem : c ∈ Icc a b := hsub_xy ⟨hc.1.le, hc.2.le⟩
    have hdist_cx : dist (c, u) (x, u) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rcases lt_or_gt_of_ne hys.2 with h | h
      · rw [min_eq_right h.le, max_eq_left h.le] at hc
        rw [abs_of_neg (by linarith [hc.2])]
        rw [abs_of_neg (by linarith)] at hy; linarith [hc.1]
      · rw [min_eq_left h.le, max_eq_right h.le] at hc
        rw [abs_of_pos (by linarith [hc.1])]
        rw [abs_of_pos (by linarith)] at hy; linarith [hc.2]
    exact (le_of_lt (by simpa [Real.dist_eq] using hδ_spec (c, u) ⟨hc_mem, hu⟩ (x, u) ⟨hx, hu⟩ hdist_cx))
  have hle : |∫ u in (0 : ℝ)..1, ((K y u - K x u) / (y - x) - K' x u)| ≤ ε / 2 * |1 - 0| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun u => (K y u - K x u) / (y - x) - K' x u) (C := ε / 2)
      (fun u hu => by
        rw [uIoc_of_le zero_le_one] at hu
        simpa [Real.norm_eq_abs] using hpt u ⟨hu.1.le, hu.2⟩)
    simpa [Real.norm_eq_abs] using this
  simp only [sub_zero, abs_one, mul_one] at hle
  linarith only [hle, hε]

/-- `C^k` differentiation under the integral sign on `[0, 1]`. -/
lemma contDiffOn_integral_Icc {a b : ℝ} (hab : a < b) :
    ∀ (k : ℕ) (K : ℝ → ℝ → ℝ),
      (∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => K x u) (Icc a b)) →
      (∀ i ≤ k, ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin i (fun x => K x p.2) (Icc a b) p.1)
        (Icc a b ×ˢ Icc 0 1)) →
      ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => ∫ u in (0 : ℝ)..1, K x u) (Icc a b) ∧
      ∀ i ≤ k, ∀ x ∈ Icc a b,
        iteratedDerivWithin i (fun y => ∫ u in (0 : ℝ)..1, K y u) (Icc a b) x =
          ∫ u in (0 : ℝ)..1, iteratedDerivWithin i (fun y => K y u) (Icc a b) x := by
  intro k
  induction k with
  | zero =>
    intro K _ hcont
    have hK0 : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc a b ×ˢ Icc 0 1) := by
      simpa only [iteratedDerivWithin_zero] using hcont 0 le_rfl
    refine ⟨contDiffOn_zero.mpr (continuousOn_integral_Icc hK0), fun i hi x _ => ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simp [iteratedDerivWithin_zero]
  | succ k ih =>
    intro K hcd hcont
    have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    set K' : ℝ → ℝ → ℝ := fun x u => derivWithin (fun y => K y u) (Icc a b) x
    have hK0 : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc a b ×ˢ Icc 0 1) := by
      simpa only [iteratedDerivWithin_zero] using hcont 0 (Nat.zero_le _)
    have hK1 : ContinuousOn (fun p : ℝ × ℝ => K' p.1 p.2) (Icc a b ×ˢ Icc 0 1) := by
      simpa only [iteratedDerivWithin_one] using hcont 1 (Nat.succ_le_succ (Nat.zero_le _))
    have hderiv : ∀ x ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun y => K y u) (K' x u) (Icc a b) x := fun x hx u hu => by
      have h1 : ContDiffOn ℝ (1 : WithTop ℕ∞) (fun y => K y u) (Icc a b) :=
        (hcd u hu).of_le (by exact_mod_cast Nat.succ_pos k)
      exact (h1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hd_int : ∀ x ∈ Icc a b,
        HasDerivWithinAt (fun y => ∫ u in (0 : ℝ)..1, K y u) (∫ u in (0 : ℝ)..1, K' x u) (Icc a b) x :=
      fun x hx => hasDerivWithinAt_integral_Icc hK0 hK1 hderiv hx
    have hK'_cd : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => K' x u) (Icc a b) := by
      intro u hu
      have h1 := hcd u hu
      have hsucc : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ∞) + 1 := by norm_cast
      rw [hsucc, contDiffOn_succ_iff_derivWithin hud] at h1
      exact h1.2.2
    have hK'_cont : ∀ i ≤ k, ContinuousOn
        (fun p : ℝ × ℝ => iteratedDerivWithin i (fun x => K' x p.2) (Icc a b) p.1) (Icc a b ×ˢ Icc 0 1) := by
      intro i hi
      have hrew : (fun p : ℝ × ℝ => iteratedDerivWithin i (fun x => K' x p.2) (Icc a b) p.1) =
          fun p : ℝ × ℝ => iteratedDerivWithin (i + 1) (fun x => K x p.2) (Icc a b) p.1 := by
        ext p; exact congrFun (iteratedDerivWithin_succ' (f := fun x => K x p.2) (s := Icc a b) (n := i)).symm p.1
      rw [hrew]; exact hcont (i + 1) (Nat.succ_le_succ hi)
    obtain ⟨hcd', hiter'⟩ := ih K' hK'_cd hK'_cont
    have hdeq : EqOn (derivWithin (fun y => ∫ u in (0 : ℝ)..1, K y u) (Icc a b))
        (fun x => ∫ u in (0 : ℝ)..1, K' x u) (Icc a b) :=
      fun x hx => (hd_int x hx).derivWithin (hud x hx)
    have hcd_succ : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun x => ∫ u in (0 : ℝ)..1, K x u) (Icc a b) := by
      have hsucc : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ∞) + 1 := by norm_cast
      rw [hsucc, contDiffOn_succ_iff_derivWithin hud]
      exact ⟨fun x hx => (hd_int x hx).differentiableWithinAt, by simp, hcd'.congr hdeq⟩
    refine ⟨hcd_succ, fun i hi x hx => ?_⟩
    cases i with
    | zero => simp [iteratedDerivWithin_zero]
    | succ j =>
      rw [iteratedDerivWithin_succ']
      have hcong : iteratedDerivWithin j (derivWithin (fun y => ∫ u in (0 : ℝ)..1, K y u) (Icc a b)) (Icc a b) x =
          iteratedDerivWithin j (fun y => ∫ u in (0 : ℝ)..1, K' y u) (Icc a b) x :=
        iteratedDerivWithin_congr hdeq hx
      rw [hcong, hiter' j (Nat.le_of_succ_le_succ hi) x hx]
      refine intervalIntegral.integral_congr fun u _ => ?_
      exact congrFun (iteratedDerivWithin_succ' (f := fun y => K y u) (s := Icc a b) (n := j)).symm x

/-! ### 2. Exact Green formulas for `α > 0`, `α < 0`, `α = 0` -/

/-- Right-side Green formula (`x > -a`, `a > 0`), singularity-free via `t = u^2`. -/
def wtGreenR (lam a : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * (x + a) ^ (-lam / 2) *
    ∫ u in (0 : ℝ)..1, u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a))

/-- Left-side Green formula (`x < a`, `a > 0`), by reflection `x ↦ -x`, `F ↦ F(-·)`. -/
def wtGreenL (lam a : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  -wtGreenR lam a (fun s => F (-s)) (-x)

/-- Positive-parameter Green solution (`α = a^2 > 0`, `a = √α`). -/
def wtGreenPos (lam a : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then wtGreenR lam a F x else wtGreenL lam a F x

/-- Negative-parameter Green solution (`α = -σ < 0`, `σ = -α > 0`), with `b(0) = 0`. -/
def wtGreenNeg (lam σ : ℝ) (R : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x ^ 2 + σ) ^ (-lam / 2) * ∫ s in (0 : ℝ)..x, (s ^ 2 + σ) ^ (lam / 2 - 1) * R s

/-- Zero-parameter Green solution (`α = 0`), with `b(0) = 0`. -/
def wtGreenZero (lam : ℝ) (R : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else |x| ^ (-lam) * ∫ s in (0 : ℝ)..x, |s| ^ (lam - 2) * R s

/-- Unified Green solution `b_R(x, α)` for all `α ∈ ℝ`. -/
def wtSolR (lam : ℝ) (R : ℝ → ℝ) (α x : ℝ) : ℝ :=
  if 0 < α then wtGreenPos lam (Real.sqrt α) (fun s => R s - wtMean lam R α) x
  else if α < 0 then wtGreenNeg lam (-α) R x
  else wtGreenZero lam R x

/-- Remainder obstruction `c_R(α)`: `wtMean lam R α` for `α > 0`, and `0` for `α ≤ 0`. -/
def wtObsR (lam : ℝ) (R : ℝ → ℝ) (α : ℝ) : ℝ :=
  if 0 < α then wtMean lam R α else 0

/-! ### 3. Shared integrability helpers for `(s^2 - a^2)^{λ/2 - 1}` and `(a^2 - s^2)^{λ/2 - 1}` -/

lemma intervalIntegrable_sub_sq_mul {lam a x : ℝ} (hlam : 1 ≤ lam) (ha : 0 < a) (hx : a < x)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a x)) :
    IntervalIntegrable (fun s => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s) volume a x := by
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  set C0 := max ((2 * a) ^ (lam / 2 - 1)) ((x + a) ^ (lam / 2 - 1)) * max MF 0
  have hdom : IntervalIntegrable (fun s => C0 * (s - a) ^ (lam / 2 - 1)) volume a x := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (lam / 2 - 1)) volume 0 (x - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 := h1.comp_sub_right a
    rw [zero_add, sub_add_cancel] at h2
    exact h2.const_mul C0
  have hae : AEStronglyMeasurable (fun s => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s) (volume.restrict (uIoc a x)) := by
    have h1 : ContinuousOn (fun s : ℝ => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1)) (Ioo a x) := fun s hs =>
      ((by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2 - a ^ 2) s).rpow_const
        (Or.inl (by nlinarith only [hs.1, ha]))).continuousWithinAt
    rw [uIoc_of_le hx.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (h1.mul (hF.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
  refine hdom.mono_fun' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [uIoc_of_le hx.le] at hs
  have hsa : 0 < s - a := by linarith [hs.1]
  have hspa : 0 < s + a := by linarith [hs.1, ha]
  rw [Real.norm_eq_abs, show s ^ 2 - a ^ 2 = (s - a) * (s + a) by ring, Real.mul_rpow hsa.le hspa.le,
    abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hsa.le _), abs_of_nonneg (Real.rpow_nonneg hspa.le _)]
  have hF1 : |F s| ≤ MF := by simpa [Real.norm_eq_abs] using hMF s ⟨hs.1.le, hs.2⟩
  have hFbd : |F s| ≤ max MF 0 := hF1.trans (le_max_left _ _)
  have hspa_bd : (s + a) ^ (lam / 2 - 1) ≤ max ((2 * a) ^ (lam / 2 - 1)) ((x + a) ^ (lam / 2 - 1)) := by
    rcases le_total (lam / 2 - 1) 0 with hexp | hexp
    · exact (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hs.1]) hexp).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow hspa.le (by linarith [hs.2]) hexp).trans (le_max_right _ _)
  have h1 : (s + a) ^ (lam / 2 - 1) * |F s| ≤ C0 :=
    mul_le_mul hspa_bd hFbd (abs_nonneg _) (le_trans (Real.rpow_nonneg (by linarith) _) (le_max_left _ _))
  calc (s - a) ^ (lam / 2 - 1) * (s + a) ^ (lam / 2 - 1) * |F s|
      = ((s + a) ^ (lam / 2 - 1) * |F s|) * (s - a) ^ (lam / 2 - 1) := by ring
    _ ≤ C0 * (s - a) ^ (lam / 2 - 1) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hsa.le _)

lemma intervalIntegrable_sq_sub_mul {lam a x : ℝ} (hlam : 1 ≤ lam) (hlo : -a < x) (hhi : x < a)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc x a)) :
    IntervalIntegrable (fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) volume x a := by
  have hxpa : 0 < x + a := by linarith
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  set C0 := max ((x + a) ^ (lam / 2 - 1)) ((2 * a) ^ (lam / 2 - 1)) * max MF 0
  have hdom : IntervalIntegrable (fun s => C0 * (a - s) ^ (lam / 2 - 1)) volume x a := by
    have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := a - x) (r := lam / 2 - 1) (by linarith)).comp_sub_left a
    rw [sub_zero, show a - (a - x) = x by ring] at h1
    exact h1.symm.const_mul C0
  have hae : AEStronglyMeasurable (fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) (volume.restrict (uIoc x a)) := by
    have h1 : ContinuousOn (fun s : ℝ => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1)) (Ioo x a) := fun s hs =>
      ((by fun_prop : ContinuousAt (fun t : ℝ => a ^ 2 - t ^ 2) s).rpow_const
        (Or.inl (by nlinarith only [hs.1, hs.2, hlo]))).continuousWithinAt
    rw [uIoc_of_le hhi.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (h1.mul (hF.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
  refine hdom.mono_fun' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [uIoc_of_le hhi.le] at hs
  rcases eq_or_lt_of_le hs.2 with hseq | hlt
  · rw [hseq, Real.norm_eq_abs, show a ^ 2 - a ^ 2 = 0 by ring, show a - a = 0 by ring]
    rcases eq_or_ne (lam / 2 - 1) 0 with h0 | hne
    · rw [h0]; simp only [Real.rpow_zero, one_mul, mul_one]
      have hFa : |F a| ≤ MF := by simpa [Real.norm_eq_abs] using hMF a ⟨hhi.le, le_rfl⟩
      have hFbd : |F a| ≤ max MF 0 := hFa.trans (le_max_left _ _)
      simpa [C0, h0] using hFbd
    · rw [Real.zero_rpow hne]; simp
  · have has : 0 < a - s := by linarith
    have hspa : 0 < s + a := by linarith [hs.1, hlo]
    rw [Real.norm_eq_abs, show a ^ 2 - s ^ 2 = (a - s) * (s + a) by ring, Real.mul_rpow has.le hspa.le,
      abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg has.le _), abs_of_nonneg (Real.rpow_nonneg hspa.le _)]
    have hF1 : |F s| ≤ MF := by simpa [Real.norm_eq_abs] using hMF s ⟨hs.1.le, hs.2⟩
    have hFbd : |F s| ≤ max MF 0 := hF1.trans (le_max_left _ _)
    have hspa_bd : (s + a) ^ (lam / 2 - 1) ≤ max ((x + a) ^ (lam / 2 - 1)) ((2 * a) ^ (lam / 2 - 1)) := by
      rcases le_total (lam / 2 - 1) 0 with hexp | hexp
      · exact (Real.rpow_le_rpow_of_nonpos hxpa (by linarith [hs.1]) hexp).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow hspa.le (by linarith [hs.2]) hexp).trans (le_max_right _ _)
    have h1 : (s + a) ^ (lam / 2 - 1) * |F s| ≤ C0 :=
      mul_le_mul hspa_bd hFbd (abs_nonneg _) (le_trans (Real.rpow_nonneg hxpa.le _) (le_max_left _ _))
    calc (a - s) ^ (lam / 2 - 1) * (s + a) ^ (lam / 2 - 1) * |F s|
        = ((s + a) ^ (lam / 2 - 1) * |F s|) * (a - s) ^ (lam / 2 - 1) := by ring
      _ ≤ C0 * (a - s) ^ (lam / 2 - 1) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg has.le _)

/-! ### 4. Integral identities for `wtGreenR` and overlap agreement `wtGreenR = wtGreenL` -/

/-- For `x > a > 0`, `(x^2 - a^2)^{λ/2} wtGreenR lam a F x = ∫_a^x (s^2 - a^2)^{λ/2 - 1} F(s) ds`. -/
lemma wtGreenR_mul_rpow_of_gt {lam a x : ℝ} (hlam : 1 ≤ lam) (ha : 0 < a) (hx : a < x)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a x)) :
    (x ^ 2 - a ^ 2) ^ (lam / 2) * wtGreenR lam a F x =
      ∫ s in a..x, (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s := by
  have hxa : 0 < x - a := by linarith
  have hxpa : 0 < x + a := by linarith
  unfold wtGreenR
  have hsub_eps : ∀ ε ∈ Ioo (0 : ℝ) 1,
      2 * (x - a) ^ (lam / 2) *
        ∫ u in ε..1, u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a)) =
      ∫ s in (a + ε ^ 2 * (x - a))..x, (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s := by
    intro ε hε
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε.1
    have hφ_sub : ∀ u ∈ uIcc ε 1, a + ε ^ 2 * (x - a) ≤ a + u ^ 2 * (x - a) ∧ a + u ^ 2 * (x - a) ≤ x := by
      intro u hu
      rw [uIcc_of_le hε.2.le] at hu
      have hu2_lo : ε ^ 2 ≤ u ^ 2 := by nlinarith only [hu.1, hε.1]
      have hu2_hi : u ^ 2 ≤ 1 := by nlinarith only [hu.1, hu.2, hε.1]
      exact ⟨by nlinarith only [hu2_lo, hxa], by nlinarith only [hu2_hi, hxa]⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv''
      (f := fun u => a + u ^ 2 * (x - a))
      (f' := fun u => 2 * u * (x - a))
      (g := fun s => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s)
      (a := ε) (b := 1)
      (by fun_prop)
      (fun u _ => by
        have h1 : HasDerivAt (fun v : ℝ => a + v ^ 2 * (x - a)) (2 * u * (x - a)) u := by
          have := ((hasDerivAt_pow 2 u).mul_const (x - a)).const_add a
          refine this.congr_deriv ?_; ring
        exact h1.hasDerivWithinAt)
      (by fun_prop)
      (by
        have himg : (fun u => a + u ^ 2 * (x - a)) '' uIcc ε 1 ⊆ Icc (a + ε ^ 2 * (x - a)) x := by
          rintro _ ⟨u, hu, rfl⟩; exact hφ_sub u hu
        refine ContinuousOn.mono ?_ himg
        have h1 : ContinuousOn (fun s : ℝ => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1)) (Icc (a + ε ^ 2 * (x - a)) x) := by
          intro s hs
          have hlt : a < s := by nlinarith only [hs.1, hε2, hxa]
          exact ((by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2 - a ^ 2) s).rpow_const
            (Or.inl (ne_of_gt (by nlinarith only [hlt, ha])))).continuousWithinAt
        exact h1.mul (hF.mono (Icc_subset_Icc (by nlinarith only [hε2, hxa]) le_rfl)))
    simp only [one_pow, one_mul, add_sub_cancel] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hε.2.le] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hε.1 hu.1
    have h2a_pos : 0 < 2 * a + u ^ 2 * (x - a) := by positivity
    have hfactor : (a + u ^ 2 * (x - a)) ^ 2 - a ^ 2 = (u ^ 2 * (x - a)) * (2 * a + u ^ 2 * (x - a)) := by ring
    simp only [Function.comp]
    rw [hfactor, Real.mul_rpow (by positivity) h2a_pos.le, Real.mul_rpow (by positivity) hxa.le,
      show (u ^ 2) ^ (lam / 2 - 1) = u ^ (lam - 2) by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; congr 1; norm_num; ring]
    have hmul_u : u ^ (lam - 2) * u = u ^ (lam - 1) := by
      rw [← Real.rpow_add_one hu_pos.ne']; congr 1; ring
    have hmul_xa : (x - a) ^ (lam / 2 - 1) * (x - a) = (x - a) ^ (lam / 2) := by
      rw [← Real.rpow_add_one hxa.ne']; congr 1; ring
    calc 2 * (x - a) ^ (lam / 2) * (u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a)))
        = (u ^ (lam - 2) * u) * ((x - a) ^ (lam / 2 - 1) * (x - a)) *
          (2 * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a))) := by
          rw [hmul_u, hmul_xa]; ring
      _ = u ^ (lam - 2) * (x - a) ^ (lam / 2 - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) *
          F (a + u ^ 2 * (x - a)) * (2 * u * (x - a)) := by ring
  have hpre : (x ^ 2 - a ^ 2) ^ (lam / 2) * (2 * (x + a) ^ (-lam / 2)) = 2 * (x - a) ^ (lam / 2) := by
    rw [show x ^ 2 - a ^ 2 = (x - a) * (x + a) by ring, Real.mul_rpow hxa.le hxpa.le]
    have hinv : (x + a) ^ (lam / 2) * (x + a) ^ (-lam / 2) = 1 := by
      rw [← Real.rpow_add hxpa, show lam / 2 + -lam / 2 = 0 by ring, Real.rpow_zero]
    calc (x - a) ^ (lam / 2) * (x + a) ^ (lam / 2) * (2 * (x + a) ^ (-lam / 2))
        = 2 * (x - a) ^ (lam / 2) * ((x + a) ^ (lam / 2) * (x + a) ^ (-lam / 2)) := by ring
      _ = 2 * (x - a) ^ (lam / 2) := by rw [hinv, mul_one]
  rw [← mul_assoc, hpre]
  set gL : ℝ → ℝ := fun u => u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a))
  have hgL_cont : ContinuousOn gL (Icc 0 1) := by
    have h1 : ContinuousOn (fun u : ℝ => u ^ (lam - 1)) (Icc 0 1) :=
      fun u _ => continuousAt_id.rpow_const (Or.inr (by linarith)) |>.continuousWithinAt
    have h2 : ContinuousOn (fun u : ℝ => (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1)) (Icc 0 1) :=
      fun u _ => (by fun_prop : ContinuousAt (fun v : ℝ => 2 * a + v ^ 2 * (x - a)) u).rpow_const
        (Or.inl (by positivity)) |>.continuousWithinAt
    have h3 : ContinuousOn (fun u : ℝ => F (a + u ^ 2 * (x - a))) (Icc 0 1) :=
      hF.comp (by fun_prop) (fun u hu => by
        have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith only [hu.1, hu.2]⟩
        exact ⟨by nlinarith only [hu2.1, hxa], by nlinarith only [hu2.2, hxa]⟩)
    exact (h1.mul h2).mul h3
  have hLHS_tend : Tendsto (fun ε => 2 * (x - a) ^ (lam / 2) * ∫ u in ε..1, gL u) (𝓝[>] 0)
      (𝓝 (2 * (x - a) ^ (lam / 2) * ∫ u in (0 : ℝ)..1, gL u)) := by
    have hint : IntervalIntegrable gL volume 0 1 := hgL_cont.intervalIntegrable_of_Icc zero_le_one
    have hcont : ContinuousOn (fun ε => ∫ u in ε..1, gL u) (Icc 0 1) := by
      have h1 : ContinuousOn (fun ε => ∫ u in (1 : ℝ)..ε, gL u) (Icc 0 1) := by
        rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        exact intervalIntegral.continuousOn_primitive_interval' hint right_mem_uIcc
      exact h1.neg.congr fun ε _ => intervalIntegral.integral_symm 1 ε
    have hlim : Tendsto (fun ε => ∫ u in ε..1, gL u) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, gL u)) :=
      (hcont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).mono_left
        (nhdsWithin_le_iff.mpr (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using ⟨ht.1.le, ht.2.le⟩))
    exact hlim.const_mul _
  set gR : ℝ → ℝ := fun s => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s
  have hgR_int : IntervalIntegrable gR volume a x := intervalIntegrable_sub_sq_mul hlam ha hx hF
  have hRHS_tend : Tendsto (fun ε => ∫ s in (a + ε ^ 2 * (x - a))..x, gR s) (𝓝[>] 0)
      (𝓝 (∫ s in a..x, gR s)) := by
    have hcont : ContinuousOn (fun t => ∫ s in t..x, gR s) (Icc a x) := by
      have h1 : ContinuousOn (fun t => ∫ s in x..t, gR s) (Icc a x) := by
        rw [← uIcc_of_le hx.le]
        exact intervalIntegral.continuousOn_primitive_interval' hgR_int right_mem_uIcc
      exact h1.neg.congr fun t _ => intervalIntegral.integral_symm x t
    have hmap : Tendsto (fun ε : ℝ => a + ε ^ 2 * (x - a)) (𝓝[>] 0) (𝓝[Icc a x] a) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : ContinuousAt (fun ε : ℝ => a + ε ^ 2 * (x - a)) 0 := by fun_prop
        simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        have hε2 : 0 ≤ ε ^ 2 ∧ ε ^ 2 ≤ 1 := ⟨sq_nonneg ε, by nlinarith only [hε.1, hε.2]⟩
        exact ⟨by nlinarith only [hε2.1, hxa], by nlinarith only [hε2.2, hxa]⟩
    exact (hcont.continuousWithinAt ⟨le_rfl, hx.le⟩).tendsto.comp hmap
  have heq_ev : (fun ε => 2 * (x - a) ^ (lam / 2) * ∫ u in ε..1, gL u) =ᶠ[𝓝[>] 0]
      fun ε => ∫ s in (a + ε ^ 2 * (x - a))..x, gR s := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε using hsub_eps ε hε
  exact tendsto_nhds_unique (hLHS_tend.congr' heq_ev) hRHS_tend

/-- For `-a < x < a` (`a > 0`), `(a^2 - x^2)^{λ/2} wtGreenR lam a F x = ∫_x^a (a^2 - s^2)^{λ/2 - 1} F(s) ds`. -/
lemma wtGreenR_mul_rpow_of_lt {lam a x : ℝ} (hlam : 1 ≤ lam) (hlo : -a < x) (hhi : x < a)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc x a)) :
    (a ^ 2 - x ^ 2) ^ (lam / 2) * wtGreenR lam a F x =
      ∫ s in x..a, (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s := by
  have hax : 0 < a - x := by linarith
  have hxpa : 0 < x + a := by linarith
  unfold wtGreenR
  have hsub_eps : ∀ ε ∈ Ioo (0 : ℝ) 1,
      2 * (a - x) ^ (lam / 2) *
        ∫ u in ε..1, u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a)) =
      ∫ s in x..(a - ε ^ 2 * (a - x)), (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s := by
    intro ε hε
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε.1
    have hφ_sub : ∀ u ∈ uIcc ε 1, x ≤ a + u ^ 2 * (x - a) ∧ a + u ^ 2 * (x - a) ≤ a - ε ^ 2 * (a - x) := by
      intro u hu
      rw [uIcc_of_le hε.2.le] at hu
      have hu2_lo : ε ^ 2 ≤ u ^ 2 := by nlinarith only [hu.1, hε.1]
      have hu2_hi : u ^ 2 ≤ 1 := by nlinarith only [hu.1, hu.2, hε.1]
      exact ⟨by nlinarith only [hu2_hi, hax], by nlinarith only [hu2_lo, hax]⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv''
      (f := fun u => a + u ^ 2 * (x - a))
      (f' := fun u => -2 * u * (a - x))
      (g := fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s)
      (a := ε) (b := 1)
      (by fun_prop)
      (fun u _ => by
        have h1 : HasDerivAt (fun v : ℝ => a + v ^ 2 * (x - a)) (-2 * u * (a - x)) u := by
          have := ((hasDerivAt_pow 2 u).mul_const (x - a)).const_add a
          refine this.congr_deriv ?_; ring
        exact h1.hasDerivWithinAt)
      (by fun_prop)
      (by
        have himg : (fun u => a + u ^ 2 * (x - a)) '' uIcc ε 1 ⊆ Icc x (a - ε ^ 2 * (a - x)) := by
          rintro _ ⟨u, hu, rfl⟩; exact hφ_sub u hu
        refine ContinuousOn.mono ?_ himg
        have h1 : ContinuousOn (fun s : ℝ => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1)) (Icc x (a - ε ^ 2 * (a - x))) :=
          fun s hs => ((by fun_prop : ContinuousAt (fun t : ℝ => a ^ 2 - t ^ 2) s).rpow_const
            (Or.inl (by
              have h1 : -a < s := lt_of_lt_of_le hlo hs.1
              have h2 : s < a := by nlinarith only [hs.2, hε2, hax]
              nlinarith only [h1, h2]))).continuousWithinAt
        exact h1.mul (hF.mono (Icc_subset_Icc le_rfl (by nlinarith only [hε2, hax]))))
    have htop : a + (1 : ℝ) ^ 2 * (x - a) = x := by ring
    have hbot : a + ε ^ 2 * (x - a) = a - ε ^ 2 * (a - x) := by ring
    rw [htop, hbot, intervalIntegral.integral_symm x (a - ε ^ 2 * (a - x))] at hcomp
    have hneg : ∫ u in ε..1, ((fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) ∘ fun u => a + u ^ 2 * (x - a)) u *
          (-2 * u * (a - x)) =
        -(2 * (a - x) ^ (lam / 2) *
          ∫ u in ε..1, u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hε.2.le] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hε.1 hu.1
      have h2a_pos : 0 < 2 * a + u ^ 2 * (x - a) := by
        have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu.1, hu.2, hε.1]
        nlinarith only [hu2, hax, hxpa]
      have hfactor : a ^ 2 - (a + u ^ 2 * (x - a)) ^ 2 = (u ^ 2 * (a - x)) * (2 * a + u ^ 2 * (x - a)) := by ring
      simp only [Function.comp]
      rw [hfactor, Real.mul_rpow (by positivity) h2a_pos.le, Real.mul_rpow (by positivity) hax.le,
        show (u ^ 2) ^ (lam / 2 - 1) = u ^ (lam - 2) by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; congr 1; norm_num; ring]
      have hmul_u : u ^ (lam - 2) * u = u ^ (lam - 1) := by
        rw [← Real.rpow_add_one hu_pos.ne']; congr 1; ring
      have hmul_ax : (a - x) ^ (lam / 2 - 1) * (a - x) = (a - x) ^ (lam / 2) := by
        rw [← Real.rpow_add_one hax.ne']; congr 1; ring
      calc u ^ (lam - 2) * (a - x) ^ (lam / 2 - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) *
            F (a + u ^ 2 * (x - a)) * (-2 * u * (a - x))
          = -((u ^ (lam - 2) * u) * ((a - x) ^ (lam / 2 - 1) * (a - x)) *
            (2 * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a)))) := by ring
        _ = -(2 * (a - x) ^ (lam / 2) *
            (u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a)))) := by
          rw [hmul_u, hmul_ax]; ring
    linarith only [hcomp, hneg]
  have hpre : (a ^ 2 - x ^ 2) ^ (lam / 2) * (2 * (x + a) ^ (-lam / 2)) = 2 * (a - x) ^ (lam / 2) := by
    rw [show a ^ 2 - x ^ 2 = (a - x) * (x + a) by ring, Real.mul_rpow hax.le hxpa.le]
    have hinv : (x + a) ^ (lam / 2) * (x + a) ^ (-lam / 2) = 1 := by
      rw [← Real.rpow_add hxpa, show lam / 2 + -lam / 2 = 0 by ring, Real.rpow_zero]
    calc (a - x) ^ (lam / 2) * (x + a) ^ (lam / 2) * (2 * (x + a) ^ (-lam / 2))
        = 2 * (a - x) ^ (lam / 2) * ((x + a) ^ (lam / 2) * (x + a) ^ (-lam / 2)) := by ring
      _ = 2 * (a - x) ^ (lam / 2) := by rw [hinv, mul_one]
  rw [← mul_assoc, hpre]
  set gL : ℝ → ℝ := fun u => u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a))
  have hgL_cont : ContinuousOn gL (Icc 0 1) := by
    have h1 : ContinuousOn (fun u : ℝ => u ^ (lam - 1)) (Icc 0 1) :=
      fun u _ => continuousAt_id.rpow_const (Or.inr (by linarith)) |>.continuousWithinAt
    have h2 : ContinuousOn (fun u : ℝ => (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1)) (Icc 0 1) := by
      intro u hu
      have hpos : 0 < 2 * a + u ^ 2 * (x - a) := by
        have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu.1, hu.2]
        nlinarith only [hu2, hax, hxpa]
      exact ((by fun_prop : ContinuousAt (fun v : ℝ => 2 * a + v ^ 2 * (x - a)) u).rpow_const
        (Or.inl hpos.ne')).continuousWithinAt
    have h3 : ContinuousOn (fun u : ℝ => F (a + u ^ 2 * (x - a))) (Icc 0 1) :=
      hF.comp (by fun_prop) (fun u hu => by
        have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu.1, hu.2]
        exact ⟨by nlinarith only [hu2, hax], by nlinarith only [hu.1, hax]⟩)
    exact (h1.mul h2).mul h3
  have hLHS_tend : Tendsto (fun ε => 2 * (a - x) ^ (lam / 2) * ∫ u in ε..1, gL u) (𝓝[>] 0)
      (𝓝 (2 * (a - x) ^ (lam / 2) * ∫ u in (0 : ℝ)..1, gL u)) := by
    have hint : IntervalIntegrable gL volume 0 1 := hgL_cont.intervalIntegrable_of_Icc zero_le_one
    have hcont : ContinuousOn (fun ε => ∫ u in ε..1, gL u) (Icc 0 1) := by
      have h1 : ContinuousOn (fun ε => ∫ u in (1 : ℝ)..ε, gL u) (Icc 0 1) := by
        rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        exact intervalIntegral.continuousOn_primitive_interval' hint right_mem_uIcc
      exact h1.neg.congr fun ε _ => intervalIntegral.integral_symm 1 ε
    have hlim : Tendsto (fun ε => ∫ u in ε..1, gL u) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, gL u)) :=
      (hcont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).mono_left
        (nhdsWithin_le_iff.mpr (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using ⟨ht.1.le, ht.2.le⟩))
    exact hlim.const_mul _
  set gR : ℝ → ℝ := fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s
  have hgR_int : IntervalIntegrable gR volume x a := intervalIntegrable_sq_sub_mul hlam hlo hhi hF
  have hRHS_tend : Tendsto (fun ε => ∫ s in x..(a - ε ^ 2 * (a - x)), gR s) (𝓝[>] 0)
      (𝓝 (∫ s in x..a, gR s)) := by
    have hcont : ContinuousOn (fun t => ∫ s in x..t, gR s) (Icc x a) := by
      rw [← uIcc_of_le hhi.le]
      exact intervalIntegral.continuousOn_primitive_interval' hgR_int left_mem_uIcc
    have hmap : Tendsto (fun ε : ℝ => a - ε ^ 2 * (a - x)) (𝓝[>] 0) (𝓝[Icc x a] a) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : ContinuousAt (fun ε : ℝ => a - ε ^ 2 * (a - x)) 0 := by fun_prop
        simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        have hε2 : 0 ≤ ε ^ 2 ∧ ε ^ 2 ≤ 1 := ⟨sq_nonneg ε, by nlinarith only [hε.1, hε.2]⟩
        exact ⟨by nlinarith only [hε2.2, hax], by nlinarith only [hε2.1, hax]⟩
    exact (hcont.continuousWithinAt ⟨hhi.le, le_rfl⟩).tendsto.comp hmap
  have heq_ev : (fun ε => 2 * (a - x) ^ (lam / 2) * ∫ u in ε..1, gL u) =ᶠ[𝓝[>] 0]
      fun ε => ∫ s in x..(a - ε ^ 2 * (a - x)), gR s := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε using hsub_eps ε hε
  exact tendsto_nhds_unique (hLHS_tend.congr' heq_ev) hRHS_tend

/-- Well integral `∫_{-a}^a (a^2 - s^2)^{λ/2 - 1} F(s) ds = a^{λ - 1} wtNorm lam * wtMean lam F (a^2)`. -/
lemma integral_well_eq_wtMean {lam a : ℝ} (hlam : 1 ≤ lam) (ha : 0 < a)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-a) a)) :
    (∫ s in (-a)..a, (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) =
      a ^ (lam - 1) * wtNorm lam * wtMean lam F (a ^ 2) := by
  unfold wtMean
  have hnorm_pos := wtNorm_pos hlam
  rw [show a ^ (lam - 1) * wtNorm lam * ((wtNorm lam)⁻¹ *
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (lam - 1) * F (Real.sqrt (a ^ 2) * Real.cos θ)) =
      a ^ (lam - 1) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (lam - 1) * F (a * Real.cos θ) by
        rw [Real.sqrt_sq ha.le, mul_assoc, ← mul_assoc (wtNorm lam), mul_inv_cancel₀ hnorm_pos.ne', one_mul]]
  have hsub_eps : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 2),
      a ^ (lam - 1) * ∫ θ in ε..(Real.pi - ε), Real.sin θ ^ (lam - 1) * F (a * Real.cos θ) =
      ∫ s in (a * Real.cos (Real.pi - ε))..(a * Real.cos ε), (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s := by
    intro ε hε
    have hle : ε ≤ Real.pi - ε := by linarith [hε.2]
    have hcos_hi : a * Real.cos ε < a := by
      have h1 : Real.cos ε < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩ hε.1
      rw [Real.cos_zero] at h1
      nlinarith only [h1, ha]
    have hcos_lo : -a < a * Real.cos (Real.pi - ε) := by
      rw [Real.cos_pi_sub]; linarith only [hcos_hi]
    have hcomp := intervalIntegral.integral_comp_mul_deriv''
      (f := fun θ => a * Real.cos θ)
      (f' := fun θ => -(a * Real.sin θ))
      (g := fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s)
      (a := ε) (b := Real.pi - ε)
      (by fun_prop)
      (fun θ _ => by
        have := (Real.hasDerivAt_cos θ).const_mul a
        exact (this.congr_deriv (by ring)).hasDerivWithinAt)
      (by fun_prop)
      (by
        have himg : (fun θ => a * Real.cos θ) '' uIcc ε (Real.pi - ε) ⊆ Icc (a * Real.cos (Real.pi - ε)) (a * Real.cos ε) := by
          rintro _ ⟨θ, hθ, rfl⟩
          rw [uIcc_of_le hle] at hθ
          have h1 : Real.cos (Real.pi - ε) ≤ Real.cos θ :=
            Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hε.1, hθ.1], by linarith [hε.1, hθ.2]⟩
              ⟨by linarith [hε.1, hε.2], by linarith [hε.1]⟩ hθ.2
          have h2 : Real.cos θ ≤ Real.cos ε :=
            Real.strictAntiOn_cos.antitoneOn ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩
              ⟨by linarith [hε.1, hθ.1], by linarith [hε.1, hθ.2]⟩ hθ.1
          exact ⟨by nlinarith only [h1, ha], by nlinarith only [h2, ha]⟩
        refine ContinuousOn.mono ?_ himg
        have h1 : ContinuousOn (fun s : ℝ => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1)) (Icc (a * Real.cos (Real.pi - ε)) (a * Real.cos ε)) :=
          fun s hs => ((by fun_prop : ContinuousAt (fun t : ℝ => a ^ 2 - t ^ 2) s).rpow_const
            (Or.inl (by nlinarith only [hs.1, hs.2, hcos_lo, hcos_hi]))).continuousWithinAt
        exact h1.mul (hF.mono (Icc_subset_Icc hcos_lo.le hcos_hi.le)))
    rw [intervalIntegral.integral_symm (a * Real.cos (Real.pi - ε)) (a * Real.cos ε)] at hcomp
    have hneg : ∫ θ in ε..(Real.pi - ε),
          ((fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) ∘ fun θ => a * Real.cos θ) θ * -(a * Real.sin θ) =
        -(a ^ (lam - 1) * ∫ θ in ε..(Real.pi - ε), Real.sin θ ^ (lam - 1) * F (a * Real.cos θ)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le hle] at hθ
      have hsp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1, hθ.1]) (by linarith [hε.1, hθ.2])
      have hfact : a ^ 2 - (a * Real.cos θ) ^ 2 = (a * Real.sin θ) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      simp only [Function.comp]
      rw [hfact, show ((a * Real.sin θ) ^ 2) ^ (lam / 2 - 1) = (a * Real.sin θ) ^ (lam - 2) by
        rw [← Real.rpow_natCast (a * Real.sin θ) 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num; ring,
        Real.mul_rpow ha.le hsp.le]
      have hma : a ^ (lam - 2) * a = a ^ (lam - 1) := by
        rw [← Real.rpow_add_one ha.ne']; congr 1; ring
      have hms : Real.sin θ ^ (lam - 2) * Real.sin θ = Real.sin θ ^ (lam - 1) := by
        rw [← Real.rpow_add_one hsp.ne']; congr 1; ring
      calc a ^ (lam - 2) * Real.sin θ ^ (lam - 2) * F (a * Real.cos θ) * -(a * Real.sin θ)
          = -((a ^ (lam - 2) * a) * ((Real.sin θ ^ (lam - 2) * Real.sin θ) * F (a * Real.cos θ))) := by ring
        _ = -(a ^ (lam - 1) * (Real.sin θ ^ (lam - 1) * F (a * Real.cos θ))) := by rw [hma, hms]
    linarith only [hcomp, hneg]
  set gR : ℝ → ℝ := fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s
  have hgR_pos : IntervalIntegrable gR volume 0 a :=
    intervalIntegrable_sq_sub_mul hlam (by linarith) ha (hF.mono (Icc_subset_Icc (by linarith) le_rfl))
  have hgR_neg : IntervalIntegrable gR volume (-a) 0 := by
    have hF' : ContinuousOn (fun s => F (-s)) (Icc 0 a) :=
      hF.comp continuous_neg.continuousOn (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have h1 := (intervalIntegrable_sq_sub_mul hlam (by linarith : -a < 0) ha hF').comp_sub_left 0
    simp only [zero_sub, neg_zero, neg_sq, neg_neg] at h1
    exact h1.symm
  have hgR_int : IntervalIntegrable gR volume (-a) a := hgR_neg.trans hgR_pos
  have hRHS_tend : Tendsto (fun ε => ∫ s in (a * Real.cos (Real.pi - ε))..(a * Real.cos ε), gR s) (𝓝[>] 0)
      (𝓝 (∫ s in (-a)..a, gR s)) := by
    have hP : ContinuousOn (fun t => ∫ s in (-a)..t, gR s) (Icc (-a) a) := by
      rw [← uIcc_of_le (by linarith : -a ≤ a)]
      exact intervalIntegral.continuousOn_primitive_interval' hgR_int left_mem_uIcc
    have hsplit : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 2),
        (∫ s in (a * Real.cos (Real.pi - ε))..(a * Real.cos ε), gR s) =
          (∫ s in (-a)..(a * Real.cos ε), gR s) - (∫ s in (-a)..(a * Real.cos (Real.pi - ε)), gR s) := by
      intro ε _
      have h1 : a * Real.cos (Real.pi - ε) ∈ Icc (-a) a :=
        ⟨by nlinarith [Real.neg_one_le_cos (Real.pi - ε), ha], by nlinarith [Real.cos_le_one (Real.pi - ε), ha]⟩
      have h2 : a * Real.cos ε ∈ Icc (-a) a :=
        ⟨by nlinarith [Real.neg_one_le_cos ε, ha], by nlinarith [Real.cos_le_one ε, ha]⟩
      have ha1 : IntervalIntegrable gR volume (-a) (a * Real.cos (Real.pi - ε)) :=
        hgR_int.mono_set (by rw [uIcc_of_le (by linarith : -a ≤ a)]; exact uIcc_subset_Icc ⟨le_rfl, by linarith⟩ h1)
      have ha2 : IntervalIntegrable gR volume (a * Real.cos (Real.pi - ε)) (a * Real.cos ε) :=
        hgR_int.mono_set (by rw [uIcc_of_le (by linarith : -a ≤ a)]; exact uIcc_subset_Icc h1 h2)
      linarith [intervalIntegral.integral_add_adjacent_intervals ha1 ha2]
    have hlim1 : Tendsto (fun ε => ∫ s in (-a)..(a * Real.cos ε), gR s) (𝓝[>] 0) (𝓝 (∫ s in (-a)..a, gR s)) := by
      have hm : Tendsto (fun ε : ℝ => a * Real.cos ε) (𝓝[>] 0) (𝓝[Icc (-a) a] a) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun ε =>
          ⟨by nlinarith [Real.neg_one_le_cos ε, ha], by nlinarith [Real.cos_le_one ε, ha]⟩⟩
        have h0 : ContinuousAt (fun ε : ℝ => a * Real.cos ε) 0 := by fun_prop
        simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
      exact (hP.continuousWithinAt ⟨by linarith, le_rfl⟩).tendsto.comp hm
    have hlim2 : Tendsto (fun ε => ∫ s in (-a)..(a * Real.cos (Real.pi - ε)), gR s) (𝓝[>] 0) (𝓝 0) := by
      have hm : Tendsto (fun ε : ℝ => a * Real.cos (Real.pi - ε)) (𝓝[>] 0) (𝓝[Icc (-a) a] (-a)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun ε =>
          ⟨by nlinarith [Real.neg_one_le_cos (Real.pi - ε), ha], by nlinarith [Real.cos_le_one (Real.pi - ε), ha]⟩⟩
        have h0 : ContinuousAt (fun ε : ℝ => a * Real.cos (Real.pi - ε)) 0 := by fun_prop
        simpa [Real.cos_pi] using h0.tendsto.mono_left nhdsWithin_le_nhds
      have hcomp := (hP.continuousWithinAt ⟨le_rfl, by linarith⟩).tendsto.comp hm
      simpa only [Function.comp_def, intervalIntegral.integral_same] using hcomp
    refine ((hlim1.sub hlim2).congr' ?_).trans (by simp)
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε using (hsplit ε hε).symm
  have hLHS_tend : Tendsto (fun ε => a ^ (lam - 1) * ∫ θ in ε..(Real.pi - ε), Real.sin θ ^ (lam - 1) * F (a * Real.cos θ))
      (𝓝[>] 0) (𝓝 (a ^ (lam - 1) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (lam - 1) * F (a * Real.cos θ))) := by
    set gT : ℝ → ℝ := fun θ => Real.sin θ ^ (lam - 1) * F (a * Real.cos θ)
    have hsin_c : ContinuousOn (fun θ : ℝ => Real.sin θ ^ (lam - 1)) (Icc 0 Real.pi) :=
      fun θ _ => (Real.continuous_sin.continuousAt.rpow_const (Or.inr (by linarith))).continuousWithinAt
    have hgT_cont : ContinuousOn gT (Icc 0 Real.pi) :=
      hsin_c.mul (hF.comp (by fun_prop) (fun θ _ =>
        ⟨by nlinarith [Real.neg_one_le_cos θ, ha], by nlinarith [Real.cos_le_one θ, ha]⟩))
    have hgT_int : IntervalIntegrable gT volume 0 Real.pi := hgT_cont.intervalIntegrable_of_Icc Real.pi_pos.le
    have hP : ContinuousOn (fun t => ∫ θ in (0 : ℝ)..t, gT θ) (Icc 0 Real.pi) := by
      rw [← uIcc_of_le Real.pi_pos.le]
      exact intervalIntegral.continuousOn_primitive_interval' hgT_int left_mem_uIcc
    have hsplit : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 2),
        (∫ θ in ε..(Real.pi - ε), gT θ) = (∫ θ in (0 : ℝ)..(Real.pi - ε), gT θ) - (∫ θ in (0 : ℝ)..ε, gT θ) := by
      intro ε hε
      have ha1 : IntervalIntegrable gT volume 0 ε :=
        hgT_int.mono_set (by rw [uIcc_of_le Real.pi_pos.le]; exact uIcc_subset_Icc ⟨le_rfl, Real.pi_pos.le⟩ ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩)
      have ha2 : IntervalIntegrable gT volume ε (Real.pi - ε) :=
        hgT_int.mono_set (by rw [uIcc_of_le Real.pi_pos.le]; exact uIcc_subset_Icc ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩ ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩)
      linarith [intervalIntegral.integral_add_adjacent_intervals ha1 ha2]
    have hlim1 : Tendsto (fun ε => ∫ θ in (0 : ℝ)..(Real.pi - ε), gT θ) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..Real.pi, gT θ)) := by
      have hm : Tendsto (fun ε : ℝ => Real.pi - ε) (𝓝[>] 0) (𝓝[Icc 0 Real.pi] Real.pi) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h0 : ContinuousAt (fun ε : ℝ => Real.pi - ε) 0 := by fun_prop
          simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε using ⟨by linarith [hε.1, hε.2, Real.pi_pos], by linarith [hε.1]⟩
      exact (hP.continuousWithinAt ⟨Real.pi_pos.le, le_rfl⟩).tendsto.comp hm
    have hlim2 : Tendsto (fun ε => ∫ θ in (0 : ℝ)..ε, gT θ) (𝓝[>] 0) (𝓝 0) := by
      have hm : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝[Icc 0 Real.pi] 0) :=
        nhdsWithin_le_iff.mpr (by filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε using ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩)
      have hcomp := (hP.continuousWithinAt ⟨le_rfl, Real.pi_pos.le⟩).tendsto.comp hm
      simpa only [Function.comp_def, intervalIntegral.integral_same] using hcomp
    have hsub : Tendsto (fun ε => ∫ θ in ε..(Real.pi - ε), gT θ) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..Real.pi, gT θ)) := by
      refine ((hlim1.sub hlim2).congr' ?_).trans (by simp)
      filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε using (hsplit ε hε).symm
    exact hsub.const_mul _
  have heq_ev : (fun ε => a ^ (lam - 1) * ∫ θ in ε..(Real.pi - ε), Real.sin θ ^ (lam - 1) * F (a * Real.cos θ)) =ᶠ[𝓝[>] 0]
      fun ε => ∫ s in (a * Real.cos (Real.pi - ε))..(a * Real.cos ε), gR s := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε using hsub_eps ε hε
  exact tendsto_nhds_unique (hRHS_tend.congr' heq_ev.symm) hLHS_tend

/-- **Overlap agreement**: when `wtMean lam F (a^2) = 0`, `wtGreenR lam a F x = wtGreenL lam a F x`
for all `x ∈ (-a, a)`. -/
theorem wtGreenR_eq_wtGreenL {lam a x : ℝ} (hlam : 1 ≤ lam) (ha : 0 < a) (hlo : -a < x) (hhi : x < a)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-a) a)) (hmean : wtMean lam F (a ^ 2) = 0) :
    wtGreenR lam a F x = wtGreenL lam a F x := by
  have h1 := wtGreenR_mul_rpow_of_lt hlam hlo hhi (hF.mono (Icc_subset_Icc hlo.le le_rfl))
  have hFneg : ContinuousOn (fun s => F (-s)) (Icc (-x) a) :=
    hF.comp continuous_neg.continuousOn (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have h2 := wtGreenR_mul_rpow_of_lt hlam (x := -x) (by linarith) (by linarith) hFneg
  have h2' : (a ^ 2 - x ^ 2) ^ (lam / 2) * wtGreenL lam a F x =
      -(∫ s in (-a)..x, (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) := by
    unfold wtGreenL
    have hneg_int := intervalIntegral.integral_comp_neg (a := -x) (b := a)
      (fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s)
    simp only [neg_neg, neg_sq] at hneg_int h2
    linarith only [h2, hneg_int]
  have hwell := integral_well_eq_wtMean hlam ha hF
  rw [hmean, mul_zero] at hwell
  have hint_pos : IntervalIntegrable (fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) volume x a :=
    intervalIntegrable_sq_sub_mul hlam hlo hhi (hF.mono (Icc_subset_Icc hlo.le le_rfl))
  have hint_neg : IntervalIntegrable (fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * F s) volume (-a) x := by
    have h1' := (intervalIntegrable_sq_sub_mul hlam (by linarith : -a < -x) (by linarith : -x < a) hFneg).comp_sub_left 0
    simp only [zero_sub, neg_neg, neg_sq] at h1'
    exact h1'.symm
  have hsum := intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos
  have hpos_pow : 0 < (a ^ 2 - x ^ 2) ^ (lam / 2) := Real.rpow_pos_of_pos (by nlinarith only [hlo, hhi]) _
  exact mul_left_cancel₀ hpos_pow.ne' (by linarith only [h1, h2', hsum, hwell])

end FormalResearch.JacobiEigenvectors.Charts
