module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSoft
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkPhasesPC

/-!
# Paper J, Phase II (WP3b, part 1b): the scalar implicit equation at a signed turn

Split from `WeberCoordBulkLocal.lean`. Contains section 3: the scalar implicit equation
`eq:smo-SWC.15` (`Hfac`, `Lfun`, `Dfun`, `Rfun`, `etaStar`), its differentiability and the
Euler-operator identities used for `local_weber_coord_eq_action`, which stays in
`WeberCoordBulkLocal.lean`. Imported by `WeberCoordBulkLocal.lean`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting

/-! ### 3. The scalar implicit equation `eq:smo-SWC.15` at a signed turn -/

/-- The turning factor `H(x, ρ, y) = 4 - 4 ρ y - x y^2` (`eq:smo-SWC.7`). -/
def Hfac (x ρ y : ℝ) : ℝ := 4 - 4 * ρ * y - x * y ^ 2

/-- Algebraic factorisation `4 u - (2 ρ + x y)^2 = x * Hfac x ρ y` (`eq:smo-SWC.7`). -/
lemma turn_factor_eq (ρ x y : ℝ) :
    4 * (ρ ^ 2 + x) - (2 * ρ + x * y) ^ 2 = x * Hfac x ρ y := by
  unfold Hfac; ring

/-- Hadamard quotient `q_1(x) = ∫_0^1 q'(u_* + t x) dt` (`eq:smo-SWC.4`, `eq:smo-RS.6`). -/
def qHadamard (q : ℝ → ℝ) (ustar x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv q (ustar + t * x)

/-- Fundamental Hadamard identity: `q(u_* + x) = q(u_*) + x * qHadamard q ustar x`. -/
lemma hadamard_eq {q : ℝ → ℝ} {ustar x : ℝ}
    (hq : ContDiffOn ℝ 1 q (uIcc ustar (ustar + x)))
    (hd : ∀ s ∈ uIcc ustar (ustar + x), HasDerivAt q (deriv q s) s) :
    q (ustar + x) = q ustar + x * qHadamard q ustar x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [qHadamard]
  · unfold qHadamard
    have hcont : ContinuousOn (fun t : ℝ => deriv q (ustar + t * x)) (Icc 0 1) := by
      -- `deriv q` is continuous on `uIcc ustar (ustar + x)`
      have hmaps : MapsTo (fun t : ℝ => ustar + t * x) (Icc 0 1) (uIcc ustar (ustar + x)) := by
        intro t ht
        rcases le_total 0 x with hx0 | hx0
        · rw [uIcc_of_le (by linarith)]; exact ⟨by nlinarith only [ht.1, hx0], by nlinarith only [ht.2, hx0]⟩
        · rw [uIcc_of_ge (by linarith)]; exact ⟨by nlinarith only [ht.2, hx0], by nlinarith only [ht.1, hx0]⟩
      have hud : UniqueDiffOn ℝ (uIcc ustar (ustar + x)) :=
        uniqueDiffOn_Icc (by
          rcases lt_or_gt_of_ne hx with h | h
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
          · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith)
      have hcd1 : ContDiffOn ℝ ((0 : ℕ∞) + 1) q (uIcc ustar (ustar + x)) := hq
      have hdw : ContinuousOn (derivWithin q (uIcc ustar (ustar + x))) (uIcc ustar (ustar + x)) :=
        ((contDiffOn_succ_iff_derivWithin hud).mp hcd1).2.2.continuousOn
      have hdeq : ContinuousOn (deriv q) (uIcc ustar (ustar + x)) :=
        hdw.congr fun s hs => ((hd s hs).hasDerivWithinAt.derivWithin (hud s hs)).symm
      exact hdeq.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) hmaps
    have h1 : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => q (ustar + s * x)) (x * deriv q (ustar + t * x)) t := by
      intro t ht
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      have hmem : ustar + t * x ∈ uIcc ustar (ustar + x) := by
        rcases le_total 0 x with hx0 | hx0
        · rw [uIcc_of_le (by linarith)]; exact ⟨by nlinarith only [ht.1, hx0], by nlinarith only [ht.2, hx0]⟩
        · rw [uIcc_of_ge (by linarith)]; exact ⟨by nlinarith only [ht.2, hx0], by nlinarith only [ht.1, hx0]⟩
      have hlin : HasDerivAt (fun s : ℝ => ustar + s * x) x t := by
        have h := (hasDerivAt_const t ustar).add ((hasDerivAt_id' t).mul_const x)
        refine h.congr_deriv ?_; ring
      have h := (hd (ustar + t * x) hmem).comp t hlin
      refine h.congr_deriv ?_; ring
    have hint : IntervalIntegrable (fun t : ℝ => x * deriv q (ustar + t * x)) volume 0 1 :=
      (continuousOn_const.mul hcont).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hint
    rw [intervalIntegral.integral_const_mul] at hftc
    simp only [one_mul, zero_mul, add_zero] at hftc
    linarith

/-- The LHS of `eq:smo-SWC.15`: `Lfun x ρ η = (1/2) ∫_0^η sqrt(H(x, ρ, y)) dy`. -/
def Lfun (x ρ η : ℝ) : ℝ :=
  (η / 2) * ∫ t in (0 : ℝ)..1, Real.sqrt (Hfac x ρ (t * η))

lemma Lfun_eq_integral (x ρ η : ℝ) :
    Lfun x ρ η = (1 / 2) * ∫ y in (0 : ℝ)..η, Real.sqrt (Hfac x ρ y) := by
  unfold Lfun
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  · have h := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
      (fun y => Real.sqrt (Hfac x ρ y)) hη
    simp only [zero_mul, one_mul, smul_eq_mul] at h
    rw [h]
    field_simp

/-- The integrand `D(x) = ∫_0^{q_1(x)} H(x, ρ, y)^{-1/2} dy` (`eq:smo-SWC.15`). -/
def Dfun (q : ℝ → ℝ) (ustar ρ x : ℝ) : ℝ :=
  qHadamard q ustar x * ∫ s in (0 : ℝ)..1, 1 / Real.sqrt (Hfac x ρ (s * qHadamard q ustar x))

lemma Dfun_eq_integral (q : ℝ → ℝ) (ustar ρ x : ℝ) :
    Dfun q ustar ρ x = ∫ y in (0 : ℝ)..(qHadamard q ustar x), 1 / Real.sqrt (Hfac x ρ y) := by
  unfold Dfun
  set q1 := qHadamard q ustar x
  rcases eq_or_ne q1 0 with hq1 | hq1
  · simp [hq1]
  · have h := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
      (fun y => 1 / Real.sqrt (Hfac x ρ y)) hq1
    simp only [zero_mul, one_mul, smul_eq_mul] at h
    rw [h]
    field_simp

/-- The RHS of `eq:smo-SWC.15`: `Rfun q ustar ρ x = 2 ∫_0^1 t^2 D(t^2 x) dt`
(obtained from `∫_0^1 v^{1/2} D(v x) dv` by `v = t^2`, removing the `v^{1/2}` singularity at `0`). -/
def Rfun (q : ℝ → ℝ) (ustar ρ x : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, t ^ 2 * Dfun q ustar ρ (t ^ 2 * x)

/-- Removable formula for the `x = 0` root `η_*` (`eq:smo-SWC.12`):
`etaStar ρ b = b * ∫_0^1 (1/3) (1 - t ρ b)^{-2/3} dt`, satisfying `1 - ρ η_* = (1 - ρ b)^{1/3}`. -/
def etaStar (ρ b : ℝ) : ℝ :=
  b * ∫ t in (0 : ℝ)..1, (1 / 3 : ℝ) * (1 - t * ρ * b) ^ (-(2 / 3 : ℝ))

private lemma convex_pos_of_pos {t a : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < a) :
    0 < (1 - t) + t * a := by
  rcases ht0.eq_or_lt with rfl | ht
  · linarith
  · nlinarith

lemma one_sub_mul_etaStar {ρ b : ℝ} (hpos : 0 < 1 - ρ * b) :
    1 - ρ * etaStar ρ b = (1 - ρ * b) ^ ((1 : ℝ) / 3) := by
  unfold etaStar
  rcases eq_or_ne (ρ * b) 0 with h0 | hne
  · have h1 : ρ * (b * ∫ t in (0 : ℝ)..1, (1 / 3 : ℝ) * (1 - t * ρ * b) ^ (-(2 / 3 : ℝ))) = 0 := by
      have : ρ * (b * ∫ t in (0 : ℝ)..1, (1 / 3 : ℝ) * (1 - t * ρ * b) ^ (-(2 / 3 : ℝ))) =
          (ρ * b) * ∫ t in (0 : ℝ)..1, (1 / 3 : ℝ) * (1 - t * ρ * b) ^ (-(2 / 3 : ℝ)) := by ring
      rw [this, h0, zero_mul]
    rw [h1, h0]; simp
  · have hpos_t : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * (ρ * b) := by
      intro t ht
      have hconv : 1 - t * (ρ * b) = (1 - t) + t * (1 - ρ * b) := by ring
      rw [hconv]; exact convex_pos_of_pos ht.1 ht.2 hpos
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => -((1 - s * (ρ * b)) ^ ((1 : ℝ) / 3)))
          ((1 / 3 : ℝ) * (ρ * b) * (1 - t * (ρ * b)) ^ (-(2 / 3 : ℝ))) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hlin : HasDerivAt (fun s : ℝ => 1 - s * (ρ * b)) (-(ρ * b)) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).mul_const (ρ * b))
        refine h.congr_deriv ?_; ring
      have hrp := (hlin.rpow_const (Or.inl (hpos_t t ht).ne') (p := (1 : ℝ) / 3)).neg
      refine hrp.congr_deriv ?_
      have hexp : (1 : ℝ) / 3 - 1 = -(2 / 3 : ℝ) := by norm_num
      rw [hexp]; ring
    have hcont : ContinuousOn (fun t : ℝ => (1 / 3 : ℝ) * (ρ * b) * (1 - t * (ρ * b)) ^ (-(2 / 3 : ℝ))) (Icc 0 1) := by
      refine continuousOn_const.mul ?_
      exact ContinuousOn.rpow_const (by fun_prop) (fun t ht => Or.inl (hpos_t t ht).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc zero_le_one)
    simp only [one_mul, zero_mul, sub_zero, Real.one_rpow] at hftc
    have hrew : (∫ t in (0 : ℝ)..1, (1 / 3 : ℝ) * (ρ * b) * (1 - t * (ρ * b)) ^ (-(2 / 3 : ℝ))) =
        ρ * (b * ∫ t in (0 : ℝ)..1, (1 / 3 : ℝ) * (1 - t * ρ * b) ^ (-(2 / 3 : ℝ))) := by
      have hmul : ∀ t : ℝ, (1 / 3 : ℝ) * (ρ * b) * (1 - t * (ρ * b)) ^ (-(2 / 3 : ℝ)) =
          (ρ * b) * ((1 / 3 : ℝ) * (1 - t * ρ * b) ^ (-(2 / 3 : ℝ))) := fun t => by ring
      simp_rw [hmul, intervalIntegral.integral_const_mul]
      ring
    linarith only [hftc, hrew]

lemma Hfac_zero_etaStar_pos {ρ b : ℝ} (hpos : 0 < 1 - ρ * b) (t : ℝ) (ht : t ∈ Icc 0 1) :
    0 < Hfac 0 ρ (t * etaStar ρ b) := by
  unfold Hfac
  have h1 := one_sub_mul_etaStar hpos
  have h2 : 0 < 1 - ρ * etaStar ρ b := by rw [h1]; exact Real.rpow_pos_of_pos hpos _
  have hlin : 0 < 1 - t * (ρ * etaStar ρ b) := by
    have hconv : 1 - t * (ρ * etaStar ρ b) = (1 - t) + t * (1 - ρ * etaStar ρ b) := by ring
    rw [hconv]; exact convex_pos_of_pos ht.1 ht.2 h2
  nlinarith only [hlin]

/-- Exact solution at `x = 0` (`eq:smo-SWC.12`): `Lfun 0 ρ (etaStar ρ b) = Rfun q ustar ρ 0`
when `b = deriv q ustar` and `1 - ρ b > 0`. -/
lemma Lfun_zero_etaStar_eq_Rfun_zero {q : ℝ → ℝ} {ustar ρ : ℝ}
    (hpos : 0 < 1 - ρ * deriv q ustar) :
    Lfun 0 ρ (etaStar ρ (deriv q ustar)) = Rfun q ustar ρ 0 := by
  set b := deriv q ustar
  have hq1_0 : qHadamard q ustar 0 = b := by
    unfold qHadamard; simp [b]
  -- Evaluate `Rfun q ustar ρ 0 = (2/3) Dfun q ustar ρ 0`
  have hR0 : Rfun q ustar ρ 0 = (2 / 3) * Dfun q ustar ρ 0 := by
    unfold Rfun
    simp only [mul_zero]
    rw [intervalIntegral.integral_mul_const]
    have hcube : ∫ t in (0 : ℝ)..1, (t : ℝ) ^ 2 = 1 / 3 := by
      rw [integral_pow]; norm_num
    rw [hcube]; ring
  -- Evaluate `Lfun 0 ρ η` and `Dfun q ustar ρ 0`
  rw [Lfun_eq_integral, hR0, Dfun_eq_integral, hq1_0]
  rcases eq_or_ne ρ 0 with rfl | hρ
  · -- Collision case `ρ = 0`: `etaStar 0 b = b / 3`, `Hfac 0 0 y = 4`
    have heta0 : etaStar 0 b = b / 3 := by
      unfold etaStar; simp; ring
    rw [heta0]
    simp only [Hfac, mul_zero, zero_mul, sub_zero, show Real.sqrt 4 = 2 by norm_num,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  · -- Non-collision case `ρ ≠ 0`: integrate `(4 - 4 ρ y)^{1/2}` and `(4 - 4 ρ y)^{-1/2}` by FTC
    set η := etaStar ρ b
    have hη_eq : 1 - ρ * η = (1 - ρ * b) ^ ((1 : ℝ) / 3) := one_sub_mul_etaStar hpos
    have hη_pos : 0 < 1 - ρ * η := by rw [hη_eq]; exact Real.rpow_pos_of_pos hpos _
    have hseg_η : ∀ y ∈ uIcc (0 : ℝ) η, 0 < 1 - ρ * y := by
      intro y hy
      rcases le_total 0 η with h | h
      · rw [uIcc_of_le h] at hy
        rcases h.eq_or_lt with h0 | hlt
        · have : y = 0 := by linarith [hy.1, hy.2, h0]
          simp [this]
        · have ht1 : 0 ≤ y / η := div_nonneg hy.1 hlt.le
          have ht2 : y / η ≤ 1 := (div_le_one hlt).mpr hy.2
          have hηne : η ≠ 0 := hlt.ne'
          have hconv : 1 - ρ * y = (1 - y / η) + (y / η) * (1 - ρ * η) := by field_simp; ring
          rw [hconv]; exact convex_pos_of_pos ht1 ht2 hη_pos
      · rw [uIcc_of_ge h] at hy
        rcases h.eq_or_lt with h0 | hlt
        · have : y = 0 := by linarith [hy.1, hy.2, h0]
          simp [this]
        · have ht1 : 0 ≤ y / η := div_nonneg_of_nonpos hy.2 hlt.le
          have ht2 : y / η ≤ 1 := (div_le_one_of_neg hlt).mpr hy.1
          have hηne : η ≠ 0 := hlt.ne
          have hconv : 1 - ρ * y = (1 - y / η) + (y / η) * (1 - ρ * η) := by field_simp; ring
          rw [hconv]; exact convex_pos_of_pos ht1 ht2 hη_pos
    have hseg_b : ∀ y ∈ uIcc (0 : ℝ) b, 0 < 1 - ρ * y := by
      intro y hy
      rcases le_total 0 b with h | h
      · rw [uIcc_of_le h] at hy
        rcases h.eq_or_lt with h0 | hlt
        · have : y = 0 := by linarith [hy.1, hy.2, h0]
          simp [this]
        · have ht1 : 0 ≤ y / b := div_nonneg hy.1 hlt.le
          have ht2 : y / b ≤ 1 := (div_le_one hlt).mpr hy.2
          have hbne : b ≠ 0 := hlt.ne'
          have hconv : 1 - ρ * y = (1 - y / b) + (y / b) * (1 - ρ * b) := by field_simp; ring
          rw [hconv]; exact convex_pos_of_pos ht1 ht2 hpos
      · rw [uIcc_of_ge h] at hy
        rcases h.eq_or_lt with h0 | hlt
        · have : y = 0 := by linarith [hy.1, hy.2, h0]
          simp [this]
        · have ht1 : 0 ≤ y / b := div_nonneg_of_nonpos hy.2 hlt.le
          have ht2 : y / b ≤ 1 := (div_le_one_of_neg hlt).mpr hy.1
          have hbne : b ≠ 0 := hlt.ne
          have hconv : 1 - ρ * y = (1 - y / b) + (y / b) * (1 - ρ * b) := by field_simp; ring
          rw [hconv]; exact convex_pos_of_pos ht1 ht2 hpos
    -- LHS integral: `∫_0^η 2 sqrt(1 - ρ y) dy = (4 / (3 ρ)) (1 - (1 - ρ η)^{3/2})`
    have hLHS : (1 / 2) * ∫ y in (0 : ℝ)..η, Real.sqrt (Hfac 0 ρ y) =
        (2 / (3 * ρ)) * (1 - (1 - ρ * η) ^ ((3 : ℝ) / 2)) := by
      have hd : ∀ y ∈ uIcc (0 : ℝ) η,
          HasDerivAt (fun s : ℝ => -(4 / (3 * ρ)) * (1 - ρ * s) ^ ((3 : ℝ) / 2))
            (Real.sqrt (Hfac 0 ρ y)) y := by
        intro y hy
        have hlin : HasDerivAt (fun s : ℝ => 1 - ρ * s) (-ρ) y := by
          have h := (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id' y).const_mul ρ)
          refine h.congr_deriv ?_; ring
        have hrp := (hlin.rpow_const (Or.inl (hseg_η y hy).ne') (p := (3 : ℝ) / 2)).const_mul (-(4 / (3 * ρ)))
        refine hrp.congr_deriv ?_
        have hexp : (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 := by norm_num
        rw [hexp, ← Real.sqrt_eq_rpow]
        unfold Hfac
        have h4 : 4 - 4 * ρ * y - 0 * y ^ 2 = 4 * (1 - ρ * y) := by ring
        rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
        field_simp; ring
      have hint : IntervalIntegrable (fun y => Real.sqrt (Hfac 0 ρ y)) volume 0 η := by
        apply Continuous.intervalIntegrable; unfold Hfac; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp only [mul_zero, sub_zero, Real.one_rpow]
      ring
    -- RHS integral: `∫_0^b 1 / (2 sqrt(1 - ρ y)) dy = (1 / ρ) (1 - (1 - ρ b)^{1/2})`
    have hRHS : ∫ y in (0 : ℝ)..b, 1 / Real.sqrt (Hfac 0 ρ y) =
        (1 / ρ) * (1 - (1 - ρ * b) ^ ((1 : ℝ) / 2)) := by
      have hd : ∀ y ∈ uIcc (0 : ℝ) b,
          HasDerivAt (fun s : ℝ => -(1 / ρ) * (1 - ρ * s) ^ ((1 : ℝ) / 2))
            (1 / Real.sqrt (Hfac 0 ρ y)) y := by
        intro y hy
        have hlin : HasDerivAt (fun s : ℝ => 1 - ρ * s) (-ρ) y := by
          have h := (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id' y).const_mul ρ)
          refine h.congr_deriv ?_; ring
        have hrp := (hlin.rpow_const (Or.inl (hseg_b y hy).ne') (p := (1 : ℝ) / 2)).const_mul (-(1 / ρ))
        refine hrp.congr_deriv ?_
        have hexp : (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg (hseg_b y hy).le, ← Real.sqrt_eq_rpow]
        unfold Hfac
        have h4 : 4 - 4 * ρ * y - 0 * y ^ 2 = 4 * (1 - ρ * y) := by ring
        rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
        field_simp
      have hcont : ContinuousOn (fun y => 1 / Real.sqrt (Hfac 0 ρ y)) (uIcc 0 b) := by
        refine continuousOn_const.div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
        intro y hy
        have h4 : Hfac 0 ρ y = 4 * (1 - ρ * y) := by unfold Hfac; ring
        rw [h4]
        exact (Real.sqrt_pos.mpr (by linarith [hseg_b y hy])).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
      simp only [mul_zero, sub_zero, Real.one_rpow]
      ring
    rw [hLHS, hRHS, hη_eq, ← Real.rpow_mul hpos.le]
    norm_num
    ring_nf

/-- Derivative of `Lfun x ρ` with respect to `η`: `∂_η Lfun x ρ η = (1/2) sqrt(Hfac x ρ η)`. -/
lemma hasDerivAt_Lfun_eta (x ρ η : ℝ) :
    HasDerivAt (Lfun x ρ) ((1 / 2) * Real.sqrt (Hfac x ρ η)) η := by
  have hrew : Lfun x ρ = fun w => (1 / 2) * ∫ y in (0 : ℝ)..w, Real.sqrt (Hfac x ρ y) := by
    ext w; exact Lfun_eq_integral x ρ w
  rw [hrew]
  have hcont : Continuous (fun y : ℝ => Real.sqrt (Hfac x ρ y)) := by unfold Hfac; fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (Continuous.intervalIntegrable (μ := volume) hcont 0 η)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 η)) hcont.continuousAt).const_mul (1 / 2)

/-- Derivative of `Lfun x ρ η` with respect to `x` at fixed `ρ, η` when `Hfac x ρ y > 0` on `uIcc 0 η`. -/
lemma hasDerivAt_Lfun_x {x ρ η : ℝ} (hpos : ∀ y ∈ uIcc 0 η, 0 < Hfac x ρ y) :
    HasDerivAt (fun s => Lfun s ρ η)
      ((1 / 2) * ∫ y in (0 : ℝ)..η, -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) x := by
  have hrew : (fun s => Lfun s ρ η) = fun s => (1 / 2) * ∫ y in (0 : ℝ)..η, Real.sqrt (Hfac s ρ y) := by
    ext s; exact Lfun_eq_integral s ρ η
  rw [hrew]
  -- Find `ε > 0` such that `Hfac s ρ y ≥ c > 0` on `ball x ε × uIcc 0 η`
  have hcontH : Continuous (fun p : ℝ × ℝ => Hfac p.1 ρ p.2) := by unfold Hfac; fun_prop
  obtain ⟨y0, hy0, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
    (hcontH.comp (continuous_const.prodMk continuous_id)).continuousOn
  set c := Hfac x ρ y0
  have hc : 0 < c := hpos y0 hy0
  set M := max |η| 1
  set ε := c / (2 * M ^ 2)
  have hε : 0 < ε := by positivity
  have hH_ge : ∀ s ∈ Metric.ball x ε, ∀ y ∈ uIcc 0 η, c / 2 ≤ Hfac s ρ y := by
    intro s hs y hy
    have hy_le : |y| ≤ M := by
      rcases le_total 0 η with h | h
      · rw [uIcc_of_le h] at hy
        rw [abs_of_nonneg hy.1]; exact hy.2.trans ((le_abs_self η).trans (le_max_left _ _))
      · rw [uIcc_of_ge h] at hy
        rw [abs_of_nonpos hy.2]
        have : -y ≤ -η := by linarith [hy.1]
        have : -η = |η| := (abs_of_nonpos h).symm
        linarith [le_max_left |η| 1]
    have hdiff : |Hfac s ρ y - Hfac x ρ y| ≤ c / 2 := by
      have heq : Hfac s ρ y - Hfac x ρ y = -(s - x) * y ^ 2 := by unfold Hfac; ring
      rw [heq, abs_mul, abs_neg, abs_sq]
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hsq : |y| ^ 2 ≤ M ^ 2 := by nlinarith only [hy_le, abs_nonneg y]
      have h1 : |s - x| * |y| ^ 2 ≤ ε * M ^ 2 := mul_le_mul hs.le hsq (sq_nonneg _) hε.le
      have h2 : ε * M ^ 2 = c / 2 := by
        have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right |η| 1)
        simp only [ε]; field_simp
      rw [sq_abs] at h1
      linarith only [h1, h2]
    have hge_x : c ≤ Hfac x ρ y := hmin hy
    linarith [(abs_le.mp hdiff).1]
  have hd_pt : ∀ s ∈ Metric.ball x ε, ∀ y ∈ uIcc 0 η,
      HasDerivAt (fun s' => Real.sqrt (Hfac s' ρ y)) (-(y ^ 2) / (2 * Real.sqrt (Hfac s ρ y))) s := by
    intro s hs y hy
    have hlin : HasDerivAt (fun s' => Hfac s' ρ y) (-(y ^ 2)) s := by
      unfold Hfac
      have h := (hasDerivAt_const s (4 - 4 * ρ * y)).sub ((hasDerivAt_id' s).mul_const (y ^ 2))
      refine h.congr_deriv ?_; ring
    exact hlin.sqrt (by linarith [hH_ge s hs y hy])
  have hbound : ∀ s ∈ Metric.ball x ε, ∀ y ∈ uIcc 0 η,
      ‖-(y ^ 2) / (2 * Real.sqrt (Hfac s ρ y))‖ ≤ M ^ 2 / (2 * Real.sqrt (c / 2)) := by
    intro s hs y hy
    have hHpos : 0 < Hfac s ρ y := by linarith [hH_ge s hs y hy]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_sq, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (Hfac s ρ y))]
    have hy_le : |y| ≤ M := by
      rcases le_total 0 η with h | h
      · rw [uIcc_of_le h] at hy
        rw [abs_of_nonneg hy.1]; exact hy.2.trans ((le_abs_self η).trans (le_max_left _ _))
      · rw [uIcc_of_ge h] at hy
        rw [abs_of_nonpos hy.2]
        have : -η = |η| := (abs_of_nonpos h).symm
        linarith [hy.1, le_max_left |η| 1]
    have hnum : y ^ 2 ≤ M ^ 2 := by nlinarith only [hy_le, abs_nonneg y, sq_abs y]
    have hden : 2 * Real.sqrt (c / 2) ≤ 2 * Real.sqrt (Hfac s ρ y) := by
      gcongr; exact hH_ge s hs y hy
    exact div_le_div₀ (sq_nonneg M) hnum (by positivity) hden
  have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (Metric.ball_mem_nhds x hε)
    (Filter.Eventually.of_forall fun s =>
      (by unfold Hfac; fun_prop : Continuous fun y => Real.sqrt (Hfac s ρ y)).aestronglyMeasurable)
    (Continuous.intervalIntegrable (μ := volume) (by unfold Hfac; fun_prop : Continuous fun y => Real.sqrt (Hfac x ρ y)) 0 η)
    (by
      have hcont : ContinuousOn (fun y => -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) (uIcc 0 η) := by
        refine (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
        intro y hy; have := hpos y hy; exact (by positivity : 0 < 2 * Real.sqrt (Hfac x ρ y)).ne'
      exact (hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun y hy => fun s hs => hbound s hs y (uIoc_subset_uIcc hy))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun y hy => fun s hs => hd_pt s hs y (uIoc_subset_uIcc hy))
  exact hdiff_int.2.const_mul (1 / 2)

/-- The key `(x ∂_x + 3/2)` identity for `Lfun` (`app_smooth.tex` line 530):
for any `C^1` function `η` at `x` with `Hfac x ρ y > 0` on `uIcc 0 (η x)`,
`x * d/dx [Lfun x ρ (η x)] + (3/2) * Lfun x ρ (η x) = (1/2) * sqrt(Hfac x ρ (η x)) * (η x + x * η'(x)) + ∫_0^{η x} H(x, ρ, y)^{-1/2} dy`. -/
lemma euler_op_Lfun {x ρ η0 η' : ℝ} {η : ℝ → ℝ}
    (hη0 : η x = η0) (hηd : HasDerivAt η η' x) (hpos : ∀ y ∈ uIcc 0 η0, 0 < Hfac x ρ y) :
    HasDerivAt (fun s => Lfun s ρ (η s))
      (((1 / 2) * ∫ y in (0 : ℝ)..η0, -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) +
        ((1 / 2) * Real.sqrt (Hfac x ρ η0)) * η') x ∧
    x * (((1 / 2) * ∫ y in (0 : ℝ)..η0, -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) +
        ((1 / 2) * Real.sqrt (Hfac x ρ η0)) * η') + (3 / 2) * Lfun x ρ η0 =
      (1 / 2) * Real.sqrt (Hfac x ρ η0) * (η0 + x * η') +
        ∫ y in (0 : ℝ)..η0, 1 / Real.sqrt (Hfac x ρ y) := by
  -- Step 1: Total derivative of `s ↦ Lfun s ρ (η s)` at `x` via `ContDiffAt` of `(s, w) ↦ Lfun s ρ w`
  -- Wait: `Lfun s ρ w = (w / 2) * ∫ t in 0..1, √(Hfac s ρ (t * w))` is `C^∞` at `(x, η0)`!
  have hpos_t : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Hfac x ρ (t * η0) := by
    intro t ht
    apply hpos
    rcases le_total 0 η0 with h | h
    · rw [uIcc_of_le h]; exact ⟨by nlinarith only [ht.1, h], by nlinarith only [ht.2, h]⟩
    · rw [uIcc_of_ge h]; exact ⟨by nlinarith only [ht.2, h], by nlinarith only [ht.1, h]⟩
  have hL_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Lfun p.1 ρ p.2) (x, η0) := by
    -- Open neighbourhood `U` of `(x, η0)` where `Hfac p.1 ρ (t * p.2) > 0` for all `t ∈ [0, 1]`
    have hcontH : Continuous (fun q : (ℝ × ℝ) × ℝ => Hfac q.1.1 ρ (q.2 * q.1.2)) := by unfold Hfac; fun_prop
    -- By compactness of `Icc 0 1`, there is an open `U ∋ (x, η0)` on which `Hfac > 0` on `U × Icc 0 1`
    have hU : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (x, η0) ∈ U ∧ ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, 0 < Hfac p.1 ρ (t * p.2) := by
      have hopen : IsOpen {q : (ℝ × ℝ) × ℝ | 0 < Hfac q.1.1 ρ (q.2 * q.1.2)} :=
        isOpen_lt continuous_const hcontH
      have hsub : {(x, η0)} ×ˢ Icc (0 : ℝ) 1 ⊆ {q : (ℝ × ℝ) × ℝ | 0 < Hfac q.1.1 ρ (q.2 * q.1.2)} := by
        rintro ⟨p, t⟩ ⟨hp, ht⟩
        have hp' : p = (x, η0) := mem_singleton_iff.mp hp
        rw [hp']
        exact hpos_t t ht
      obtain ⟨U, V, hUo, _, hUmem, hVsub, hprod⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
      exact ⟨U, hUo, hUmem (mem_singleton _), fun p hp t ht => hprod (Set.mk_mem_prod hp (hVsub ht))⟩
    obtain ⟨U, hUo, hUmem, hUpos⟩ := hU
    have hint_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, Real.sqrt (Hfac p.1 ρ (t * p.2))) U := by
      have hrew : (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, Real.sqrt (Hfac p.1 ρ (t * p.2))) =
          fun p : ℝ × ℝ => ∫ t in Ioc (0 : ℝ) 1, Real.sqrt (Hfac p.1 ρ (t * p.2)) := by
        ext p; rw [intervalIntegral.integral_of_le zero_le_one]
      rw [hrew]
      refine ContDiffOn.parametric_integral hUo isCompact_Icc Ioc_subset_Icc_self ?_ (by simp)
      have hH_cd : ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ => Hfac q.1.1 ρ (q.2 * q.1.2)) (U ×ˢ Icc 0 1) := by
        unfold Hfac; fun_prop
      exact hH_cd.sqrt (fun q hq => (hUpos q.1 hq.1 q.2 hq.2).ne')
    have hL_on : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Lfun p.1 ρ p.2) U := by
      unfold Lfun
      exact (contDiffOn_snd.div_const 2).mul hint_cd
    exact hL_on.contDiffAt (hUo.mem_nhds hUmem)
  have hfd := hL_cd.differentiableAt one_ne_zero |>.hasFDerivAt
  have h1 : fderiv ℝ (fun p : ℝ × ℝ => Lfun p.1 ρ p.2) (x, η0) (1, 0) =
      (1 / 2) * ∫ y in (0 : ℝ)..η0, -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y)) := by
    have hc := hfd.comp x ((hasDerivAt_id x).prodMk (hasDerivAt_const x η0)).hasFDerivAt
    simpa using hc.hasDerivAt.unique (hasDerivAt_Lfun_x hpos)
  have h2 : fderiv ℝ (fun p : ℝ × ℝ => Lfun p.1 ρ p.2) (x, η0) (0, 1) =
      (1 / 2) * Real.sqrt (Hfac x ρ η0) := by
    have hc := hfd.comp η0 ((hasDerivAt_const η0 x).prodMk (hasDerivAt_id η0)).hasFDerivAt
    simpa using hc.hasDerivAt.unique (hasDerivAt_Lfun_eta x ρ η0)
  have htot : HasDerivAt (fun s => Lfun s ρ (η s))
      (((1 / 2) * ∫ y in (0 : ℝ)..η0, -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) +
        ((1 / 2) * Real.sqrt (Hfac x ρ η0)) * η') x := by
    have hfd' : HasFDerivAt (fun p : ℝ × ℝ => Lfun p.1 ρ p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => Lfun p.1 ρ p.2) (x, η0)) (x, η x) := by
      rwa [hη0]
    have hcomp2 := (hfd'.comp x ((hasDerivAt_id' x).prodMk hηd).hasFDerivAt).hasDerivAt
    refine hcomp2.congr_deriv ?_
    have hsplit : ((1 : ℝ), η') = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + η' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [hsplit, map_add, map_smul, map_smul, h1, h2]
    simp only [smul_eq_mul, one_mul]
    ring
  refine ⟨htot, ?_⟩
  -- Step 2: Algebraic integral identity `(x ∂_x + 3/2) ((1/2) √H) = (1/2) ∂_y (y √H) + 1/√H`
  rw [Lfun_eq_integral]
  have hftc : (1 / 2) * (η0 * Real.sqrt (Hfac x ρ η0)) =
      ∫ y in (0 : ℝ)..η0, (1 / 2) * (Real.sqrt (Hfac x ρ y) + y * (-4 * ρ - 2 * x * y) / (2 * Real.sqrt (Hfac x ρ y))) := by
    have hd : ∀ y ∈ uIcc 0 η0,
        HasDerivAt (fun s => (1 / 2) * (s * Real.sqrt (Hfac x ρ s)))
          ((1 / 2) * (Real.sqrt (Hfac x ρ y) + y * (-4 * ρ - 2 * x * y) / (2 * Real.sqrt (Hfac x ρ y)))) y := by
      intro y hy
      have hH_d : HasDerivAt (fun s => Hfac x ρ s) (-4 * ρ - 2 * x * y) y := by
        unfold Hfac
        have h := ((hasDerivAt_const y (4 : ℝ)).sub ((hasDerivAt_id' y).const_mul (4 * ρ))).sub
          ((hasDerivAt_pow 2 y).const_mul x)
        refine h.congr_deriv ?_; ring
      have hsq := hH_d.sqrt (hpos y hy).ne'
      have hprod := ((hasDerivAt_id' y).mul hsq).const_mul (1 / 2 : ℝ)
      refine hprod.congr_deriv ?_; ring
    have hcont : ContinuousOn (fun y => (1 / 2) * (Real.sqrt (Hfac x ρ y) +
        y * (-4 * ρ - 2 * x * y) / (2 * Real.sqrt (Hfac x ρ y)))) (uIcc 0 η0) := by
      have hden : ∀ y ∈ uIcc 0 η0, 2 * Real.sqrt (Hfac x ρ y) ≠ 0 :=
        fun y hy => by have := hpos y hy; exact (by positivity : 0 < 2 * Real.sqrt (Hfac x ρ y)).ne'
      refine continuousOn_const.mul ((Continuous.continuousOn (by unfold Hfac; fun_prop)).add
        ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by unfold Hfac; fun_prop)) hden))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    simp
  have hint1 : IntervalIntegrable (fun y => -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) volume 0 η0 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
    intro y hy; have := hpos y hy; exact (by positivity : 0 < 2 * Real.sqrt (Hfac x ρ y)).ne'
  have hint2 : IntervalIntegrable (fun y => Real.sqrt (Hfac x ρ y)) volume 0 η0 :=
    Continuous.intervalIntegrable (by unfold Hfac; fun_prop) 0 η0
  have hint3 : IntervalIntegrable (fun y => 1 / Real.sqrt (Hfac x ρ y)) volume 0 η0 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
    intro y hy; exact (Real.sqrt_pos.mpr (hpos y hy)).ne'
  have hpt : ∀ y ∈ uIcc 0 η0,
      x * ((1 / 2) * (-(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y)))) + (3 / 2) * ((1 / 2) * Real.sqrt (Hfac x ρ y)) =
        (1 / 2) * (Real.sqrt (Hfac x ρ y) + y * (-4 * ρ - 2 * x * y) / (2 * Real.sqrt (Hfac x ρ y))) +
        1 / Real.sqrt (Hfac x ρ y) := by
    intro y hy
    have hs : 0 < Real.sqrt (Hfac x ρ y) := Real.sqrt_pos.mpr (hpos y hy)
    have hsq : Real.sqrt (Hfac x ρ y) ^ 2 = Hfac x ρ y := Real.sq_sqrt (hpos y hy).le
    have hne : Real.sqrt (Hfac x ρ y) ≠ 0 := hs.ne'
    field_simp
    rw [hsq]; unfold Hfac; ring
  have hint_eq : ∫ y in (0 : ℝ)..η0,
      (x * ((1 / 2) * (-(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y)))) + (3 / 2) * ((1 / 2) * Real.sqrt (Hfac x ρ y))) =
      ∫ y in (0 : ℝ)..η0,
        ((1 / 2) * (Real.sqrt (Hfac x ρ y) + y * (-4 * ρ - 2 * x * y) / (2 * Real.sqrt (Hfac x ρ y))) +
          1 / Real.sqrt (Hfac x ρ y)) :=
    intervalIntegral.integral_congr hpt
  have hint_a : IntervalIntegrable (fun y => (1 / 2) * (Real.sqrt (Hfac x ρ y) +
      y * (-4 * ρ - 2 * x * y) / (2 * Real.sqrt (Hfac x ρ y)))) volume 0 η0 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hden : ∀ y ∈ uIcc 0 η0, 2 * Real.sqrt (Hfac x ρ y) ≠ 0 :=
      fun y hy => by have := hpos y hy; exact (by positivity : 0 < 2 * Real.sqrt (Hfac x ρ y)).ne'
    refine continuousOn_const.mul ((Continuous.continuousOn (by unfold Hfac; fun_prop)).add
      ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by unfold Hfac; fun_prop)) hden))
  rw [intervalIntegral.integral_add ((hint1.const_mul (1 / 2)).const_mul x) ((hint2.const_mul (1 / 2)).const_mul (3 / 2)),
    intervalIntegral.integral_add hint_a hint3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hftc] at hint_eq
  nlinarith only [hint_eq]

/-- The `(x ∂_x + 3/2)` identity for `Rfun`: if `D` is `C^1` on an open set `U` containing `uIcc 0 x`,
then `R(s) = 2 ∫_0^1 t^2 D(t^2 s) dt` has derivative `2 ∫_0^1 t^4 D'(t^2 x) dt` at `x`, and
`x * R'(x) + (3/2) * R(x) = D(x)`. -/
lemma euler_op_Rfun {D : ℝ → ℝ} {U : Set ℝ} {x : ℝ} (hU : IsOpen U) (hxU : uIcc 0 x ⊆ U)
    (hD : ContDiffOn ℝ 1 D U) :
    HasDerivAt (fun s => 2 * ∫ t in (0 : ℝ)..1, t ^ 2 * D (t ^ 2 * s))
      (2 * ∫ t in (0 : ℝ)..1, t ^ 4 * deriv D (t ^ 2 * x)) x ∧
    x * (2 * ∫ t in (0 : ℝ)..1, t ^ 4 * deriv D (t ^ 2 * x)) +
      (3 / 2) * (2 * ∫ t in (0 : ℝ)..1, t ^ 2 * D (t ^ 2 * x)) = D x := by
  -- Find `ε > 0` such that `t^2 * s ∈ U` for `s ∈ ball x ε`, `t ∈ [0, 1]`
  have hcont_mul : Continuous (fun q : ℝ × ℝ => q.2 ^ 2 * q.1) := by fun_prop
  have hopen : IsOpen {q : ℝ × ℝ | q.2 ^ 2 * q.1 ∈ U} := hU.preimage hcont_mul
  have hsub : {x} ×ˢ Icc (0 : ℝ) 1 ⊆ {q : ℝ × ℝ | q.2 ^ 2 * q.1 ∈ U} := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hs' : s = x := mem_singleton_iff.mp hs
    rw [hs']
    apply hxU
    have ht2 : t ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg t, by nlinarith only [ht.1, ht.2]⟩
    rcases le_total 0 x with hx0 | hx0
    · rw [uIcc_of_le hx0]; exact ⟨by nlinarith only [ht2.1, hx0], by nlinarith only [ht2.2, hx0]⟩
    · rw [uIcc_of_ge hx0]; exact ⟨by nlinarith only [ht2.2, hx0], by nlinarith only [ht2.1, hx0]⟩
  obtain ⟨V, W, hVo, _, hVx, hWsub, hprod⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo x (hVx (mem_singleton x))
  have hball_in : ∀ s ∈ Metric.closedBall x (ε / 2), ∀ t ∈ Icc (0 : ℝ) 1, t ^ 2 * s ∈ U := fun s hs t ht =>
    hprod (Set.mk_mem_prod (hball (Metric.closedBall_subset_ball (by linarith only [hε] : ε / 2 < ε) hs)) (hWsub ht))
  have hD'c : ContinuousOn (deriv D) U := by
    have h1 : ContDiffOn ℝ ((0 : ℕ∞) + 1) D U := hD
    exact ((contDiffOn_succ_iff_derivWithin hU.uniqueDiffOn).mp h1).2.2.continuousOn.congr
      (fun y hy => (derivWithin_of_isOpen hU hy).symm)
  -- Uniform bound on `|deriv D (t^2 * s)|` on `closedBall x (ε/2) × Icc 0 1`
  have hcomp : IsCompact (Metric.closedBall x (ε / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x (ε / 2)).prod isCompact_Icc
  have hcomp_cont : ContinuousOn (fun q : ℝ × ℝ => q.2 ^ 4 * deriv D (q.2 ^ 2 * q.1))
      (Metric.closedBall x (ε / 2) ×ˢ Icc (0 : ℝ) 1) := by
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    exact hD'c.comp hcont_mul.continuousOn (fun q hq => hball_in q.1 hq.1 q.2 hq.2)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcomp_cont
  have hd_pt : ∀ s ∈ Metric.ball x (ε / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s' => t ^ 2 * D (t ^ 2 * s')) (t ^ 4 * deriv D (t ^ 2 * s)) s := by
    intro s hs t ht
    have hmem : t ^ 2 * s ∈ U := hball_in s (Metric.ball_subset_closedBall hs) t ht
    have hDd : HasDerivAt D (deriv D (t ^ 2 * s)) (t ^ 2 * s) :=
      ((hD.differentiableOn one_ne_zero _ hmem).differentiableAt (hU.mem_nhds hmem)).hasDerivAt
    have hlin : HasDerivAt (fun s' : ℝ => t ^ 2 * s') (t ^ 2) s := by
      simpa using (hasDerivAt_id' s).const_mul (t ^ 2)
    have h := (hDd.comp s hlin).const_mul (t ^ 2)
    refine h.congr_deriv ?_; ring
  have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F' := fun s t => t ^ 4 * deriv D (t ^ 2 * s))
    (Metric.ball_mem_nhds x (half_pos hε))
    (by
      filter_upwards [Metric.ball_mem_nhds x (half_pos hε)] with s hs
      have hc : ContinuousOn (fun t : ℝ => t ^ 2 * D (t ^ 2 * s)) (Icc 0 1) :=
        (Continuous.continuousOn (by fun_prop)).mul
          (hD.continuousOn.comp (Continuous.continuousOn (by fun_prop))
            (fun t ht => hball_in s (Metric.ball_subset_closedBall hs) t ht))
      exact (hc.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
    (by
      have hc : ContinuousOn (fun t : ℝ => t ^ 2 * D (t ^ 2 * x)) (Icc 0 1) :=
        (Continuous.continuousOn (by fun_prop)).mul
          (hD.continuousOn.comp (Continuous.continuousOn (by fun_prop))
            (fun t ht => hball_in x (Metric.mem_closedBall_self (half_pos hε).le) t ht))
      exact hc.intervalIntegrable_of_Icc zero_le_one)
    (by
      have hc : ContinuousOn (fun t : ℝ => t ^ 4 * deriv D (t ^ 2 * x)) (Icc 0 1) :=
        (Continuous.continuousOn (by fun_prop)).mul
          (hD'c.comp (Continuous.continuousOn (by fun_prop))
            (fun t ht => hball_in x (Metric.mem_closedBall_self (half_pos hε).le) t ht))
      exact (hc.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht => fun s hs => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hM (s, t) ⟨Metric.ball_subset_closedBall hs, ht.1.le, ht.2⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht => fun s hs => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hd_pt s hs t ⟨ht.1.le, ht.2⟩)
  refine ⟨hdiff_int.2.const_mul 2, ?_⟩
  -- FTC on `t ↦ t^3 * D(t^2 * x)` on `[0, 1]`
  have hftc : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s ^ 3 * D (s ^ 2 * x))
        (3 * t ^ 2 * D (t ^ 2 * x) + 2 * x * t ^ 4 * deriv D (t ^ 2 * x)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hmem : t ^ 2 * x ∈ U := hball_in x (Metric.mem_closedBall_self (half_pos hε).le) t ht
    have hDd : HasDerivAt D (deriv D (t ^ 2 * x)) (t ^ 2 * x) :=
      ((hD.differentiableOn one_ne_zero _ hmem).differentiableAt (hU.mem_nhds hmem)).hasDerivAt
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 * x) (2 * t * x) t := by
      have h := (hasDerivAt_pow 2 t).mul_const x
      refine h.congr_deriv ?_; ring
    have hprod := (hasDerivAt_pow 3 t).mul (hDd.comp t hsq)
    refine hprod.congr_deriv ?_; simp only [Function.comp_apply]; ring
  have hint1 : IntervalIntegrable (fun t : ℝ => t ^ 2 * D (t ^ 2 * x)) volume 0 1 :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (hD.continuousOn.comp (Continuous.continuousOn (by fun_prop))
        (fun t ht => hball_in x (Metric.mem_closedBall_self (half_pos hε).le) t ht))).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun t : ℝ => t ^ 4 * deriv D (t ^ 2 * x)) volume 0 1 :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (hD'c.comp (Continuous.continuousOn (by fun_prop))
        (fun t ht => hball_in x (Metric.mem_closedBall_self (half_pos hε).le) t ht))).intervalIntegrable_of_Icc zero_le_one
  have hint_sum : IntervalIntegrable (fun t : ℝ => 3 * t ^ 2 * D (t ^ 2 * x) + 2 * x * t ^ 4 * deriv D (t ^ 2 * x)) volume 0 1 := by
    have h1 := (hint1.const_mul 3).add (hint2.const_mul (2 * x))
    refine h1.congr fun t _ => by ring
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_sum
  simp only [one_pow, one_mul, zero_pow (by norm_num : 3 ≠ 0), zero_mul, sub_zero] at hval
  have hsplit : ∫ t in (0 : ℝ)..1, (3 * t ^ 2 * D (t ^ 2 * x) + 2 * x * t ^ 4 * deriv D (t ^ 2 * x)) =
      3 * (∫ t in (0 : ℝ)..1, t ^ 2 * D (t ^ 2 * x)) + 2 * x * (∫ t in (0 : ℝ)..1, t ^ 4 * deriv D (t ^ 2 * x)) := by
    have hrew : (fun t : ℝ => 3 * t ^ 2 * D (t ^ 2 * x) + 2 * x * t ^ 4 * deriv D (t ^ 2 * x)) =
        fun t : ℝ => 3 * (t ^ 2 * D (t ^ 2 * x)) + (2 * x) * (t ^ 4 * deriv D (t ^ 2 * x)) := by
      ext t; ring
    rw [hrew, intervalIntegral.integral_add (hint1.const_mul 3) (hint2.const_mul (2 * x)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

end FormalResearch.JacobiEigenvectors.Charts
