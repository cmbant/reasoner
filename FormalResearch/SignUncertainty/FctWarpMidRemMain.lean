/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidRem

/-!
# Middle band: assembly of the oscillatory Newton-remainder estimate (`fct:newton-rem`)

`mid_newton_rem`: for `v ≥ 100`, `u₀ = 2√v`, an amplitude `H ∈ C³((0,∞))` with
`‖H^{(r)}(u)‖ ≤ D u^{σ-r} max(u,u₀)^p` (`r ≤ 3`, `σ ∈ {1/2, 3/2}`, `p ≥ 0`) vanishing on `[U, ∞)`
(`U ≥ 2.1 √v`), and `κ` with `u^{-1/2} κ = (u² - 4v) H`, the Abel limit `𝒮_{-v}[κ]` exists and
`‖𝒮_{-v}[κ]‖ ≤ C D (u₀^{p+σ-3/2} + (U+1)^{σ+p-6})` with `C = C(p, σ)` (`σ + p ≠ 6`).

Class: proved.  Regions and the oscillatory estimates are in `FctWarpMidRem`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctSymA

namespace FormalResearch.SignUncertainty
namespace MidRem

lemma a_rpow {u0 : ℝ} (hu0 : 0 < u0) (s : ℝ) : (4 / u0 ^ 2) ^ s = 4 ^ s * u0 ^ (-(2 * s)) := by
  rw [Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_two u0, ← Real.rpow_mul hu0.le,
    Real.rpow_neg hu0.le, div_eq_mul_inv]

lemma u0pow_le {u0 s t : ℝ} (hu0 : 1 ≤ u0) (h : s ≤ t) : u0 ^ s ≤ u0 ^ t :=
  Real.rpow_le_rpow_of_exponent_le hu0 h

lemma conv1 {u0 D p σ : ℝ} (hu0 : 20 ≤ u0) (hD : 0 ≤ D) (hσ : 1 / 2 ≤ σ) :
    D * u0 ^ (p + 2) * ((4 / u0 ^ 2) ^ (σ + 1) / (σ + 1)) ≤
      (4 ^ (σ + 1) / (σ + 1)) * D * u0 ^ (p + σ - 3 / 2) := by
  have hu : 0 < u0 := by linarith
  rw [a_rpow hu]
  have h1 : u0 ^ (p + 2) * u0 ^ (-(2 * (σ + 1))) = u0 ^ (p - 2 * σ) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  have h2 : u0 ^ (p - 2 * σ) ≤ u0 ^ (p + σ - 3 / 2) := u0pow_le (by linarith) (by linarith)
  calc D * u0 ^ (p + 2) * (4 ^ (σ + 1) * u0 ^ (-(2 * (σ + 1))) / (σ + 1))
      = (4 ^ (σ + 1) / (σ + 1)) * D * (u0 ^ (p + 2) * u0 ^ (-(2 * (σ + 1)))) := by ring
    _ = (4 ^ (σ + 1) / (σ + 1)) * D * u0 ^ (p - 2 * σ) := by rw [h1]
    _ ≤ _ := by
      have : 0 ≤ (4 : ℝ) ^ (σ + 1) / (σ + 1) := by positivity
      gcongr

lemma conv2 {u0 D p σ : ℝ} (hu0 : 20 ≤ u0) (hD : 0 ≤ D) (hσ : 1 / 2 ≤ σ) :
    4 * (D * (4 / u0 ^ 2) ^ σ * u0 ^ p) ≤ (4 * 4 ^ σ) * D * u0 ^ (p + σ - 3 / 2) := by
  have hu : 0 < u0 := by linarith
  rw [a_rpow hu]
  have h1 : u0 ^ (-(2 * σ)) * u0 ^ p = u0 ^ (p - 2 * σ) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  have h2 : u0 ^ (p - 2 * σ) ≤ u0 ^ (p + σ - 3 / 2) := u0pow_le (by linarith) (by linarith)
  calc 4 * (D * (4 ^ σ * u0 ^ (-(2 * σ))) * u0 ^ p)
      = (4 * 4 ^ σ) * D * (u0 ^ (-(2 * σ)) * u0 ^ p) := by ring
    _ = (4 * 4 ^ σ) * D * u0 ^ (p - 2 * σ) := by rw [h1]
    _ ≤ _ := by
      have : 0 ≤ 4 * (4 : ℝ) ^ σ := by positivity
      gcongr

lemma conv3 {u0 D p σ : ℝ} (hu0 : 20 ≤ u0) (hD : 0 ≤ D) (hσ : σ = 1 / 2 ∨ σ = 3 / 2) :
    52000 * D * u0 ^ (p - 2) * ((3 / 4 * u0) ^ (σ - 1) + (4 / u0 ^ 2) ^ (σ - 1)) ≤
      (52000 * (2 + 4 ^ (σ - 1))) * D * u0 ^ (p + σ - 3 / 2) := by
  have hu : 0 < u0 := by linarith
  have hσ1 : -1 ≤ σ - 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 : 1 / 2 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  rw [a_rpow hu, Real.mul_rpow (by norm_num) hu.le]
  have h34 : (3 / 4 : ℝ) ^ (σ - 1) ≤ 2 := by
    calc (3 / 4 : ℝ) ^ (σ - 1) ≤ (3 / 4 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hσ1
      _ = 4 / 3 := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ 2 := by norm_num
  have h1 : u0 ^ (p - 2) * u0 ^ (σ - 1) = u0 ^ (p + σ - 3) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  have h2 : u0 ^ (p - 2) * u0 ^ (-(2 * (σ - 1))) = u0 ^ (p - 2 * σ) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  have h3 : u0 ^ (p + σ - 3) ≤ u0 ^ (p + σ - 3 / 2) := u0pow_le (by linarith) (by linarith)
  have h4 : u0 ^ (p - 2 * σ) ≤ u0 ^ (p + σ - 3 / 2) := u0pow_le (by linarith) (by linarith)
  have hu1 : 0 ≤ u0 ^ (p + σ - 3) := Real.rpow_nonneg hu.le _
  have hu2 : 0 ≤ u0 ^ (p - 2 * σ) := Real.rpow_nonneg hu.le _
  have hp4 : 0 ≤ (4 : ℝ) ^ (σ - 1) := by positivity
  calc 52000 * D * u0 ^ (p - 2) * ((3 / 4 : ℝ) ^ (σ - 1) * u0 ^ (σ - 1) +
        4 ^ (σ - 1) * u0 ^ (-(2 * (σ - 1))))
      = 52000 * D * ((3 / 4 : ℝ) ^ (σ - 1) * (u0 ^ (p - 2) * u0 ^ (σ - 1)) +
        4 ^ (σ - 1) * (u0 ^ (p - 2) * u0 ^ (-(2 * (σ - 1))))) := by ring
    _ = 52000 * D * ((3 / 4 : ℝ) ^ (σ - 1) * u0 ^ (p + σ - 3) + 4 ^ (σ - 1) * u0 ^ (p - 2 * σ)) := by
        rw [h1, h2]
    _ ≤ 52000 * D * (2 * u0 ^ (p + σ - 3 / 2) + 4 ^ (σ - 1) * u0 ^ (p + σ - 3 / 2)) := by
        gcongr
    _ = _ := by ring


lemma conv4 {u0 D p σ : ℝ} (hu0 : 20 ≤ u0) :
    8 * (D * max ((3 / 4 : ℝ) ^ (σ - 1)) ((21 / 20 : ℝ) ^ (σ - 1)) * u0 ^ (σ - 1) * (21 / 20 * u0) ^ p +
        (3 / 10 * u0) * (D * max ((3 / 4 : ℝ) ^ (σ - 2)) ((21 / 20 : ℝ) ^ (σ - 2)) * u0 ^ (σ - 2) *
          (21 / 20 * u0) ^ p)) / Real.sqrt (3 * u0 / 8) =
      (8 * (21 / 20 : ℝ) ^ p * (max ((3 / 4 : ℝ) ^ (σ - 1)) ((21 / 20 : ℝ) ^ (σ - 1)) +
        3 / 10 * max ((3 / 4 : ℝ) ^ (σ - 2)) ((21 / 20 : ℝ) ^ (σ - 2))) / Real.sqrt (3 / 8)) *
        D * u0 ^ (p + σ - 3 / 2) := by
  have hu : 0 < u0 := by linarith
  have e1 : (21 / 20 * u0) ^ p = (21 / 20 : ℝ) ^ p * u0 ^ p := Real.mul_rpow (by norm_num) hu.le
  have e2 : u0 * u0 ^ (σ - 2) = u0 ^ (σ - 1) := by
    calc u0 * u0 ^ (σ - 2) = u0 ^ (1 : ℝ) * u0 ^ (σ - 2) := by rw [Real.rpow_one]
      _ = u0 ^ (1 + (σ - 2)) := (Real.rpow_add hu _ _).symm
      _ = u0 ^ (σ - 1) := by congr 1; ring
  have e3 : Real.sqrt (3 * u0 / 8) = Real.sqrt (3 / 8) * u0 ^ (1 / 2 : ℝ) := by
    rw [show 3 * u0 / 8 = (3 / 8) * u0 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow u0]
  have e4 : u0 ^ (σ - 1) * u0 ^ p = u0 ^ (p + σ - 3 / 2) * u0 ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
  have hs : 0 < Real.sqrt (3 / 8) := Real.sqrt_pos.2 (by norm_num)
  have hq : 0 < u0 ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu _
  rw [e1, e3]
  have hnum : D * max ((3 / 4 : ℝ) ^ (σ - 1)) ((21 / 20 : ℝ) ^ (σ - 1)) * u0 ^ (σ - 1) *
        ((21 / 20 : ℝ) ^ p * u0 ^ p) +
      (3 / 10 * u0) * (D * max ((3 / 4 : ℝ) ^ (σ - 2)) ((21 / 20 : ℝ) ^ (σ - 2)) * u0 ^ (σ - 2) *
        ((21 / 20 : ℝ) ^ p * u0 ^ p)) =
      D * (21 / 20 : ℝ) ^ p * (max ((3 / 4 : ℝ) ^ (σ - 1)) ((21 / 20 : ℝ) ^ (σ - 1)) +
        3 / 10 * max ((3 / 4 : ℝ) ^ (σ - 2)) ((21 / 20 : ℝ) ^ (σ - 2))) *
        (u0 ^ (σ - 1) * u0 ^ p) := by
    rw [← e2]; ring
  rw [hnum, e4]
  field_simp

lemma conv5 {u0 D p σ U : ℝ} (hu0 : 20 ≤ u0) (hD : 0 ≤ D) (hps : σ + p - 6 ≠ 0) (_hp : 0 ≤ p)
    (_hσ : 1 / 2 ≤ σ) :
    (1600 / 41 / u0 ^ 2) * D * ((21 / 20 * u0) ^ (σ + p - 1) +
        (104 * 22 ^ 3 * 44) * (21 / 20 * u0) ^ (σ + p - 4)) +
      (104 * 22 ^ 3 * 44) ^ 2 * D *
        (((U + 1) ^ (σ + p - 6) + (21 / 20 * u0) ^ (σ + p - 6)) / |σ + p - 6|) ≤
      ((1600 / 41) * ((21 / 20 : ℝ) ^ (σ + p - 1) + (104 * 22 ^ 3 * 44) * (21 / 20 : ℝ) ^ (σ + p - 4)) +
        (104 * 22 ^ 3 * 44) ^ 2 * (21 / 20 : ℝ) ^ (σ + p - 6) / |σ + p - 6|) * D * u0 ^ (p + σ - 3 / 2) +
      ((104 * 22 ^ 3 * 44) ^ 2 / |σ + p - 6|) * D * (U + 1) ^ (σ + p - 6) := by
  have hu : 0 < u0 := by linarith
  have hu1 : (1 : ℝ) ≤ u0 := by linarith
  have habs : 0 < |σ + p - 6| := abs_pos.2 hps
  have hP := fun s : ℝ => Real.rpow_nonneg hu.le s
  have hm : ∀ s : ℝ, (21 / 20 * u0) ^ s = (21 / 20 : ℝ) ^ s * u0 ^ s := fun s =>
    Real.mul_rpow (by norm_num) hu.le
  have hsq : ∀ s : ℝ, 1 / u0 ^ 2 * u0 ^ s = u0 ^ (s - 2) := fun s => by
    rw [Real.rpow_sub hu, Real.rpow_two]; ring
  have h1 : u0 ^ (σ + p - 1 - 2) ≤ u0 ^ (p + σ - 3 / 2) := u0pow_le hu1 (by linarith)
  have h2 : u0 ^ (σ + p - 4 - 2) ≤ u0 ^ (p + σ - 3 / 2) := u0pow_le hu1 (by linarith)
  have h3 : u0 ^ (σ + p - 6) ≤ u0 ^ (p + σ - 3 / 2) := u0pow_le hu1 (by linarith)
  have hc1 : 0 ≤ (21 / 20 : ℝ) ^ (σ + p - 1) := by positivity
  have hc2 : 0 ≤ (21 / 20 : ℝ) ^ (σ + p - 4) := by positivity
  have hc3 : 0 ≤ (21 / 20 : ℝ) ^ (σ + p - 6) := by positivity
  have hU0 : 0 ≤ ((104 * 22 ^ 3 * 44 : ℝ) ^ 2 * D) := by positivity
  rw [hm, hm, hm]
  have ea : 1600 / 41 / u0 ^ 2 * D * ((21 / 20 : ℝ) ^ (σ + p - 1) * u0 ^ (σ + p - 1)) =
      (1600 / 41) * (21 / 20 : ℝ) ^ (σ + p - 1) * D * u0 ^ (σ + p - 1 - 2) := by
    rw [← hsq]; ring
  have eb : 1600 / 41 / u0 ^ 2 * D * ((104 * 22 ^ 3 * 44) * ((21 / 20 : ℝ) ^ (σ + p - 4) * u0 ^ (σ + p - 4))) =
      (1600 / 41) * ((104 * 22 ^ 3 * 44) * (21 / 20 : ℝ) ^ (σ + p - 4)) * D * u0 ^ (σ + p - 4 - 2) := by
    rw [← hsq]; ring
  have key : 1600 / 41 / u0 ^ 2 * D * ((21 / 20 : ℝ) ^ (σ + p - 1) * u0 ^ (σ + p - 1) +
        (104 * 22 ^ 3 * 44) * ((21 / 20 : ℝ) ^ (σ + p - 4) * u0 ^ (σ + p - 4))) =
      (1600 / 41) * (21 / 20 : ℝ) ^ (σ + p - 1) * D * u0 ^ (σ + p - 1 - 2) +
      (1600 / 41) * ((104 * 22 ^ 3 * 44) * (21 / 20 : ℝ) ^ (σ + p - 4)) * D * u0 ^ (σ + p - 4 - 2) := by
    rw [mul_add, ea, eb]
  rw [key]
  have t1 : (1600 / 41) * (21 / 20 : ℝ) ^ (σ + p - 1) * D * u0 ^ (σ + p - 1 - 2) ≤
      (1600 / 41) * (21 / 20 : ℝ) ^ (σ + p - 1) * D * u0 ^ (p + σ - 3 / 2) := by gcongr
  have t2 : (1600 / 41) * ((104 * 22 ^ 3 * 44) * (21 / 20 : ℝ) ^ (σ + p - 4)) * D * u0 ^ (σ + p - 4 - 2) ≤
      (1600 / 41) * ((104 * 22 ^ 3 * 44) * (21 / 20 : ℝ) ^ (σ + p - 4)) * D * u0 ^ (p + σ - 3 / 2) := by
    gcongr
  have t3 : (104 * 22 ^ 3 * 44) ^ 2 * D *
      (((U + 1) ^ (σ + p - 6) + (21 / 20 : ℝ) ^ (σ + p - 6) * u0 ^ (σ + p - 6)) / |σ + p - 6|) ≤
      (104 * 22 ^ 3 * 44) ^ 2 * (21 / 20 : ℝ) ^ (σ + p - 6) / |σ + p - 6| * D * u0 ^ (p + σ - 3 / 2) +
      ((104 * 22 ^ 3 * 44) ^ 2 / |σ + p - 6|) * D * (U + 1) ^ (σ + p - 6) := by
    have : (104 * 22 ^ 3 * 44 : ℝ) ^ 2 * D *
        (((U + 1) ^ (σ + p - 6) + (21 / 20 : ℝ) ^ (σ + p - 6) * u0 ^ (σ + p - 6)) / |σ + p - 6|) =
        (104 * 22 ^ 3 * 44) ^ 2 * (21 / 20 : ℝ) ^ (σ + p - 6) / |σ + p - 6| * D * u0 ^ (σ + p - 6) +
        ((104 * 22 ^ 3 * 44) ^ 2 / |σ + p - 6|) * D * (U + 1) ^ (σ + p - 6) := by
      field_simp
      ring
    rw [this]
    gcongr
  nlinarith [t1, t2, t3]


/-- Constant multiplying `D u₀^{p+σ-3/2}` in `mid_newton_rem`. -/
noncomputable def cP (p σ : ℝ) : ℝ :=
  4 ^ (σ + 1) / (σ + 1) + 4 * 4 ^ σ +
    4 * (52000 * (2 + 4 ^ (σ - 1)) +
      8 * (21 / 20 : ℝ) ^ p * (max ((3 / 4 : ℝ) ^ (σ - 1)) ((21 / 20 : ℝ) ^ (σ - 1)) +
        3 / 10 * max ((3 / 4 : ℝ) ^ (σ - 2)) ((21 / 20 : ℝ) ^ (σ - 2))) / Real.sqrt (3 / 8) +
      ((1600 / 41) * ((21 / 20 : ℝ) ^ (σ + p - 1) +
        (104 * 22 ^ 3 * 44) * (21 / 20 : ℝ) ^ (σ + p - 4)) +
        (104 * 22 ^ 3 * 44) ^ 2 * (21 / 20 : ℝ) ^ (σ + p - 6) / |σ + p - 6|))

/-- Constant multiplying `D (U+1)^{σ+p-6}` in `mid_newton_rem` (before the factor `4`). -/
noncomputable def c6 (p σ : ℝ) : ℝ := (104 * 22 ^ 3 * 44) ^ 2 / |σ + p - 6|

lemma cP_nonneg (p σ : ℝ) (_hp : 0 ≤ p) (hσ : σ = 1 / 2 ∨ σ = 3 / 2) : 0 ≤ cP p σ := by
  have hσ0 : 0 < σ := by rcases hσ with rfl | rfl <;> norm_num
  unfold cP
  positivity

lemma c6_nonneg (p σ : ℝ) : 0 ≤ c6 p σ := by unfold c6; positivity

/-- **Oscillatory Newton-remainder estimate** (`fct:warp-mid`, `fct:newton-rem`; proved).
See the module docstring.  `C` depends only on `(p, σ)`. -/
theorem mid_newton_rem (p σ : ℝ) (hp : 0 ≤ p) (hσ : σ = 1 / 2 ∨ σ = 3 / 2) (hps : σ + p - 6 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v D U : ℝ} {H κ : ℝ → ℂ}, 100 ≤ v → 0 ≤ D → 2.1 * Real.sqrt v ≤ U →
      MidAmp (2 * Real.sqrt v) D p σ H → (∀ u, U ≤ u → H u = 0) →
      (∀ u, 0 < u → fctRho u * κ u = ((u ^ 2 - 4 * v : ℝ) : ℂ) * H u) →
      (∃ L, FctSLimit (-v) κ L) ∧
      ‖fctS (-v) κ‖ ≤ C * D * ((2 * Real.sqrt v) ^ (p + σ - 3 / 2) + (U + 1) ^ (σ + p - 6)) := by
  have hσ0 : 0 < σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 : 1 / 2 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hcP := cP_nonneg p σ hp hσ
  have hc6 := c6_nonneg p σ
  refine ⟨cP p σ + 4 * c6 p σ, by linarith, ?_⟩
  intro v D U H κ hv hD hU hH hH0 hκ
  have hsv : 10 ≤ Real.sqrt v := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hv
  set u0 : ℝ := 2 * Real.sqrt v with hu0def
  have hu0 : 20 ≤ u0 := by rw [hu0def]; linarith
  have hu0pos : 0 < u0 := by linarith
  have hvu : v = u0 ^ 2 / 4 := by
    rw [hu0def, mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hb3 : 21 / 20 * u0 ≤ U := by
    have h21 : (2.1 : ℝ) = 21 / 10 := by norm_num
    rw [h21] at hU
    rw [hu0def]; linarith
  have hU0 : 0 < U := by nlinarith
  have hW0 : 0 < U + 1 := by linarith
  have hH1 : ContDiffOn ℝ 1 H (Ioi 0) := hH.cd.of_le (by norm_num)
  have hHc : ContinuousOn H (Ioi 0) := hH.cd.continuousOn
  -- a uniform bound for the integrand
  set B0 : ℝ := ((U + 1) ^ 2 + 4 * v) * (D * (U + 1) ^ σ * max (U + 1) u0 ^ p) with hB0
  have hbd : ∀ u ∈ Ioc 0 (U + 1), ‖((u ^ 2 - 4 * v : ℝ) : ℂ) * H u‖ ≤ B0 := by
    intro u hu
    have hu0' : 0 < u := hu.1
    have huW : u ≤ U + 1 := hu.2
    have hH0b := hH.bd 0 (by norm_num) u hu0'
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hH0b
    have h1 : u ^ σ ≤ (U + 1) ^ σ := Real.rpow_le_rpow hu0'.le huW hσ0.le
    have h2 : max u u0 ^ p ≤ max (U + 1) u0 ^ p :=
      Real.rpow_le_rpow (le_max_of_le_right hu0pos.le) (max_le_max huW le_rfl) hp
    have h3 : |u ^ 2 - 4 * v| ≤ (U + 1) ^ 2 + 4 * v := by
      have : u ^ 2 ≤ (U + 1) ^ 2 := pow_le_pow_left₀ hu0'.le huW 2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |u ^ 2 - 4 * v| * ‖H u‖ ≤ ((U + 1) ^ 2 + 4 * v) * (D * u ^ σ * max u u0 ^ p) :=
          mul_le_mul h3 hH0b (norm_nonneg _) (by positivity)
      _ ≤ B0 := by rw [hB0]; gcongr
  have hlim := mid_limit hW0 hκ hHc (fun u hu => hH0 u (by linarith)) hbd
  refine ⟨⟨_, hlim⟩, ?_⟩
  rw [hlim.fctS_eq, norm_mul, norm_phase, one_mul]
  -- the integrand
  set f : ℝ → ℂ := fun u => ((u ^ 2 - 4 * v : ℝ) : ℂ) * H u *
    Complex.exp (Complex.I * (ph v u : ℂ)) with hf
  have hfint : IntegrableOn f (Ioc 0 (U + 1)) := by
    have hbint : IntegrableOn (fun _ : ℝ => B0) (Ioc 0 (U + 1)) := integrableOn_const (by simp)
    refine Integrable.mono' hbint ?_ ?_
    · have h1 : ContinuousOn (fun u : ℝ => ((u ^ 2 - 4 * v : ℝ) : ℂ)) (Ioi 0) :=
        (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
      have h2 : Continuous (fun u : ℝ => Complex.exp (Complex.I * (ph v u : ℂ))) := by
        have : Continuous (ph v) := (contDiff_ph v).continuous
        fun_prop
      exact (((h1.mul hHc).mul h2.continuousOn).mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
      have := hbd u hu
      simp only [hf, norm_mul, norm_expI, mul_one] at this ⊢
      exact this
  set a : ℝ := 4 / u0 ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hau : a ≤ 3 / 4 * u0 := by rw [ha, div_le_iff₀ (by positivity)]; nlinarith
  have hb2b3 : 3 / 4 * u0 ≤ 21 / 20 * u0 := by linarith
  have hb3W : 21 / 20 * u0 ≤ U + 1 := by linarith
  have haW : a ≤ U + 1 := by linarith
  have h1 : IntervalIntegrable f volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le).2 (hfint.mono_set (Ioc_subset_Ioc_right haW))
  have h2 : IntervalIntegrable f volume a (U + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le haW).2 (hfint.mono_set (Ioc_subset_Ioc_left ha0.le))
  have hsplit : ∫ u in Ioc 0 (U + 1), f u =
      (∫ u in (0 : ℝ)..a, f u) + ∫ u in a..(U + 1), f u := by
    rw [← intervalIntegral.integral_of_le hW0.le,
      intervalIntegral.integral_add_adjacent_intervals h1 h2]
  -- exact step on `[a, U+1]`
  have hstep := step1_ibp (v := v) ha0 haW hH1
  have hHW : H (U + 1) = 0 := hH0 (U + 1) (by linarith)
  -- split `∫ H' e`
  set g : ℝ → ℂ := fun u => deriv H u * Complex.exp (Complex.I * (ph v u : ℂ)) with hg
  have hgc : ContinuousOn g (Ioi 0) := by
    have h1 : ContinuousOn (deriv H) (Ioi 0) := hH.cd_deriv.continuousOn
    have h2 : Continuous (fun u : ℝ => Complex.exp (Complex.I * (ph v u : ℂ))) := by
      have : Continuous (ph v) := (contDiff_ph v).continuous
      fun_prop
    exact h1.mul h2.continuousOn
  have hgi : ∀ x y : ℝ, 0 < x → x ≤ y → IntervalIntegrable g volume x y := fun x y hx hxy =>
    (hgc.mono (by rw [uIcc_of_le hxy]; intro z hz; exact lt_of_lt_of_le hx hz.1)).intervalIntegrable
  have hg2 := intervalIntegral.integral_add_adjacent_intervals
    (hgi a (3 / 4 * u0) ha0 hau) (hgi (3 / 4 * u0) (21 / 20 * u0) (by linarith) hb2b3)
  have hg3 := intervalIntegral.integral_add_adjacent_intervals
    ((hgi a (3 / 4 * u0) ha0 hau).trans (hgi (3 / 4 * u0) (21 / 20 * u0) (by linarith) hb2b3))
    (hgi (21 / 20 * u0) (U + 1) (by linarith) hb3W)
  have hGnorm : ‖∫ u in a..(U + 1), g u‖ ≤ ‖∫ u in a..(3 / 4 * u0), g u‖ +
      ‖∫ u in (3 / 4 * u0)..(21 / 20 * u0), g u‖ + ‖∫ u in (21 / 20 * u0)..(U + 1), g u‖ := by
    rw [← hg3, ← hg2]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hHa : ‖H a‖ ≤ D * a ^ σ * u0 ^ p := by
    have := hH.bd 0 (by norm_num) a ha0
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at this
    rwa [max_eq_right (by linarith : a ≤ u0)] at this
  have hstepn : ‖∫ u in a..(U + 1), f u‖ ≤ 4 * ‖H a‖ + 4 * ‖∫ u in a..(U + 1), g u‖ := by
    have hs : ∫ u in a..(U + 1), f u = 4 * Complex.I * (H (U + 1) *
        Complex.exp (Complex.I * (ph v (U + 1) : ℂ)) - H a * Complex.exp (Complex.I * (ph v a : ℂ))) -
        4 * Complex.I * ∫ u in a..(U + 1), g u := hstep
    rw [hs]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [hHW]; simp [norm_expI]
    · simp
  -- regions
  have hRI : ‖∫ u in (0 : ℝ)..a, f u‖ ≤ D * u0 ^ (p + 2) * ((4 / u0 ^ 2) ^ (σ + 1) / (σ + 1)) :=
    regI hvu hu0 hD hσ0 hH
  have hRII : ‖∫ u in a..(3 / 4 * u0), g u‖ ≤
      52000 * D * u0 ^ (p - 2) * ((3 / 4 * u0) ^ (σ - 1) + (4 / u0 ^ 2) ^ (σ - 1)) :=
    regII hvu hu0 hD hσ hH
  have hRIII : ‖∫ u in (3 / 4 * u0)..(21 / 20 * u0), g u‖ ≤
      8 * (D * max ((3 / 4 : ℝ) ^ (σ - 1)) ((21 / 20 : ℝ) ^ (σ - 1)) * u0 ^ (σ - 1) *
          (21 / 20 * u0) ^ p +
        (3 / 10 * u0) * (D * max ((3 / 4 : ℝ) ^ (σ - 2)) ((21 / 20 : ℝ) ^ (σ - 2)) *
          u0 ^ (σ - 2) * (21 / 20 * u0) ^ p)) / Real.sqrt (3 * u0 / 8) :=
    regIII hvu hu0 hD hp hH
  have hRIV := regIV hvu hu0 hD hps hH hb3 hH0
  have hcv1 := conv1 (D := D) (p := p) hu0 hD hσ2
  have hcv2 := conv2 (D := D) (p := p) hu0 hD hσ2
  have hcv3 := conv3 (D := D) (p := p) hu0 hD hσ
  have hcv4 := conv4 (D := D) (p := p) (σ := σ) hu0
  have hcv5 := conv5 (D := D) (p := p) (U := U) hu0 hD hps hp hσ2
  rw [← ha] at hcv1 hcv2 hcv3 hRI hRII
  have hP : 0 ≤ u0 ^ (p + σ - 3 / 2) := Real.rpow_nonneg hu0pos.le _
  have hQ : 0 ≤ (U + 1) ^ (σ + p - 6) := Real.rpow_nonneg hW0.le _
  have hsum : ‖(∫ u in (0 : ℝ)..a, f u) + ∫ u in a..(U + 1), f u‖ ≤
      ‖∫ u in (0 : ℝ)..a, f u‖ + ‖∫ u in a..(U + 1), f u‖ := norm_add_le _ _
  rw [hsplit]
  have hDP : 0 ≤ D * u0 ^ (p + σ - 3 / 2) := mul_nonneg hD hP
  have hDQ : 0 ≤ D * (U + 1) ^ (σ + p - 6) := mul_nonneg hD hQ
  have hT : ‖(∫ u in (0 : ℝ)..a, f u) + ∫ u in a..(U + 1), f u‖ ≤
      cP p σ * (D * u0 ^ (p + σ - 3 / 2)) + 4 * c6 p σ * (D * (U + 1) ^ (σ + p - 6)) := by
    have s1 := hRI.trans hcv1
    have s2 : 4 * ‖H a‖ ≤ (4 * 4 ^ σ) * D * u0 ^ (p + σ - 3 / 2) :=
      (by linarith [hHa] : 4 * ‖H a‖ ≤ 4 * (D * a ^ σ * u0 ^ p)).trans hcv2
    have s3 := hRII.trans hcv3
    have s4 := hRIII.trans hcv4.le
    have s5 := hRIV.trans hcv5
    unfold cP c6
    linarith [hsum, hstepn, hGnorm, s1, s2, s3, s4, s5]
  calc _ ≤ cP p σ * (D * u0 ^ (p + σ - 3 / 2)) + 4 * c6 p σ * (D * (U + 1) ^ (σ + p - 6)) := hT
    _ ≤ (cP p σ + 4 * c6 p σ) * (D * u0 ^ (p + σ - 3 / 2)) +
          (cP p σ + 4 * c6 p σ) * (D * (U + 1) ^ (σ + p - 6)) := by
        have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hc6) hDP
        have h2 := mul_nonneg hcP hDQ
        linarith
    _ = _ := by ring

end MidRem

/-- info: 'FormalResearch.SignUncertainty.MidRem.mid_newton_rem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MidRem.mid_newton_rem

end FormalResearch.SignUncertainty
