/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctEdgeIbp

/-!
# Far band `fct:warp-asymp` (4): the shoulder IBP on the half-line

`fct_edge_ibp_shoulder` (`fct:edge-ibp` (2)) is stated on all of `ℝ` for an amplitude vanishing on `|τ| < r`.
`halfline_shoulder` is the same estimate for an amplitude given on `(0, ∞)` only (vanishing on `(0, r)`),
extended by `0` to `τ ≤ 0`; the phase `Φ` is an arbitrary function on `ℝ` satisfying the phase hypotheses on
`{r < |τ|}` (in practice the even extension of a half-line phase).  The conclusion is for
`∫_{(0,∞)} a(τ) e^{icΦ(τ)} dτ`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- **Half-line shoulder IBP** (`fct:edge-ibp` (2) on `(0, ∞)`). -/
theorem halfline_shoulder {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ) {K : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c u r A : ℝ} {a : ℝ → ℂ} {Φ : ℝ → ℝ},
      0 < c → 0 < u → 0 < r → r ≤ 1 → 0 ≤ A →
      ContDiffOn ℝ (n : ℕ) a (Ioi 0) →
      (∀ τ : ℝ, 0 < τ → τ < r → a τ = 0) →
      (∀ k ≤ n, ∀ τ : ℝ, r < τ →
        ‖iteratedDeriv k a τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) →
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Φ {τ : ℝ | r < |τ|} →
      (∀ τ : ℝ, r < |τ| → κ * u ≤ |deriv Φ τ|) →
      (∀ k, 1 ≤ k → k ≤ n → ∀ τ : ℝ, r < |τ| →
        |iteratedDeriv (k + 1) Φ τ| ≤ K k * edgeW τ ^ (-(k : ℤ)) * |deriv Φ τ|) →
      IntegrableOn (fun τ : ℝ => a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ))) (Ioi 0) ∧
      ‖∫ τ in Ioi (0 : ℝ), a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ))‖ ≤
        C * A * ((c * u) ^ n)⁻¹ * r ^ (1 / 2 - (n : ℝ)) := by
  obtain ⟨C, hC0, hibp⟩ := fct_edge_ibp_shoulder (n := n) hn hκ hK
  refine ⟨C, hC0, fun {c u r A a Φ} hc hu hr hr1 hA ha_cd ha_zero ha_bd hΦ_cd hΦ_lb hΦ_bd => ?_⟩
  let b : ℝ → ℂ := fun τ => if 0 < τ then a τ else 0
  have hb_zero : ∀ τ : ℝ, |τ| < r → b τ = 0 := fun τ hτ => by
    by_cases hpos : 0 < τ
    · have h0 := ha_zero τ hpos (by rwa [abs_of_pos hpos] at hτ)
      simp only [b, hpos, ↓reduceIte, h0]
    · simp only [b, hpos, ↓reduceIte]
  have hb_cd : ContDiff ℝ (n : ℕ) b := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    rcases lt_or_ge τ r with hlt | hge
    · have hev : b =ᶠ[𝓝 τ] (0 : ℝ → ℂ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        by_cases hpos : 0 < s
        · exact hb_zero s (by rw [abs_of_pos hpos]; exact hs)
        · simp only [b, hpos, ↓reduceIte]; rfl
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
    · have hpos : 0 < τ := lt_of_lt_of_le hr hge
      have hev : b =ᶠ[𝓝 τ] a := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
        simp only [b, mem_Ioi.mp hs, ↓reduceIte]
      exact (ha_cd.contDiffAt (isOpen_Ioi.mem_nhds hpos)).congr_of_eventuallyEq hev
  have hb_bd : ∀ k ≤ n, ∀ τ : ℝ, r < |τ| →
      ‖iteratedDeriv k b τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * |τ| ^ (-(1 / 2 : ℝ)) * (1 + |τ|) ^ (-2 : ℤ) := by
    intro k hk τ hτ
    have hτ0 : τ ≠ 0 := abs_pos.mp (lt_trans hr hτ)
    rcases lt_or_gt_of_ne hτ0 with hneg | hpos
    · have hev : b =ᶠ[𝓝 τ] (0 : ℝ → ℂ) := by
        filter_upwards [isOpen_Iio.mem_nhds hneg] with s hs
        simp only [b, not_lt_of_gt hs, ↓reduceIte]; rfl
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero, norm_zero]
      have h1 : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ0).le _
      have h2 : 0 ≤ |τ| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
      have h3 : 0 ≤ (1 + |τ|) ^ (-2 : ℤ) := zpow_nonneg (by linarith only [abs_nonneg τ]) _
      positivity
    · have hev : b =ᶠ[𝓝 τ] a := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
        simp only [b, mem_Ioi.mp hs, ↓reduceIte]
      rw [hev.iteratedDeriv_eq k, abs_of_pos hpos]
      rw [abs_of_pos hpos] at hτ
      exact ha_bd k hk τ hτ
  obtain ⟨hint, hbd⟩ := hibp hc hu hr hr1 hA hb_cd hb_zero hb_bd hΦ_cd hΦ_lb hΦ_bd
  have hzero : ∀ τ ∈ (Ioi (0 : ℝ))ᶜ, b τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) = 0 := by
    intro τ hτ
    have : ¬ (0 < τ) := fun h => hτ h
    simp only [b, this, ↓reduceIte, zero_mul]
  have heq : ∫ τ in Ioi (0 : ℝ), b τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) =
      ∫ τ : ℝ, b τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  have hcongr : ∀ τ ∈ Ioi (0 : ℝ), b τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) =
      a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) := fun τ hτ => by
    simp only [b, mem_Ioi.mp hτ, ↓reduceIte]
  refine ⟨hint.integrableOn.congr_fun hcongr measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, heq]
  exact hbd

/-- info: 'FormalResearch.SignUncertainty.halfline_shoulder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfline_shoulder

end FormalResearch.SignUncertainty
