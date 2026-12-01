/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarShoulder
public import FormalResearch.SignUncertainty.FctWarpFarPhase

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the half-line shoulder IBP for a half-line phase, any `r > 0`

`halfline_ibp`: for an amplitude `a` on `(0, ∞)` vanishing on `(0, r)` with the symbol bound of `warpEdgeAmp_symbol`, and a phase `P` given on `(r, ∞)` only
(`ContDiffOn (n+1)`, `κ u ≤ |P'|`, `|P^{(k+1)}| ≤ K_k edgeW^{-k} |P'|` there),
`‖∫_{(0,∞)} a e^{icP}‖ ≤ C A (c u)^{-n} (min r 1)^{1/2 - n}`.  For `r ≤ 1` this is `halfline_shoulder` for the even extension of `P`; for `r > 1` the
amplitude and phase are translated by `r - 1` (the symbol class only improves, since `edgeW = 1` on `[1, ∞)`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- Even extension of a half-line phase: smoothness on `{r < |τ|}`. -/
lemma evenExt_contDiffOn {P : ℝ → ℝ} {N : WithTop ℕ∞} {r : ℝ} (hr : 0 < r) (hP : ContDiffOn ℝ N P (Ioi r)) :
    ContDiffOn ℝ N (fun s : ℝ => if 0 ≤ s then P s else P (-s)) {τ : ℝ | r < |τ|} := by
  intro τ hτ
  have hτ' : r < |τ| := hτ
  have hτ0 : τ ≠ 0 := abs_pos.mp (lt_trans hr hτ')
  rcases lt_or_gt_of_ne hτ0 with hneg | hpos
  · have hev : (fun s : ℝ => if 0 ≤ s then P s else P (-s)) =ᶠ[𝓝 τ] fun s => P (-s) := by
      filter_upwards [isOpen_Iio.mem_nhds hneg] with s hs
      exact ite_eq_right_iff.mpr fun h => absurd (mem_Iio.mp hs) (not_lt_of_ge h)
    have hmem : -τ ∈ Ioi r := by
      rw [abs_of_neg hneg] at hτ'; exact hτ'
    have hcd_neg : ContDiffAt ℝ N (fun s => P (-s)) τ :=
      (hP.contDiffAt (isOpen_Ioi.mem_nhds hmem)).comp τ contDiff_neg.contDiffAt
    exact (hcd_neg.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : (fun s : ℝ => if 0 ≤ s then P s else P (-s)) =ᶠ[𝓝 τ] P := by
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
      exact ite_eq_left_iff.mpr fun h => absurd (mem_Ioi.mp hs).le h
    have hmem : τ ∈ Ioi r := by
      rw [abs_of_pos hpos] at hτ'; exact hτ'
    exact ((hP.contDiffAt (isOpen_Ioi.mem_nhds hmem)).congr_of_eventuallyEq hev).contDiffWithinAt

/-- The case `r ≤ 1`. -/
theorem halfline_ibp_le1 {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ) {K : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c u r A : ℝ} {a : ℝ → ℂ} {P : ℝ → ℝ},
      0 < c → 0 < u → 0 < r → r ≤ 1 → 0 ≤ A →
      ContDiffOn ℝ (n : ℕ) a (Ioi 0) →
      (∀ τ : ℝ, 0 < τ → τ < r → a τ = 0) →
      (∀ k ≤ n, ∀ τ : ℝ, r < τ →
        ‖iteratedDeriv k a τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) →
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) P (Ioi r) →
      (∀ τ : ℝ, r < τ → κ * u ≤ |deriv P τ|) →
      (∀ k, 1 ≤ k → k ≤ n → ∀ τ : ℝ, r < τ →
        |iteratedDeriv (k + 1) P τ| ≤ K k * edgeW τ ^ (-(k : ℤ)) * |deriv P τ|) →
      ‖∫ τ in Ioi (0 : ℝ), a τ * Complex.exp (Complex.I * ((c * P τ : ℝ) : ℂ))‖ ≤
        C * A * ((c * u) ^ n)⁻¹ * r ^ (1 / 2 - (n : ℝ)) := by
  obtain ⟨C, hC0, hsh⟩ := halfline_shoulder (n := n) hn hκ hK
  refine ⟨C, hC0, fun {c u r A a P} hc hu hr hr1 hA ha_cd ha_zero ha_bd hP_cd hP_lb hP_bd => ?_⟩
  set Φ : ℝ → ℝ := fun s => if 0 ≤ s then P s else P (-s) with hΦ
  have hw_abs : ∀ τ : ℝ, edgeW |τ| = edgeW τ := fun τ => by
    rcases le_or_gt 0 τ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, edgeW_neg]
  obtain ⟨-, hbd⟩ := hsh (c := c) (u := u) (r := r) (A := A) (a := a) (Φ := Φ) hc hu hr hr1 hA ha_cd ha_zero ha_bd
    (evenExt_contDiffOn hr hP_cd)
    (fun τ hτ => by
      have hτ0 : τ ≠ 0 := abs_pos.mp (lt_trans hr hτ)
      have := farEven_deriv_abs (P := P) 1 hτ0
      rw [iteratedDeriv_one, iteratedDeriv_one] at this
      rw [hΦ, this]; exact hP_lb |τ| hτ)
    (fun k hk1 hkn τ hτ => by
      have hτ0 : τ ≠ 0 := abs_pos.mp (lt_trans hr hτ)
      have h1 := farEven_deriv_abs (P := P) 1 hτ0
      rw [iteratedDeriv_one, iteratedDeriv_one] at h1
      have h2 := farEven_deriv_abs (P := P) (k + 1) hτ0
      rw [hΦ, h1, h2, ← hw_abs τ]
      exact hP_bd k hk1 hkn |τ| hτ)
  have hcongr : ∀ τ ∈ Ioi (0 : ℝ), a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) =
      a τ * Complex.exp (Complex.I * ((c * P τ : ℝ) : ℂ)) := fun τ hτ => by
    simp only [hΦ, (mem_Ioi.mp hτ).le, ite_true]
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact hbd

/-- Translation of the integral: if `f = 0` on `(0, d]`, `d ≥ 0`, then `∫_{(0,∞)} f(τ + d) = ∫_{(0,∞)} f`. -/
lemma setIntegral_Ioi_shift {f : ℝ → ℂ} {d : ℝ} (hd : 0 ≤ d) (hf : ∀ τ : ℝ, 0 < τ → τ ≤ d → f τ = 0) :
    ∫ τ in Ioi (0 : ℝ), f (τ + d) = ∫ τ in Ioi (0 : ℝ), f τ := by
  have hind : (Ioi (0 : ℝ)).indicator f = (Ioi d).indicator f := by
    ext τ
    by_cases h1 : 0 < τ
    · by_cases h2 : d < τ
      · simp [indicator, h1, h2]
      · simp [indicator, h1, h2, hf τ h1 (not_lt.mp h2)]
    · have h2 : ¬ d < τ := fun h => h1 (lt_of_le_of_lt hd h)
      simp [indicator, h1, h2]
  calc ∫ τ in Ioi (0 : ℝ), f (τ + d) = ∫ τ, (Ioi (0 : ℝ)).indicator (fun τ => f (τ + d)) τ :=
        (integral_indicator measurableSet_Ioi).symm
    _ = ∫ τ, (Ioi d).indicator f (τ + d) := by
        congr 1; ext τ; simp [indicator]
    _ = ∫ τ, (Ioi d).indicator f τ := integral_add_right_eq_self _ d
    _ = ∫ τ, (Ioi (0 : ℝ)).indicator f τ := by rw [hind]
    _ = ∫ τ in Ioi (0 : ℝ), f τ := integral_indicator measurableSet_Ioi

lemma edgeW_eq_one_of_one_le {τ : ℝ} (h : 1 ≤ τ) : edgeW τ = 1 := by
  have h1 : 1 ≤ edgeW τ := edgeW_ge_r le_rfl (by rw [abs_of_nonneg (by linarith only [h])]; exact h)
  exact le_antisymm (edgeW_le_one τ) h1

/-- The case `r ≥ 1`, by translation by `r - 1`. -/
theorem halfline_ibp_ge1 {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ) {K : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c u r A : ℝ} {a : ℝ → ℂ} {P : ℝ → ℝ},
      0 < c → 0 < u → 1 ≤ r → 0 ≤ A →
      ContDiffOn ℝ (n : ℕ) a (Ioi 0) →
      (∀ τ : ℝ, 0 < τ → τ < r → a τ = 0) →
      (∀ k ≤ n, ∀ τ : ℝ, r < τ →
        ‖iteratedDeriv k a τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) →
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) P (Ioi r) →
      (∀ τ : ℝ, r < τ → κ * u ≤ |deriv P τ|) →
      (∀ k, 1 ≤ k → k ≤ n → ∀ τ : ℝ, r < τ →
        |iteratedDeriv (k + 1) P τ| ≤ K k * edgeW τ ^ (-(k : ℤ)) * |deriv P τ|) →
      ‖∫ τ in Ioi (0 : ℝ), a τ * Complex.exp (Complex.I * ((c * P τ : ℝ) : ℂ))‖ ≤
        C * A * ((c * u) ^ n)⁻¹ := by
  obtain ⟨C, hC0, h⟩ := halfline_ibp_le1 (n := n) hn hκ hK
  refine ⟨C, hC0, fun {c u r A a P} hc hu hr hA ha_cd ha_zero ha_bd hP_cd hP_lb hP_bd => ?_⟩
  set d : ℝ := r - 1 with hd
  have hd0 : 0 ≤ d := by linarith only [hr]
  have hshift : ∀ τ : ℝ, 0 < τ → 0 < τ + d := fun τ hτ => by linarith only [hτ, hd0]
  have hbd := h (c := c) (u := u) (r := 1) (A := A) (a := fun τ => a (τ + d)) (P := fun τ => P (τ + d)) hc hu one_pos le_rfl hA
    (ha_cd.comp ((contDiffOn_id.add contDiffOn_const)) (fun τ hτ => hshift τ hτ))
    (fun τ hτ hτ1 => ha_zero (τ + d) (hshift τ hτ) (by rw [hd]; linarith only [hτ1]))
    (fun k hk τ hτ => by
      have hτ1 : 1 < τ := hτ
      have hτd : r < τ + d := by rw [hd]; linarith only [hτ1]
      rw [iteratedDeriv_comp_add_const]
      refine (ha_bd k hk (τ + d) hτd).trans ?_
      have e1 : edgeW (τ + d) = edgeW τ := by
        rw [edgeW_eq_one_of_one_le (by linarith only [hτ1, hd0]), edgeW_eq_one_of_one_le (by linarith only [hτ1])]
      rw [e1]
      have hτ0 : 0 < τ := by linarith only [hτ1]
      have e2 : (τ + d) ^ (-(1 / 2 : ℝ)) ≤ τ ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hτ0 (by linarith only [hd0]) (by norm_num)
      have e3 : (1 + (τ + d)) ^ (-2 : ℤ) ≤ (1 + τ) ^ (-2 : ℤ) := by
        have h2 : ∀ x : ℝ, x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := fun x => by simp [zpow_neg]
        rw [h2, h2]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith only [hτ0]) (by linarith only [hd0]) 2)
      have e4 : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ0.ne').le _
      have e5 : 0 ≤ (1 + (τ + d)) ^ (-2 : ℤ) := zpow_nonneg (by linarith only [hτ0, hd0]) _
      have e6 : 0 ≤ (τ + d) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith only [hτ0, hd0]) _
      have e7 : 0 ≤ τ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hτ0.le _
      have : (1 + τ + d) = 1 + (τ + d) := by ring
      calc A * edgeW τ ^ (-(k : ℤ)) * (τ + d) ^ (-(1 / 2 : ℝ)) * (1 + (τ + d)) ^ (-2 : ℤ)
          ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by
            apply mul_le_mul _ e3 e5 (by positivity)
            exact mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = _ := by rfl)
    (hP_cd.comp ((contDiffOn_id.add contDiffOn_const)) (fun τ hτ => by
      have hτ1 : 1 < τ := hτ
      show τ + d ∈ Set.Ioi r
      rw [Set.mem_Ioi, hd]; linarith only [hτ1]))
    (fun τ hτ => by
      have hτ1 : 1 < τ := hτ
      have hτd : r < τ + d := by rw [hd]; linarith only [hτ1]
      rw [deriv_comp_add_const]
      exact hP_lb (τ + d) hτd)
    (fun k hk1 hkn τ hτ => by
      have hτ1 : 1 < τ := hτ
      have hτd : r < τ + d := by rw [hd]; linarith only [hτ1]
      rw [iteratedDeriv_comp_add_const, deriv_comp_add_const]
      have e1 : edgeW (τ + d) = edgeW τ := by
        rw [edgeW_eq_one_of_one_le (by linarith only [hτ1, hd0]), edgeW_eq_one_of_one_le (by linarith only [hτ1])]
      rw [← e1]
      exact hP_bd k hk1 hkn (τ + d) hτd)
  have hint : ∫ τ in Ioi (0 : ℝ), a (τ + d) * Complex.exp (Complex.I * ((c * P (τ + d) : ℝ) : ℂ)) =
      ∫ τ in Ioi (0 : ℝ), a τ * Complex.exp (Complex.I * ((c * P τ : ℝ) : ℂ)) :=
    setIntegral_Ioi_shift (f := fun τ => a τ * Complex.exp (Complex.I * ((c * P τ : ℝ) : ℂ))) hd0
      (fun τ hτ hτd => by
        rw [ha_zero τ hτ (by rw [hd] at hτd; linarith only [hτd]), zero_mul])
  rw [← hint]
  simpa using hbd

/-- info: 'FormalResearch.SignUncertainty.halfline_ibp_le1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfline_ibp_le1

/-- info: 'FormalResearch.SignUncertainty.halfline_ibp_ge1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfline_ibp_ge1

end FormalResearch.SignUncertainty
