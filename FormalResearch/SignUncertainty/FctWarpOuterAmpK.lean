/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctKernelRho
public import FormalResearch.SignUncertainty.FctWarpOuterBase
public import FormalResearch.SignUncertainty.FctCompDTargets
public import FormalResearch.SignUncertainty.FctCompDPart2a
public import FormalResearch.SignUncertainty.UctSeedEdgeKW

/-!
# Kind-indexed outer amplitude `warpAmpScalK` (Paper I, `fct:main-ce`)

* `warpAmpScalK kind τ := m(τ) ‖H₀(iτ)‖ / √((6/π²) m'(τ))`, with `H₀ = stripH0 kind`.
* `warpAmpScalK_star`: `warpAmpScalK .star = warpAmpScal` (definitional).
* `warpAmpScalK_ce_eq`: for `τ > 0`, `warpAmpScalK .ce τ = warpAmpScal τ * rhoCE τ`
  (the factorisation `|H_CE(iτ)| = |H_*(iτ)| · ρ(τ)` of `FctKernelRho`).
* `warpAmpScalK_ce_edge_bounds`, `warpAmpScalK_ce_tau_edge_bounds`: the edge bounds of the star
  amplitude (and of `t · amplitude`) transported to `.ce` by the Leibniz rule with `ρ`.
* `warpAmpScalK_ce_symW_Ioc`, `warpAmpScalK_ce_symW_Ici`: the `SymW` bounds on the two pieces.

Class: proved, no hypotheses.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctCompD

/-- The kind-indexed outer amplitude `m(τ) ‖H₀(iτ)‖ / √((6/π²) m'(τ))`. Star: `warpAmpScal`. -/
noncomputable def warpAmpScalK (kind : StripKernelChoice) (τ : ℝ) : ℝ :=
  uctM τ * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ / Real.sqrt (6 / π ^ 2 * uctMderiv τ)

lemma warpAmpScalK_star (τ : ℝ) : warpAmpScalK .star τ = warpAmpScal τ := rfl

/-- `|H_CE(iτ)| = |H_*(iτ)| · ρ(τ)` for `τ > 0`. -/
lemma norm_stripH0_ce_eq_star_mul_rhoCE {τ : ℝ} (hτ : 0 < τ) :
    ‖stripH0 .ce (Complex.I * (τ : ℂ))‖ = ‖stripH0 .star (Complex.I * (τ : ℂ))‖ * rhoCE τ := by
  have hcomm : Complex.I * (τ : ℂ) = (τ : ℂ) * Complex.I := mul_comm _ _
  have hstar : ‖stripH0 .star (Complex.I * (τ : ℂ))‖ = π ^ 2 * Real.cosh (π * τ) / Real.sinh (π * τ) ^ 2 :=
    norm_uctHstar_edge hτ
  rw [hcomm, norm_stripH0_ce_imag hτ, ← hcomm, hstar]
  unfold rhoCE
  have hsh : Real.sinh (π * τ) = 2 * Real.sinh (π * τ / 2) * Real.cosh (π * τ / 2) := by
    rw [← Real.sinh_two_mul]; congr 1; ring
  have hs : 0 < Real.sinh (π * τ / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hc : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
  have hch : 0 < Real.cosh (π * τ) := Real.cosh_pos _
  rw [hsh]
  field_simp
  ring

/-- For `τ > 0`, the CE amplitude is the star amplitude times `ρ`. -/
lemma warpAmpScalK_ce_eq {τ : ℝ} (hτ : 0 < τ) : warpAmpScalK .ce τ = warpAmpScal τ * rhoCE τ := by
  unfold warpAmpScalK warpAmpScal
  rw [norm_stripH0_ce_eq_star_mul_rhoCE hτ]
  rw [show stripH0 .star (Complex.I * (τ : ℂ)) = uctHstar (Complex.I * (τ : ℂ)) from rfl]
  ring

/-- The edge bound of `warpAmpScalK .ce`, from the star bound and the Leibniz rule with `ρ`. -/
lemma warpAmpScalK_ce_edge_bounds (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
      |iteratedDeriv k (warpAmpScalK .ce) τ| ≤
        C * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) * edgeW τ ^ (-(k : ℤ)) := by
  obtain ⟨C0, hC0, hstar⟩ := warpAmpScal_edge_bounds n
  have hf_cd : ContDiffOn ℝ n warpAmpScal (Ioi 0) := (contDiffOn_warpAmpScal.of_le (by exact_mod_cast le_top))
  obtain ⟨C, hC, hmul⟩ := iteratedDeriv_mul_rhoCE_edge (S := Ioi 0) isOpen_Ioi
    (fun τ hτ => hτ) (f := warpAmpScal) (wf := fun τ => τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ))
    (Cf := fun _ => C0) hf_cd
    (fun τ hτ => mul_nonneg (Real.rpow_nonneg hτ.le _) (zpow_nonneg (by linarith [show (0 : ℝ) < τ from hτ]) _))
    (fun _ _ => hC0)
    (fun k hk τ hτ => by
      have := hstar k hk τ hτ
      calc |iteratedDeriv k warpAmpScal τ| ≤ C0 * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) * edgeW τ ^ (-(k : ℤ)) := this
        _ = C0 * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ)) := by ring)
  refine ⟨C, hC, fun k hk τ hτ => ?_⟩
  have hev : warpAmpScalK .ce =ᶠ[nhds τ] fun t => warpAmpScal t * rhoCE t :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hτ) (fun t ht => warpAmpScalK_ce_eq ht)
  rw [hev.iteratedDeriv_eq k]
  have := hmul k hk τ hτ
  calc |iteratedDeriv k (fun t => warpAmpScal t * rhoCE t) τ|
      ≤ C * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ)) := this
    _ = C * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) * edgeW τ ^ (-(k : ℤ)) := by ring

/-- `SymW` on `(0, 1/8]` for the CE amplitude: the star bound times the weight-one bound of `ρ`. -/
lemma warpAmpScalK_ce_symW_Ioc : ∃ K : ℕ → ℝ,
    SymW (Ioc (0 : ℝ) (1 / 8)) (fun τ => τ ^ (-(1 / 2 : ℝ))) K (fun τ => warpAmpScal τ * rhoCE τ) := by
  obtain ⟨K1, h1⟩ := warpAmpScal_Ioc_symW
  obtain ⟨K2, h2⟩ := rhoCE_symW_Ioi
  have hρ := h2.mono_set (S' := Ioc (0 : ℝ) (1 / 8)) (fun x hx => hx.1)
  exact ⟨_, (h1.mul hρ).of_le (fun x _ => (mul_one _).le) (fun r => le_rfl)⟩

/-- `SymW` on `[1/8, ∞)` for the CE amplitude: the star bound times the weight-one bound of `ρ`. -/
lemma warpAmpScalK_ce_symW_Ici : ∃ K : ℕ → ℝ,
    SymW (Ici (1 / 8 : ℝ)) (fun τ => Real.exp (-(π / 4 * τ))) K (fun τ => warpAmpScal τ * rhoCE τ) := by
  obtain ⟨K1, h1⟩ := warpAmpScal_Ici_symW
  obtain ⟨K2, h2⟩ := rhoCE_symW_Ioi
  have hρ := h2.mono_set (S' := Ici (1 / 8 : ℝ))
    (fun x hx => lt_of_lt_of_le (by norm_num) (show (1 / 8 : ℝ) ≤ x from hx))
  exact ⟨_, (h1.mul hρ).of_le (fun x _ => (mul_one _).le) (fun r => le_rfl)⟩

/-- Edge bound of `t · warpAmpScalK .ce t` (the `tau_mul` form of the star bound, times `ρ`). -/
lemma warpAmpScalK_ce_tau_edge_bounds (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
      |iteratedDeriv k (fun t => t * warpAmpScal t * rhoCE t) τ| ≤
        C * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) * edgeW τ ^ (-(k : ℤ)) := by
  obtain ⟨C0, hC0, hstar⟩ := tau_mul_warpAmpScal_edge_bounds n
  have hf_cd : ContDiffOn ℝ n (fun t => t * warpAmpScal t) (Ioi 0) :=
    (contDiffOn_id.mul contDiffOn_warpAmpScal).of_le (by exact_mod_cast le_top)
  obtain ⟨C, hC, hmul⟩ := iteratedDeriv_mul_rhoCE_edge (S := Ioi 0) isOpen_Ioi (fun τ hτ => hτ)
    (f := fun t => t * warpAmpScal t) (wf := fun τ => τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ))
    (Cf := fun _ => C0) hf_cd
    (fun τ hτ => mul_nonneg (Real.rpow_nonneg hτ.le _) (zpow_nonneg (by linarith [show (0 : ℝ) < τ from hτ]) _))
    (fun _ _ => hC0)
    (fun k hk τ hτ => by
      have := hstar k hk τ hτ
      calc |iteratedDeriv k (fun t => t * warpAmpScal t) τ|
          ≤ C0 * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) * edgeW τ ^ (-(k : ℤ)) := this
        _ = C0 * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ)) := by ring)
  refine ⟨C, hC, fun k hk τ hτ => ?_⟩
  have := hmul k hk τ hτ
  calc |iteratedDeriv k (fun t => t * warpAmpScal t * rhoCE t) τ|
      ≤ C * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ)) := this
    _ = C * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) * edgeW τ ^ (-(k : ℤ)) := by ring

lemma warpAmpScalK_star_fun : warpAmpScalK .star = warpAmpScal := funext fun _ => rfl

/-- Smoothness of the kind-indexed amplitude on `(0, ∞)`. -/
lemma contDiffOn_warpAmpScalK (kind : StripKernelChoice) : ContDiffOn ℝ ∞ (warpAmpScalK kind) (Ioi 0) := by
  cases kind with
  | star => rw [warpAmpScalK_star_fun]; exact contDiffOn_warpAmpScal
  | ce =>
    exact ((contDiffOn_warpAmpScal).mul rhoCE_contDiff.contDiffOn).congr (fun τ hτ => warpAmpScalK_ce_eq hτ)

/-- Edge bound of the kind-indexed amplitude (star: `warpAmpScal_edge_bounds`; CE: Leibniz with `ρ`). -/
lemma warpAmpScalK_edge_bounds (kind : StripKernelChoice) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
      |iteratedDeriv k (warpAmpScalK kind) τ| ≤
        C * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) * edgeW τ ^ (-(k : ℤ)) := by
  cases kind with
  | star => rw [warpAmpScalK_star_fun]; exact warpAmpScal_edge_bounds n
  | ce => exact warpAmpScalK_ce_edge_bounds n

/-- Edge bound of `t · warpAmpScalK kind t` (star: `tau_mul_warpAmpScal_edge_bounds`; CE: Leibniz). -/
lemma tau_mul_warpAmpScalK_edge_bounds (kind : StripKernelChoice) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
      |iteratedDeriv k (fun t => t * warpAmpScalK kind t) τ| ≤
        C * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) * edgeW τ ^ (-(k : ℤ)) := by
  cases kind with
  | star => rw [warpAmpScalK_star_fun]; exact tau_mul_warpAmpScal_edge_bounds n
  | ce =>
    obtain ⟨C, hC, h⟩ := warpAmpScalK_ce_tau_edge_bounds n
    refine ⟨C, hC, fun k hk τ hτ => ?_⟩
    have hev : (fun t => t * warpAmpScalK .ce t) =ᶠ[nhds τ] fun t => t * warpAmpScal t * rhoCE t :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hτ)
        (fun t ht => by simp only [warpAmpScalK_ce_eq (show (0 : ℝ) < t from ht)]; ring)
    rw [hev.iteratedDeriv_eq k]
    exact h k hk τ hτ

/-- `SymW` on `(0, 1/8]` of the kind-indexed amplitude. -/
lemma warpAmpScalK_symW_Ioc (kind : StripKernelChoice) : ∃ K : ℕ → ℝ,
    SymW (Ioc (0 : ℝ) (1 / 8)) (fun τ => τ ^ (-(1 / 2 : ℝ))) K (warpAmpScalK kind) := by
  cases kind with
  | star => rw [warpAmpScalK_star_fun]; exact warpAmpScal_Ioc_symW
  | ce =>
    obtain ⟨K, h⟩ := warpAmpScalK_ce_symW_Ioc
    exact ⟨K, h.congr (U := Ioi 0) isOpen_Ioi (fun x hx => hx.1)
      (fun x hx => (warpAmpScalK_ce_eq hx).symm)⟩

/-- `SymW` on `[1/8, ∞)` of the kind-indexed amplitude. -/
lemma warpAmpScalK_symW_Ici (kind : StripKernelChoice) : ∃ K : ℕ → ℝ,
    SymW (Ici (1 / 8 : ℝ)) (fun τ => Real.exp (-(π / 4 * τ))) K (warpAmpScalK kind) := by
  cases kind with
  | star => rw [warpAmpScalK_star_fun]; exact warpAmpScal_Ici_symW
  | ce =>
    obtain ⟨K, h⟩ := warpAmpScalK_ce_symW_Ici
    exact ⟨K, h.congr (U := Ioi 0) isOpen_Ioi
      (fun x hx => lt_of_lt_of_le (by norm_num) (show (1 / 8 : ℝ) ≤ x from hx))
      (fun x hx => (warpAmpScalK_ce_eq hx).symm)⟩

/-- info: 'FormalResearch.SignUncertainty.warpAmpScalK_ce_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms warpAmpScalK_ce_eq

/-- info: 'FormalResearch.SignUncertainty.warpAmpScalK_ce_edge_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms warpAmpScalK_ce_edge_bounds

/-- info: 'FormalResearch.SignUncertainty.warpAmpScalK_ce_tau_edge_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms warpAmpScalK_ce_tau_edge_bounds

/-- info: 'FormalResearch.SignUncertainty.warpAmpScalK_ce_symW_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms warpAmpScalK_ce_symW_Ioc

/-- info: 'FormalResearch.SignUncertainty.warpAmpScalK_ce_symW_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms warpAmpScalK_ce_symW_Ici

/-- info: 'FormalResearch.SignUncertainty.warpAmpScalK_star_fun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms warpAmpScalK_star_fun

/-- info: 'FormalResearch.SignUncertainty.contDiffOn_warpAmpScalK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_warpAmpScalK

/-- info: 'FormalResearch.SignUncertainty.warpAmpScalK_edge_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms warpAmpScalK_edge_bounds

/-- info: 'FormalResearch.SignUncertainty.tau_mul_warpAmpScalK_edge_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tau_mul_warpAmpScalK_edge_bounds

/-- info: 'FormalResearch.SignUncertainty.warpAmpScalK_symW_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms warpAmpScalK_symW_Ioc

/-- info: 'FormalResearch.SignUncertainty.warpAmpScalK_symW_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms warpAmpScalK_symW_Ici

end FormalResearch.SignUncertainty
