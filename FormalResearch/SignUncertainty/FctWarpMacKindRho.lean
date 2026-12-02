/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacAmpA
public import FormalResearch.SignUncertainty.FctEJCE

/-!
# The kernel modulus factor `kindRho` and the kind-indexed smooth amplitude profile `warpGK`

`kindRho kind` is the factor with `‖H₀(iτ)‖ = ‖H_*(iτ)‖ · kindRho kind τ` (`τ > 0`): `1` for `.star`, the CE/star modulus
ratio `ρ(τ) = cosh²(πτ/2)/cosh(πτ)` (`rhoCE`) for `.ce`.  It lets the star macroscopic-band amplitude calculus
(`warpG`, `zBar`, `ampPsi`, ...) transport to the CE kernel: `warpGK kind = warpG · kindRho kind` is the smooth profile of
`τ^{1/2} warpAmpScalK kind τ`.

Class: proved, no hypotheses.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The factor `‖H₀(iτ)‖ / ‖H_*(iτ)‖`: `1` (star), `ρ_CE` (CE). -/
noncomputable def kindRho : StripKernelChoice → ℝ → ℝ
  | .star => fun _ => 1
  | .ce => rhoCE

lemma kindRho_star : kindRho .star = fun _ => 1 := rfl
lemma kindRho_ce : kindRho .ce = rhoCE := rfl

lemma kindRho_zero (kind : StripKernelChoice) : kindRho kind 0 = 1 := by
  cases kind
  · rfl
  · simp [kindRho, rhoCE]

lemma kindRho_even (kind : StripKernelChoice) (t : ℝ) : kindRho kind (-t) = kindRho kind t := by
  cases kind
  · rfl
  · simp [kindRho, rhoCE, mul_neg, neg_div, Real.cosh_neg]

lemma kindRho_le_one (kind : StripKernelChoice) (t : ℝ) : kindRho kind t ≤ 1 := by
  cases kind
  · exact le_rfl
  · exact (abs_le.mp (rhoCE_abs_le_one t)).2

lemma kindRho_half_le (kind : StripKernelChoice) (t : ℝ) : 1 / 2 ≤ kindRho kind t := by
  cases kind
  · show (1 / 2 : ℝ) ≤ 1; norm_num
  · show 1 / 2 ≤ rhoCE t
    rw [rhoCE_eq_half_add]
    have : 0 ≤ rhoPhi (Real.exp (-π * t)) := by unfold rhoPhi; positivity
    linarith

lemma kindRho_pos (kind : StripKernelChoice) (t : ℝ) : 0 < kindRho kind t :=
  lt_of_lt_of_le (by norm_num) (kindRho_half_le kind t)

lemma kindRho_contDiff (kind : StripKernelChoice) : ContDiff ℝ ∞ (kindRho kind) := by
  cases kind
  · exact contDiff_const
  · exact rhoCE_contDiff

/-- `‖H₀(iτ)‖ = ‖H_*(iτ)‖ · kindRho kind τ` for `τ > 0`. -/
lemma norm_stripH0_eq_mul_kindRho (kind : StripKernelChoice) {τ : ℝ} (hτ : 0 < τ) :
    ‖stripH0 kind (Complex.I * (τ : ℂ))‖ = ‖uctHstar (Complex.I * (τ : ℂ))‖ * kindRho kind τ := by
  cases kind
  · exact (mul_one _).symm
  · exact norm_stripH0_ce_eq_star_mul_rhoCE hτ

lemma warpAmpScalK_eq_mul_kindRho (kind : StripKernelChoice) {τ : ℝ} (hτ : 0 < τ) :
    warpAmpScalK kind τ = warpAmpScal τ * kindRho kind τ := by
  unfold warpAmpScalK warpAmpScal
  rw [norm_stripH0_eq_mul_kindRho kind hτ]
  ring

/-- `kindRho kind` is a symbol of order `0` on `(0, ∞)`. -/
lemma kindRho_symW (kind : StripKernelChoice) :
    ∃ K : ℕ → ℝ, SymW (Ioi (0 : ℝ)) (fun _ => 1) K (kindRho kind) := by
  cases kind
  · obtain ⟨K, hK⟩ : ∃ K : ℕ → ℝ, SymW (Ioi (0 : ℝ)) (fun _ => |(1 : ℝ)|) K (fun _ => (1 : ℝ)) :=
      ⟨_, SymW.const (fun x hx => hx) 1⟩
    exact ⟨K, by simpa [kindRho_star] using hK⟩
  · exact rhoCE_symW_Ioi

/-- `kindRho kind - 1 ∈ SymW (0, 1/8] (t²)`. -/
lemma kindRho_sub_one_symW (kind : StripKernelChoice) :
    ∃ K : ℕ → ℝ, SymW (Ioc (0 : ℝ) (1 / 8)) (fun t => t ^ 2) K (fun t => kindRho kind t - 1) := by
  obtain ⟨K, hK⟩ := even_sub_symW (f := kindRho kind)
    ((kindRho_contDiff kind).contDiffOn.mono (subset_univ _)) (fun t _ => kindRho_even kind t)
  exact ⟨K, by simpa [kindRho_zero] using hK⟩

/-- `kindRho kind` is globally Lipschitz. -/
lemma kindRho_lip (kind : StripKernelChoice) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, |kindRho kind x - kindRho kind y| ≤ L * |x - y| := by
  cases kind
  · exact ⟨0, le_rfl, fun x y => by simp [kindRho]⟩
  · obtain ⟨B, hB⟩ := rhoCE_iteratedDeriv_bdd 1
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
    refine ⟨B, hB0, fun x y => ?_⟩
    have hdiff : ∀ t ∈ (univ : Set ℝ), DifferentiableAt ℝ rhoCE t := fun t _ =>
      (rhoCE_contDiff.differentiable (by simp)) t
    have hder : ∀ t ∈ (univ : Set ℝ), ‖deriv rhoCE t‖ ≤ B := fun t _ => by
      have := hB t
      rwa [iteratedDeriv_one, ← Real.norm_eq_abs] at this
    have := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hder convex_univ (mem_univ y) (mem_univ x)
    simpa [kindRho, Real.norm_eq_abs] using this

/-- The kind-indexed smooth amplitude profile `warpG · kindRho` (`.star`: `warpG`). -/
noncomputable def warpGK (kind : StripKernelChoice) (t : ℝ) : ℝ := warpG t * kindRho kind t

lemma warpGK_star (t : ℝ) : warpGK .star t = warpG t := mul_one _

lemma warpGK_zero (kind : StripKernelChoice) : warpGK kind 0 = π ^ 2 / 12 := by
  rw [warpGK, kindRho_zero, mul_one, warpG_zero]

lemma contDiffOn_warpGK (kind : StripKernelChoice) : ContDiffOn ℝ ∞ (warpGK kind) (Ioo 0 (1 / 4)) :=
  ((contDiffOn_warpG.mono (fun x (hx : x ∈ Ioo (0 : ℝ) (1 / 4)) => ⟨by linarith [hx.1], hx.2⟩)).mul
    (kindRho_contDiff kind).contDiffOn)

/-- Moving a constant factor of the weight into the constants. -/
lemma symW_unscale_w {S : Set ℝ} {w : ℝ → ℝ} {K : ℕ → ℝ} {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : SymW S (fun x => a * w x) K f) (hw : ∀ x ∈ S, 0 ≤ w x) : SymW S w (fun r => a * K r) f where
  pos := h.pos
  smooth := h.smooth
  K_nonneg := fun r => mul_nonneg ha (h.K_nonneg r)
  w_nonneg := hw
  bound := fun r x hx => by
    have := h.bound r x hx
    calc _ ≤ K r * (a * w x) * (x ^ r)⁻¹ := this
      _ = a * K r * w x * (x ^ r)⁻¹ := by ring

/-- `warpGK kind - π²/12 ∈ SymW (0, 1/8] (t²)`. -/
lemma warpGK_sub_symW (kind : StripKernelChoice) :
    ∃ K : ℕ → ℝ, SymW (Ioc (0 : ℝ) (1 / 8)) (fun t => t ^ 2) K (fun t => warpGK kind t - π ^ 2 / 12) := by
  obtain ⟨Kw, hKw⟩ := warpG_sub_symW
  obtain ⟨Kr, hKr⟩ := kindRho_symW kind
  obtain ⟨Kr1, hKr1⟩ := kindRho_sub_one_symW kind
  have h1 := hKw.mul (hKr.mono_set (S' := Ioc (0 : ℝ) (1 / 8)) (fun x hx => hx.1))
  have h2 := hKr1.smul (π ^ 2 / 12)
  have hW : ∀ x ∈ Ioc (0 : ℝ) (1 / 8), (1 + |π ^ 2 / 12|) * x ^ 2 = x ^ 2 + |π ^ 2 / 12| * x ^ 2 := fun x _ => by ring
  have h3 := (h1.of_le (w' := fun t => (1 + |π ^ 2 / 12|) * t ^ 2) (fun x hx => by
      have := sq_nonneg x; show x ^ 2 * 1 ≤ _; nlinarith [abs_nonneg (π ^ 2 / 12)]) (fun r => le_rfl)).add
    (h2.of_le (w' := fun t => (1 + |π ^ 2 / 12|) * t ^ 2) (fun x hx => by
      have := sq_nonneg x; nlinarith) (fun r => le_rfl))
  have h4 := symW_unscale_w (a := 1 + |π ^ 2 / 12|) (w := fun t => t ^ 2) (by positivity) h3
    (fun x _ => sq_nonneg x)
  exact ⟨_, h4.congr (U := univ) isOpen_univ (subset_univ _) (fun x _ => by
    simp only [warpGK]; ring)⟩

end FormalResearch.SignUncertainty
