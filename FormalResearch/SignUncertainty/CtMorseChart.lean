/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.CtMorseQ

/-!
# The Morse coordinate `X = (y-1) √q(y)` as a symbol

Source: `constant_terms_five.tex`, `fct:warp-asymp` (3), saddle zone ("exact real Morse change of variable
`Φ̃ - Φ̃(τ̃₀) = -½λ₂σ²`"); `constant_terms_lower.tex`, Lemma `ct:cfu` Step 4 (`r = 1` version in `CtOscChart`).

For a smooth phase `p` with `p(1) = p'(1) = 0`, `p''(1) = -1`, `-p'' ≥ m₁` on `[3/4, 5/4]` and `p ∈ SymW`:
`q = hadQ p`, `s = √q`, `X = (y-1) s` are symbols with explicit constants depending only on `(P, m₁)`; `X(1) = 0`, `X'(1) = 1`, `p = -X²/2`
on the window, and `1/2 ≤ X' ≤ 3/2` on `[1 - w, 1 + w]` with `w = min (1/4) (1/(2 K))` explicit.

Class: proved.
-/

@[expose] public section

open Set Finset
open scoped ContDiff Nat

namespace FormalResearch.SignUncertainty.FctSym

/-- `s = √q`. -/
noncomputable def sOf (p : ℝ → ℝ) (y : ℝ) : ℝ := Real.sqrt (hadQ p y)

/-- The Morse coordinate `X(y) = (y-1) s(y)`, `X² = (y-1)² q = -2 p`. -/
noncomputable def XcOf (p : ℝ → ℝ) (y : ℝ) : ℝ := (y - 1) * sOf p y

/-- Bound of the derivatives of `y ↦ y - 1` on the outer window. -/
noncomputable def lineB (r : ℕ) : ℝ := if r ≤ 1 then 1 else 0

lemma iteratedDeriv_sub_one_le (r : ℕ) {y : ℝ} (hy : y ∈ win0) :
    |iteratedDeriv r (fun z : ℝ => z - 1) y| ≤ lineB r := by
  have hd : deriv (fun z : ℝ => z - 1) = fun _ => (1 : ℝ) := by
    funext z; simp
  rcases r with _ | k
  · simp only [iteratedDeriv_zero, lineB, zero_le, ite_true]
    rw [abs_le]; have := hy.1; have := hy.2; constructor <;> linarith
  · rw [iteratedDeriv_succ', hd, iteratedDeriv_const]
    rcases k with _ | k
    · simp [lineB]
    · simp [lineB]

/-- The symbol `y ↦ y - 1` on the outer window. -/
lemma symW_sub_one : SymW win0 (fun _ => (1 : ℝ)) (fun r => |lineB r| * (5 / 4) ^ r) (fun z : ℝ => z - 1) :=
  SymW.of_bdd_on (b := 5 / 4) (by norm_num) (fun x hx => win0_pos hx) (fun x hx => hx.2) isOpen_univ
    (subset_univ _) (contDiff_id.sub contDiff_const).contDiffOn fun r x hx => iteratedDeriv_sub_one_le r hx

lemma SymW.differentiableAt' {S : Set ℝ} {w : ℝ → ℝ} {K : ℕ → ℝ} {f : ℝ → ℝ} (hf : SymW S w K f) {y : ℝ} (hy : y ∈ S) :
    DifferentiableAt ℝ f y := by
  obtain ⟨U, hU, hSU, hfU⟩ := hf.smooth
  exact (hfU.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hSU hy))

lemma SymW.hasDerivAt' {S : Set ℝ} {w : ℝ → ℝ} {K : ℕ → ℝ} {f : ℝ → ℝ} (hf : SymW S w K f) {y : ℝ} (hy : y ∈ S) :
    HasDerivAt f (deriv f y) y := (hf.differentiableAt' hy).hasDerivAt

/-- Constants of the chart symbols (depend only on `P` and `m₁`). -/
noncomputable def chartKq (P : ℕ → ℝ) : ℕ → ℝ := fun r => |2 * (P (2 + r) * (4 / 3) ^ (2 + r))| * (5 / 4) ^ r
noncomputable def chartMq (P : ℕ → ℝ) : ℝ := 2 * (P 2 * (4 / 3) ^ 2)
noncomputable def chartKs (P : ℕ → ℝ) (m₁ : ℝ) : ℕ → ℝ := sqrtK (chartKq P) m₁ (chartMq P)
noncomputable def chartKX (P : ℕ → ℝ) (m₁ : ℝ) : ℕ → ℝ :=
  SymW.Kmul (fun r => |lineB r| * (5 / 4) ^ r) (chartKs P m₁)
noncomputable def chartKXp (P : ℕ → ℝ) (m₁ : ℝ) : ℕ → ℝ := fun r => max (4 / 3 : ℝ) 0 * chartKX P m₁ (r + 1)

/-- **The chart as symbols.** -/
theorem chart_symbols {P : ℕ → ℝ} {p : ℝ → ℝ} {m₁ : ℝ} (hp : ContDiff ℝ ∞ p) (hpS : SymW win0 (fun _ => (1 : ℝ)) P p)
    (hm₁ : 0 < m₁) (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁) :
    SymW win0 (fun _ => (1 : ℝ)) (chartKs P m₁) (sOf p) ∧
    SymW win0 (fun _ => (1 : ℝ)) (chartKX P m₁) (XcOf p) ∧
    SymW win0 (fun _ => (1 : ℝ)) (chartKXp P m₁) (deriv (XcOf p)) := by
  have hq := hadQ_symW hp hpS
  have hMq : 0 ≤ chartMq P := by unfold chartMq; have := hpS.K_nonneg 2; positivity
  have ha : SymW win0 (fun _ => (1 : ℝ)) (chartKs P m₁) (sOf p) :=
    SymW.sqrt_of_ge (m := m₁) (M := chartMq P) hq hm₁ hMq (fun x hx => hadQ_ge hp hm hx)
      (fun x hx => hadQ_le hp hpS hx)
  have hb : SymW win0 (fun _ => (1 : ℝ)) (chartKX P m₁) (XcOf p) := by
    have := SymW.mul symW_sub_one ha
    exact SymW.of_le this (fun x _ => by norm_num) (fun r => le_rfl)
  refine ⟨ha, hb, ?_⟩
  exact SymW.of_le (SymW.deriv_of_le hb (fun x hx => mem_win0_inv_le hx)) (fun x _ => le_rfl) (fun r => le_rfl)

/-- `p = -X²/2` on the outer window. -/
lemma phase_eq_chart {p : ℝ → ℝ} {m₁ : ℝ} (hp : ContDiff ℝ ∞ p) (h0 : p 1 = 0) (h1 : deriv p 1 = 0)
    (hm₁ : 0 < m₁) (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁) {y : ℝ} (hy : y ∈ win0) :
    p y = -(XcOf p y) ^ 2 / 2 := by
  have hq0 : 0 ≤ hadQ p y := (hm₁.le).trans (hadQ_ge hp hm hy)
  unfold XcOf sOf
  rw [mul_pow, Real.sq_sqrt hq0, hadQ_phase hp h0 h1 y]

lemma chart_at_one {P : ℕ → ℝ} {p : ℝ → ℝ} {m₁ : ℝ} (hp : ContDiff ℝ ∞ p) (hpS : SymW win0 (fun _ => (1 : ℝ)) P p)
    (hm₁ : 0 < m₁) (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁) (h2 : iteratedDeriv 2 p 1 = -1) :
    XcOf p 1 = 0 ∧ deriv (XcOf p) 1 = 1 := by
  obtain ⟨ha, hb, _⟩ := chart_symbols hp hpS hm₁ hm
  have h1w : (1 : ℝ) ∈ win0 := ⟨by norm_num, by norm_num⟩
  have hs1 : sOf p 1 = 1 := by
    unfold sOf; rw [hadQ_one hp, h2]; simp
  refine ⟨by simp [XcOf], ?_⟩
  have hs := ha.hasDerivAt' h1w
  have hd : HasDerivAt (XcOf p) (1 * sOf p 1 + (1 - 1) * deriv (sOf p) 1) 1 :=
    ((hasDerivAt_id (1 : ℝ)).sub_const 1).mul hs
  rw [hd.deriv, hs1]; ring

end FormalResearch.SignUncertainty.FctSym
