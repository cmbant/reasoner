/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.CtMorseInv

/-!
# The pulled-back amplitude `B = (g/X') ∘ T` and its jets

Source: `constant_terms_five.tex`, `fct:warp-asymp` (3), saddle zone ("the pulled-back amplitude `Ã(t(s)) t'(s)`",
"`C^{2r}` jets of the pulled-back amplitude"); `constant_terms_lower.tex`, `ct:cfu` Step 4.

For the chart `X = XcOf p` with inverse `T` on `(-w/2, w/2)` and a symbol amplitude `g`, `B(Z) = (g/X')(T Z)` satisfies
`B^{(j)}(Z) = (D^j (g/X'))(T Z)` with `D h = h'/X'`, hence `|B^{(j)}| ≤ K_j` with `K_j` depending only on `(P, m₁, K_g)`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Nat

namespace FormalResearch.SignUncertainty.FctSym

/-- The window `[1 - w, 1 + w]` of the chart. -/
def chartWin (w : ℝ) : Set ℝ := Icc (1 - w) (1 + w)

/-- Constants of the amplitude quotient `G = g/X'`. -/
noncomputable def chartKG (P : ℕ → ℝ) (m₁ : ℝ) (Kg : ℕ → ℝ) : ℕ → ℝ :=
  SymW.Kmul Kg (compK (1 / 2 : ℝ)⁻¹ (fun j => (j ! : ℝ) / (1 / 2 : ℝ) ^ (j + 1)) (fun k => chartKXp P m₁ (k + 1)) 1)

/-- Constants of `B^{(j)}`: `K_j = (D^j G)` bound at order `0`. -/
noncomputable def chartKB (P : ℕ → ℝ) (m₁ : ℝ) (Kg : ℕ → ℝ) (j : ℕ) : ℝ :=
  dopIterK (chartKG P m₁ Kg) (chartKXp P m₁) (1 / 2) (4 / 3) j 0

theorem symW_G {P : ℕ → ℝ} {p : ℝ → ℝ} {m₁ : ℝ} {g : ℝ → ℝ} {Kg : ℕ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) (hm₁ : 0 < m₁) (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁)
    (h2 : iteratedDeriv 2 p 1 = -1) (hg : SymW win0 (fun _ => (1 : ℝ)) Kg g) :
    SymW (chartWin (chartW P m₁)) (fun _ => (1 : ℝ)) (chartKG P m₁ Kg) (fun y => g y / deriv (XcOf p) y) := by
  obtain ⟨_, _, hXp⟩ := chart_symbols hp hpS hm₁ hm
  have hsub : chartWin (chartW P m₁) ⊆ win0 := Icc_sub_win0 (chartW_le_quarter P m₁)
  have hXp' := hXp.mono_set hsub
  have hg' := hg.mono_set hsub
  have hinv := SymW.inv hXp' (c := 1 / 2) (by norm_num) (fun y hy => (chart_deriv_bounds hp hpS hm₁ hm h2 hy).1)
  have h3 := SymW.mul hg' hinv
  have h4 := SymW.of_le (w' := fun _ => (1 : ℝ)) h3 (fun x _ => by norm_num) (fun r => le_rfl)
  have hfun : (fun y => g y / deriv (XcOf p) y) = fun y => g y * (deriv (XcOf p) y)⁻¹ := by
    funext y; simp [div_eq_mul_inv]
  rw [hfun]
  exact h4

lemma chartWin_sub_win0 (P : ℕ → ℝ) (m₁ : ℝ) : chartWin (chartW P m₁) ⊆ win0 :=
  Icc_sub_win0 (chartW_le_quarter P m₁)

lemma Ioo_sub_chartWin (w : ℝ) : Ioo (1 - w) (1 + w) ⊆ chartWin w := fun _y hy => ⟨hy.1.le, hy.2.le⟩

/-- **Jets of the pulled-back amplitude.**  For `B(Z) = (g/X')(T Z)`: `B^{(j)}(Z) = (D^j (g/X'))(T Z)`, bounded by `K_j`. -/
theorem chart_B_jets {P : ℕ → ℝ} {p : ℝ → ℝ} {m₁ : ℝ} {g : ℝ → ℝ} {Kg : ℕ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) (hm₁ : 0 < m₁) (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁)
    (h2 : iteratedDeriv 2 p 1 = -1) (hg : SymW win0 (fun _ => (1 : ℝ)) Kg g) {T : ℝ → ℝ}
    (hT1 : ∀ Z ∈ Ioo (-(chartW P m₁ / 2)) (chartW P m₁ / 2), T Z ∈ Ioo (1 - chartW P m₁) (1 + chartW P m₁))
    (hT3 : ∀ Z ∈ Ioo (-(chartW P m₁ / 2)) (chartW P m₁ / 2), HasDerivAt T (deriv (XcOf p) (T Z))⁻¹ Z) (j : ℕ) :
    ∀ Z ∈ Ioo (-(chartW P m₁ / 2)) (chartW P m₁ / 2),
      iteratedDeriv j (fun Z => (fun y => g y / deriv (XcOf p) y) (T Z)) Z =
        ((Dop (deriv (XcOf p)))^[j] (fun y => g y / deriv (XcOf p) y)) (T Z) ∧
      ‖iteratedDeriv j (fun Z => (fun y => g y / deriv (XcOf p) y) (T Z)) Z‖ ≤ chartKB P m₁ Kg j := by
  obtain ⟨_, _, hXp⟩ := chart_symbols hp hpS hm₁ hm
  have hXp' := hXp.mono_set (chartWin_sub_win0 P m₁)
  have hG := symW_G hp hpS hm₁ hm h2 hg
  have hmX : ∀ y ∈ chartWin (chartW P m₁), (1 / 2 : ℝ) ≤ deriv (XcOf p) y :=
    fun y hy => (chart_deriv_bounds hp hpS hm₁ hm h2 hy).1
  have hB : ∀ y ∈ chartWin (chartW P m₁), y⁻¹ ≤ 4 / 3 := fun y hy => mem_win0_inv_le (chartWin_sub_win0 P m₁ hy)
  have hHj : ∀ j, SymW (chartWin (chartW P m₁)) (fun _ => (1 : ℝ)) (dopIterK (chartKG P m₁ Kg) (chartKXp P m₁) (1 / 2) (4 / 3) j)
      ((Dop (deriv (XcOf p)))^[j] (fun y => g y / deriv (XcOf p) y)) := fun j =>
    SymW.dop_iterate hG hXp' (by norm_num) hmX hB j
  set w := chartW P m₁ with hw
  have hmem : ∀ Z ∈ Ioo (-(w / 2)) (w / 2), T Z ∈ chartWin w := fun Z hZ => Ioo_sub_chartWin w (hT1 Z hZ)
  have hid : ∀ j, ∀ Z ∈ Ioo (-(w / 2)) (w / 2),
      iteratedDeriv j (fun Z => (fun y => g y / deriv (XcOf p) y) (T Z)) Z =
        ((Dop (deriv (XcOf p)))^[j] (fun y => g y / deriv (XcOf p) y)) (T Z) := by
    intro j
    induction j with
    | zero => intro Z hZ; simp
    | succ j ih =>
      intro Z hZ
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j (fun Z => (fun y => g y / deriv (XcOf p) y) (T Z)) =ᶠ[𝓝 Z]
          fun Z => ((Dop (deriv (XcOf p)))^[j] (fun y => g y / deriv (XcOf p) y)) (T Z) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hZ.1 hZ.2) fun Z' hZ' => ih Z' hZ'
      rw [hev.deriv_eq]
      have hd := ((hHj j).differentiableAt' (hmem Z hZ)).hasDerivAt.comp Z (hT3 Z hZ)
      have hd' := hd.deriv
      simp only [Function.comp_def] at hd'
      rw [hd', Function.iterate_succ_apply']
      simp [Dop, div_eq_mul_inv]
  intro Z hZ
  refine ⟨hid j Z hZ, ?_⟩
  rw [hid j Z hZ, Real.norm_eq_abs]
  have := (hHj j).bound 0 (T Z) (hmem Z hZ)
  simpa [chartKB] using this

end FormalResearch.SignUncertainty.FctSym
