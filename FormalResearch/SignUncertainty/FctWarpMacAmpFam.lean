/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarAmp

/-!
# Edge-amplitude families for the macroscopic band (`fct:warp-asymp` (3))

`EdgeAmpFamily kind n adm amp`: the family `amp K4 c L1 α : ℝ → ℂ` of edge amplitudes, for the admissible parameters `adm K4 c L1 α` (for the concrete amplitude every parameter; for `ĥ` the zero pair of the datum), has the all-order symbol bound of `fct:edge-ibp` (2)
(`C^n` on `τ > 0`, `‖∂^k a(τ)‖ ≤ A edgeW(τ)^{-k} τ^{-1/2}(1+τ)^{-2}`) uniformly on the standard size window of the zero pair
`(L₁, α)` for the kernel `kind`.  It is the only property of the amplitude used by the right piece `macRight` and the other
amplitude-agnostic pieces of the macroscopic band.  `warpEdgeAmp_symbolK` is the statement that the concrete edge amplitude
`concreteEdgeAmpK kind` is such a family; `hhatMacAmp_symbol_ce` gives the family for the `ĥ` amplitude.

Class: proved.
-/

@[expose] public section

open Set
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- The edge-amplitude family `amp K4 c L1 α` has the all-order symbol bound of order `n` on the standard window. -/
def EdgeAmpFamily (kind : StripKernelChoice) (n : ℕ) (adm : ℝ → ℝ → ℝ → ℝ → Prop) (amp : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ A c₀ : ℝ, 0 ≤ A ∧ 16 ≤ c₀ ∧ ∀ {K4 c L1 α : ℝ}, adm K4 c L1 α → 1 ≤ K4 → c₀ ≤ c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
    |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    ContDiffOn ℝ n (amp K4 c L1 α) (Ioi 0) ∧
    ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
      ‖iteratedDeriv k (amp K4 c L1 α) τ‖ ≤
        A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)

/-- A family with the symbol bound of order `n` has the bound of every smaller order. -/
theorem EdgeAmpFamily.mono {kind : StripKernelChoice} {m n : ℕ} {adm : ℝ → ℝ → ℝ → ℝ → Prop}
    {amp : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ} (hmn : m ≤ n)
    (h : EdgeAmpFamily kind n adm amp) : EdgeAmpFamily kind m adm amp := by
  obtain ⟨A, c₀, hA, hc, H⟩ := h
  refine ⟨A, c₀, hA, hc, fun {K4 c L1 α} h0 h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨hcd, hb⟩ := H h0 h1 h2 h3 h4 h5 h6
  exact ⟨hcd.of_le (by exact_mod_cast hmn), fun k hk τ hτ => hb k (hk.trans hmn) τ hτ⟩

/-- The concrete edge amplitude is an edge-amplitude family. -/
theorem edgeAmpFamily_concrete (kind : StripKernelChoice) (n : ℕ) :
    EdgeAmpFamily kind n (fun _ _ _ _ => True) (concreteEdgeAmpK kind) := by
  obtain ⟨A, c₀, hA, hc, H⟩ := warpEdgeAmp_symbolK kind n
  exact ⟨A, c₀, hA, hc, fun {K4 c L1 α} _ => H⟩

end FormalResearch.SignUncertainty
