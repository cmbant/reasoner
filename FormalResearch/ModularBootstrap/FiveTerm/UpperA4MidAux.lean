module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAll

/-!
# FIVE-U assembly A4: two helpers of the `E8cellMid` shell

* `slot_mid`: the bookkeeping of the error budget against `cellRelErr` (`slot_low` with the extra `E_a |v - |a_n|| n^{-2/3}` term);
* `wtip_re_nonneg_cell`: `Re W_D^tip(-v) ≥ 0` on a Mid/Low cell (off the node by `low_pt`, at the node by continuity).

Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAux

open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm UpperDesign UpperA4Low UpperA4MidCore UpperE8

lemma slot_mid {G A B0 B Cθ Ea C C' Kn a b e J H q m : ℝ} (hG : 0 ≤ G) (hA : 0 ≤ A) (hB0 : 0 ≤ B0) (hB : 0 ≤ B)
    (hCθ : 0 ≤ Cθ) (hEa : 0 ≤ Ea) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hJ : 0 ≤ J) (hH : 0 ≤ H)
    (hq : q ≤ Kn * e) (hq0 : 0 ≤ q) (hm : 0 < m) (hC1 : G * A ≤ C) (hC2 : G * B0 ≤ C) (hC3 : G * Ea ≤ C)
    (hC' : G * B * Cθ * (1 + Kn) ≤ C') :
    G * (A * (a + b + e) + Ea * H + B * Cθ * (e + q) / m + B0 * J) ≤ C * (a + b + e + J + H) + C' * (e / m) := by
  have h1 : G * (B * Cθ * (e + q) / m) ≤ C' * (e / m) := by
    have hGB : 0 ≤ G * B * Cθ := by positivity
    calc G * (B * Cθ * (e + q) / m) = G * B * Cθ * (e + q) / m := by ring
      _ ≤ G * B * Cθ * ((1 + Kn) * e) / m := by
          gcongr
          linarith only [hq]
      _ = (G * B * Cθ * (1 + Kn)) * (e / m) := by ring
      _ ≤ C' * (e / m) := mul_le_mul_of_nonneg_right hC' (by positivity)
  have h2 : G * A * (a + b + e) ≤ C * (a + b + e) := mul_le_mul_of_nonneg_right hC1 (by positivity)
  have h3 : G * B0 * J ≤ C * J := mul_le_mul_of_nonneg_right hC2 hJ
  have h4 : G * Ea * H ≤ C * H := mul_le_mul_of_nonneg_right hC3 hH
  nlinarith only [h1, h2, h3, h4]

/-- **`Re W(-v) ≥ 0` on a cell, against a general continuous window** `W` (`W v` stands for `Re W^tip(-v)`): the off-node floor
`hoff` (`W w ≥ 0` for `w` in the cell, off `|a_n|`, with `w ≥ |a_1| + d`) and continuity of `W` give the floor at the node.
The Virasoro and datum forms are instances (`wtip_re_nonneg_cell`, `wtip_re_nonneg_cellOf`). -/
theorem wtip_re_nonneg_cell_gen (W : ℝ → ℝ) (hW : Continuous W) (d : ℝ) {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : AiryCell n v)
    (hpref : 0 ≤ v - |airyZero 1| - d)
    (hoff : ∀ w : ℝ, AiryCell n w → w ≠ |airyZero n| → 0 ≤ w - |airyZero 1| - d → 0 ≤ W w) :
    0 ≤ W v := by
  by_cases hne : v = |airyZero n|
  · subst hne
    set z := |airyZero n| with hz
    have hzz : z < |airyZero (n + 1)| := by
      rw [hz, abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg (n + 1))]
      have := airyZero_strictAnti (n := n) (by omega); linarith
    set g := (|airyZero (n + 1)| - z) / 2 with hg
    have hg0 : 0 < g := by rw [hg]; linarith
    have hev : ∀ᶠ w in nhdsWithin z (Ioi z), 0 ≤ W w := by
      filter_upwards [Ioo_mem_nhdsGT (show z < z + g by linarith)] with w hw
      refine hoff w ⟨?_, ?_⟩ hw.1.ne' (by linarith only [hpref, hw.1])
      · have h1 : |airyZero (n - 1)| ≤ z := by
          rw [hz, abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg (n - 1))]
          have := airyZero_anti (m := n - 1) (n := n) (by omega) (by omega); linarith
        linarith [hw.1]
      · show w ≤ (|airyZero n| + |airyZero (n + 1)|) / 2
        have := hw.2; rw [hg] at this; rw [← hz]; linarith
    exact ge_of_tendsto (hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  · exact hoff v hv hne hpref

/-- `Re W(-v) ≥ 0` on the cell of `a_n` (`2 ≤ n ≤ N`) when `v ≥ |a_1| + d`: the Virasoro instance of `wtip_re_nonneg_cell_gen`
(off the node by `low_pt`). -/
theorem wtip_re_nonneg_cell (P : UpperParams) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ Nsplit P.toCutoffParams c)
    {D : ℝ} (hD : 0 ≤ D)
    (hdisp : ∀ k : ℕ, Nsplit P.toCutoffParams c < k →
      |airyZero k - uSite P.toCutoffParams c k| ≤ D * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hS : 4 * (5 * D * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
      (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * D ^ 2) ≤ 1 / 4)
    {v : ℝ} (hv : AiryCell n v) (hpref : 0 ≤ v - |airyZero 1| - d) :
    0 ≤ (Wtip P c d ((-v : ℝ) : ℂ)).re :=
  wtip_re_nonneg_cell_gen (fun v => (Wtip P c d ((-v : ℝ) : ℂ)).re) (wtip_re_continuous P c d) d hn hv hpref
    (fun w hw hne hp => by
      show 0 ≤ (Wtip P c d ((-w : ℝ) : ℂ)).re
      have h := low_pt P c d hn hnN hw (cell_ne hn hw hne) hD hdisp hS hp
      refine le_trans ?_ h
      have : 0 ≤ (w - |airyZero 1| - d) / (w - |airyZero 1|) ^ 2 := by positivity
      positivity)

/-- `Re W_D^tip(-v) ≥ 0` on the cell of `a_n` over `D : UpperDatum` (`WtipOf D`, `uSiteOf D`): the datum form of
`wtip_re_nonneg_cell`, off the node by `low_ptOf`. -/
theorem wtip_re_nonneg_cellOf (D : OuterStrip.UpperDatum) (P : UpperParams) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hnN : n ≤ Nsplit P.toCutoffParams c) {Dl : ℝ} (hD : 0 ≤ Dl)
    (hdisp : ∀ k : ℕ, Nsplit P.toCutoffParams c < k →
      |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Dl * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hS : 4 * (5 * Dl * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
      (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * Dl ^ 2) ≤ 1 / 4)
    {v : ℝ} (hv : AiryCell n v) (hpref : 0 ≤ v - |airyZero 1| - d) :
    0 ≤ (UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)).re :=
  wtip_re_nonneg_cell_gen (fun v => (UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)).re) (wtip_re_continuousOf D P c d) d hn hv hpref
    (fun w hw hne hp => by
      show 0 ≤ (UpperE8.WtipOf D P c d ((-w : ℝ) : ℂ)).re
      have h := low_ptOf D P c d hn hnN hw (cell_ne hn hw hne) hD hdisp hS hp
      refine le_trans ?_ h
      have : 0 ≤ (w - |airyZero 1| - d) / (w - |airyZero 1|) ^ 2 := by positivity
      positivity)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAux.wtip_re_nonneg_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_re_nonneg_cell

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAux.wtip_re_nonneg_cellOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_re_nonneg_cellOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAux
