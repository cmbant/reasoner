module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HHole
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Scale
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# FIVE-U package E6, step S7 (the comb phase `ã` and the cosine of the two-sided clause)

* `cos_frac_sub`: `|cos(2π(a - ⌊a⌋)) - cos(2π m + π/2)| ≤ 2π |a - 1/4 - m|` (periodicity and the Lipschitz bound);
* `aTilde_spec`: for `x ≥ x_split`, `ã(x) ≥ N_split` and `χ̃(ã(x)) = x` (`χ̃` is continuous, strictly increasing on
  `[1, ∞)` by `chiTilde_scaleHyp`, and unbounded).

Together with `Mc(x) = ã - 1/4 + O(1/c)` (next module) this turns the hole phase into `cos(2π M_c + π/2)`.
Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE2

lemma cos_frac_sub (a m : ℝ) :
    |Real.cos (2 * π * (a - ⌊a⌋)) - Real.cos (2 * π * m + π / 2)| ≤ 2 * π * |a - 1 / 4 - m| := by
  have h1 : Real.cos (2 * π * (a - ⌊a⌋)) = Real.cos (2 * π * a) := by
    rw [← Real.cos_sub_int_mul_two_pi (2 * π * a) ⌊a⌋]; congr 1; ring
  have h2 := Real.abs_cos_sub_cos_le (2 * π * a) (2 * π * m + π / 2)
  have h3 : |2 * π * a - (2 * π * m + π / 2)| = 2 * π * |a - 1 / 4 - m| := by
    rw [show 2 * π * a - (2 * π * m + π / 2) = 2 * π * (a - 1 / 4 - m) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [h1]; linarith

/-- Inverse of `chiTildeOf D P c` on `[1, ∞)` over any `D : OuterStrip.OuterTipDatum`. -/
noncomputable def aTildeOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (c x : ℝ) : ℝ :=
  sInf {b : ℝ | 1 ≤ b ∧ x ≤ UpperE1.chiTildeOf D P c b}

lemma aTildeOf_virasoro (P : CutoffParams) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    aTildeOf OuterStrip.virasoroOuterTipDatum P c x = aTilde P c x := by
  unfold aTildeOf aTilde
  simp only [chiTildeOf_virasoro_pos P hc]

theorem aTildeOf_spec (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ x : ℝ, UpperE1.xsplitOf D P c ≤ x → 1 ≤ aTildeOf D P c x ∧ UpperE1.chiTildeOf D P c (aTildeOf D P c x) = x ∧
      (Nsplit P c : ℝ) ≤ aTildeOf D P c x := by
  obtain ⟨C0, c1s, hc1s, hs⟩ := chiTildeOf_scaleHyp D P hν
  have hν0 := P.ν0_pos
  refine ⟨max c1s (1 / P.ν0), le_trans hc1s (le_max_left _ _), fun c hc x hx => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hcs, hcν⟩ := hc
  have hc0 : 0 < c := by linarith
  have hνc : 1 ≤ P.ν0 * c := by
    rw [div_le_iff₀ hν0] at hcν; linarith
  have hN1 : 1 ≤ Nsplit P c := Nat.le_floor (by simpa using hνc)
  have hN1r : (1 : ℝ) ≤ (Nsplit P c : ℝ) := by exact_mod_cast hN1
  have hsh := hs c hcs
  have hmono := s_strictMono hsh
  have hcont := s_contOn hsh
  have htend : Tendsto (UpperE1.chiTildeOf D P c) atTop atTop := by
    refine (chiShOf_tendsto_atTop (D := D.toOuterStripDatum) (P := P) hc0).congr' ?_
    filter_upwards [eventually_gt_atTop (2 * (Nsplit P c : ℝ))] with a ha
    unfold UpperE1.chiTildeOf
    rw [ite_eq_right (not_le.2 ha)]
  obtain ⟨A, hA⟩ := (htend.eventually_ge_atTop x).and (eventually_ge_atTop (1 : ℝ)) |>.exists
  have hxN : UpperE1.chiTildeOf D P c (Nsplit P c : ℝ) ≤ x := hx
  have h1N : UpperE1.chiTildeOf D P c 1 ≤ x := le_trans (hmono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hN1r) hN1r) hxN
  obtain ⟨a, haI, hax⟩ := intermediate_value_Icc hA.2 (hcont.mono (Icc_subset_Ici_self))
    ⟨h1N, hA.1⟩
  have hS : sInf {b : ℝ | 1 ≤ b ∧ x ≤ UpperE1.chiTildeOf D P c b} = a := by
    apply le_antisymm
    · exact csInf_le ⟨1, fun b hb => hb.1⟩ ⟨haI.1, hax.ge⟩
    · refine le_csInf ⟨a, haI.1, hax.ge⟩ (fun b hb => ?_)
      by_contra hlt
      have := hmono (mem_Ici.2 hb.1) (mem_Ici.2 haI.1) (not_le.1 hlt)
      linarith [hb.2]
  have hdef : aTildeOf D P c x = a := hS
  refine ⟨by rw [hdef]; exact haI.1, by rw [hdef]; exact hax, ?_⟩
  rw [hdef]
  by_contra hlt
  have := hmono (mem_Ici.2 haI.1) (mem_Ici.2 hN1r) (not_le.1 hlt)
  linarith

theorem aTilde_spec (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ x : ℝ, xsplit P c ≤ x → 1 ≤ aTilde P c x ∧ chiTilde P c (aTilde P c x) = x ∧
      (Nsplit P c : ℝ) ≤ aTilde P c x := by
  obtain ⟨c1, hc1, h⟩ := aTildeOf_spec OuterStrip.virasoroOuterTipDatum P hν
  refine ⟨c1, hc1, fun c hc x hx => ?_⟩
  have hc0 : 0 < c := by linarith
  have hx' : UpperE1.xsplitOf OuterStrip.virasoroOuterTipDatum P c ≤ x := by
    rwa [xsplitOf_virasoro_pos P hc0]
  have h1 := h c hc x hx'
  rwa [aTildeOf_virasoro P hc0, chiTildeOf_virasoro_pos P hc0] at h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.cos_frac_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cos_frac_sub

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.aTilde_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aTilde_spec

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
