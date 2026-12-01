module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7BodyEsm
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Site
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Final

/-!
# FIVE-U package E7, part 72: the wrapper `E7` from `Esm6`

`e7_of_esm6` proves the shell statement `E7` (`UniformEstBuf` of `E7Body`) from three inputs:

* `E1` (`UpperE1.e1`): the height clauses, giving `HeightHyps P C1 c` with `Ce := C1` (the `P`-free constant of `E1`);
* `site_data3` (`UpperE8.site_data3`): the displacement bound `|a_k - u_k| ≤ Cs λ k^{-2/3}` with `Cs := C2`;
* `E8` (`UpperE8.e8_final`): the envelope `‖W(u)‖ ≤ Cwe (1+|u|)^{-3/2} e(u)` with `Cwe := C3` (the first constant of `E8`).

The range `R` is the merge of the ranges of `E1`, `site_data3`, `E8` and of the `e7Body_of_esm` range `(νs, Km)`; the first constant
of `E7` is `1`; the second is the constant `C` of the body hypothesis; `d`-smallness `|d| ≤ 1/100` follows from `|d| ≤ D c^{-4/3} log c`
for `c` large (`e7_dlim`).

Two inputs are explicit hypotheses:

* `hS : ∀ P Ce, Esm6 ρ₂ P Ce` (E7.6, in the shape of `Esm6`, quantified over all `P` and `Ce`; the E7.6 agent may restrict it to the range);
* `hBody` (an `e7Body_of_esm` with the radius `rs` prescribed).  `e7Body_of_esm` gives `∃ rs` for each `P`, and the window radius
  `rs` it returns depends on `P` through the sub-lemmas' radii `ρ_i(P)`; the shell `E7` needs `E7Body rs` at the `rs` it is given,
  for all `rs ≤ r0`.  That uniformity in `P` is not in `e7Body_of_esm` and is stated here as `hBody`.

Class: proved modulo `hS` and `hBody`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.Special

/-- Intersection of two parameter ranges (the `mergeR` of `UpperA4Cell1Shell`, declared again here so that this module
does not depend on that file). -/
def e7Merge (R1 R2 : ParamRange) : ParamRange :=
  ⟨min R1.ν0max R2.ν0max, fun ν => max (R1.Kmin ν) (R2.Kmin ν), max R1.CIlin R2.CIlin, max R1.n0min R2.n0min⟩

lemma e7Merge_ok0 {R1 R2 : ParamRange} {P0 : CutoffParams} (h : (e7Merge R1 R2).ok0 P0) :
    R1.ok0 P0 ∧ R2.ok0 P0 :=
  ⟨⟨h.1.trans (min_le_left _ _), (le_max_left _ _).trans h.2⟩,
    ⟨h.1.trans (min_le_right _ _), (le_max_right _ _).trans h.2⟩⟩

lemma e7Merge_ok {R1 R2 : ParamRange} {P : UpperParams} (h : (e7Merge R1 R2).ok P) : R1.ok P ∧ R2.ok P :=
  ⟨⟨(e7Merge_ok0 h.1).1, (add_le_add le_rfl (le_max_left _ _)).trans h.2.1, (le_max_left _ _).trans h.2.2⟩,
    ⟨(e7Merge_ok0 h.1).2, (add_le_add le_rfl (le_max_right _ _)).trans h.2.1, (le_max_right _ _).trans h.2.2⟩⟩

/-- The decay of the shell bound: for `D > 0`, `D c^{-4/3} log c ≤ 1/100` for all large `c`. -/
lemma e7_dlim {D : ℝ} (hD : 0 < D) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → D * c ^ (-(4 / 3) : ℝ) * Real.log c ≤ 1 / 100 := by
  refine ⟨max 1 (300 * D), le_max_left _ _, fun c hc => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc300 : 300 * D ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc1]
  have hlog : Real.log c ≤ c ^ (1 / 3 : ℝ) / (1 / 3) := Real.log_le_rpow_div hc0.le (by norm_num)
  have hpow : c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c⁻¹ := by
    rw [← Real.rpow_add hc0, show (-(4 / 3) : ℝ) + 1 / 3 = -1 by norm_num, Real.rpow_neg_one]
  have hpos : 0 ≤ c ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have h1 : c ^ (-(4 / 3) : ℝ) * Real.log c ≤ 3 * c⁻¹ := by
    calc c ^ (-(4 / 3) : ℝ) * Real.log c ≤ c ^ (-(4 / 3) : ℝ) * (c ^ (1 / 3 : ℝ) / (1 / 3)) :=
          mul_le_mul_of_nonneg_left hlog hpos
      _ = 3 * (c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) := by ring
      _ = 3 * c⁻¹ := by rw [hpow]
  calc D * c ^ (-(4 / 3) : ℝ) * Real.log c = D * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by ring
    _ ≤ D * (3 * c⁻¹) := mul_le_mul_of_nonneg_left h1 hD.le
    _ ≤ 1 / 100 := by
      linarith only [mul_le_mul_of_nonneg_left hc300 (inv_nonneg.2 hc0.le), inv_mul_cancel₀ hc0.ne']

/-- **`E7` from `Esm6`.**  `hS` is the E7.6 input in the shape of `Esm6`; `hBody` is `e7Body_of_esm` with the window radius
prescribed (see the module docstring). -/
theorem e7_of_esm6 (ρ₂ : ℝ)
    (hS : ∀ (P : UpperParams) (Ce : ℝ), Esm6 ρ₂ P Ce)
    (hBody : ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∃ r0' : ℝ, 0 < r0' ∧
      ∀ rs : ℝ, 0 < rs → rs ≤ r0' → ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI →
        ∀ Ce Cs Cwe : ℝ, 0 ≤ Cs → 0 ≤ Cwe → Esm6 ρ₂ P Ce →
          ∃ C c0 : ℝ, 0 ≤ C ∧ 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → HeightHyps P Ce c →
            (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
            ∀ d : ℝ, |d| ≤ 1 / 100 →
              (∀ u : ℂ, ‖Wtip P c d u‖ ≤ Cwe * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) → E7Body rs C P c d) :
    E7 := by
  obtain ⟨νs, hνs, Km, r0', hr0', hB⟩ := hBody
  obtain ⟨r1, hr1, H1⟩ := UpperE1.e1
  obtain ⟨r2, hr2, H2⟩ := UpperE8.site_data3
  obtain ⟨r3, hr3, H3⟩ := UpperE8.e8_final
  rw [e7_iff]
  refine ⟨min (min r1 r2) (min r3 r0'), lt_min (lt_min hr1 hr2) (lt_min hr3 hr0'), fun rs hrs hrsr => ?_⟩
  have hrs1 : rs ≤ r1 := hrsr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrs2 : rs ≤ r2 := hrsr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrs3 : rs ≤ r3 := hrsr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrs0 : rs ≤ r0' := hrsr.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R1, hR1, K1⟩ := H1 rs hrs hrs1
  obtain ⟨R2, hR2, K2⟩ := H2 rs hrs hrs2
  obtain ⟨R3, hR3, K3⟩ := H3 rs hrs hrs3
  let Rb : ParamRange := ⟨νs, Km, 8, 0⟩
  refine ⟨e7Merge (e7Merge R1 R2) (e7Merge R3 Rb), lt_min (lt_min hR1 hR2) (lt_min hR3 hνs), fun P0 hP0 => ?_⟩
  obtain ⟨h12, h3b⟩ := e7Merge_ok0 hP0
  obtain ⟨h1, h2⟩ := e7Merge_ok0 h12
  obtain ⟨h3, -⟩ := e7Merge_ok0 h3b
  obtain ⟨C1, -, K1'⟩ := K1 P0 h1
  obtain ⟨C2, hC2, K2'⟩ := K2 P0 h2
  obtain ⟨C3, hC3, K3'⟩ := K3 P0 h3
  refine ⟨1, le_rfl, fun P hPm hPok => ?_⟩
  obtain ⟨hq12, hq3b⟩ := e7Merge_ok hPok
  obtain ⟨hq1, hq2⟩ := e7Merge_ok hq12
  obtain ⟨hq3, hqb⟩ := e7Merge_ok hq3b
  obtain ⟨⟨hν, hK⟩, hCI, -⟩ := hqb
  obtain ⟨CB, c0B, hCB, -, hBc⟩ := hB rs hrs hrs0 P hν hK hCI C1 C2 C3 (by linarith only [hC2])
    (by linarith only [hC3]) (hS P C1)
  obtain ⟨_, -, K3D⟩ := K3' P hPm hq3
  refine ⟨CB, hCB, fun D hD => ?_⟩
  obtain ⟨c1, hc1⟩ := K1' P hPm hq1 D hD
  obtain ⟨c2, hc2⟩ := K2' P hPm hq2 D hD
  obtain ⟨c3, hc3⟩ := K3D D hD
  obtain ⟨c4, -, hc4⟩ := e7_dlim hD
  refine ⟨|c1| + |c2| + |c3| + |c4| + |c0B|, fun c hc d hd => ?_⟩
  have hc1c : c1 ≤ c := by linarith only [le_abs_self c1, abs_nonneg c2, abs_nonneg c3, abs_nonneg c4, abs_nonneg c0B, hc]
  have hc2c : c2 ≤ c := by linarith only [le_abs_self c2, abs_nonneg c1, abs_nonneg c3, abs_nonneg c4, abs_nonneg c0B, hc]
  have hc3c : c3 ≤ c := by linarith only [le_abs_self c3, abs_nonneg c1, abs_nonneg c2, abs_nonneg c4, abs_nonneg c0B, hc]
  have hc4c : c4 ≤ c := by linarith only [le_abs_self c4, abs_nonneg c1, abs_nonneg c2, abs_nonneg c3, abs_nonneg c0B, hc]
  have hc0c : c0B ≤ c := by linarith only [le_abs_self c0B, abs_nonneg c1, abs_nonneg c2, abs_nonneg c3, abs_nonneg c4, hc]
  have hd100 : |d| ≤ 1 / 100 := hd.trans (hc4 c hc4c)
  obtain ⟨-, -, -, -, -, -, -, -, hHt, hHn, hHl, -⟩ := hc1 c hc1c d hd
  have hH : HeightHyps P C1 c :=
    ⟨fun k hk => ⟨(hHt k hk).1, (hHt k hk).2.1, (hHt k hk).2.2.1, (hHt k hk).2.2.2.1⟩, hHn, hHl⟩
  obtain ⟨hdisp, -, -⟩ := hc2 c hc2c d hd
  obtain ⟨hw, -⟩ := hc3 c hc3c d hd
  exact hBc c hc0c hH hdisp d hd100 hw

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_of_esm6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_of_esm6

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
