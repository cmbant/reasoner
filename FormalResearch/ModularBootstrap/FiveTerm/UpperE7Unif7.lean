module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7BodyEsm
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif6

/-!
# FIVE-U package E7, part 74: uniform-radius versions of the radius feeders of `e7_assembly` and `e7_hb3`

Each `_unif` lemma here takes its window radius from the absolute lemmas of `UpperE7Unif` (`tauHat_lip_unif`,
`sigmaHat_window_unif`, ...) and quantifies it before `P`; only the thresholds `c_1` depend on `P`.  The proofs are the
original ones with the absolute facts moved before `intro P`.

* `tauHat_sub_ge_unif` (radius of `tauHat_sub_ge`);
* `tauHat_deriv_upper_unif` (radius of `tauHat_deriv_upper`);
* `sigmaHat_le_iff_unif` (radius of `sigmaHat_le_iff`).

Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7


open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm.UpperE8

set_option maxHeartbeats 1600000 in
/-- **Uniform `E7Body` from the smooth part `Esm`.**  The radius `r0` is absolute (chosen before `P`); the assembled
body holds for every `rs ∈ (0, r0]` for which some radius `ρ₂ ≥ rs` works for `Esm6` (`E7.6`).  Class: proved (modulo that hypothesis and `hdisp`, `hWenv` as in `e7Body_of_esm`). -/
theorem e7Body_of_esm_unif : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∃ r0 : ℝ, 0 < r0 ∧ r0 < xiStar ∧
    ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce Cs Cwe : ℝ, 0 ≤ Cs → 0 ≤ Cwe →
    ∀ rs : ℝ, 0 < rs → rs ≤ r0 → (∃ ρ₂ : ℝ, rs ≤ ρ₂ ∧ Esm6 ρ₂ P Ce Cs) → ∃ C c0 : ℝ, 0 ≤ C ∧ 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → HeightHyps P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
      ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      (∀ u : ℂ, ‖Wtip P c d u‖ ≤ Cwe * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) → E7Body rs C P c d := by
  obtain ⟨νa, hνa, hνa10, Ka, ρa, hρa, hρaξ, hA⟩ := e7_assembly_unif
  obtain ⟨νb, hνb, hνb10, Kb, ρb, hρb, hρbξ, hB⟩ := e7_hb3_unif
  obtain ⟨ρh, hρh, hρhξ, hintU⟩ := e7_hint_unif
  have hr0 : 0 < min (min ρa ρb) ρh := lt_min (lt_min hρa hρb) hρh
  have hr0ξ : min (min ρa ρb) ρh < xiStar :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hρaξ
  refine ⟨min νa νb, lt_min hνa hνb, (min_le_left _ _).trans hνa10, fun ν => max (Ka ν) (Kb ν),
    min (min ρa ρb) ρh, hr0, hr0ξ, fun P hP hK hCI Ce Cs Cwe hCs hCwe => ?_⟩
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := ((hP.trans (min_le_left _ _)).trans hνa10 : P.ν0 ≤ kTip / 10)
  obtain ⟨Ca, c1a, hCa, hc1a, hasm⟩ :=
    hA P (hP.trans (min_le_left _ _)) ((le_max_left _ _).trans hK) hCI Ce
  obtain ⟨C₁, c1b, hC₁, hc1b, hb3⟩ :=
    hB P (hP.trans (min_le_right _ _)) ((le_max_right _ _).trans hK) hCI Ce Cs Cwe hCs hCwe
  obtain ⟨c1h, hc1h, hint⟩ := hintU P
  obtain ⟨r1, hr1, hr1ξ, c1w, hc1w, hwin⟩ := sigmaHat_window P.toCutoffParams hν'
  obtain ⟨rg, hrg, c1g, hc1g, hxge⟩ := xsplit_ge P.toCutoffParams hν'
  have hC₁' : 0 ≤ max Ca C₁ := le_max_of_le_left hCa
  intro rs hrs0 hrsr0 hE6
  obtain ⟨ρ₂, hrs2, hE6⟩ := hE6
  obtain ⟨C₂, c₂, hC₂, hc₂, hE6'⟩ := hE6
  have hrsa : rs ≤ ρa := hrsr0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrsb : rs ≤ ρb := hrsr0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrsh : rs ≤ ρh := hrsr0.trans (min_le_right _ _)
  have hrsξ : rs < xiStar := lt_of_le_of_lt hrsa hρaξ
  refine ⟨max Ca C₁ + C₂, max (max (max c1a c1b) (max c₂ c1h)) (max (max c1w c1g) 2), by positivity, ?_, ?_⟩
  · exact le_max_of_le_right (le_max_right _ _) |>.trans' (by norm_num)
  intro c hc hH hdisp heps d hd hd3 hWenv
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcb⟩, ⟨hc2, hch⟩⟩, ⟨hcw, hcg⟩, hc2'⟩ := hc
  have hlo1 : xiStar - ρa ≤ xiStar - rs := by linarith
  obtain ⟨hXs1, -⟩ := hwin c hcw
  have hXge : xiStar ≤ xsplit P.toCutoffParams c := by linarith [hxge c hcg]
  obtain ⟨E, hEc, hid, Z, hZfin, hξZ, hZd, hZsum, hnbZ, hEsmall⟩ :=
    hasm c hca hH d hd (xiStar - rs) (by linarith) (by linarith)
  obtain ⟨Esm, hEsmC1, hEsmEq, hEsmB⟩ := hE6' c d hc2 hH hdisp heps hd hd3 (xiStar - rs) (by linarith) (by linarith)
  obtain ⟨hb1, hb2⟩ := hEsmall Esm hEsmC1.continuous hEsmEq
  have hXiZ : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P.toCutoffParams c → x ∉ Z →
      (fun y => E y - Esm y) x = ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x := fun x h1 h2 h3 => by
    show E x - Esm x = _
    rw [hEsmEq x h1 h2 (hnbZ x h1 h2 h3)]; exact hZsum x h1 h2 h3
  have hI := hb3 c (by linarith [le_max_left c1a c1b, le_max_right c1a c1b]) hH hdisp d hd hWenv (xiStar - rs) (by linarith)
    (by linarith) (fun y => E y - Esm y) (hEc.sub hEsmC1.continuous) Z hZfin hξZ hXiZ hZd
  have hint' := hint c d hch (fun y => E y - Esm y) (hEc.sub hEsmC1.continuous) (xiStar - rs) (xsplit P.toCutoffParams c)
    (by linarith) (by linarith) (by linarith)
  refine e7Body_of_split (C₁ := max Ca C₁) (C₂ := C₂) (by linarith) hC₁' hC₂ le_rfl E Esm hEc hEsmC1 hid
    (fun x h1 h2 => hEsmB x h1 h2) ?_ ?_ hint' ?_
  · refine hb1.trans ?_
    gcongr
    exact le_max_left _ _
  · intro x h1 h2
    refine (hb2 x h1 h2).trans ?_
    have : 0 ≤ lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹ := by
      have := lam_pos7 (by linarith : (0 : ℝ) < c)
      positivity
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  · refine hI.trans ?_
    have : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by linarith))
    nlinarith only [mul_le_mul_of_nonneg_right (le_max_right Ca C₁) this]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7Body_of_esm_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7Body_of_esm_unif

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem e7Body_of_esm_unifOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∃ r0 : ℝ, 0 < r0 ∧ r0 < xiStar ∧
    ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce Cs Cwe : ℝ, 0 ≤ Cs → 0 ≤ Cwe →
    ∀ rs : ℝ, 0 < rs → rs ≤ r0 → (∃ ρ₂ : ℝ, rs ≤ ρ₂ ∧ Esm6Of D ρ₂ P Ce Cs) → ∃ C c0 : ℝ, 0 ≤ C ∧ 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → HeightHypsOf D P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ Cs * lam c) →
      ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      (∀ u : ℂ, ‖UpperE8.WtipOf D P c d u‖ ≤ Cwe * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) → E7BodyOf D rs C P c d := by
  obtain ⟨νa, hνa, hνa10, Ka, ρa, hρa, hρaξ, hA⟩ := e7_assembly_unifOf D
  obtain ⟨νb, hνb, hνb10, Kb, ρb, hρb, hρbξ, hB⟩ := e7_hb3_unifOf D
  obtain ⟨ρh, hρh, hρhξ, hintU⟩ := e7_hint_unifOf D
  have hr0 : 0 < min (min ρa ρb) ρh := lt_min (lt_min hρa hρb) hρh
  have hr0ξ : min (min ρa ρb) ρh < xiStar :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hρaξ
  refine ⟨min νa νb, lt_min hνa hνb, (min_le_left _ _).trans hνa10, fun ν => max (Ka ν) (Kb ν),
    min (min ρa ρb) ρh, hr0, hr0ξ, fun P hP hK hCI Ce Cs Cwe hCs hCwe => ?_⟩
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := ((hP.trans (min_le_left _ _)).trans hνa10 : P.ν0 ≤ kTip / 10)
  obtain ⟨Ca, c1a, hCa, hc1a, hasm⟩ :=
    hA P (hP.trans (min_le_left _ _)) ((le_max_left _ _).trans hK) hCI Ce
  obtain ⟨C₁, c1b, hC₁, hc1b, hb3⟩ :=
    hB P (hP.trans (min_le_right _ _)) ((le_max_right _ _).trans hK) hCI Ce Cs Cwe hCs hCwe
  obtain ⟨c1h, hc1h, hint⟩ := hintU P
  obtain ⟨r1, hr1, hr1ξ, c1w, hc1w, hwin⟩ := sigmaHatOf_window D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨rg, hrg, c1g, hc1g, hxge⟩ := xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν'
  have hC₁' : 0 ≤ max Ca C₁ := le_max_of_le_left hCa
  intro rs hrs0 hrsr0 hE6
  obtain ⟨ρ₂, hrs2, hE6⟩ := hE6
  obtain ⟨C₂, c₂, hC₂, hc₂, hE6'⟩ := hE6
  have hrsa : rs ≤ ρa := hrsr0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrsb : rs ≤ ρb := hrsr0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrsh : rs ≤ ρh := hrsr0.trans (min_le_right _ _)
  have hrsξ : rs < xiStar := lt_of_le_of_lt hrsa hρaξ
  refine ⟨max Ca C₁ + C₂, max (max (max c1a c1b) (max c₂ c1h)) (max (max c1w c1g) 2), by positivity, ?_, ?_⟩
  · exact le_max_of_le_right (le_max_right _ _) |>.trans' (by norm_num)
  intro c hc hH hdisp heps d hd hd3 hWenv
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcb⟩, ⟨hc2, hch⟩⟩, ⟨hcw, hcg⟩, hc2'⟩ := hc
  have hlo1 : xiStar - ρa ≤ xiStar - rs := by linarith
  obtain ⟨hXs1, -⟩ := hwin c hcw
  have hXge : xiStar ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c := by linarith [hxge c hcg]
  obtain ⟨E, hEc, hid, Z, hZfin, hξZ, hZd, hZsum, hnbZ, hEsmall⟩ :=
    hasm c hca hH d hd (xiStar - rs) (by linarith) (by linarith)
  obtain ⟨Esm, hEsmC1, hEsmEq, hEsmB⟩ := hE6' c d hc2 hH hdisp heps hd hd3 (xiStar - rs) (by linarith) (by linarith)
  obtain ⟨hb1, hb2⟩ := hEsmall Esm hEsmC1.continuous hEsmEq
  have hXiZ : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → x ∉ Z →
      (fun y => E y - Esm y) x = ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x := fun x h1 h2 h3 => by
    show E x - Esm x = _
    rw [hEsmEq x h1 h2 (hnbZ x h1 h2 h3)]; exact hZsum x h1 h2 h3
  have hI := hb3 c (by linarith [le_max_left c1a c1b, le_max_right c1a c1b]) hH hdisp d hd hWenv (xiStar - rs) (by linarith)
    (by linarith) (fun y => E y - Esm y) (hEc.sub hEsmC1.continuous) Z hZfin hξZ hXiZ hZd
  have hint' := hint c d hch (fun y => E y - Esm y) (hEc.sub hEsmC1.continuous) (xiStar - rs) (xsplitOf D.toOuterTipDatum P.toCutoffParams c)
    (by linarith) (by linarith) (by linarith)
  refine e7Body_of_splitOf D (C₁ := max Ca C₁) (C₂ := C₂) (by linarith) hC₁' hC₂ le_rfl E Esm hEc hEsmC1 hid
    (fun x h1 h2 => hEsmB x h1 h2) ?_ ?_ hint' ?_
  · refine hb1.trans ?_
    gcongr
    exact le_max_left _ _
  · intro x h1 h2
    refine (hb2 x h1 h2).trans ?_
    have : 0 ≤ lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹ := by
      have := lam_pos7 (by linarith : (0 : ℝ) < c)
      positivity
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  · refine hI.trans ?_
    have : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by linarith))
    nlinarith only [mul_le_mul_of_nonneg_right (le_max_right Ca C₁) this]



/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7Body_of_esm_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7Body_of_esm_unifOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
