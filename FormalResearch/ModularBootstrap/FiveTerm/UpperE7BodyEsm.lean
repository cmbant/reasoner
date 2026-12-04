module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Hb3

/-!
# FIVE-U package E7, part 71: `E7Body` from the smooth part `Esm`

`Esm6 P Ce` is the E7.6 statement in the form `E7Body` needs: for `c` large, `|d| ≤ 1/100`, `|d| ≤ c^{-1/3}`, the site data (displacement and `ε_u² ≤ C_s λ`) and the window `[ξ_* - ρ₂, x_split]`
there is a `C¹` function `Esm` equal to `Esm2` on the window with `|Esm| + |Esm'| ≤ C₂/c`.  `e7Body_of_esm` combines `e7_assembly`
(pointwise clauses and the exceptional set `Z`), `e7_hb3` (the integral clause) and `e7Body_of_split`.  The two remaining inputs
are the displacement bound `site_data3` (`hdisp`) and the envelope of `W` (`E8` (i), `hWenv`), supplied as hypotheses.  Class: proved
(modulo `Esm6`, `hdisp`, `hWenv`).
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.Special

/-- **E7.6 in the form used by `E7Body`**: for `lo ≥ ξ_* - ρ₂` (the radius `ρ₂` is fixed before `P`), a `C¹` function equal to `Esm2` on the window
off the junk set `Bad7` (Airy-zero points and sites, where `Esm2` takes `log 0 = 0` values and has a removable jump), with
`|Esm| + |Esm'| ≤ C₂/c` on the window.  (Equality at every window point is false: `Esm2` is discontinuous at `-κσ̂ = a_k`.) -/
def Esm6 (ρ₂ : ℝ) (P : UpperParams) (Ce Cs : ℝ) : Prop :=
  ∃ C₂ c₂ : ℝ, 0 ≤ C₂ ∧ 1 ≤ c₂ ∧ ∀ c d : ℝ, c₂ ≤ c → HeightHyps P Ce c →
    (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
    (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
    |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
    ∀ lo : ℝ, xiStar - ρ₂ ≤ lo → lo ≤ xiStar →
      ∃ Esm : ℝ → ℝ, ContDiff ℝ 1 Esm ∧
        (∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c → ¬ Bad7 P c x → Esm x = Esm2 P c d x) ∧
        ∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c → |Esm x| + |deriv Esm x| ≤ C₂ / c

theorem e7Body_of_esm : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ ρ₂ Ce Cs Cwe : ℝ, 0 < ρ₂ → 0 ≤ Cs → 0 ≤ Cwe → Esm6 ρ₂ P Ce Cs →
    ∃ rs C c0 : ℝ, 0 < rs ∧ rs < xiStar ∧ 0 ≤ C ∧ 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → HeightHyps P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
      ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      (∀ u : ℂ, ‖Wtip P c d u‖ ≤ Cwe * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) → E7Body rs C P c d := by
  obtain ⟨νa, hνa, hνa10, Ka, hA⟩ := e7_assembly
  obtain ⟨νb, hνb, hνb10, Kb, hB⟩ := e7_hb3
  refine ⟨min νa νb, lt_min hνa hνb, (min_le_left _ _).trans hνa10, fun ν => max (Ka ν) (Kb ν),
    fun P hP hK hCI ρ₂ Ce Cs Cwe hρ₂ hCs hCwe hE6 => ?_⟩
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := ((hP.trans (min_le_left _ _)).trans hνa10 : P.ν0 ≤ kTip / 10)
  obtain ⟨ρa, Ca, c1a, hρa, hρaξ, hCa, hc1a, hasm⟩ :=
    hA P (hP.trans (min_le_left _ _)) ((le_max_left _ _).trans hK) hCI Ce
  obtain ⟨C₁, ρb, c1b, hC₁, hρb, hρbξ, hc1b, hb3⟩ :=
    hB P (hP.trans (min_le_right _ _)) ((le_max_right _ _).trans hK) hCI Ce Cs Cwe hCs hCwe
  obtain ⟨C₂, c₂, hC₂, hc₂, hE6'⟩ := hE6
  obtain ⟨ρh, c1h, hρh, hρhξ, hc1h, hint⟩ := e7_hint P
  obtain ⟨r1, hr1, hr1ξ, c1w, hc1w, hwin⟩ := sigmaHat_window P.toCutoffParams hν'
  obtain ⟨rg, hrg, c1g, hc1g, hxge⟩ := xsplit_ge P.toCutoffParams hν'
  obtain ⟨rs, hrs0, hrsξ, hrsa, hrsb, hrs2, hrsh⟩ : ∃ rs : ℝ, 0 < rs ∧ rs < xiStar ∧ rs ≤ ρa ∧ rs ≤ ρb ∧ rs ≤ ρ₂ ∧
      rs ≤ ρh :=
    ⟨min (min (min ρa ρb) ρ₂) ρh, lt_min (lt_min (lt_min hρa hρb) hρ₂) hρh,
      lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hρaξ,
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hC₁' : 0 ≤ max Ca C₁ := le_max_of_le_left hCa
  refine ⟨rs, max Ca C₁ + C₂, max (max (max c1a c1b) (max c₂ c1h)) (max (max c1w c1g) 2), hrs0, hrsξ,
    by positivity, ?_, ?_⟩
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

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7Body_of_esm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7Body_of_esm

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **E7.6 in the form used by `E7Body`**: for `lo ≥ ξ_* - ρ₂` (the radius `ρ₂` is fixed before `P`), a `C¹` function equal to `Esm2` on the window
off the junk set `Bad7` (Airy-zero points and sites, where `Esm2` takes `log 0 = 0` values and has a removable jump), with
`|Esm| + |Esm'| ≤ C₂/c` on the window.  (Equality at every window point is false: `Esm2` is discontinuous at `-κσ̂ = a_k`.) -/
def Esm6Of (D : UpperDatum) (ρ₂ : ℝ) (P : UpperParams) (Ce Cs : ℝ) : Prop :=
  ∃ C₂ c₂ : ℝ, 0 ≤ C₂ ∧ 1 ≤ c₂ ∧ ∀ c d : ℝ, c₂ ≤ c → HeightHypsOf D P Ce c →
    (∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
    (∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ Cs * lam c) →
    |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
    ∀ lo : ℝ, xiStar - ρ₂ ≤ lo → lo ≤ xiStar →
      ∃ Esm : ℝ → ℝ, ContDiff ℝ 1 Esm ∧
        (∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → ¬ Bad7Of D.toOuterTipDatum P c x → Esm x = Esm2Of D P c d x) ∧
        ∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → |Esm x| + |deriv Esm x| ≤ C₂ / c


theorem e7Body_of_esmOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ ρ₂ Ce Cs Cwe : ℝ, 0 < ρ₂ → 0 ≤ Cs → 0 ≤ Cwe → Esm6Of D ρ₂ P Ce Cs →
    ∃ rs C c0 : ℝ, 0 < rs ∧ rs < xiStar ∧ 0 ≤ C ∧ 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → HeightHypsOf D P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ Cs * lam c) →
      ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      (∀ u : ℂ, ‖UpperE8.WtipOf D P c d u‖ ≤ Cwe * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) → E7BodyOf D rs C P c d := by
  obtain ⟨νa, hνa, hνa10, Ka, hA⟩ := e7_assemblyOf D
  obtain ⟨νb, hνb, hνb10, Kb, hB⟩ := e7_hb3Of D
  refine ⟨min νa νb, lt_min hνa hνb, (min_le_left _ _).trans hνa10, fun ν => max (Ka ν) (Kb ν),
    fun P hP hK hCI ρ₂ Ce Cs Cwe hρ₂ hCs hCwe hE6 => ?_⟩
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := ((hP.trans (min_le_left _ _)).trans hνa10 : P.ν0 ≤ kTip / 10)
  obtain ⟨ρa, Ca, c1a, hρa, hρaξ, hCa, hc1a, hasm⟩ :=
    hA P (hP.trans (min_le_left _ _)) ((le_max_left _ _).trans hK) hCI Ce
  obtain ⟨C₁, ρb, c1b, hC₁, hρb, hρbξ, hc1b, hb3⟩ :=
    hB P (hP.trans (min_le_right _ _)) ((le_max_right _ _).trans hK) hCI Ce Cs Cwe hCs hCwe
  obtain ⟨C₂, c₂, hC₂, hc₂, hE6'⟩ := hE6
  obtain ⟨ρh, c1h, hρh, hρhξ, hc1h, hint⟩ := e7_hintOf D P
  obtain ⟨r1, hr1, hr1ξ, c1w, hc1w, hwin⟩ := sigmaHatOf_window D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨rg, hrg, c1g, hc1g, hxge⟩ := xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨rs, hrs0, hrsξ, hrsa, hrsb, hrs2, hrsh⟩ : ∃ rs : ℝ, 0 < rs ∧ rs < xiStar ∧ rs ≤ ρa ∧ rs ≤ ρb ∧ rs ≤ ρ₂ ∧
      rs ≤ ρh :=
    ⟨min (min (min ρa ρb) ρ₂) ρh, lt_min (lt_min (lt_min hρa hρb) hρ₂) hρh,
      lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hρaξ,
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hC₁' : 0 ≤ max Ca C₁ := le_max_of_le_left hCa
  refine ⟨rs, max Ca C₁ + C₂, max (max (max c1a c1b) (max c₂ c1h)) (max (max c1w c1g) 2), hrs0, hrsξ,
    by positivity, ?_, ?_⟩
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


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7Body_of_esmOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7Body_of_esmOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
