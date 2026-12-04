module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartDecomp

/-!
# FIVE-U package E7, part 96: window-level congruence for `PieceReg`

`PieceReg` only constrains the function off a finite set `B ⊇ Bad7 ∩ window`, so equality of two families off `Bad7` on the window
(for `c ≥ c₀`, under the `PieceReg` hypotheses) transfers `PieceReg`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special

/-- `PieceReg` is invariant under changing the family by one that agrees off `Bad7` on the window. -/
theorem pieceReg_congr_window {ρ₂ : ℝ} {P : UpperParams} {Ce Cs : ℝ} {F F' : ℝ → ℝ → ℝ → ℝ}
    (hF : PieceReg ρ₂ P Ce Cs F)
    (h : ∃ c0 : ℝ, ∀ c d : ℝ, c0 ≤ c → HeightHyps P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
      |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      ∀ lo : ℝ, xiStar - ρ₂ ≤ lo → lo ≤ xiStar →
        ∀ x ∈ Icc lo (xsplit P.toCutoffParams c), ¬ Bad7 P c x → F c d x = F' c d x) :
    PieceReg ρ₂ P Ce Cs F' := by
  obtain ⟨C, c₂, hC, hc₂, H⟩ := hF
  obtain ⟨c0, hc0⟩ := h
  refine ⟨C, max c₂ c0, hC, le_trans hc₂ (le_max_left _ _), fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  have hc2 : c₂ ≤ c := (le_max_left _ _).trans hc
  have hc0' : c0 ≤ c := (le_max_right _ _).trans hc
  obtain ⟨G, D, B, hf, hB, hGD, hDc, hGE, hb⟩ := H c d hc2 hH hdisp heps hd hd3 lo hlo1 hlo2
  have heq := hc0 c d hc0' hH hdisp heps hd hd3 lo hlo1 hlo2
  refine ⟨G, D, B, hf, hB, hGD, hDc, fun x hx hbd => (hGE x hx hbd).trans (heq x hx hbd), fun x hx hxB => ?_⟩
  have hnb : Bᶜ ∈ 𝓝 x := hf.isClosed.isOpen_compl.mem_nhds hxB
  have hev : F' c d =ᶠ[𝓝 x] F c d := by
    filter_upwards [hnb, Ioo_mem_nhds hx.1 hx.2] with y hyB hy
    exact (heq y (Ioo_subset_Icc_self hy) (fun hbd => hyB (hB y (Ioo_subset_Icc_self hy) hbd))).symm
  rw [hev.deriv_eq, hev.eq_of_nhds]
  exact hb x hx hxB

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_congr_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_congr_window

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `PieceReg` is invariant under changing the family by one that agrees off `Bad7` on the window. -/
theorem pieceReg_congr_windowOf (D : UpperDatum) {ρ₂ : ℝ} {P : UpperParams} {Ce Cs : ℝ} {F F' : ℝ → ℝ → ℝ → ℝ}
    (hF : PieceRegOf D ρ₂ P Ce Cs F)
    (h : ∃ c0 : ℝ, ∀ c d : ℝ, c0 ≤ c → HeightHypsOf D P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ Cs * lam c) →
      |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      ∀ lo : ℝ, xiStar - ρ₂ ≤ lo → lo ≤ xiStar →
        ∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), ¬ Bad7Of D.toOuterTipDatum P c x → F c d x = F' c d x) :
    PieceRegOf D ρ₂ P Ce Cs F' := by
  obtain ⟨C, c₂, hC, hc₂, H⟩ := hF
  obtain ⟨c0, hc0⟩ := h
  refine ⟨C, max c₂ c0, hC, le_trans hc₂ (le_max_left _ _), fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  have hc2 : c₂ ≤ c := (le_max_left _ _).trans hc
  have hc0' : c0 ≤ c := (le_max_right _ _).trans hc
  obtain ⟨G, Dd, B, hf, hB, hGD, hDc, hGE, hb⟩ := H c d hc2 hH hdisp heps hd hd3 lo hlo1 hlo2
  have heq := hc0 c d hc0' hH hdisp heps hd hd3 lo hlo1 hlo2
  refine ⟨G, Dd, B, hf, hB, hGD, hDc, fun x hx hbd => (hGE x hx hbd).trans (heq x hx hbd), fun x hx hxB => ?_⟩
  have hnb : Bᶜ ∈ 𝓝 x := hf.isClosed.isOpen_compl.mem_nhds hxB
  have hev : F' c d =ᶠ[𝓝 x] F c d := by
    filter_upwards [hnb, Ioo_mem_nhds hx.1 hx.2] with y hyB hy
    exact (heq y (Ioo_subset_Icc_self hy) (fun hbd => hyB (hB y (Ioo_subset_Icc_self hy) hbd))).symm
  rw [hev.deriv_eq, hev.eq_of_nhds]
  exact hb x hx hxB


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_congr_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_congr_windowOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
