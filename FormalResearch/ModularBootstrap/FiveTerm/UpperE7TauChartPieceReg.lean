module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceGeo
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# E7 window regularity from a smooth representative

The open-neighborhood representative in the contour argument for
`ctu:tip-kernel` (1) gives the `PieceReg` contract on the closed E7 window.
The finite exceptional set comes from the existing window geometry.
-/

@[expose] public section

open Set Filter Topology

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Ramped

/-- A quantitative `C¹` representative on an open neighborhood gives the
E7 `PieceReg` bound used in `ctu:tip-kernel` (1). Agreement with the original
function is only needed on the window off `Bad7`. -/
theorem pieceReg_of_contDiffOn_window
    {ρ₂ r B cgeo Ce Cs : ℝ} {P : UpperParams} {F : ℝ → ℝ → ℝ → ℝ}
    (hρ₂ : ρ₂ ≤ r) (hgeo : WindowGeo P r B cgeo)
    (h : ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧
      ∀ c d : ℝ, c₀ ≤ c → ∀ lo : ℝ, xiStar - ρ₂ ≤ lo → lo ≤ xiStar →
        ∃ (G : ℝ → ℝ) (U : Set ℝ), IsOpen U ∧ Icc lo (xsplit P.toCutoffParams c) ⊆ U ∧
          ContDiffOn ℝ 1 G U ∧
          (∀ x ∈ Icc lo (xsplit P.toCutoffParams c), ¬ Bad7 P c x → G x = F c d x) ∧
          ∀ x ∈ Icc lo (xsplit P.toCutoffParams c), |G x| + |deriv G x| ≤ C / c) :
    PieceReg ρ₂ P Ce Cs F := by
  obtain ⟨C, c₀, hC, hc₀, hrep⟩ := h
  refine ⟨C, max c₀ cgeo, hC, hc₀.trans (le_max_left _ _), ?_⟩
  intro c d hc _ _ _ _ _ lo hlo hloξ
  have hc₀' := (le_max_left c₀ cgeo).trans hc
  have hcgeo := (le_max_right c₀ cgeo).trans hc
  obtain ⟨hN, hwindow⟩ := hgeo c hcgeo
  obtain ⟨hmono, _, _, hchart⟩ := hwindow lo (by linarith only [hρ₂, hlo]) hloξ
  obtain ⟨G, U, hU, hsub, hG, heq, hbound⟩ := hrep c d hc₀' lo hlo hloξ
  let J := Icc lo (xsplit P.toCutoffParams c)
  let bad : Set ℝ := {x | x ∈ J ∧ Bad7 P c x}
  have hbad : bad.Finite := bad7_window_finite P c lo (by omega) hmono hchart
  have hd : ∀ x ∈ J, HasDerivAt G (deriv G x) x :=
    fun x hx => ((hG.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hsub hx))).hasDerivAt
  refine ⟨G, deriv G, bad, hbad, fun x hx hbx => ⟨hx, hbx⟩,
    fun x hx => (hd x hx).hasDerivWithinAt,
    (hG.continuousOn_deriv_of_isOpen hU le_rfl).mono hsub, heq, ?_⟩
  intro x hx hxB
  have hnb : badᶜ ∈ 𝓝 x := hbad.isClosed.isOpen_compl.mem_nhds hxB
  have hev : G =ᶠ[𝓝 x] F c d := by
    filter_upwards [hnb, Ioo_mem_nhds hx.1 hx.2] with y hyB hy
    have hyJ := Ioo_subset_Icc_self hy
    exact heq y hyJ (fun hby => hyB ⟨hyJ, hby⟩)
  rw [← hev.deriv_eq, ← hev.eq_of_nhds]
  exact hbound x (Ioo_subset_Icc_self hx)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_of_contDiffOn_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_of_contDiffOn_window

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- A quantitative `C¹` representative on an open neighborhood gives the
E7 `PieceReg` bound used in `ctu:tip-kernel` (1). Agreement with the original
function is only needed on the window off `Bad7`. -/
theorem pieceReg_of_contDiffOn_windowOf (D : UpperDatum)
    {ρ₂ r B cgeo Ce Cs : ℝ} {P : UpperParams} {F : ℝ → ℝ → ℝ → ℝ}
    (hρ₂ : ρ₂ ≤ r) (hgeo : WindowGeoOf D.toOuterTipDatum P r B cgeo)
    (h : ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧
      ∀ c d : ℝ, c₀ ≤ c → ∀ lo : ℝ, xiStar - ρ₂ ≤ lo → lo ≤ xiStar →
        ∃ (G : ℝ → ℝ) (U : Set ℝ), IsOpen U ∧ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ⊆ U ∧
          ContDiffOn ℝ 1 G U ∧
          (∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), ¬ Bad7Of D.toOuterTipDatum P c x → G x = F c d x) ∧
          ∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), |G x| + |deriv G x| ≤ C / c) :
    PieceRegOf D ρ₂ P Ce Cs F := by
  obtain ⟨C, c₀, hC, hc₀, hrep⟩ := h
  refine ⟨C, max c₀ cgeo, hC, hc₀.trans (le_max_left _ _), ?_⟩
  intro c d hc _ _ _ _ _ lo hlo hloξ
  have hc₀' := (le_max_left c₀ cgeo).trans hc
  have hcgeo := (le_max_right c₀ cgeo).trans hc
  obtain ⟨hN, hwindow⟩ := hgeo c hcgeo
  obtain ⟨hmono, _, _, hchart⟩ := hwindow lo (by linarith only [hρ₂, hlo]) hloξ
  obtain ⟨G, U, hU, hsub, hG, heq, hbound⟩ := hrep c d hc₀' lo hlo hloξ
  let J := Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c)
  let bad : Set ℝ := {x | x ∈ J ∧ Bad7Of D.toOuterTipDatum P c x}
  have hbad : bad.Finite := bad7_window_finiteOf D.toOuterTipDatum P c lo (by omega) hmono hchart
  have hd : ∀ x ∈ J, HasDerivAt G (deriv G x) x :=
    fun x hx => ((hG.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hsub hx))).hasDerivAt
  refine ⟨G, deriv G, bad, hbad, fun x hx hbx => ⟨hx, hbx⟩,
    fun x hx => (hd x hx).hasDerivWithinAt,
    (hG.continuousOn_deriv_of_isOpen hU le_rfl).mono hsub, heq, ?_⟩
  intro x hx hxB
  have hnb : badᶜ ∈ 𝓝 x := hbad.isClosed.isOpen_compl.mem_nhds hxB
  have hev : G =ᶠ[𝓝 x] F c d := by
    filter_upwards [hnb, Ioo_mem_nhds hx.1 hx.2] with y hyB hy
    have hyJ := Ioo_subset_Icc_self hy
    exact heq y hyJ (fun hby => hyB ⟨hyJ, hby⟩)
  rw [← hev.deriv_eq, ← hev.eq_of_nhds]
  exact hbound x (Ioo_subset_Icc_self hx)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_of_contDiffOn_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_of_contDiffOn_windowOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
