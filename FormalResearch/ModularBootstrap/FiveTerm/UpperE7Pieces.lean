module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7EsmReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Assembly

/-!
# FIVE-U package E7, part 77: `Esm2Reg` from a three-piece decomposition

`PieceReg ρ₂ P Ce F` is `Esm2Reg` for an arbitrary family `F c d : ℝ → ℝ` in place of `Esm2 P c d`: a `C¹` extension `G` (derivative `D`)
of `F` across the finite junk set `B ⊇ Bad7`, and `|F| + |F'| ≤ C/c` off `B`.  `esm2Reg_of_pieces`: if `Esm2 = F₁ + F₂ + F₃` off `Bad7`
and each `Fᵢ` is a `PieceReg`, then `Esm2Reg`.  The pieces of the TeX proof of `cts:shifted-langer` (smooth-kernel Euler-Maclaurin with the
tip term, lattice-vs-Airy comparison, site/pair tails) are the three `Fᵢ`; see the run-21 block of `E7_WORKING_NOTES.md`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special

/-- `Esm2Reg` for a general family of functions (the quantitative content off a finite junk set containing `Bad7`). -/
def PieceReg (ρ₂ : ℝ) (P : UpperParams) (Ce Cs : ℝ) (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C₂ c₂ : ℝ, 0 ≤ C₂ ∧ 1 ≤ c₂ ∧ ∀ c d : ℝ, c₂ ≤ c → HeightHyps P Ce c →
    (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
    (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
    |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
    ∀ lo : ℝ, xiStar - ρ₂ ≤ lo → lo ≤ xiStar → ∃ G D : ℝ → ℝ, ∃ B : Set ℝ, B.Finite ∧
      (∀ x ∈ Icc lo (xsplit P.toCutoffParams c), Bad7 P c x → x ∈ B) ∧
      (∀ x ∈ Icc lo (xsplit P.toCutoffParams c), HasDerivWithinAt G (D x) (Icc lo (xsplit P.toCutoffParams c)) x) ∧
      ContinuousOn D (Icc lo (xsplit P.toCutoffParams c)) ∧
      (∀ x ∈ Icc lo (xsplit P.toCutoffParams c), ¬ Bad7 P c x → G x = F c d x) ∧
      ∀ x ∈ Ioo lo (xsplit P.toCutoffParams c), x ∉ B → |F c d x| + |deriv (F c d) x| ≤ C₂ / c

theorem esm2Reg_of_pieces {ρ₂ : ℝ} {P : UpperParams} {Ce Cs : ℝ} (F₁ F₂ F₃ : ℝ → ℝ → ℝ → ℝ)
    (hsplit : ∀ c d x : ℝ, ¬ Bad7 P c x → Esm2 P c d x = F₁ c d x + F₂ c d x + F₃ c d x)
    (h₁ : PieceReg ρ₂ P Ce Cs F₁) (h₂ : PieceReg ρ₂ P Ce Cs F₂) (h₃ : PieceReg ρ₂ P Ce Cs F₃) : Esm2Reg ρ₂ P Ce Cs := by
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := h₁
  obtain ⟨C₂, c₂, hC₂, hc₂, H₂⟩ := h₂
  obtain ⟨C₃, c₃, hC₃, hc₃, H₃⟩ := h₃
  refine ⟨C₁ + C₂ + C₃, max (max c₁ c₂) c₃, by positivity,
    le_trans hc₁ ((le_max_left _ _).trans (le_max_left _ _)), fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  have hc1 : c₁ ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc2 : c₂ ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc3 : c₃ ≤ c := (le_max_right _ _).trans hc
  obtain ⟨G₁, D₁, B₁, hf₁, hB₁, hGD₁, hDc₁, hGE₁, hb₁⟩ := H₁ c d hc1 hH hdisp heps hd hd3 lo hlo1 hlo2
  obtain ⟨G₂, D₂, B₂, hf₂, hB₂, hGD₂, hDc₂, hGE₂, hb₂⟩ := H₂ c d hc2 hH hdisp heps hd hd3 lo hlo1 hlo2
  obtain ⟨G₃, D₃, B₃, hf₃, hB₃, hGD₃, hDc₃, hGE₃, hb₃⟩ := H₃ c d hc3 hH hdisp heps hd hd3 lo hlo1 hlo2
  set xs := xsplit P.toCutoffParams c with hxs
  have hBf : (B₁ ∪ B₂ ∪ B₃).Finite := (hf₁.union hf₂).union hf₃
  refine ⟨fun x => G₁ x + G₂ x + G₃ x, fun x => D₁ x + D₂ x + D₃ x, B₁ ∪ B₂ ∪ B₃, hBf, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hb
    exact Or.inl (Or.inl (hB₁ x hx hb))
  · intro x hx
    exact ((hGD₁ x hx).add (hGD₂ x hx)).add (hGD₃ x hx)
  · exact (hDc₁.add hDc₂).add hDc₃
  · intro x hx hb
    show G₁ x + G₂ x + G₃ x = _
    rw [hsplit c d x hb, hGE₁ x hx hb, hGE₂ x hx hb, hGE₃ x hx hb]
  · intro x hx hxB
    have hx1 : x ∉ B₁ := fun h => hxB (Or.inl (Or.inl h))
    have hx2 : x ∉ B₂ := fun h => hxB (Or.inl (Or.inr h))
    have hx3 : x ∉ B₃ := fun h => hxB (Or.inr h)
    have hopen : (B₁ ∪ B₂ ∪ B₃)ᶜ ∈ 𝓝 x := (hBf.isClosed.isOpen_compl).mem_nhds hxB
    have hnb : ∀ᶠ y in 𝓝 x, y ∈ Ioo lo xs ∧ y ∉ B₁ ∪ B₂ ∪ B₃ := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2, hopen] with y hy1 hy2 using ⟨hy1, hy2⟩
    have hnbad : ∀ y, y ∈ Ioo lo xs → y ∉ B₁ ∪ B₂ ∪ B₃ → ¬ Bad7 P c y := fun y hy hyB hb =>
      hyB (Or.inl (Or.inl (hB₁ y (Ioo_subset_Icc_self hy) hb)))
    have hev : ∀ (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ),
        (∀ y ∈ Icc lo xs, ¬ Bad7 P c y → G y = F c d y) → G =ᶠ[𝓝 x] F c d := by
      intro G F hGE
      filter_upwards [hnb] with y hy
      exact hGE y (Ioo_subset_Icc_self hy.1) (hnbad y hy.1 hy.2)
    have hdr : ∀ (G : ℝ → ℝ) (D : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ),
        (∀ y ∈ Icc lo xs, HasDerivWithinAt G (D y) (Icc lo xs) y) →
        (∀ y ∈ Icc lo xs, ¬ Bad7 P c y → G y = F c d y) → HasDerivAt (F c d) (D x) x := by
      intro G D F hGD hGE
      have h1 : HasDerivAt G (D x) x := (hGD x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      exact h1.congr_of_eventuallyEq (hev G F hGE).symm
    have d1 := hdr G₁ D₁ F₁ hGD₁ hGE₁
    have d2 := hdr G₂ D₂ F₂ hGD₂ hGE₂
    have d3 := hdr G₃ D₃ F₃ hGD₃ hGE₃
    have hsum : HasDerivAt (fun y => F₁ c d y + F₂ c d y + F₃ c d y) (D₁ x + D₂ x + D₃ x) x := (d1.add d2).add d3
    have hE : Esm2 P c d =ᶠ[𝓝 x] fun y => F₁ c d y + F₂ c d y + F₃ c d y := by
      filter_upwards [hnb] with y hy
      exact hsplit c d y (hnbad y hy.1 hy.2)
    have hE2 : deriv (Esm2 P c d) x = D₁ x + D₂ x + D₃ x := by
      rw [hE.deriv_eq]; exact hsum.deriv
    have b1 := hb₁ x hx hx1
    have b2 := hb₂ x hx hx2
    have b3 := hb₃ x hx hx3
    rw [d1.deriv] at b1
    rw [d2.deriv] at b2
    rw [d3.deriv] at b3
    rw [hE2, hsplit c d x (hnbad x hx hxB)]
    have habs : |F₁ c d x + F₂ c d x + F₃ c d x| ≤ |F₁ c d x| + |F₂ c d x| + |F₃ c d x| := by
      refine (abs_add_le _ _).trans ?_
      linarith [abs_add_le (F₁ c d x) (F₂ c d x)]
    have habs2 : |D₁ x + D₂ x + D₃ x| ≤ |D₁ x| + |D₂ x| + |D₃ x| := by
      refine (abs_add_le _ _).trans ?_
      linarith [abs_add_le (D₁ x) (D₂ x)]
    have : (C₁ + C₂ + C₃) / c = C₁ / c + C₂ / c + C₃ / c := by ring
    rw [this]
    linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.esm2Reg_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms esm2Reg_of_pieces

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `Esm2Reg` for a general family of functions (the quantitative content off a finite junk set containing `Bad7`). -/
def PieceRegOf (D : UpperDatum) (ρ₂ : ℝ) (P : UpperParams) (Ce Cs : ℝ) (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C₂ c₂ : ℝ, 0 ≤ C₂ ∧ 1 ≤ c₂ ∧ ∀ c d : ℝ, c₂ ≤ c → HeightHypsOf D P Ce c →
    (∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
    (∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ Cs * lam c) →
    |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
    ∀ lo : ℝ, xiStar - ρ₂ ≤ lo → lo ≤ xiStar → ∃ G Dd : ℝ → ℝ, ∃ B : Set ℝ, B.Finite ∧
      (∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), Bad7Of D.toOuterTipDatum P c x → x ∈ B) ∧
      (∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), HasDerivWithinAt G (Dd x) (Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) x) ∧
      ContinuousOn Dd (Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) ∧
      (∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), ¬ Bad7Of D.toOuterTipDatum P c x → G x = F c d x) ∧
      ∀ x ∈ Ioo lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), x ∉ B → |F c d x| + |deriv (F c d) x| ≤ C₂ / c


theorem esm2Reg_of_piecesOf (D : UpperDatum) {ρ₂ : ℝ} {P : UpperParams} {Ce Cs : ℝ} (F₁ F₂ F₃ : ℝ → ℝ → ℝ → ℝ)
    (hsplit : ∀ c d x : ℝ, ¬ Bad7Of D.toOuterTipDatum P c x → Esm2Of D P c d x = F₁ c d x + F₂ c d x + F₃ c d x)
    (h₁ : PieceRegOf D ρ₂ P Ce Cs F₁) (h₂ : PieceRegOf D ρ₂ P Ce Cs F₂) (h₃ : PieceRegOf D ρ₂ P Ce Cs F₃) : Esm2RegOf D ρ₂ P Ce Cs := by
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := h₁
  obtain ⟨C₂, c₂, hC₂, hc₂, H₂⟩ := h₂
  obtain ⟨C₃, c₃, hC₃, hc₃, H₃⟩ := h₃
  refine ⟨C₁ + C₂ + C₃, max (max c₁ c₂) c₃, by positivity,
    le_trans hc₁ ((le_max_left _ _).trans (le_max_left _ _)), fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  have hc1 : c₁ ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc2 : c₂ ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc3 : c₃ ≤ c := (le_max_right _ _).trans hc
  obtain ⟨G₁, Dd₁, B₁, hf₁, hB₁, hGD₁, hDc₁, hGE₁, hb₁⟩ := H₁ c d hc1 hH hdisp heps hd hd3 lo hlo1 hlo2
  obtain ⟨G₂, Dd₂, B₂, hf₂, hB₂, hGD₂, hDc₂, hGE₂, hb₂⟩ := H₂ c d hc2 hH hdisp heps hd hd3 lo hlo1 hlo2
  obtain ⟨G₃, Dd₃, B₃, hf₃, hB₃, hGD₃, hDc₃, hGE₃, hb₃⟩ := H₃ c d hc3 hH hdisp heps hd hd3 lo hlo1 hlo2
  set xs := xsplitOf D.toOuterTipDatum P.toCutoffParams c with hxs
  have hBf : (B₁ ∪ B₂ ∪ B₃).Finite := (hf₁.union hf₂).union hf₃
  refine ⟨fun x => G₁ x + G₂ x + G₃ x, fun x => Dd₁ x + Dd₂ x + Dd₃ x, B₁ ∪ B₂ ∪ B₃, hBf, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hb
    exact Or.inl (Or.inl (hB₁ x hx hb))
  · intro x hx
    exact ((hGD₁ x hx).add (hGD₂ x hx)).add (hGD₃ x hx)
  · exact (hDc₁.add hDc₂).add hDc₃
  · intro x hx hb
    show G₁ x + G₂ x + G₃ x = _
    rw [hsplit c d x hb, hGE₁ x hx hb, hGE₂ x hx hb, hGE₃ x hx hb]
  · intro x hx hxB
    have hx1 : x ∉ B₁ := fun h => hxB (Or.inl (Or.inl h))
    have hx2 : x ∉ B₂ := fun h => hxB (Or.inl (Or.inr h))
    have hx3 : x ∉ B₃ := fun h => hxB (Or.inr h)
    have hopen : (B₁ ∪ B₂ ∪ B₃)ᶜ ∈ 𝓝 x := (hBf.isClosed.isOpen_compl).mem_nhds hxB
    have hnb : ∀ᶠ y in 𝓝 x, y ∈ Ioo lo xs ∧ y ∉ B₁ ∪ B₂ ∪ B₃ := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2, hopen] with y hy1 hy2 using ⟨hy1, hy2⟩
    have hnbad : ∀ y, y ∈ Ioo lo xs → y ∉ B₁ ∪ B₂ ∪ B₃ → ¬ Bad7Of D.toOuterTipDatum P c y := fun y hy hyB hb =>
      hyB (Or.inl (Or.inl (hB₁ y (Ioo_subset_Icc_self hy) hb)))
    have hev : ∀ (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ),
        (∀ y ∈ Icc lo xs, ¬ Bad7Of D.toOuterTipDatum P c y → G y = F c d y) → G =ᶠ[𝓝 x] F c d := by
      intro G F hGE
      filter_upwards [hnb] with y hy
      exact hGE y (Ioo_subset_Icc_self hy.1) (hnbad y hy.1 hy.2)
    have hdr : ∀ (G : ℝ → ℝ) (Dd : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ),
        (∀ y ∈ Icc lo xs, HasDerivWithinAt G (Dd y) (Icc lo xs) y) →
        (∀ y ∈ Icc lo xs, ¬ Bad7Of D.toOuterTipDatum P c y → G y = F c d y) → HasDerivAt (F c d) (Dd x) x := by
      intro G Dd F hGD hGE
      have h1 : HasDerivAt G (Dd x) x := (hGD x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      exact h1.congr_of_eventuallyEq (hev G F hGE).symm
    have d1 := hdr G₁ Dd₁ F₁ hGD₁ hGE₁
    have d2 := hdr G₂ Dd₂ F₂ hGD₂ hGE₂
    have d3 := hdr G₃ Dd₃ F₃ hGD₃ hGE₃
    have hsum : HasDerivAt (fun y => F₁ c d y + F₂ c d y + F₃ c d y) (Dd₁ x + Dd₂ x + Dd₃ x) x := (d1.add d2).add d3
    have hE : Esm2Of D P c d =ᶠ[𝓝 x] fun y => F₁ c d y + F₂ c d y + F₃ c d y := by
      filter_upwards [hnb] with y hy
      exact hsplit c d y (hnbad y hy.1 hy.2)
    have hE2 : deriv (Esm2Of D P c d) x = Dd₁ x + Dd₂ x + Dd₃ x := by
      rw [hE.deriv_eq]; exact hsum.deriv
    have b1 := hb₁ x hx hx1
    have b2 := hb₂ x hx hx2
    have b3 := hb₃ x hx hx3
    rw [d1.deriv] at b1
    rw [d2.deriv] at b2
    rw [d3.deriv] at b3
    rw [hE2, hsplit c d x (hnbad x hx hxB)]
    have habs : |F₁ c d x + F₂ c d x + F₃ c d x| ≤ |F₁ c d x| + |F₂ c d x| + |F₃ c d x| := by
      refine (abs_add_le _ _).trans ?_
      linarith [abs_add_le (F₁ c d x) (F₂ c d x)]
    have habs2 : |Dd₁ x + Dd₂ x + Dd₃ x| ≤ |Dd₁ x| + |Dd₂ x| + |Dd₃ x| := by
      refine (abs_add_le _ _).trans ?_
      linarith [abs_add_le (Dd₁ x) (Dd₂ x)]
    have : (C₁ + C₂ + C₃) / c = C₁ / c + C₂ / c + C₃ / c := by ring
    rw [this]
    linarith


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.esm2Reg_of_piecesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms esm2Reg_of_piecesOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
