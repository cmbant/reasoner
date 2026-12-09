module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftRowRegPi
public import FormalResearch.JacobiEigenvectors.Charts.SoftRowRegJets
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgePCDefect

/-!
# Paper J, charts (soft row regularity): uniform expansions of the PC model rows, generic in `μ₂`

Source: `charts.tex` `thm:cha-PC`, `eq:cha-defect-odd`; `thmB.tex` *Local residual*.

For the model PC chain `(P₀ + h² P₂, Q₀ + h² Q₂, g₀ = pcG0, 0, Π_±(ζ, μ₀ + h² μ₂))` (`pcPPM`, `pcQQM`, `pcMuM`),
`soft_row_paf` is the uniform order-3 `h`-expansion of the model defect rows at a base point `U + κ h`
(`pc_model_rows_family_shift`), for an arbitrary bounded `μ₂`, from the `BSB` data of `soft_thick_data`;
`soft_pi_bdd` is the uniform bound of `Π_±`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.Engine
open FormalResearch.JacobiEigenvectors.TheoremA

variable {Par : Type*} [TopologicalSpace Par]

/-- The PC model bond symbol `P₀ + h² P₂`. -/
abbrev pcPPM (F : SymbolFamily Par) (uc : Par → ℝ) (μ : Par) (x h : ℝ) : ℝ :=
  pcP0 F uc μ x + h ^ 2 * pcP2 F uc μ x

/-- The PC model diagonal symbol `Q₀ + h² Q₂` (`Q₀` the Langer symbol of `(P₀, ζ, μ₀)`). -/
abbrev pcQQM (F : SymbolFamily Par) (uc : Par → ℝ) (ζ : ℝ → ℝ) (μ0 : ℝ) (μ : Par) (x h : ℝ) : ℝ :=
  pcLanger0 (pcP0 F uc μ) ζ μ0 x + h ^ 2 * pcQ2 F uc μ x

/-- The PC model shift polynomial `μ₀ + h² μ₂`. -/
abbrev pcMuM (μ0 μ2 h : ℝ) : ℝ := μ0 + h ^ 2 * μ2

/-- **Uniform order-3 expansion of the PC model defect rows at the base point `U + κ h`**, generic in the bounded `μ₂`.
Hypotheses are the `BSB` data of `soft_thick_data` on the collar `[-2η - ε₁/2, 2η + ε₁/2] ⊇ [a', b']`. -/
theorem soft_row_paf {α : Type*} {S : Set α} (F : SymbolFamily Par) {K : Set Par} {η : ℝ} (uc : Par → ℝ)
    (D : SoftPCCoordC6Data F K η uc) {mu2 : Par → ℝ → ℝ} {δ2 Cmu2 ε1 B a' b' : ℝ} (hδ2_le0 : δ2 ≤ D.δ0)
    (hmu2_bd : ∀ μ ∈ K, ∀ α, |α| ≤ δ2 → |mu2 μ α| ≤ Cmu2) (hB0 : 0 ≤ B)
    (ha' : -2 * η - ε1 / 2 < a') (hb' : b' < 2 * η + ε1 / 2)
    (hζB : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 4 B (D.zeta μ α))
    (hgB : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B
      (fun x => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x))
    (hP0B : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B (pcP0 F uc μ))
    (hP2B : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B (pcP2 F uc μ))
    (hQ2B : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B (pcQ2 F uc μ))
    (hLB : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B
      (fun x => pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x))
    (b : α → Par × ℝ) (hb : ∀ a ∈ S, (b a).1 ∈ K ∧ (b a).2 ∈ Icc (-δ2) δ2)
    (U : α → ℝ) (hU : ∀ a ∈ S, U a ∈ Icc a' b') (κ : ℝ) (k : Fin 2) :
    PAF S 3 (fun a h => defectRow (pcPPM F uc (b a).1)
      (pcQQM F uc (D.zeta (b a).1 (b a).2) (D.mu0 (b a).1 (b a).2) (b a).1)
      (fun u _ => pcG0 (pcP0 F uc (b a).1) (D.zeta (b a).1 (b a).2) (D.mu0 (b a).1 (b a).2) u) (fun _ _ => 0)
      (pcPiP (D.zeta (b a).1 (b a).2) (pcMuM (D.mu0 (b a).1 (b a).2) (mu2 (b a).1 (b a).2)))
      (pcPiM (D.zeta (b a).1 (b a).2) (pcMuM (D.mu0 (b a).1 (b a).2) (mu2 (b a).1 (b a).2)))
      (U a + κ * h) h k) := by
  have hbα : ∀ a ∈ S, |(b a).2| ≤ D.δ0 := fun a ha => (abs_le.mpr (hb a ha).2).trans hδ2_le0
  have hμ_paf : PAF S 3 (fun a h => pcMuM (D.mu0 (b a).1 (b a).2) (mu2 (b a).1 (b a).2) h) :=
    PAF.of_three (fun a => D.mu0 (b a).1 (b a).2) (fun _ => 0) (fun a => mu2 (b a).1 (b a).2)
      (C := D.Cmu + |Cmu2| + 1)
      (fun a ha => ⟨by linarith [D.mu0_bd (b a).1 (hb a ha).1 (b a).2 (hbα a ha), abs_nonneg Cmu2],
        by rw [abs_zero]; linarith [D.hCmu, abs_nonneg Cmu2],
        by linarith [hmu2_bd (b a).1 (hb a ha).1 (b a).2 ((abs_le.mpr (hb a ha).2)), le_abs_self Cmu2, D.hCmu]⟩)
      0 1 one_pos (fun _ _ _ _ => by simp)
  have hh2_paf : PAF S 3 (fun (_ : α) (h : ℝ) => h ^ 2) :=
    PAF.of_three (fun _ => 0) (fun _ => 0) (fun _ => 1) (C := 1) (fun _ _ => by norm_num) 0 1 one_pos
      (fun _ _ _ _ => by simp)
  have shiftP : ∀ (G : Par → ℝ → ℝ), (∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2,
      BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B (G μ)) → ∀ c : ℝ,
      PAF S 3 (fun a h => G (b a).1 (U a + c * h)) := fun G hG c =>
    PAF.shift (S := S) ha' hb' hB0 (fun a => G (b a).1) U (fun a ha => hG _ (hb a ha).1 _ (hb a ha).2) hU c
  have hpp_sh : ∀ c : ℝ, PAF S 3 (fun a h => pcPPM F uc (b a).1 (U a + c * h) h) := fun c =>
    (shiftP (pcP0 F uc) hP0B c).add (hh2_paf.mul (shiftP (pcP2 F uc) hP2B c))
  have hqq : ∀ c : ℝ, PAF S 3 (fun a h => pcQQM F uc (D.zeta (b a).1 (b a).2) (D.mu0 (b a).1 (b a).2) (b a).1
      (U a + c * h) h) := fun c => by
    have h1 : PAF S 3 (fun a h => pcLanger0 (pcP0 F uc (b a).1) (D.zeta (b a).1 (b a).2) (D.mu0 (b a).1 (b a).2)
        (U a + c * h)) :=
      PAF.shift (S := S) ha' hb' hB0 (fun a => fun x => pcLanger0 (pcP0 F uc (b a).1) (D.zeta (b a).1 (b a).2)
        (D.mu0 (b a).1 (b a).2) x) U (fun a ha => hLB _ (hb a ha).1 _ (hb a ha).2) hU c
    exact h1.add (hh2_paf.mul (shiftP (pcQ2 F uc) hQ2B c))
  exact pc_model_rows_family_shift (S := S) ha' hb' hB0 κ (fun a => D.zeta (b a).1 (b a).2)
    (fun a => fun x => pcG0 (pcP0 F uc (b a).1) (D.zeta (b a).1 (b a).2) (D.mu0 (b a).1 (b a).2) x)
    (fun a => pcMuM (D.mu0 (b a).1 (b a).2) (mu2 (b a).1 (b a).2))
    (fun a => pcPPM F uc (b a).1) (fun a => pcQQM F uc (D.zeta (b a).1 (b a).2) (D.mu0 (b a).1 (b a).2) (b a).1) U
    (fun a ha => hζB _ (hb a ha).1 _ (hb a ha).2) (fun a ha => hgB _ (hb a ha).1 _ (hb a ha).2) hμ_paf
    ((hpp_sh (κ + 1 / 2)).congr fun _ _ _ => by ring_nf)
    ((hpp_sh (κ - 1 / 2)).congr fun _ _ _ => by ring_nf)
    (hqq κ) hU k

/-- **Uniform bound of the PC propagators `Π_±` of the model chain** on the base points `U a ∈ [a', b']`, small `h`. -/
theorem soft_pi_bdd {α : Type*} {S : Set α} (F : SymbolFamily Par) {K : Set Par} {η : ℝ} (uc : Par → ℝ)
    (D : SoftPCCoordC6Data F K η uc) {mu2 : Par → ℝ → ℝ} {δ2 Cmu2 ε1 B a' b' : ℝ} (hδ2_le0 : δ2 ≤ D.δ0)
    (hmu2_bd : ∀ μ ∈ K, ∀ α, |α| ≤ δ2 → |mu2 μ α| ≤ Cmu2) (hB0 : 0 ≤ B)
    (ha' : -2 * η - ε1 / 2 < a') (hb' : b' < 2 * η + ε1 / 2)
    (hζB : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 4 B (D.zeta μ α))
    (b : α → Par × ℝ) (hb : ∀ a ∈ S, (b a).1 ∈ K ∧ (b a).2 ∈ Icc (-δ2) δ2)
    (U : α → ℝ) (hU : ∀ a ∈ S, U a ∈ Icc a' b') :
    ∃ Bp δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ h : ℝ, |h| < δ → ∀ i j : Fin 2,
      |pcPiP (D.zeta (b a).1 (b a).2) (pcMuM (D.mu0 (b a).1 (b a).2) (mu2 (b a).1 (b a).2)) (U a) h i j| ≤ Bp ∧
      |pcPiM (D.zeta (b a).1 (b a).2) (pcMuM (D.mu0 (b a).1 (b a).2) (mu2 (b a).1 (b a).2)) (U a) h i j| ≤ Bp := by
  have hbα : ∀ a ∈ S, |(b a).2| ≤ D.δ0 := fun a ha => (abs_le.mpr (hb a ha).2).trans hδ2_le0
  have hμ_paf : PAF S 3 (fun a h => pcMuM (D.mu0 (b a).1 (b a).2) (mu2 (b a).1 (b a).2) h) :=
    PAF.of_three (fun a => D.mu0 (b a).1 (b a).2) (fun _ => 0) (fun a => mu2 (b a).1 (b a).2)
      (C := D.Cmu + |Cmu2| + 1)
      (fun a ha => ⟨by linarith [D.mu0_bd (b a).1 (hb a ha).1 (b a).2 (hbα a ha), abs_nonneg Cmu2],
        by rw [abs_zero]; linarith [D.hCmu, abs_nonneg Cmu2],
        by linarith [hmu2_bd (b a).1 (hb a ha).1 (b a).2 ((abs_le.mpr (hb a ha).2)), le_abs_self Cmu2, D.hCmu]⟩)
      0 1 one_pos (fun _ _ _ _ => by simp)
  obtain ⟨hP, hM, -⟩ := pc_props_paf (S := S) ha' hb' hB0 (fun a => D.zeta (b a).1 (b a).2)
    (fun a => pcMuM (D.mu0 (b a).1 (b a).2) (mu2 (b a).1 (b a).2)) U
    (fun a ha => hζB _ (hb a ha).1 _ (hb a ha).2) hμ_paf hU
  have key : ∀ i j : Fin 2, ∃ Bf δf : ℝ, 0 < δf ∧ ∀ a ∈ S, ∀ h : ℝ, |h| < δf →
      |pcPiP (D.zeta (b a).1 (b a).2) (pcMuM (D.mu0 (b a).1 (b a).2) (mu2 (b a).1 (b a).2)) (U a) h i j| ≤ Bf ∧
      |pcPiM (D.zeta (b a).1 (b a).2) (pcMuM (D.mu0 (b a).1 (b a).2) (mu2 (b a).1 (b a).2)) (U a) h i j| ≤ Bf := by
    intro i j
    obtain ⟨b1, d1, hd1, H1⟩ := (hP i j).bdd
    obtain ⟨b2, d2, hd2, H2⟩ := (hM i j).bdd
    refine ⟨max b1 b2, min d1 d2, lt_min hd1 hd2, fun a ha h hh => ⟨?_, ?_⟩⟩
    · exact (H1 a ha h (lt_of_lt_of_le hh (min_le_left _ _))).trans (le_max_left _ _)
    · exact (H2 a ha h (lt_of_lt_of_le hh (min_le_right _ _))).trans (le_max_right _ _)
  obtain ⟨b00, d00, hd00, H00⟩ := key 0 0
  obtain ⟨b01, d01, hd01, H01⟩ := key 0 1
  obtain ⟨b10, d10, hd10, H10⟩ := key 1 0
  obtain ⟨b11, d11, hd11, H11⟩ := key 1 1
  refine ⟨max (max b00 b01) (max b10 b11), min (min d00 d01) (min d10 d11),
    lt_min (lt_min hd00 hd01) (lt_min hd10 hd11), fun a ha h hh i j => ?_⟩
  fin_cases i <;> fin_cases j
  · have := H00 a ha h (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _)))
    exact ⟨this.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      this.2.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  · have := H01 a ha h (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _)))
    exact ⟨this.1.trans ((le_max_right _ _).trans (le_max_left _ _)),
      this.2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · have := H10 a ha h (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨this.1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      this.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · have := H11 a ha h (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨this.1.trans ((le_max_right _ _).trans (le_max_right _ _)),
      this.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.soft_row_paf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms soft_row_paf

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.soft_pi_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms soft_pi_bdd

end FormalResearch.JacobiEigenvectors.Charts
