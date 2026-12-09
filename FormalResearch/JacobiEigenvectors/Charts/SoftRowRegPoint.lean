module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftRowRegPAF

/-!
# Paper J, charts (soft row regularity): pointwise `K = 0` engine and parity for the PC model rows

Source: `thm:eng-corr` (`K = 0`), `charts.tex` `thm:cha-PC`.

* `pcRowM`: the model defect row `(g₀, 0)` of the PC model chain at base point `x`;
* `soft_row_pointwise`: pointwise `|pcRowM| ≤ C h²` for both rows at every base point of the thick collar
  (`pc_K0_engine`), for an arbitrary `μ₂`;
* `pcRowM_odd`: the second row is odd in `h` (`pc_par_Pi`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.Engine
open FormalResearch.JacobiEigenvectors.TheoremA

variable {Par : Type*} [TopologicalSpace Par]

/-- The model defect row `(g₀, 0)` of the PC model chain `(P₀ + h² P₂, Q₀ + h² Q₂, μ₀ + h² μ₂)` at the base point `x`. -/
abbrev pcRowM (F : SymbolFamily Par) (uc : Par → ℝ) (ζ : ℝ → ℝ) (μ0 μ2 : ℝ) (μ : Par) (x h : ℝ) (k : Fin 2) : ℝ :=
  defectRow (pcPPM F uc μ) (pcQQM F uc ζ μ0 μ) (fun u _ => pcG0 (pcP0 F uc μ) ζ μ0 u) (fun _ _ => 0)
    (pcPiP ζ (pcMuM μ0 μ2)) (pcPiM ζ (pcMuM μ0 μ2)) x h k

omit [TopologicalSpace Par] in
/-- `pcRowM` with the symbols frozen at `h` (for continuity in the base point). -/
lemma pcRowM_eq_fixed (F : SymbolFamily Par) (uc : Par → ℝ) (ζ : ℝ → ℝ) (μ0 μ2 : ℝ) (μ : Par) (x h : ℝ) (k : Fin 2) :
    pcRowM F uc ζ μ0 μ2 μ x h k = defectRow (fun s _ => pcPPM F uc μ s h) (fun u _ => pcQQM F uc ζ μ0 μ u h)
      (fun u _ => pcG0 (pcP0 F uc μ) ζ μ0 u) (fun _ _ => 0) (pcPiP ζ (pcMuM μ0 μ2)) (pcPiM ζ (pcMuM μ0 μ2)) x h k := rfl

omit [TopologicalSpace Par] in
/-- The second model defect row is odd in `h`. -/
lemma pcRowM_odd (F : SymbolFamily Par) (uc : Par → ℝ) (ζ : ℝ → ℝ) (μ0 μ2 : ℝ) (μ : Par) (x h : ℝ) :
    pcRowM F uc ζ μ0 μ2 μ x (-h) 1 = -pcRowM F uc ζ μ0 μ2 μ x h 1 := by
  have hμe : ∀ t, pcMuM μ0 μ2 (-t) = pcMuM μ0 μ2 t := fun t => by simp only [pcMuM]; ring
  have hpar := pc_par_Pi ζ (pcMuM μ0 μ2) hμe x h
  have hpar' := pc_par_Pi ζ (pcMuM μ0 μ2) hμe x (-h)
  rw [neg_neg] at hpar'
  have h01P : pcPiP ζ (pcMuM μ0 μ2) x (-h) 0 1 = -(pcPiM ζ (pcMuM μ0 μ2) x h 0 1) := by
    have := congrFun (congrFun hpar 0) 1
    simp only [Sg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, mul_neg] at this
    linarith
  have h01M : pcPiM ζ (pcMuM μ0 μ2) x (-h) 0 1 = -(pcPiP ζ (pcMuM μ0 μ2) x h 0 1) := by
    have := congrFun (congrFun hpar' 0) 1
    simp only [Sg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, mul_neg] at this
    linarith
  simp only [pcRowM, defectRow, vrow, rowMul, Matrix.cons_val_zero, Matrix.cons_val_one, h01P, h01M]
  have hpp1 : pcPPM F uc μ (x + -h / 2) (-h) = pcPPM F uc μ (x - h / 2) h := by
    have e1 : x + -h / 2 = x - h / 2 := by ring
    rw [e1]; simp only [pcPPM]; ring
  have hpp2 : pcPPM F uc μ (x - -h / 2) (-h) = pcPPM F uc μ (x + h / 2) h := by
    have e1 : x - -h / 2 = x + h / 2 := by ring
    rw [e1]; simp only [pcPPM]; ring
  have e3 : x + -h = x - h := by ring
  have e4 : x - -h = x + h := by ring
  rw [hpp1, hpp2, e3, e4]; ring

/-- **Pointwise `O(h²)` of both model defect rows** (`pc_K0_engine`), at every base point `x` of the collar
`[-2η - ε₁/16, 2η + ε₁/16]`, for an arbitrary shift coefficient `μ₂`. -/
theorem soft_row_pointwise (F : SymbolFamily Par) {K : Set Par} {η : ℝ} (uc : Par → ℝ)
    (D : SoftPCCoordC6Data F K η uc) {mu2 : Par → ℝ → ℝ} {δ2 ε1 B : ℝ} (hB0 : 0 ≤ B)
    (hε1 : 0 < ε1)
    (hP0B : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B (pcP0 F uc μ))
    (hP2B : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B (pcP2 F uc μ))
    (hQ2B : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B (pcQ2 F uc μ))
    (hLB : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B
      (fun x => pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x))
    (hpt : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ x ∈ Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2),
        ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (D.zeta μ α) x ∧
        ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (pcP0 F uc μ) x ∧
        ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (pcP2 F uc μ) x ∧
        0 < pcV0bar (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x)
    {μ : Par} (hμ : μ ∈ K) {α : ℝ} (hα : α ∈ Icc (-δ2) δ2) {x : ℝ}
    (hx : x ∈ Icc (-2 * η - ε1 / 16) (2 * η + ε1 / 16)) (k : Fin 2) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      |pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ x h k| ≤ C * |h| ^ 2 := by
  have hεk : 0 < ε1 / 8 := by linarith
  have hsub_k : ∀ u ∈ Icc (x - 2 * (ε1 / 8)) (x + 2 * (ε1 / 8)), u ∈ Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2) :=
    fun u hu => ⟨by linarith [hu.1, hx.1], by linarith [hu.2, hx.2]⟩
  have hμ_u : PAF (univ : Set Unit) 3 (fun _ h => pcMuM (D.mu0 μ α) (mu2 μ α) h) :=
    PAF.of_three (fun _ => D.mu0 μ α) (fun _ => 0) (fun _ => mu2 μ α)
      (C := |D.mu0 μ α| + |mu2 μ α| + 1)
      (fun _ _ => ⟨by linarith [abs_nonneg (mu2 μ α)], by rw [abs_zero]; positivity,
        by linarith [abs_nonneg (D.mu0 μ α)]⟩)
      0 1 one_pos (fun _ _ _ _ => by simp)
  have hI_k : Icc (x - ε1 / 8) (x + ε1 / 8) ⊆ Icc (-2 * η - ε1 / 4) (2 * η + ε1 / 4) :=
    Icc_subset_Icc (by linarith [hx.1]) (by linarith [hx.2])
  have hh2_k : PAF (Icc (x - ε1 / 8) (x + ε1 / 8)) 3 (fun _ h => h ^ 2) :=
    PAF.of_three (fun _ => 0) (fun _ => 0) (fun _ => 1) (C := 1) (fun _ _ => by norm_num) 0 1 one_pos
      (fun _ _ _ _ => by simp)
  have hpp_k : ∀ c : ℝ, PAF (Icc (x - ε1 / 8) (x + ε1 / 8)) 3 (fun u h => pcPPM F uc μ (u + c * h) h) := fun c => by
    have h0 := PAF.shift (by linarith : -2 * η - ε1 / 2 < -2 * η - ε1 / 4)
      (by linarith : 2 * η + ε1 / 4 < 2 * η + ε1 / 2) hB0 (fun _ => pcP0 F uc μ) id
      (fun _ _ => hP0B μ hμ α hα) (fun u hu => hI_k hu) c
    have h2 := PAF.shift (by linarith : -2 * η - ε1 / 2 < -2 * η - ε1 / 4)
      (by linarith : 2 * η + ε1 / 4 < 2 * η + ε1 / 2) hB0 (fun _ => pcP2 F uc μ) id
      (fun _ _ => hP2B μ hμ α hα) (fun u hu => hI_k hu) c
    exact h0.add (hh2_k.mul h2)
  have hqq_k : PAF (Icc (x - ε1 / 8) (x + ε1 / 8)) 3
      (fun u h => pcQQM F uc (D.zeta μ α) (D.mu0 μ α) μ u h) := by
    have h1 := PAF.shift (by linarith : -2 * η - ε1 / 2 < -2 * η - ε1 / 4)
      (by linarith : 2 * η + ε1 / 4 < 2 * η + ε1 / 2) hB0
      (fun _ => fun u => pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) u) id
      (fun _ _ => hLB μ hμ α hα) (fun u hu => hI_k hu) 0
    have h2 := PAF.shift (by linarith : -2 * η - ε1 / 2 < -2 * η - ε1 / 4)
      (by linarith : 2 * η + ε1 / 4 < 2 * η + ε1 / 2) hB0 (fun _ => pcQ2 F uc μ) id
      (fun _ _ => hQ2B μ hμ α hα) (fun u hu => hI_k hu) 0
    exact (h1.add (hh2_k.mul h2)).congr fun u _ h => by simp
  have e1 : (fun s => pcPPM F uc μ s 0) = pcP0 F uc μ := funext fun s => by simp only [pcPPM]; ring
  have e2 : pcMuM (D.mu0 μ α) (mu2 μ α) 0 = D.mu0 μ α := by simp only [pcMuM]; ring
  have hK0 := pc_K0_engine (a := x) (b := x) (η := ε1 / 8) (ζ := D.zeta μ α)
    (μh := pcMuM (D.mu0 μ α) (mu2 μ α)) (pp := pcPPM F uc μ)
    (qq := pcQQM F uc (D.zeta μ α) (D.mu0 μ α) μ) le_rfl hεk
    (fun t => by simp only [pcMuM]; ring) hμ_u
    (fun s t => by simp only [pcPPM]; ring) (fun u t => by simp only [pcQQM]; ring)
    (fun u hu => (hpt μ hμ α hα u (hsub_k u hu)).1)
    (fun u hu => ((hpt μ hμ α hα u (hsub_k u hu)).2.1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp only [pcPPM]; ring))
    (fun u hu => by rw [e1, e2]; exact (hpt μ hμ α hα u (hsub_k u hu)).2.2.2)
    (fun u _ => by rw [e1, e2]; simp only [pcQQM]; ring)
    hpp_k hqq_k
  obtain ⟨C, δ, hδ, H⟩ := hK0.1 k
  refine ⟨C, δ, hδ, fun h hh => ?_⟩
  have := H x ⟨le_rfl, le_rfl⟩ h hh
  rw [e1, e2] at this
  exact this

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.soft_row_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms soft_row_pointwise

end FormalResearch.JacobiEigenvectors.Charts
