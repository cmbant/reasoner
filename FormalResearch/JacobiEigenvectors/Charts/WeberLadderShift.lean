module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberLadderExpansion
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrectorFam

/-!
# Paper J, Phase III P5a: the `h`-expansion of the Weber propagators at a moving base point

Source: `lem:cha-weber-ladder`, `thm:eng-defect` (the one-step row difference of the defect).

`weber_symbolExp_family` (`WeberLadderExpansion.lean`) expands `Π_±(U, h)` at a base point `U` that does not depend on `h`.  The
row difference `D(u + h, h) - D(u, h)` of the defect (`BulkRowRegModel.lean`) needs the same expansion at the base point
`U + κ h` (`κ = 1`): `weber_Pi_family_shift` is `weber_symbolExp_family` for the propagators with `U` replaced by `U + κ h`, and
`model_rows_family_shift` is the expansion of the two components of the model defect row `(g₀, 0)` at the base point `U + κ h`
(`model_family_facts` is the case `κ = 0` with a bounded `Q₀`).  The constants are those of `weber_symbolExp_family`: they depend
only on the common bound `B`.
-/

@[expose] public section

noncomputable section

open Set Finset

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Engine

variable {α : Type*} {S : Set α}

/-- **Uniform `h`-expansion of the Weber propagators at the base point `U + κ h`.** -/
theorem weber_Pi_family_shift {L R a' b' B : ℝ} (hL : L < a') (hR : b' < R) (hB : 0 ≤ B) (κ : ℝ)
    (Y : α → ℝ → ℝ) (U : α → ℝ) (hY : ∀ a ∈ S, BSB (Icc L R) 4 B (Y a)) (hU : ∀ a ∈ S, U a ∈ Icc a' b') :
    (∀ i j, PAF S 3 (fun a h => weberPiP (Y a) (U a + κ * h) h i j)) ∧
    (∀ i j, PAF S 3 (fun a h => weberPiM (Y a) (U a + κ * h) h i j)) := by
  have hY3 : ∀ a ∈ S, BSB (Icc L R) 3 B (Y a) := fun a ha => (hY a ha).mono (by norm_num)
  have hUa : PAF S 3 (fun a h => U a) := PAF.of_bdd U (C := max |a'| |b'|) fun a ha => by
    have := hU a ha
    rw [abs_le]; constructor
    · linarith [neg_abs_le a', le_max_left |a'| |b'|, this.1, le_abs_self a']
    · linarith [le_abs_self b', le_max_right |a'| |b'|, this.2]
  have hUk : PAF S 3 (fun a h => U a + κ * h) := hUa.add (PAF.mul_left_const κ (PAF.hid 3))
  have hY0 : PAF S 3 (fun a h => Y a (U a + κ * h)) := PAF.shift hL hR hB Y U hY3 hU κ
  have hVp : PAF S 3 (fun a h => U a + κ * h + h) :=
    hUk.add (PAF.hid 3)
  have hVm : PAF S 3 (fun a h => U a + κ * h - h) :=
    hUk.sub (PAF.hid 3)
  have hσp : PAF S 3 (fun a h => weberStepUp (Y a) (U a + κ * h) h) :=
    (paf_dquot hL hR hB Y U hY hU (κ + 1) κ).congr fun a _ h => by
      unfold weberStepUp dquot
      by_cases h0 : h = 0
      · simp [h0]
      · simp only [h0, ite_false]; ring_nf
  have hσm : PAF S 3 (fun a h => weberStepDn (Y a) (U a + κ * h) h) :=
    (paf_dquot hL hR hB Y U hY hU (κ - 1) κ).congr fun a _ h => by
      unfold weberStepDn dquot
      by_cases h0 : h = 0
      · simp [h0]
      · simp only [h0, ite_false]; ring_nf
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · exact paf_flow_Mup hY0 hVp hσp hUk i j
  · exact paf_flow_Mdn hY0 hVm hσm hUk i j

/-- **Uniform expansions of the two rows of the model defect at the base point `U + κ h`** (`K = 0`, `m = 1`, row `(g₀, 0)`): the
family of data has common `BSB` bounds (`Y` of order four; `pp₀`, `qq₀`, `g₀` of order three), and `defectRow` is evaluated at
`u = U a + κ h`. -/
theorem model_rows_family_shift {L R a' b' B : ℝ} (hL : L < a') (hR : b' < R) (hB : 0 ≤ B) (κ : ℝ)
    (Y pp0 qq0 g0 : α → ℝ → ℝ) (U : α → ℝ)
    (hY : ∀ a ∈ S, BSB (Icc L R) 4 B (Y a)) (hpp : ∀ a ∈ S, BSB (Icc L R) 3 B (pp0 a))
    (hqq : ∀ a ∈ S, BSB (Icc L R) 3 B (qq0 a)) (hg : ∀ a ∈ S, BSB (Icc L R) 3 B (g0 a))
    (hU : ∀ a ∈ S, U a ∈ Icc a' b') (k : Fin 2) :
    PAF S 3 (fun a h => defectRow (fun s _ => pp0 a s) (fun u _ => qq0 a u) (fun u _ => g0 a u) (fun _ _ => 0)
      (weberPiP (Y a)) (weberPiM (Y a)) (U a + κ * h) h k) := by
  obtain ⟨P1, P2⟩ := weber_Pi_family_shift hL hR hB κ Y U hY hU
  have shp : ∀ c : ℝ, PAF S 3 (fun a h => pp0 a (U a + c * h)) := fun c => PAF.shift hL hR hB pp0 U hpp hU c
  have shq : ∀ c : ℝ, PAF S 3 (fun a h => qq0 a (U a + c * h)) := fun c => PAF.shift hL hR hB qq0 U hqq hU c
  have shg : ∀ c : ℝ, PAF S 3 (fun a h => g0 a (U a + c * h)) := fun c => PAF.shift hL hR hB g0 U hg hU c
  have pa : PAF S 3 (fun a h => pp0 a (U a + κ * h + h / 2)) := (shp (κ + 1 / 2)).congr fun a _ h => by ring_nf
  have pb : PAF S 3 (fun a h => pp0 a (U a + κ * h - h / 2)) := (shp (κ - 1 / 2)).congr fun a _ h => by ring_nf
  have ga : PAF S 3 (fun a h => g0 a (U a + κ * h + h)) := (shg (κ + 1)).congr fun a _ h => by ring_nf
  have gb : PAF S 3 (fun a h => g0 a (U a + κ * h - h)) := (shg (κ - 1)).congr fun a _ h => by ring_nf
  have gc : PAF S 3 (fun a h => g0 a (U a + κ * h)) := shg κ
  have qc : PAF S 3 (fun a h => qq0 a (U a + κ * h)) := shq κ
  fin_cases k
  · refine ((((pa.mul (P1 0 0)).mul ga).add ((pb.mul (P2 0 0)).mul gb)).sub (qc.mul gc)).congr fun a _ h => ?_
    simp [defectRow, vrow, rowMul]
    ring
  · refine (((pa.mul (P1 0 1)).mul ga).add ((pb.mul (P2 0 1)).mul gb)).congr fun a _ h => ?_
    simp [defectRow, vrow, rowMul]
    ring

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.model_rows_family_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms model_rows_family_shift

end FormalResearch.JacobiEigenvectors.Charts
