module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftRowRegLattice
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberChainCore

/-!
# Paper J, charts (soft row regularity): the four `SoftRowReg` bounds for the explicit soft PC patch

Source: `thmB.tex` *Local residual* (`O(h^{m+1})` defect row, `O(h^{m+2})` one-step difference, `m = 1`), `thm:cha-PC`.

`soft_rowreg_explicit`: for the patch-2 fields of `softChain` (`pp 2 = pcPP`, `qq 2 = weberQQ`, `AA 2 = g₀(· - u_c)`, `BB 2 = 0`,
`Π_± 2 = pcPiP/pcPiM (ζ(· - u_c)) (μ₀ + h² μ₂)`), uniformly in `μ ∈ K`, `|X - bandHi μ| ≤ δ₂`, `N ≥ N₂`, on the rows
`j₁ ≤ n < N_R` (`j₁ = jj 1 = weberNR (u_c - η) h`, `N_R = weberNR (u_c + 2η) h`): `Π_+` is bounded with `O(h)` one-step difference,
`defectRow` is `O(h²)` (`n ≤ N_R`) with `O(h³)` one-step difference.  It holds for every bounded `μ₂`, from `soft_row_model` and
`soft_lat_diff`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.Engine
open FormalResearch.JacobiEigenvectors.TheoremA

variable {Par : Type*} [TopologicalSpace Par]

set_option maxHeartbeats 800000 in
/-- **The explicit soft patch-2 row bounds of `SoftRowReg`** (module docstring). -/
theorem soft_rowreg_explicit (F : SymbolFamily Par) {K : Set Par} (hK : IsCompact K) (hH : HypOn F K)
    {r : ℕ} (hEK : EK F K 1 r) {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (D : SoftPCCoordC6Data F K η uc) {mu2 : Par → ℝ → ℝ} {δ2 Cmu2 : ℝ} (hδ2 : 0 < δ2) (hδ2_le0 : δ2 ≤ D.δ0)
    (hδ2_μ : δ2 ≤ 1 / (4 * D.Cmu0 * D.dp ^ 2)) (hmu2_bd : ∀ μ ∈ K, ∀ α, |α| ≤ δ2 → |mu2 μ α| ≤ Cmu2) :
    ∃ (N2 : ℕ) (CPi CD0 CD1 : ℝ), 0 ≤ CPi ∧ 0 ≤ CD0 ∧ 0 ≤ CD1 ∧
      ∀ μ ∈ K, ∀ X : ℝ, |X - F.bandHi μ| ≤ δ2 → ∀ N : ℕ, N2 ≤ N →
        (∀ n : ℤ, weberNR (uc μ - η) (F.step N) ≤ n → n < weberNR (uc μ + 2 * η) (F.step N) → ∀ i j : Fin 2,
          |pcPiP (fun u => D.zeta μ (F.bandHi μ - X) (u - uc μ))
            (muEvenPoly (fun r => if r = 0 then D.mu0 μ (F.bandHi μ - X)
              else if r = 1 then mu2 μ (F.bandHi μ - X) else 0) 2) (uNode (F.step N) n) (F.step N) i j| ≤ CPi) ∧
        (∀ n : ℤ, weberNR (uc μ - η) (F.step N) ≤ n → n + 1 < weberNR (uc μ + 2 * η) (F.step N) → ∀ i j : Fin 2,
          |pcPiP (fun u => D.zeta μ (F.bandHi μ - X) (u - uc μ))
              (muEvenPoly (fun r => if r = 0 then D.mu0 μ (F.bandHi μ - X)
                else if r = 1 then mu2 μ (F.bandHi μ - X) else 0) 2) (uNode (F.step N) (n + 1)) (F.step N) i j -
            pcPiP (fun u => D.zeta μ (F.bandHi μ - X) (u - uc μ))
              (muEvenPoly (fun r => if r = 0 then D.mu0 μ (F.bandHi μ - X)
                else if r = 1 then mu2 μ (F.bandHi μ - X) else 0) 2) (uNode (F.step N) n) (F.step N) i j| ≤
            CPi * F.step N) ∧
        (∀ n : ℤ, weberNR (uc μ - η) (F.step N) ≤ n → n ≤ weberNR (uc μ + 2 * η) (F.step N) → ∀ i : Fin 2,
          |defectRow (pcPP F μ N) (weberQQ F μ N X)
              (fun u _ => pcG0 (pcP0 F uc μ) (D.zeta μ (F.bandHi μ - X)) (D.mu0 μ (F.bandHi μ - X)) (u - uc μ))
              (fun _ _ => 0)
              (pcPiP (fun u => D.zeta μ (F.bandHi μ - X) (u - uc μ))
                (muEvenPoly (fun r => if r = 0 then D.mu0 μ (F.bandHi μ - X)
                  else if r = 1 then mu2 μ (F.bandHi μ - X) else 0) 2))
              (pcPiM (fun u => D.zeta μ (F.bandHi μ - X) (u - uc μ))
                (muEvenPoly (fun r => if r = 0 then D.mu0 μ (F.bandHi μ - X)
                  else if r = 1 then mu2 μ (F.bandHi μ - X) else 0) 2))
              (uNode (F.step N) n) (F.step N) i| ≤ CD0 * F.step N ^ 2) ∧
        (∀ n : ℤ, weberNR (uc μ - η) (F.step N) ≤ n → n < weberNR (uc μ + 2 * η) (F.step N) → ∀ i : Fin 2,
          |defectRow (pcPP F μ N) (weberQQ F μ N X)
              (fun u _ => pcG0 (pcP0 F uc μ) (D.zeta μ (F.bandHi μ - X)) (D.mu0 μ (F.bandHi μ - X)) (u - uc μ))
              (fun _ _ => 0)
              (pcPiP (fun u => D.zeta μ (F.bandHi μ - X) (u - uc μ))
                (muEvenPoly (fun r => if r = 0 then D.mu0 μ (F.bandHi μ - X)
                  else if r = 1 then mu2 μ (F.bandHi μ - X) else 0) 2))
              (pcPiM (fun u => D.zeta μ (F.bandHi μ - X) (u - uc μ))
                (muEvenPoly (fun r => if r = 0 then D.mu0 μ (F.bandHi μ - X)
                  else if r = 1 then mu2 μ (F.bandHi μ - X) else 0) 2))
              (uNode (F.step N) (n + 1)) (F.step N) i -
            defectRow (pcPP F μ N) (weberQQ F μ N X)
              (fun u _ => pcG0 (pcP0 F uc μ) (D.zeta μ (F.bandHi μ - X)) (D.mu0 μ (F.bandHi μ - X)) (u - uc μ))
              (fun _ _ => 0)
              (pcPiP (fun u => D.zeta μ (F.bandHi μ - X) (u - uc μ))
                (muEvenPoly (fun r => if r = 0 then D.mu0 μ (F.bandHi μ - X)
                  else if r = 1 then mu2 μ (F.bandHi μ - X) else 0) 2))
              (pcPiM (fun u => D.zeta μ (F.bandHi μ - X) (u - uc μ))
                (muEvenPoly (fun r => if r = 0 then D.mu0 μ (F.bandHi μ - X)
                  else if r = 1 then mu2 μ (F.bandHi μ - X) else 0) 2))
              (uNode (F.step N) n) (F.step N) i| ≤ CD1 * F.step N ^ 3) := by
  obtain ⟨εc, Bg, Bp, Lp, C0, C1, δm, hεc, hεcD, hBg, hBp, hLp, hC0, hC1, hδm, hδmε, hδm1, Hm⟩ :=
    soft_row_model F hK hH hEK hη uc huc_spec D hδ2 hδ2_le0 hδ2_μ hmu2_bd
  obtain ⟨Cd, h1, hCd, hh1, Hd⟩ := soft_lat_diff (mu2 := mu2) (δ2 := δ2) F hK hH hEK hη uc huc_spec D hδ2_le0
    hεc hεcD hBg hBp
  set t : ℝ := min (min (δm / 2) (h1 / 2)) η with ht_def
  have ht : 0 < t := lt_min (lt_min (by positivity) (by positivity)) hη
  obtain ⟨N2, hN2⟩ := exists_step_le F ht
  refine ⟨N2, max Bp Lp, C0 + Cd, C1 + 2 * Cd, le_max_of_le_left hBp, by positivity, by positivity, ?_⟩
  intro μ hμ X hX N hN
  set h := F.step N with hh_def
  have hh : 0 < h := FormalResearch.JB.stepSize_pos F.L_pos N
  have hle : h ≤ t := hN2 N hN
  have hhδ : h < δm := by
    have := (hle.trans (le_trans (min_le_left _ _) (min_le_left _ _))); linarith [hδm]
  have hhh1 : h < h1 := by
    have := (hle.trans (le_trans (min_le_left _ _) (min_le_right _ _))); linarith [hh1]
  have hhη : h ≤ η := hle.trans (min_le_right _ _)
  have hh1' : h ≤ 1 := by
    have := (hle.trans (le_trans (min_le_left _ _) (min_le_left _ _))); linarith [hδm1, hδm]
  set α := F.bandHi μ - X with hα_def
  have hα : α ∈ Icc (-δ2) δ2 := by
    have := abs_le.mp hX
    constructor <;> linarith [this.1, this.2]
  have hαX : F.bandHi μ - X = α := rfl
  obtain ⟨Hg, HPi, HLip, Hrow, Hstep⟩ := Hm μ hμ α hα
  set j1 := weberNR (uc μ - η) h with hj1
  set nr := weberNR (uc μ + 2 * η) h with hnr
  have hμh_eq : muEvenPoly (fun r => if r = 0 then D.mu0 μ α else if r = 1 then mu2 μ α else 0) 2 =
      pcMuM (D.mu0 μ α) (mu2 μ α) := by
    funext s; rw [muEvenPoly_two]; simp [pcMuM]
  have hu_j1_gt : uc μ - η - h < uNode h j1 := by
    have h1' : uc μ - η < uNode h (j1 + 1) := lt_uNode_weberNR_succ hh
    have h2 : uNode h (j1 + 1) = uNode h j1 + h := by unfold uNode; push_cast; ring
    linarith only [h1', h2]
  have hu_nr_le : uNode h nr ≤ uc μ + 2 * η := uNode_weberNR_le hh
  have hnode : ∀ n : ℤ, j1 ≤ n → n ≤ nr → uNode h n - uc μ ∈ Icc (-2 * η) (2 * η) := fun n hn1 hn2 =>
    ⟨by linarith only [hu_j1_gt, SoftEdgeChart.uNode_mono_le hh.le hn1, hhη, hη],
     by linarith only [SoftEdgeChart.uNode_mono_le hh.le hn2, hu_nr_le]⟩
  have hnode_succ : ∀ n : ℤ, uNode h (n + 1) - uc μ = (uNode h n - uc μ) + h := fun n => by
    unfold uNode; push_cast; ring
  have hthick : ∀ x ∈ Icc (-2 * η) (2 * η), x ∈ Icc (-2 * η - εc) (2 * η + εc) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdiff := Hd μ hμ α hα X N hhh1 Hg (fun x hx i j => HPi x hx h hh hhδ i j) hαX
  have hlat : ∀ k : Fin 2, ∀ n : ℤ, j1 ≤ n → n ≤ nr → ∀ x : ℝ, x = uNode h n - uc μ →
      |defectRow (pcPP F μ N) (weberQQ F μ N X)
          (fun u _ => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (u - uc μ)) (fun _ _ => 0)
          (pcPiP (fun u => D.zeta μ α (u - uc μ)) (muEvenPoly (fun r => if r = 0 then D.mu0 μ α
            else if r = 1 then mu2 μ α else 0) 2))
          (pcPiM (fun u => D.zeta μ α (u - uc μ)) (muEvenPoly (fun r => if r = 0 then D.mu0 μ α
            else if r = 1 then mu2 μ α else 0) 2)) (uNode h n) h k -
        pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ x h k| ≤ Cd * h ^ 4 := by
    intro k n hn1 hn2 x hx
    rw [defectRow_pc_shift_sub (pcPP F μ N) (weberQQ F μ N X) (fun u => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) u)
      (D.zeta μ α) _ (uc μ) (uNode h n) h k, hμh_eq, ← hx]
    exact hdiff x (hx ▸ hnode n hn1 hn2) k
  have hh2 : h ^ 2 ≤ 1 := by nlinarith only [hh, hh1']
  have hh4_2 : h ^ 4 ≤ h ^ 2 :=
    calc h ^ 4 = h ^ 2 * h ^ 2 := by ring
      _ ≤ h ^ 2 * 1 := mul_le_mul_of_nonneg_left hh2 (sq_nonneg h)
      _ = h ^ 2 := mul_one _
  have hh4_3 : h ^ 4 ≤ h ^ 3 :=
    calc h ^ 4 = h ^ 3 * h := by ring
      _ ≤ h ^ 3 * 1 := mul_le_mul_of_nonneg_left hh1' (pow_nonneg hh.le 3)
      _ = h ^ 3 := mul_one _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn1 hn2 i j
    have hx := hnode n hn1 hn2.le
    rw [pcPiP_shift_sub, hμh_eq]
    exact (HPi _ (hthick _ hx) h hh hhδ i j).1.trans ((le_max_left _ _))
  · intro n hn1 hn2 i j
    have hx := hnode n hn1 (by omega)
    have hx2 := hnode (n + 1) (by omega) (by omega)
    rw [pcPiP_shift_sub, pcPiP_shift_sub, hμh_eq, hnode_succ n]
    exact (HLip _ hx.1 h hh hhδ (by rw [← hnode_succ n]; exact hx2.2) i j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
  · intro n hn1 hn2 i
    have hx := hnode n hn1 hn2
    have h1' := hlat i n hn1 hn2 _ rfl
    have h2' := Hrow _ (hthick _ hx) h hh hhδ i
    have h3 := abs_add_le (defectRow (pcPP F μ N) (weberQQ F μ N X)
          (fun u _ => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (u - uc μ)) (fun _ _ => 0)
          (pcPiP (fun u => D.zeta μ α (u - uc μ)) (muEvenPoly (fun r => if r = 0 then D.mu0 μ α
            else if r = 1 then mu2 μ α else 0) 2))
          (pcPiM (fun u => D.zeta μ α (u - uc μ)) (muEvenPoly (fun r => if r = 0 then D.mu0 μ α
            else if r = 1 then mu2 μ α else 0) 2)) (uNode h n) h i -
        pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ (uNode h n - uc μ) h i)
      (pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ (uNode h n - uc μ) h i)
    rw [sub_add_cancel] at h3
    have h4 : Cd * h ^ 4 ≤ Cd * h ^ 2 := mul_le_mul_of_nonneg_left hh4_2 hCd
    linarith only [h1', h2', h3, h4]
  · intro n hn1 hn2 i
    have hx := hnode n hn1 hn2.le
    have hx2 := hnode (n + 1) (by omega) (by omega)
    have h1' := hlat i (n + 1) (by omega) (by omega) _ rfl
    have h2' := hlat i n hn1 hn2.le _ rfl
    rw [hnode_succ n] at h1'
    have h3 := Hstep _ hx.1 h hh hhδ (by rw [← hnode_succ n]; exact hx2.2) i
    have h4 : Cd * h ^ 4 ≤ Cd * h ^ 3 := mul_le_mul_of_nonneg_left hh4_3 hCd
    have tri : ∀ (a b Ma Mb A B : ℝ), |a - Ma| ≤ A → |b - Mb| ≤ A → |Ma - Mb| ≤ B → |a - b| ≤ 2 * A + B :=
      fun a b Ma Mb A B e1 e2 e3 => by
        have t1 := abs_sub_le a Ma b
        have t2 := abs_sub_le Ma Mb b
        rw [abs_sub_comm b Mb] at e2
        linarith only [t1, t2, e1, e2, e3]
    have := tri _ _ _ _ _ _ h1' h2' h3
    linarith only [this, h4]

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.soft_rowreg_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms soft_rowreg_explicit

end FormalResearch.JacobiEigenvectors.Charts
