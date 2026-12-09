module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Setting.JacobiFamily
public import FormalResearch.JacobiEigenvectors.TheoremA.BandFacts

/-!
# Paper J, jet-order alignment: capping unused jets (`capJets`) and `(D_{2K})` → `StdDM`

Source: Paper J `thmA.tex` Section 4.1 (*Standing assumptions*, `(E_K^-)`, lines ~31–33) and `app_thmA.tex`
Remark `rem:relative-sharp` (spin example).

For odd comparison order `m = 2 K - 1` (`K >= 1`), the paper needs only `(D_{m+1}) = (D_{2K})`, not `(D_{2K+1})`:
setting the missing top odd jet `G_{2K+1}, B_{2K+1}` to zero leaves the matrix `J_h` and step `h` unchanged while
giving the parity-frozen family `(E_K^-)` (remainder `O(h^{2K+1}) = O(h^{m+2})`, absorbed by the PC weights `rho >= h`).
This works for **odd `m = 2 K - 1` only**: at even `m = 2 K`, `app_thmA.tex` (`rem:relative-sharp`, spin example) shows
that `(D_m)` is not sufficient for the relative tail bound of `thm:A (ii)` using only the supplied jets and the exact
eigenvalue.

## Proved here (axiom-pinned)

* `capJets F M`: same `L`, `Gh`, `Bh` (hence identical `step`, `entryE`, `entryB`, `bondA`, `diagQ`, `jacobiMat`),
  with jets `G j`, `B j` set to `0` for `j > M`.
* `hypOn_capJets_iff`: `HypOn (capJets F M) K ↔ HypOn F K`.
* `dm_capJets`: `DM F K M → DM (capJets F M) K M`.
* `frozenReg_of_dm_cap`: for `1 ≤ Kidx`, `DM F K (2 * Kidx) → FrozenReg (capJets F (2 * Kidx)) K Kidx (regBudget (2 * Kidx))`.
* `stdDM_of_dm_cap`: for `1 ≤ Kidx`, compact `K`, `DM F K (2 * Kidx) → StdDM (capJets F (2 * Kidx)) K Kidx`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Set Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA

/-- Cap the jet sequence of `F` at order `M`: jets `G j, B j` with `j > M` are set to `0`, while `L`, `Gh`, `Bh`
(and hence `step`, `entryE`, `entryB`, `bondA`, `diagQ`, `jacobiMat`) are unchanged. -/
def capJets {Par : Type*} (F : SymbolFamily Par) (M : ℕ) : SymbolFamily Par where
  L := F.L
  L_pos := F.L_pos
  Gh := F.Gh
  Bh := F.Bh
  G := fun j => if j ≤ M then F.G j else 0
  B := fun j => if j ≤ M then F.B j else 0

section Simp

variable {Par : Type*} (F : SymbolFamily Par) (M : ℕ)

@[simp] theorem capJets_L : (capJets F M).L = F.L := rfl
@[simp] theorem capJets_Gh : (capJets F M).Gh = F.Gh := rfl
@[simp] theorem capJets_Bh : (capJets F M).Bh = F.Bh := rfl
@[simp] theorem capJets_step (N : ℕ) : (capJets F M).step N = F.step N := rfl
@[simp] theorem capJets_entryE (μ : Par) (N : ℕ) (n : ℤ) : (capJets F M).entryE μ N n = F.entryE μ N n := rfl
@[simp] theorem capJets_entryB (μ : Par) (N : ℕ) (n : ℤ) : (capJets F M).entryB μ N n = F.entryB μ N n := rfl
@[simp] theorem capJets_bondA (μ : Par) (N : ℕ) (n : ℤ) : (capJets F M).bondA μ N n = F.bondA μ N n := rfl
@[simp] theorem capJets_diagQ (μ : Par) (N : ℕ) (X : ℝ) (n : ℤ) : (capJets F M).diagQ μ N X n = F.diagQ μ N X n := rfl
@[simp] theorem capJets_jacobiMat (μ : Par) (N : ℕ) : (capJets F M).jacobiMat μ N = F.jacobiMat μ N := rfl

@[simp] theorem capJets_G_of_le {j : ℕ} (hj : j ≤ M) : (capJets F M).G j = F.G j := by
  simp [capJets, hj]

@[simp] theorem capJets_B_of_le {j : ℕ} (hj : j ≤ M) : (capJets F M).B j = F.B j := by
  simp [capJets, hj]

@[simp] theorem capJets_G_of_gt {j : ℕ} (hj : M < j) : (capJets F M).G j = 0 := by
  simp [capJets, Nat.not_le.mpr hj]

@[simp] theorem capJets_B_of_gt {j : ℕ} (hj : M < j) : (capJets F M).B j = 0 := by
  simp [capJets, Nat.not_le.mpr hj]

@[simp] theorem capJets_G_zero : (capJets F M).G 0 = F.G 0 := capJets_G_of_le F M (Nat.zero_le M)
@[simp] theorem capJets_B_zero : (capJets F M).B 0 = F.B 0 := capJets_B_of_le F M (Nat.zero_le M)

@[simp] theorem capJets_bandHi (μ : Par) : (capJets F M).bandHi μ = F.bandHi μ := by
  simp [SymbolFamily.bandHi]

@[simp] theorem capJets_bandLo (μ : Par) : (capJets F M).bandLo μ = F.bandLo μ := by
  simp [SymbolFamily.bandLo]

@[simp] theorem capJets_uMinus (μ : Par) (X : ℝ) : (capJets F M).uMinus μ X = F.uMinus μ X := by
  simp [SymbolFamily.uMinus]

@[simp] theorem capJets_uPlus (μ : Par) (X : ℝ) : (capJets F M).uPlus μ X = F.uPlus μ X := by
  simp [SymbolFamily.uPlus]

theorem hypOn_capJets_iff (K : Set Par) : HypOn (capJets F M) K ↔ HypOn F K := by
  simp [HypOn]

end Simp

section Regularity

variable {Par : Type*} [TopologicalSpace Par]

private lemma jetReg_zero_const {K : Set Par} (L : ℝ) (r : ℕ) :
    JetReg (fun (_ : Par) (_ : ℝ) => (0 : ℝ)) K L r := by
  refine ⟨fun _ _ => contDiffOn_const, fun i _ => ?_⟩
  have h0 : ∀ x : ℝ, iteratedDerivWithin i (fun _ : ℝ => (0 : ℝ)) (Icc 0 L) x = 0 := fun x => by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin]
    simp
  simpa only [h0] using continuousOn_const

/-- `DM F K M` transfers directly to `capJets F M`. -/
theorem dm_capJets {F : SymbolFamily Par} {K : Set Par} {M : ℕ} (hD : DM F K M) :
    DM (capJets F M) K M where
  reg := fun j hj => by
    rw [capJets_G_of_le F M hj, capJets_B_of_le F M hj, capJets_L]
    exact hD.reg j hj
  rem := by
    obtain ⟨C, hC⟩ := hD.rem
    refine ⟨C, fun μ hμ N s hs => ?_⟩
    have hG : ∑ j ∈ range (M + 1), (capJets F M).step N ^ j * (capJets F M).G j μ s =
        ∑ j ∈ range (M + 1), F.step N ^ j * F.G j μ s :=
      Finset.sum_congr rfl fun j hj => by
        rw [capJets_step, capJets_G_of_le F M (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hB : ∑ j ∈ range (M + 1), (capJets F M).step N ^ j * (capJets F M).B j μ s =
        ∑ j ∈ range (M + 1), F.step N ^ j * F.B j μ s :=
      Finset.sum_congr rfl fun j hj => by
        rw [capJets_step, capJets_B_of_le F M (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [hG, hB]
    exact hC μ hμ N s hs

/-- **`(D_{2 Kidx})` gives `FrozenReg` of `capJets F (2 * Kidx)`** (odd comparison order `m = 2 Kidx - 1`, `1 ≤ Kidx`):
the top odd jet `2 Kidx + 1` is `0`, so the frozen remainder of order `2 Kidx + 1` is literally `DM.rem` at order
`2 Kidx`, with exponent `2 Kidx + 1 = max (2 Kidx + 1) 2`.  Applies to odd `m = 2 Kidx - 1` only (at even `m = 2 K`,
the spin example of `app_thmA.tex` `rem:relative-sharp` shows `(D_m)` does not suffice). -/
theorem frozenReg_of_dm_cap {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} (hk : 1 ≤ Kidx)
    (hD : DM F K (2 * Kidx)) :
    FrozenReg (capJets F (2 * Kidx)) K Kidx (regBudget (2 * Kidx)) := by
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · unfold regBudget; omega
  · have h2j : 2 * j ≤ 2 * Kidx := by omega
    have hG := hD.reg (2 * j) h2j
    have e1 : (2 * j) / 2 = j := by omega
    rw [e1] at hG
    rw [capJets_G_of_le F (2 * Kidx) h2j, capJets_B_of_le F (2 * Kidx) h2j, capJets_L]
    refine ⟨hG.1, hG.2, ?_, ?_⟩
    · by_cases hlt : j < Kidx
      · have h2j1 : 2 * j + 1 ≤ 2 * Kidx := by omega
        have hG1 := hD.reg (2 * j + 1) h2j1
        have e2 : (2 * j + 1) / 2 = j := by omega
        rw [e2] at hG1
        rw [capJets_G_of_le F (2 * Kidx) h2j1]
        exact hG1.1
      · have hgt : 2 * Kidx < 2 * j + 1 := by omega
        rw [capJets_G_of_gt F (2 * Kidx) hgt]
        exact jetReg_zero_const F.L _
    · by_cases hlt : j < Kidx
      · have h2j1 : 2 * j + 1 ≤ 2 * Kidx := by omega
        have hG1 := hD.reg (2 * j + 1) h2j1
        have e2 : (2 * j + 1) / 2 = j := by omega
        rw [e2] at hG1
        rw [capJets_B_of_le F (2 * Kidx) h2j1]
        exact hG1.2
      · have hgt : 2 * Kidx < 2 * j + 1 := by omega
        rw [capJets_B_of_gt F (2 * Kidx) hgt]
        exact jetReg_zero_const F.L _
  · obtain ⟨C, hC⟩ := hD.rem
    refine ⟨C, fun μ hμ N s hs => ?_⟩
    have hsumG : ∑ i ∈ Finset.range (2 * Kidx + 1 + 1), (capJets F (2 * Kidx)).step N ^ i * (capJets F (2 * Kidx)).G i μ s =
        ∑ i ∈ Finset.range (2 * Kidx + 1), F.step N ^ i * F.G i μ s := by
      rw [Finset.sum_range_succ, capJets_G_of_gt F (2 * Kidx) (by omega : 2 * Kidx < 2 * Kidx + 1)]
      simp only [Pi.zero_apply, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun i hi => by
        rw [capJets_step, capJets_G_of_le F (2 * Kidx) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    have hsumB : ∑ i ∈ Finset.range (2 * Kidx + 1 + 1), (capJets F (2 * Kidx)).step N ^ i * (capJets F (2 * Kidx)).B i μ s =
        ∑ i ∈ Finset.range (2 * Kidx + 1), F.step N ^ i * F.B i μ s := by
      rw [Finset.sum_range_succ, capJets_B_of_gt F (2 * Kidx) (by omega : 2 * Kidx < 2 * Kidx + 1)]
      simp only [Pi.zero_apply, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun i hi => by
        rw [capJets_step, capJets_B_of_le F (2 * Kidx) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    have hexp : max (2 * Kidx + 1) 2 = 2 * Kidx + 1 := by omega
    rw [hsumG, hsumB, hexp]
    exact hC μ hμ N s hs

/-- **`(D_{2 Kidx})` on a compact set implies `StdDM (capJets F (2 * Kidx)) K Kidx`** for `1 ≤ Kidx`
(odd comparison order `m = 2 Kidx - 1`, matching `(E_K^-)` of `thmA.tex`). -/
theorem stdDM_of_dm_cap {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} (hk : 1 ≤ Kidx)
    (hK : IsCompact K) (hD : DM F K (2 * Kidx)) :
    StdDM (capJets F (2 * Kidx)) K Kidx :=
  ⟨dm_mono _ K (by omega) hK (dm_capJets hD), regBudget (2 * Kidx), frozenReg_of_dm_cap hk hD⟩

end Regularity

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.frozenReg_of_dm_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.frozenReg_of_dm_cap

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.stdDM_of_dm_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.stdDM_of_dm_cap

end FormalResearch.JacobiEigenvectors.TheoremB
