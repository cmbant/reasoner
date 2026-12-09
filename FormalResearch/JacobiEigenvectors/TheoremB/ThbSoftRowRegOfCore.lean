module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSoftLocalAux
public import FormalResearch.JacobiEigenvectors.Charts.SoftRowRegExplicit
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeCore

/-!
# Paper J, Theorem B, Track B (soft blocks): `SoftRowReg` for the chart of a core with the explicit soft chain

Source: `thmB.tex`, Section `sec:thb-proof` (*Local residual*, soft blocks), `thm:cha-PC`, `eq:cha-defect-odd`.

`softRowReg_of_core` proves the named analytic input `SoftRowReg` (`ThbSoftLocalAux.lean`) for `SoftEdgeChart.ofCore C hL N0' h`, `C` any
`SoftEdgeCore F K 1 2 pcU pcV (fun _ => 1)` whose chain is `softChain F (u_c μ) η Y g₀W (ζ μ (bandHi μ - X)) (μ₀, μ₂, 0, …)
(pcG0 (pcP0 F uc μ) …)` for the coordinate `ζ, μ₀` of a `SoftPCCoordC6Data` and *any* bounded shift coefficient `μ₂` (the Weber
data `Y`, `g₀W` of patch 1 are arbitrary: they do not enter the rows of patch 2), above a threshold `N₂ ≤ C.N0`, provided
`C.δ0 ≤ δ₂` where `δ₂ ≤ D.δ0` and `δ₂ ≤ 1 / (4 μ₀' dp²)` (the smallness for which `V̄₀ > 0`, as in `pc_model_uniform`).  The proof is
`soft_rowreg_explicit` (`Charts/SoftRowRegExplicit.lean`): `O(h²)` model rows (`K = 0` engine), `O(h³)` one-step difference of the model rows
(parity for row `1`, `paf_rowdiff` for row `0`), `O(h⁴)` lattice-to-model comparison (`EK F K 1 8`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts
  FormalResearch.JacobiEigenvectors.Engine

variable {Par : Type*} [TopologicalSpace Par]

/-- **`SoftRowReg` for the chart of a core with the explicit soft chain** (module docstring; `m = 1`, `q = 2`). -/
theorem softRowReg_of_core {F : SymbolFamily (Par × ℝ)} {K : Set (Par × ℝ)} {η : ℝ}
    (hK : IsCompact K) (hH : HypOn F K) (hEK : EK F K 1 8) (hη : 0 < η) (uc : Par × ℝ → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (D : SoftPCCoordC6Data F K η uc) {mu2 : Par × ℝ → ℝ → ℝ} {δ2 Cmu2 : ℝ} (hδ2 : 0 < δ2) (hδ2_le0 : δ2 ≤ D.δ0)
    (hδ2_μ : δ2 ≤ 1 / (4 * D.Cmu0 * D.dp ^ 2)) (hmu2_bd : ∀ μ ∈ K, ∀ α, |α| ≤ δ2 → |mu2 μ α| ≤ Cmu2) :
    ∃ N2 : ℕ, ∀ C : SoftEdgeCore F K 1 2 pcU pcV (fun _ => 1), C.δ0 ≤ δ2 →
      ∀ Yf g0W : Par × ℝ → ℝ → ℝ → ℝ,
      (∀ μ X N, C.chain μ X N = softChain F (uc μ) η (Yf μ X) (g0W μ X) (D.zeta μ (F.bandHi μ - X))
          (fun r => if r = 0 then D.mu0 μ (F.bandHi μ - X) else if r = 1 then mu2 μ (F.bandHi μ - X) else 0)
          (pcG0 (pcP0 F uc μ) (D.zeta μ (F.bandHi μ - X)) (D.mu0 μ (F.bandHi μ - X))) μ X N) →
      N2 ≤ C.N0 → ∀ hL : C.FamilyInputs, ∀ (N0' : ℕ) (h : C.chartN0 hL ≤ N0'),
        SoftRowReg (SoftEdgeChart.ofCore C hL N0' h) := by
  obtain ⟨N2, CPi, CD0, CD1, hCPi, hCD0, hCD1, H⟩ :=
    soft_rowreg_explicit F hK hH hEK hη uc huc_spec D hδ2 hδ2_le0 hδ2_μ hmu2_bd
  refine ⟨N2, fun C hδ Yf g0W hch hN2 hL N0' h0 => ?_⟩
  have hcore := SoftEdgeChart.ofCore_core C hL N0' h0
  have hδ0 : (SoftEdgeChart.ofCore C hL N0' h0).δ0 = C.δ0 := by
    have := congrArg SoftEdgeCore.δ0 hcore
    exact this
  have hN0 : (SoftEdgeChart.ofCore C hL N0' h0).N0 = max C.N0 N0' := by
    have := congrArg SoftEdgeCore.N0 hcore
    exact this
  have hchain : ∀ p X N, (SoftEdgeChart.ofCore C hL N0' h0).chain p X N = C.chain p X N := fun p X N => by
    have := congrArg (fun E : SoftEdgeCore F K 1 2 pcU pcV (fun _ => 1) => E.chain p X N) hcore
    exact this
  refine ⟨CPi, CD0, CD1, hCPi, hCD0, hCD1, fun p hp X hX N hN => ?_⟩
  have hX' : |X - F.bandHi p| ≤ δ2 := hX.trans (hδ0 ▸ hδ)
  have hN' : N2 ≤ N := hN2.trans ((le_max_left _ _).trans (hN0 ▸ hN))
  rw [hchain, hch]
  exact H p hp X hX' N hN'

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softRowReg_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms softRowReg_of_core

end FormalResearch.JacobiEigenvectors.TheoremB
