module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeCore
public import FormalResearch.JacobiEigenvectors.Charts.ChartInputs
public import FormalResearch.JacobiEigenvectors.TheoremB.MirrorHyp
public import FormalResearch.JacobiEigenvectors.TheoremA.SoftEigen

/-!
# Paper J, charts: `FamilyInputs` of a mirror core from the left one

`SoftEdgeCore.familyInputs_of_mirror`: if `CR` on `mirrorFamily F` is the mirror of `CL` on `F` in the sense of
`SoftEdgeCore.Mirror` (`u_c^R = L - u_c`, the same `eta`, `delta_0`), then `CR.FamilyInputs` follows from `CL.FamilyInputs`:
`CoreReg` is mirror invariant (`coreReg_mirror`), the lower bound of `G_0` transfers along `u -> L - u`, and the geometry of
`lem:tha-geom` (d) transfers because `T`, `B_0` are reflected and `X_s^+` is unchanged (`bandHi_mirror`).
-/

@[expose] public section

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.JacobiEigenvectors.TheoremB

/-- `SoftMirror` for cores: `u_c^R = L - u_c`, `zeta_R(-x) = -zeta(x)`, the same shifts, `eta`, `delta_0` and `N_0`. -/
def SoftEdgeCore.Mirror {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {P : Set Par} {m q : ℕ} {U V : ℝ → ℝ → ℝ} {Lm : ℝ → ℝ}
    (CL : SoftEdgeCore F P m q U V Lm) (CR : SoftEdgeCore (mirrorFamily F) P m q U V Lm) : Prop :=
  (∀ p ∈ P, CR.uc p = F.L - CL.uc p) ∧ (∀ p ∈ P, ∀ α x, CR.zeta p α (-x) = -CL.zeta p α x) ∧
    (∀ r, ∀ p ∈ P, ∀ α, CR.muS r p α = CL.muS r p α) ∧ CR.η = CL.η ∧ CR.δ0 = CL.δ0 ∧ CR.N0 = CL.N0

/-- `T` of the mirror family is the reflection of `T`. -/
lemma tfun_mirror {Par : Type*} (F : SymbolFamily Par) (μ : Par) (X u : ℝ) :
    Tfun F.L ((mirrorFamily F).G 0 μ) ((mirrorFamily F).B 0 μ) X u = Tfun F.L (F.G 0 μ) (F.B 0 μ) X (F.L - u) := by
  unfold Tfun E0 mirrorFamily
  simp only
  ring_nf

/-- **`FamilyInputs` of a mirror core from the left core.** -/
theorem SoftEdgeCore.familyInputs_of_mirror {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {P : Set Par}
    {m q : ℕ} {U V : ℝ → ℝ → ℝ} {Lm : ℝ → ℝ}
    {CL : SoftEdgeCore F P m q U V Lm} {CR : SoftEdgeCore (mirrorFamily F) P m q U V Lm}
    (hM : CL.Mirror CR) (hL : CL.FamilyInputs) : CR.FamilyInputs := by
  obtain ⟨h1, -, -, h4, h5, -⟩ := hM
  obtain ⟨⟨e, he, hreg⟩, ⟨g, hg, hG⟩, ⟨δs, hδs, hδ, hgeom⟩⟩ := hL
  refine ⟨⟨e, he, coreReg_mirror hreg⟩, ⟨g, hg, fun μ hμ u hu => ?_⟩, ⟨δs, hδs, by rw [h5]; exact hδ, ?_⟩⟩
  · have hu' : u ∈ Set.Icc 0 F.L := hu
    exact hG μ hμ (F.L - u) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
  · intro μ hμ δ0' h0 hs X hX u hu hfar
    rw [bandHi_mirror] at hX
    have hu' : u ∈ Set.Icc 0 F.L := hu
    have hLu : F.L - u ∈ Set.Icc 0 F.L := ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
    have hf : CL.η / 4 ≤ |(F.L - u) - CL.uc μ| := by
      have : |(F.L - u) - CL.uc μ| = |u - CR.uc μ| := by
        rw [h1 μ hμ, ← abs_neg]; congr 1; ring
      rw [this, ← h4]; exact hfar
    have := hgeom μ hμ δ0' h0 hs X hX _ hLu hf
    show Tfun F.L ((mirrorFamily F).G 0 μ) ((mirrorFamily F).B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ (F.L - u)
    rw [tfun_mirror]
    exact this

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.SoftEdgeCore.familyInputs_of_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.SoftEdgeCore.familyInputs_of_mirror

end FormalResearch.JacobiEigenvectors.Charts
