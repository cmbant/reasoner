module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeCoreOps
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordSoftC6
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSoftSeamD
public import FormalResearch.JacobiEigenvectors.Assembly.M1SoftHalf

/-!
# Mirror-equivariant soft-edge core constructor and `SoftMirrorCorr`

Constructs a mirror pair `(CL, CR)` of `SoftEdgeCore`s at `m = 1`, `q = 2`, `Lm = fun _ => 1`
from `IsCompact K`, `HypOn F K`, and `EK F K 1 11`, with:

* `CL.Mirror CR` (shared `δ0`, `η`, `N0`, `muS`, reflected `uc` and `zeta`);
* `CL.FamilyInputs` (hence `CR.FamilyInputs` via `SoftEdgeCore.familyInputs_of_mirror`);
* explicit `softChain` equalities for both `CL` and `CR` (matching the interface required
  by the parallel `SoftRowReg` producer);
* `SoftMirrorCorr (CL.pairChartL CR hM hL) (CL.pairChartR CR hM hL)` (proved unconditionally
  from `pcG0_mirror` and `BB = 0` on patches 2--3).

## Key reflection mechanism

Under `x ↦ -x`, `h ↦ -h`, `ζ_R(x) = -ζ(-x)`, and even `μh(-h) = μh(h)`, the PC ladder
transfer matrices satisfy the exact identities `pcPiP ζ_R μh x h = pcPiP ζ μh (-x) (-h)`
and `pcPiM ζ_R μh x h = pcPiM ζ μh (-x) (-h)`. Hence `Fcas` and `defectRow` for
`mirrorFamily F` agree identically with those for `F` at `(-x, -h)`, transferring all
uniform model bounds of `pc_model_uniform` (`Charts/SoftEdgePCModel.lean`) to
`mirrorFamily F` with the **same** first-order shift `mu2` (`r = 1`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.Engine
open FormalResearch.JacobiEigenvectors.TheoremA
open FormalResearch.JacobiEigenvectors.TheoremB

/-! ### Section 1: Exact reflection identities for PC symbols, ladder matrices, `Fcas`, and `defectRow` -/

lemma pcP2_mirror {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (μ : Par) (x : ℝ) :
    pcP2 (mirrorFamily F) (fun μ => F.L - uc μ) μ x = pcP2 F uc μ (-x) := by
  unfold pcP2
  rw [pcP0_mirror]
  unfold mirrorFamily; simp only
  have e : F.L - (F.L - uc μ + x) = uc μ + (-x) := by ring
  rw [e]; ring

lemma pcQ2_mirror {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (μ : Par) (x : ℝ) :
    pcQ2 (mirrorFamily F) (fun μ => F.L - uc μ) μ x = pcQ2 F uc μ (-x) := by
  unfold pcQ2 mirrorFamily; simp only
  have e : F.L - (F.L - uc μ + x) = uc μ + (-x) := by ring
  rw [e]

lemma pcV0bar_mirror {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (μ : Par)
    (ζ : ℝ → ℝ) (μ0 x : ℝ) :
    pcV0bar (pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ) (fun y => -ζ (-y)) μ0 x =
      pcV0bar (pcP0 F uc μ) ζ μ0 (-x) := by
  unfold pcV0bar
  have hd : deriv (fun y => -ζ (-y)) x = deriv ζ (-x) := by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
  rw [pcP0_mirror, neg_sq, hd]

lemma pcG0_mirror {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (μ : Par)
    (ζ : ℝ → ℝ) (μ0 x : ℝ) :
    pcG0 (pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ) (fun y => -ζ (-y)) μ0 x =
      pcG0 (pcP0 F uc μ) ζ μ0 (-x) := by
  unfold pcG0; rw [pcV0bar_mirror]

lemma pcLanger0_mirror {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (μ : Par)
    (ζ : ℝ → ℝ) (μ0 x : ℝ) :
    pcLanger0 (pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ) (fun y => -ζ (-y)) μ0 x =
      pcLanger0 (pcP0 F uc μ) ζ μ0 (-x) := by
  unfold pcLanger0
  have hd : deriv (fun y => -ζ (-y)) x = deriv ζ (-x) := by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
  rw [pcP0_mirror, neg_sq, hd]

lemma pcPiP_mirror (ζ μh : ℝ → ℝ) (hμ_even : ∀ h, μh (-h) = μh h) (x h : ℝ) :
    pcPiP (fun y => -ζ (-y)) μh x h = pcPiP ζ μh (-x) (-h) := by
  unfold pcPiP
  have hq : qPC (fun y => -ζ (-y)) μh x h = qPC ζ μh (-x) (-h) := by
    funext s; unfold qPC; rw [hμ_even h]; ring
  have hs : pcStepUp (fun y => -ζ (-y)) x h = pcStepUp ζ (-x) (-h) := by
    unfold pcStepUp
    by_cases h0 : h = 0
    · subst h0; simp only [↓reduceIte, neg_zero]
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    · have hn0 : -h ≠ 0 := neg_ne_zero.mpr h0
      simp only [h0, hn0, ↓reduceIte]
      have e : -(x + h) = -x + -h := by ring
      rw [e]; field_simp [h0]; ring
  have h1 : ∀ (q1 q2 : ℝ → ℝ) (hc1 : Continuous q1) (hc2 : Continuous q2) (t1 t2 : ℝ),
      q1 = q2 → t1 = t2 → odeFund q1 hc1 0 t1 = odeFund q2 hc2 0 t2 := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  exact h1 _ _ _ _ _ _ hq hs

lemma pcPiM_mirror (ζ μh : ℝ → ℝ) (hμ_even : ∀ h, μh (-h) = μh h) (x h : ℝ) :
    pcPiM (fun y => -ζ (-y)) μh x h = pcPiM ζ μh (-x) (-h) := by
  unfold pcPiM
  have hq : qPC (fun y => -ζ (-y)) μh x h = qPC ζ μh (-x) (-h) := by
    funext s; unfold qPC; rw [hμ_even h]; ring
  have hs : pcStepDn (fun y => -ζ (-y)) x h = pcStepDn ζ (-x) (-h) := by
    unfold pcStepDn
    by_cases h0 : h = 0
    · subst h0; simp only [↓reduceIte, neg_zero]
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    · have hn0 : -h ≠ 0 := neg_ne_zero.mpr h0
      simp only [h0, hn0, ↓reduceIte]
      have e : -(x - h) = -x - -h := by ring
      rw [e]; field_simp [h0]; ring
  have h1 : ∀ (q1 q2 : ℝ → ℝ) (hc1 : Continuous q1) (hc2 : Continuous q2) (t1 t2 : ℝ),
      q1 = q2 → t1 = t2 → odeFund q1 hc1 0 t1 = odeFund q2 hc2 0 t2 := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  exact h1 _ _ _ _ _ _ hq hs

lemma Fcas_mirror {pp ppR : ℝ → ℝ → ℝ} {g gR : ℝ → ℝ} {ζ μh : ℝ → ℝ}
    (hpp : ∀ x h, ppR x h = pp (-x) (-h)) (hg : ∀ x, gR x = g (-x))
    (hμ_even : ∀ h, μh (-h) = μh h) (x h : ℝ) :
    Fcas ppR (fun u _ => gR u) (fun _ _ => 0) (pcPiM (fun y => -ζ (-y)) μh) x h =
      Fcas pp (fun u _ => g u) (fun _ _ => 0) (pcPiM ζ μh) (-x) (-h) := by
  unfold Fcas
  rw [hpp x h, pcPiM_mirror ζ μh hμ_even]
  have e1 : -(x + h / 2) = -x + -h / 2 := by ring
  have e2 : -(x - h / 2) = -x - -h / 2 := by ring
  have hv1 : vrow (fun u _ => gR u) (fun _ _ => 0) (x + h / 2) h =
      vrow (fun u _ => g u) (fun _ _ => 0) (-x + -h / 2) (-h) := by
    funext i; fin_cases i <;> simp [vrow, hg, e1]
  have hv2 : vrow (fun u _ => gR u) (fun _ _ => 0) (x - h / 2) h =
      vrow (fun u _ => g u) (fun _ _ => 0) (-x - -h / 2) (-h) := by
    funext i; fin_cases i <;> simp [vrow, hg, e2]
  rw [hv1, hv2, e1]

lemma defectRow_mirror {pp ppR qq qqR : ℝ → ℝ → ℝ} {g gR : ℝ → ℝ} {ζ μh : ℝ → ℝ}
    (hpp : ∀ x h, ppR x h = pp (-x) (-h)) (hqq : ∀ x h, qqR x h = qq (-x) (-h))
    (hg : ∀ x, gR x = g (-x)) (hμ_even : ∀ h, μh (-h) = μh h) (x h : ℝ) (k : Fin 2) :
    defectRow ppR qqR (fun u _ => gR u) (fun _ _ => 0)
        (pcPiP (fun y => -ζ (-y)) μh) (pcPiM (fun y => -ζ (-y)) μh) x h k =
      defectRow pp qq (fun u _ => g u) (fun _ _ => 0)
        (pcPiP ζ μh) (pcPiM ζ μh) (-x) (-h) k := by
  unfold defectRow
  rw [hpp, hpp, hqq, pcPiP_mirror ζ μh hμ_even, pcPiM_mirror ζ μh hμ_even]
  have e1 : -(x + h / 2) = -x + -h / 2 := by ring
  have e2 : -(x - h / 2) = -x - -h / 2 := by ring
  have e3 : -(x + h) = -x + -h := by ring
  have e4 : -(x - h) = -x - -h := by ring
  have hv0 : vrow (fun u _ => gR u) (fun _ _ => 0) x h =
      vrow (fun u _ => g u) (fun _ _ => 0) (-x) (-h) := by
    funext i; fin_cases i <;> simp [vrow, hg]
  have hvp : vrow (fun u _ => gR u) (fun _ _ => 0) (x + h) h =
      vrow (fun u _ => g u) (fun _ _ => 0) (-x + -h) (-h) := by
    funext i; fin_cases i <;> simp [vrow, hg, e3]
  have hvm : vrow (fun u _ => gR u) (fun _ _ => 0) (x - h) h =
      vrow (fun u _ => g u) (fun _ _ => 0) (-x - -h) (-h) := by
    funext i; fin_cases i <;> simp [vrow, hg, e4]
  rw [e1, e2, hv0, hvp, hvm]

/-! ### Section 2: Lattice PC defect from a prescribed model uniform package -/

/-- Packages the model-level PC uniform bounds returned by `pc_model_uniform` (`Charts/SoftEdgePCModel.lean`)
so they can be transferred verbatim to `mirrorFamily F` with the same `mu2`. -/
private structure PCModelUniformData {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    (K : Set Par) (η : ℝ) (uc : Par → ℝ) (D : SoftPCCoordC6Data F K η uc) (mu2 : Par → ℝ → ℝ) where
  δ2 : ℝ
  εc : ℝ
  Cmu2 : ℝ
  Bg0 : ℝ
  gm : ℝ
  Lg : ℝ
  Bp : ℝ
  δp : ℝ
  Ccas_m : ℝ
  δcas : ℝ
  Cdef1_m : ℝ
  δdef1 : ℝ
  Cdef0_rem : ℝ
  δdef0 : ℝ
  C_A2_rho : ℝ
  hδ2 : 0 < δ2
  hδ2_le0 : δ2 ≤ D.δ0
  hεc : 0 < εc
  hεc_le : εc ≤ D.ε / 2
  hCmu2 : 0 ≤ Cmu2
  hBg0_nn : 0 ≤ Bg0
  hgm_pos : 0 < gm
  hLg_nn : 0 ≤ Lg
  hδp : 0 < δp
  hδcas : 0 < δcas
  hδdef1 : 0 < δdef1
  hδdef0 : 0 < δdef0
  hC_A2_nn : 0 ≤ C_A2_rho
  hmu2_bd : ∀ μ ∈ K, ∀ α, |α| ≤ δ2 → |mu2 μ α| ≤ Cmu2
  hmu2_cont : ContinuousOn (fun p : Par × ℝ => mu2 p.1 p.2) (K ×ˢ Icc (-δ2) δ2)
  hg0_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ x ∈ Icc (-2 * η - εc) (2 * η + εc),
    gm ≤ pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x ∧
    pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x ≤ Bg0
  hg0_lip : ∀ μ ∈ K, ∀ α, |α| ≤ δ2 → ∀ x y, |x| ≤ 2 * η → |y| ≤ 2 * η →
    |pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x - pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) y| ≤ Lg * |x - y|
  hg0_contA : ∀ μ ∈ K, ∀ x, |x| ≤ 2 * η →
    ContinuousOn (fun α => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x) {α | |α| ≤ δ2}
  hPi_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ x ∈ Icc (-2 * η - εc) (2 * η + εc), ∀ h : ℝ, |h| < δp → ∀ i j : Fin 2,
    |pcPiP (D.zeta μ α) (fun h => D.mu0 μ α + h ^ 2 * mu2 μ α) x h i j| ≤ Bp ∧
    |pcPiM (D.zeta μ α) (fun h => D.mu0 μ α + h ^ 2 * mu2 μ α) x h i j| ≤ Bp
  hcas_m_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ x ∈ Icc (-2 * η - εc) (2 * η + εc), ∀ h : ℝ, |h| < δcas →
    |Fcas (fun x h => pcP0 F uc μ x + h ^ 2 * pcP2 F uc μ x)
      (fun u _ => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) u) (fun _ _ => 0)
      (pcPiM (D.zeta μ α) (fun h => D.mu0 μ α + h ^ 2 * mu2 μ α)) x h - (-1)| ≤ Ccas_m * |h| ^ 2
  hdef1_m_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ x ∈ Icc (-2 * η) (2 * η), ∀ h : ℝ, |h| < δdef1 →
    |defectRow (fun x h => pcP0 F uc μ x + h ^ 2 * pcP2 F uc μ x)
      (fun x h => pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x + h ^ 2 * pcQ2 F uc μ x)
      (fun u _ => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) u) (fun _ _ => 0)
      (pcPiP (D.zeta μ α) (fun h => D.mu0 μ α + h ^ 2 * mu2 μ α))
      (pcPiM (D.zeta μ α) (fun h => D.mu0 μ α + h ^ 2 * mu2 μ α)) x h 1| ≤ Cdef1_m * |h| ^ 3
  hdef0_m_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ x ∈ Icc (-2 * η) (2 * η), ∀ h : ℝ, |h| < δdef0 →
    |defectRow (fun x h => pcP0 F uc μ x + h ^ 2 * pcP2 F uc μ x)
      (fun x h => pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x + h ^ 2 * pcQ2 F uc μ x)
      (fun u _ => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) u) (fun _ _ => 0)
      (pcPiP (D.zeta μ α) (fun h => D.mu0 μ α + h ^ 2 * mu2 μ α))
      (pcPiM (D.zeta μ α) (fun h => D.mu0 μ α + h ^ 2 * mu2 μ α)) x h 0| ≤
      C_A2_rho * (|D.zeta μ α x ^ 2 - 4 * D.mu0 μ α| + |D.zeta μ α x|) * h ^ 2 + Cdef0_rem * |h| ^ 3

/-- Transfers `PCModelUniformData` from `F` to `mirrorFamily F` with the **exact same `mu2`**. -/
private def PCModelUniformData.mirror {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par}
    {K : Set Par} {η : ℝ} (hη : 0 < η) {uc : Par → ℝ} {D : SoftPCCoordC6Data F K η uc}
    {mu2 : Par → ℝ → ℝ} (M : PCModelUniformData F K η uc D mu2) :
    PCModelUniformData (mirrorFamily F) K η (fun μ => F.L - uc μ) (D.mirror hη) mu2 where
  δ2 := M.δ2
  εc := M.εc
  Cmu2 := M.Cmu2
  Bg0 := M.Bg0
  gm := M.gm
  Lg := M.Lg
  Bp := M.Bp
  δp := M.δp
  Ccas_m := M.Ccas_m
  δcas := M.δcas
  Cdef1_m := M.Cdef1_m
  δdef1 := M.δdef1
  Cdef0_rem := M.Cdef0_rem
  δdef0 := M.δdef0
  C_A2_rho := M.C_A2_rho
  hδ2 := M.hδ2
  hδ2_le0 := M.hδ2_le0
  hεc := M.hεc
  hεc_le := M.hεc_le
  hCmu2 := M.hCmu2
  hBg0_nn := M.hBg0_nn
  hgm_pos := M.hgm_pos
  hLg_nn := M.hLg_nn
  hδp := M.hδp
  hδcas := M.hδcas
  hδdef1 := M.hδdef1
  hδdef0 := M.hδdef0
  hC_A2_nn := M.hC_A2_nn
  hmu2_bd := M.hmu2_bd
  hmu2_cont := M.hmu2_cont
  hg0_bd := fun μ hμ α hα x hx => by
    dsimp only [SoftPCCoordC6Data.mirror]
    rw [pcG0_mirror]
    exact M.hg0_bd μ hμ α hα (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  hg0_lip := fun μ hμ α hα x y hx hy => by
    change |pcG0 (pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ) (fun z => -D.zeta μ α (-z)) (D.mu0 μ α) x -
        pcG0 (pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ) (fun z => -D.zeta μ α (-z)) (D.mu0 μ α) y| ≤ _
    rw [pcG0_mirror, pcG0_mirror]
    have h1 := M.hg0_lip μ hμ α hα (-x) (-y) (by rwa [abs_neg]) (by rwa [abs_neg])
    have e : |-x - -y| = |x - y| := by rw [← abs_neg (x - y)]; congr 1; ring
    rwa [e] at h1
  hg0_contA := fun μ hμ x hx => by
    have h1 := M.hg0_contA μ hμ (-x) (by rwa [abs_neg])
    exact h1.congr fun α _ => pcG0_mirror F uc μ (D.zeta μ α) (D.mu0 μ α) x
  hPi_bd := fun μ hμ α hα x hx h hh i j => by
    have heven : ∀ t : ℝ, D.mu0 μ α + (-t) ^ 2 * mu2 μ α = D.mu0 μ α + t ^ 2 * mu2 μ α := fun t => by ring
    change |pcPiP (fun y => -D.zeta μ α (-y)) _ x h i j| ≤ _ ∧ |pcPiM (fun y => -D.zeta μ α (-y)) _ x h i j| ≤ _
    rw [pcPiP_mirror _ _ heven, pcPiM_mirror _ _ heven]
    exact M.hPi_bd μ hμ α hα (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-h) (by rwa [abs_neg]) i j
  hcas_m_bd := fun μ hμ α hα x hx h hh => by
    have heven : ∀ t : ℝ, D.mu0 μ α + (-t) ^ 2 * mu2 μ α = D.mu0 μ α + t ^ 2 * mu2 μ α := fun t => by ring
    have hpp : ∀ u t, pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ u + t ^ 2 * pcP2 (mirrorFamily F) (fun μ => F.L - uc μ) μ u =
        pcP0 F uc μ (-u) + (-t) ^ 2 * pcP2 F uc μ (-u) := fun u t => by rw [pcP0_mirror, pcP2_mirror, neg_sq]
    have hg : ∀ u, pcG0 (pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ) (fun y => -D.zeta μ α (-y)) (D.mu0 μ α) u =
        pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (-u) := fun u => pcG0_mirror F uc μ (D.zeta μ α) (D.mu0 μ α) u
    dsimp only [SoftPCCoordC6Data.mirror]
    rw [Fcas_mirror (pp := fun u t => pcP0 F uc μ u + t ^ 2 * pcP2 F uc μ u) hpp hg heven]
    have h1 := M.hcas_m_bd μ hμ α hα (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-h) (by rwa [abs_neg])
    rwa [abs_neg] at h1
  hdef1_m_bd := fun μ hμ α hα x hx h hh => by
    have heven : ∀ t : ℝ, D.mu0 μ α + (-t) ^ 2 * mu2 μ α = D.mu0 μ α + t ^ 2 * mu2 μ α := fun t => by ring
    have hpp : ∀ u t, pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ u + t ^ 2 * pcP2 (mirrorFamily F) (fun μ => F.L - uc μ) μ u =
        pcP0 F uc μ (-u) + (-t) ^ 2 * pcP2 F uc μ (-u) := fun u t => by rw [pcP0_mirror, pcP2_mirror, neg_sq]
    have hqq : ∀ u t, pcLanger0 (pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ) (fun y => -D.zeta μ α (-y)) (D.mu0 μ α) u +
          t ^ 2 * pcQ2 (mirrorFamily F) (fun μ => F.L - uc μ) μ u =
        pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (-u) + (-t) ^ 2 * pcQ2 F uc μ (-u) := fun u t => by
      rw [pcLanger0_mirror, pcQ2_mirror, neg_sq]
    have hg : ∀ u, pcG0 (pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ) (fun y => -D.zeta μ α (-y)) (D.mu0 μ α) u =
        pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (-u) := fun u => pcG0_mirror F uc μ (D.zeta μ α) (D.mu0 μ α) u
    dsimp only [SoftPCCoordC6Data.mirror]
    rw [defectRow_mirror (pp := fun u t => pcP0 F uc μ u + t ^ 2 * pcP2 F uc μ u)
      (qq := fun u t => pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) u + t ^ 2 * pcQ2 F uc μ u) hpp hqq hg heven]
    have h1 := M.hdef1_m_bd μ hμ α hα (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-h) (by rwa [abs_neg])
    rwa [abs_neg] at h1
  hdef0_m_bd := fun μ hμ α hα x hx h hh => by
    have heven : ∀ t : ℝ, D.mu0 μ α + (-t) ^ 2 * mu2 μ α = D.mu0 μ α + t ^ 2 * mu2 μ α := fun t => by ring
    have hpp : ∀ u t, pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ u + t ^ 2 * pcP2 (mirrorFamily F) (fun μ => F.L - uc μ) μ u =
        pcP0 F uc μ (-u) + (-t) ^ 2 * pcP2 F uc μ (-u) := fun u t => by rw [pcP0_mirror, pcP2_mirror, neg_sq]
    have hqq : ∀ u t, pcLanger0 (pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ) (fun y => -D.zeta μ α (-y)) (D.mu0 μ α) u +
          t ^ 2 * pcQ2 (mirrorFamily F) (fun μ => F.L - uc μ) μ u =
        pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (-u) + (-t) ^ 2 * pcQ2 F uc μ (-u) := fun u t => by
      rw [pcLanger0_mirror, pcQ2_mirror, neg_sq]
    have hg : ∀ u, pcG0 (pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ) (fun y => -D.zeta μ α (-y)) (D.mu0 μ α) u =
        pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (-u) := fun u => pcG0_mirror F uc μ (D.zeta μ α) (D.mu0 μ α) u
    dsimp only [SoftPCCoordC6Data.mirror]
    rw [defectRow_mirror (pp := fun u t => pcP0 F uc μ u + t ^ 2 * pcP2 F uc μ u)
      (qq := fun u t => pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) u + t ^ 2 * pcQ2 F uc μ u) hpp hqq hg heven]
    have h1 := M.hdef0_m_bd μ hμ α hα (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-h) (by rwa [abs_neg])
    simpa only [SoftPCCoordC6Data.mirror, neg_sq, abs_neg] using h1

set_option maxHeartbeats 600000 in
/-- Constructs a `SoftEdgeCore` from a prescribed `D : SoftPCCoordC6Data` and `PCModelUniformData`
(with prescribed `mu2`), exposing the explicit `softChain`, `uc`, `η`, `zeta`, and `muS`. -/
private theorem exists_softEdgeCore_of_model {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} {r : ℕ} (hK : IsCompact K) (hH : HypOn F K) (hEK : EK F K 1 r)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (D : SoftPCCoordC6Data F K η uc) (mu2 : Par → ℝ → ℝ)
    (M : PCModelUniformData F K η uc D mu2) :
    let muS : ℕ → Par → ℝ → ℝ := fun r μ α => if r = 0 then D.mu0 μ α else if r = 1 then mu2 μ α else 0
    ∃ C : SoftEdgeCore F K 1 2 pcU pcV (fun _ => 1),
      C.η = η ∧ C.uc = uc ∧ C.zeta = D.zeta ∧ C.muS = muS ∧
      (∀ μ X N, C.chain μ X N =
        softChain F (uc μ) η (softWeberYExt F uc η 1 μ X) (softG0W F uc η 1 μ X)
          (D.zeta μ (F.bandHi μ - X)) (fun r => muS r μ (F.bandHi μ - X))
          (pcG0 (pcP0 F uc μ) (D.zeta μ (F.bandHi μ - X)) (D.mu0 μ (F.bandHi μ - X))) μ X N) := by
  intro muS
  have hr : 18 ≤ r := by have := hEK.budget; unfold regBudget at this; omega
  have hR6 : PrincipalReg F K 6 := principalReg_mono (hEK.reg 0 (by omega)) (by omega)
  have hR4 : PrincipalReg F K 4 := principalReg_mono hR6 (by norm_num)
  have hR3 : PrincipalReg F K 3 := principalReg_mono hR4 (by norm_num)
  have hR2 : PrincipalReg F K 2 := principalReg_mono hR3 (by norm_num)
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  have hhi_cont : ContinuousOn F.bandHi K := continuousOn_bandHi_of_uc F hR2 uc huc_cont huc_spec
  have huc_in : ∀ μ ∈ K, 0 < uc μ - η / 2 ∧ uc μ - η / 2 < F.L := fun μ hμ =>
    ⟨by linarith [(D.uc_eps μ hμ).1, D.hε], by linarith [(D.uc_eps μ hμ).2, D.hε]⟩
  have hucη : ∀ μ ∈ K, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < F.L := fun μ hμ =>
    ⟨by linarith [(D.uc_eps μ hμ).1, D.hε], by linarith [(D.uc_eps μ hμ).2, D.hε]⟩
  -- Step 1: PC lattice defect from `M` (same argument as `pc_lattice_defect`)
  obtain ⟨CP, h0P, hCP0, hh0P, hPP_err⟩ := pcPP_taylor2_err F hK hH hEK hη D.hε uc huc_cont D.uc_eps
  obtain ⟨CR, hCR⟩ := hEK.rem
  set CR' : ℝ := max CR 0
  set Bp' : ℝ := max M.Bp 0
  set Ccas_m' : ℝ := max M.Ccas_m 0
  set Cdef1_m' : ℝ := max M.Cdef1_m 0
  set Cdef0_rem' : ℝ := max M.Cdef0_rem 0
  set Ccas_tot : ℝ := CP * M.Bg0 ^ 2 * Bp' * F.L + Ccas_m'
  set h_thresh : ℝ := min (min (min 1 F.L) (min h0P (min (η / 2) (M.εc / 2))))
    (min (min (M.δp / 2) (M.δcas / 2)) (min (min (M.δdef1 / 2) (M.δdef0 / 2)) (Real.sqrt (1 / (2 * (Ccas_tot + 1))))))
  have hh_thresh : 0 < h_thresh := by
    have hL_pos : 0 < F.L := F.L_pos
    have h1 : 0 < Real.sqrt (1 / (2 * (Ccas_tot + 1))) := Real.sqrt_pos.mpr (by have := M.hBg0_nn; positivity)
    have := M.hεc; have := M.hδp; have := M.hδcas; have := M.hδdef1; have := M.hδdef0; positivity
  obtain ⟨N1_PC, hN1_PC⟩ := exists_step_le F hh_thresh
  set KDPC : ℝ := M.C_A2_rho * (1 + 4 * M.Cmu2) + Cdef0_rem' + Cdef1_m' + (2 * CP * M.Bg0 * Bp' + CR' * M.Bg0)
  set g0PC : Par → ℝ → ℝ → ℝ := fun μ α x => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x
  have hPC_def : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ M.δ2 → ∀ N ≥ N1_PC,
      let h := F.step N
      let α := F.bandHi μ - X
      let j1 := weberNR (uc μ - η) h
      let nr := weberNR (uc μ + 2 * η) h
      let μh := muEvenPoly (fun r => muS r μ α) 2
      (∀ j ∈ Finset.Icc j1 nr,
        (1 / 2 : ℝ) ≤ |Fcas (pcPP F μ N) (fun u _ => g0PC μ α (u - uc μ)) (fun _ _ => 0)
          (pcPiM (fun u => D.zeta μ α (u - uc μ)) μh) (sNode h j) h|) ∧
      (∀ k ∈ Finset.Icc (j1 + 1) (nr - 1),
        |defectRow (pcPP F μ N) (weberQQ F μ N X) (fun u _ => g0PC μ α (u - uc μ)) (fun _ _ => 0)
          (pcPiP (fun u => D.zeta μ α (u - uc μ)) μh) (pcPiM (fun u => D.zeta μ α (u - uc μ)) μh)
          (uNode h k) h 0| ≤ KDPC * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k ∧
        |defectRow (pcPP F μ N) (weberQQ F μ N X) (fun u _ => g0PC μ α (u - uc μ)) (fun _ _ => 0)
          (pcPiP (fun u => D.zeta μ α (u - uc μ)) μh) (pcPiM (fun u => D.zeta μ α (u - uc μ)) μh)
          (uNode h k) h 1| ≤ KDPC * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k) ∧
      (∀ k ∈ Finset.Icc j1 nr, |g0PC μ α (uNode h k - uc μ)| ≤ M.Bg0) := by
    intro μ hμ X hX N hN
    set h := F.step N
    set α := F.bandHi μ - X
    set j1 := weberNR (uc μ - η) h
    set nr := weberNR (uc μ + 2 * η) h
    set μh := muEvenPoly (fun r => muS r μ α) 2
    have hh : 0 < h := FormalResearch.JB.stepSize_pos F.L_pos N
    have hle_th : h ≤ h_thresh := hN1_PC N hN
    have hh1 : h ≤ 1 := hle_th.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hhL : h ≤ F.L := hle_th.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hh0P' : h ≤ h0P := hle_th.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hhη : h ≤ η / 2 := hle_th.trans (((min_le_left _ _).trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hhεc : h ≤ M.εc / 2 := hle_th.trans (((min_le_left _ _).trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hhδp : |h| < M.δp := by rw [abs_of_pos hh]; linarith [hle_th.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)), M.hδp]
    have hhδcas : |h| < M.δcas := by rw [abs_of_pos hh]; linarith [hle_th.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)), M.hδcas]
    have hhδdef1 : |h| < M.δdef1 := by rw [abs_of_pos hh]; linarith [hle_th.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)), M.hδdef1]
    have hhδdef0 : |h| < M.δdef0 := by rw [abs_of_pos hh]; linarith [hle_th.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)), M.hδdef0]
    have hh_cas : Ccas_tot * h ^ 2 ≤ 1 / 2 := by
      have h1 : h ≤ Real.sqrt (1 / (2 * (Ccas_tot + 1))) :=
        hle_th.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
      have h2 : h ^ 2 ≤ 1 / (2 * (Ccas_tot + 1)) := by
        calc h ^ 2 ≤ (Real.sqrt (1 / (2 * (Ccas_tot + 1)))) ^ 2 := pow_le_pow_left₀ hh.le h1 2
          _ = 1 / (2 * (Ccas_tot + 1)) := Real.sq_sqrt (by have := F.L_pos; have := M.hBg0_nn; positivity)
      have hpos : (0 : ℝ) < 2 * (Ccas_tot + 1) := by have := F.L_pos; have := M.hBg0_nn; positivity
      have h3 := (le_div_iff₀ hpos).mp h2
      nlinarith only [h3, sq_nonneg h]
    have hα_bd : |α| ≤ M.δ2 := by dsimp only [α]; rwa [abs_sub_comm]
    have hαI : α ∈ Icc (-M.δ2) M.δ2 := abs_le.mp hα_bd
    have hμh_eq : μh = fun t => D.mu0 μ α + t ^ 2 * mu2 μ α := by
      funext t; dsimp only [μh]; rw [muEvenPoly_two]; simp [muS]
    have hu_j1_gt : uc μ - η - h < uNode h j1 := by
      have h1 : uc μ - η < uNode h (j1 + 1) := lt_uNode_weberNR_succ hh
      have h2 : uNode h (j1 + 1) = uNode h j1 + h := by unfold uNode; push_cast; ring
      linarith only [h1, h2]
    have hu_nr_le : uNode h nr ≤ uc μ + 2 * η := uNode_weberNR_le hh
    let ppM : ℝ → ℝ → ℝ := fun x t => pcP0 F uc μ x + t ^ 2 * pcP2 F uc μ x
    let qqM : ℝ → ℝ → ℝ := fun x t => pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x + t ^ 2 * pcQ2 F uc μ x
    let μhM : ℝ → ℝ := fun t => D.mu0 μ α + t ^ 2 * mu2 μ α
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hj1 : j1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjnr : j ≤ nr := (Finset.mem_Icc.mp hj).2
      have hu_j : uNode h j1 ≤ uNode h j := SoftEdgeChart.uNode_mono_le hh.le hj1
      have hu_j_nr : uNode h j ≤ uNode h nr := SoftEdgeChart.uNode_mono_le hh.le hjnr
      have e1 : sNode h j = uNode h j + h / 2 := by unfold sNode uNode; ring
      have e2 : sNode h j + h / 2 = uNode h j + h := by unfold sNode uNode; ring
      set sx := sNode h j - uc μ
      have hs_x : sx ∈ Icc (-2 * η - M.εc) (2 * η + M.εc) :=
        ⟨by dsimp only [sx]; linarith only [hu_j1_gt, hu_j, e1, hhη, hη, M.hεc],
         by dsimp only [sx]; linarith only [hu_j_nr, hu_nr_le, e1, hhεc, M.hεc]⟩
      have hs_xp : sx + h / 2 ∈ Icc (-2 * η - M.εc) (2 * η + M.εc) :=
        ⟨by linarith only [hs_x.1, hh], by dsimp only [sx]; linarith only [hu_j_nr, hu_nr_le, e2, hhεc, M.hεc]⟩
      have hs_xm : sx - h / 2 ∈ Icc (-2 * η - M.εc) (2 * η + M.εc) :=
        ⟨by dsimp only [sx]; linarith only [hu_j1_gt, hu_j, e1, hhη, hη, M.hεc], by linarith only [hs_x.2, hh]⟩
      change 1 / 2 ≤ |Fcas (pcPP F μ N) (fun u _ => g0PC μ α (u - uc μ)) (fun _ _ => 0)
        (pcPiM (fun u => D.zeta μ α (u - uc μ)) μh) (sNode h j) h|
      rw [Fcas_pc_shift_sub, hμh_eq]
      have hmod := M.hcas_m_bd μ hμ α hαI sx hs_x h hhδcas
      have hpp_e := hPP_err μ hμ N hh0P' sx ⟨by linarith only [hs_x.1, M.hεc_le, D.hε], by linarith only [hs_x.2, M.hεc_le, D.hε]⟩
      have hgp := M.hg0_bd μ hμ α hαI (sx + h / 2) hs_xp
      have hgm := M.hg0_bd μ hμ α hαI (sx - h / 2) hs_xm
      have hpm := (M.hPi_bd μ hμ α hαI (sx + h / 2) hs_xp h hhδp 0 1).2
      have hdiff : |Fcas (fun x h' => pcPP F μ N (uc μ + x) h') (fun x _ => g0PC μ α x) (fun _ _ => 0)
            (pcPiM (D.zeta μ α) μhM) sx h -
          Fcas ppM (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiM (D.zeta μ α) μhM) sx h| ≤
          CP * M.Bg0 ^ 2 * Bp' * F.L * h ^ 2 := by
        rw [Fcas_g_formula, Fcas_g_formula, ← sub_mul, abs_mul, abs_mul, abs_mul]
        have h1 : |g0PC μ α (sx + h / 2)| ≤ M.Bg0 := by rw [abs_of_pos (lt_of_lt_of_le M.hgm_pos hgp.1)]; exact hgp.2
        have h2 : |g0PC μ α (sx - h / 2)| ≤ M.Bg0 := by rw [abs_of_pos (lt_of_lt_of_le M.hgm_pos hgm.1)]; exact hgm.2
        have h3 : |pcPiM (D.zeta μ α) μhM (sx + h / 2) h 0 1| ≤ Bp' := hpm.trans (le_max_left _ _)
        have h32 : h ^ 3 ≤ F.L * h ^ 2 := by nlinarith only [hhL, sq_nonneg h]
        have := M.hBg0_nn
        calc _ ≤ (CP * h ^ 3) * (M.Bg0 * (M.Bg0 * Bp')) :=
              mul_le_mul hpp_e (mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) M.hBg0_nn)
                (by positivity) M.hBg0_nn) (by positivity) (by positivity)
          _ = CP * M.Bg0 ^ 2 * Bp' * h ^ 3 := by ring
          _ ≤ CP * M.Bg0 ^ 2 * Bp' * (F.L * h ^ 2) := mul_le_mul_of_nonneg_left h32 (by positivity)
          _ = _ := by ring
      have hmod' : |Fcas ppM (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiM (D.zeta μ α) μhM) sx h - (-1)| ≤ Ccas_m' * h ^ 2 := by
        rw [sq_abs] at hmod; exact hmod.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      have htri := abs_sub_le
        (Fcas (fun x h' => pcPP F μ N (uc μ + x) h') (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiM (D.zeta μ α) μhM) sx h)
        (Fcas ppM (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiM (D.zeta μ α) μhM) sx h) (-1)
      have htot : |Fcas (fun x h' => pcPP F μ N (uc μ + x) h') (fun x _ => g0PC μ α x) (fun _ _ => 0)
            (pcPiM (D.zeta μ α) μhM) sx h - (-1)| ≤ 1 / 2 := by
        have : CP * M.Bg0 ^ 2 * Bp' * F.L * h ^ 2 + Ccas_m' * h ^ 2 = Ccas_tot * h ^ 2 := by dsimp only [Ccas_tot]; ring
        linarith only [htri, hdiff, hmod', this, hh_cas]
      have hneg_le := (abs_le.mp htot).2
      have hle_neg : (1 / 2 : ℝ) ≤ -(Fcas (fun x h' => pcPP F μ N (uc μ + x) h') (fun x _ => g0PC μ α x) (fun _ _ => 0)
            (pcPiM (D.zeta μ α) μhM) sx h) := by linarith only [hneg_le]
      exact hle_neg.trans (neg_le_abs _)
    · intro k hk
      have hk1 : j1 + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hknr : k ≤ nr - 1 := (Finset.mem_Icc.mp hk).2
      have hnot_le : ¬ k ≤ j1 := by omega
      have hrho_eq : softRho (D.zeta μ α) (uc μ) (μh h) h j1 k =
          |D.zeta μ α (uNode h k - uc μ) ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)| +
          |D.zeta μ α (uNode h k - uc μ)| + h := by
        unfold softRho; rw [ite_eq_right hnot_le, hμh_eq]
      set ux := uNode h k - uc μ
      have hu_k1 : uNode h j1 ≤ uNode h (k - 1) := SoftEdgeChart.uNode_mono_le hh.le (by omega)
      have hu_k2 : uNode h (k + 1) ≤ uNode h nr := SoftEdgeChart.uNode_mono_le hh.le (by omega)
      have ek_p : uNode h (k + 1) = uNode h k + h := by unfold uNode; push_cast; ring
      have ek_m : uNode h k = uNode h (k - 1) + h := by unfold uNode; push_cast; ring
      have hux_in : ux ∈ Icc (-2 * η) (2 * η) := ⟨by dsimp only [ux]; linarith only [hu_j1_gt, hu_k1, ek_m, hhη, hη], by dsimp only [ux]; linarith only [hu_k2, hu_nr_le, ek_p, hh]⟩
      have huxp_in : ux + h ∈ Icc (-2 * η) (2 * η) := ⟨by linarith only [hux_in.1, hh], by dsimp only [ux]; linarith only [hu_k2, hu_nr_le, ek_p]⟩
      have huxm_in : ux - h ∈ Icc (-2 * η) (2 * η) := ⟨by dsimp only [ux]; linarith only [hu_j1_gt, hu_k1, ek_m, hhη, hη], by linarith only [hux_in.2, hh]⟩
      have hgp := M.hg0_bd μ hμ α hαI (ux + h) ⟨by linarith only [huxp_in.1, M.hεc], by linarith only [huxp_in.2, M.hεc]⟩
      have hgm := M.hg0_bd μ hμ α hαI (ux - h) ⟨by linarith only [huxm_in.1, M.hεc], by linarith only [huxm_in.2, M.hεc]⟩
      have hg0 := M.hg0_bd μ hμ α hαI ux ⟨by linarith only [hux_in.1, M.hεc], by linarith only [hux_in.2, M.hεc]⟩
      have hpp_p := hPP_err μ hμ N hh0P' (ux + h / 2) ⟨by linarith only [hux_in.1, hh, D.hε], by linarith only [huxp_in.2, hh, D.hε]⟩
      have hpp_m := hPP_err μ hμ N hh0P' (ux - h / 2) ⟨by linarith only [huxm_in.1, hh, D.hε], by linarith only [hux_in.2, hh, D.hε]⟩
      have hqq_e : |weberQQ F μ N X (uc μ + ux) h - qqM ux h| ≤ CR' * h ^ 3 := by
        have hs_in : uc μ + ux ∈ Icc 0 F.L :=
          ⟨by linarith only [(D.uc_eps μ hμ).1, hux_in.1, D.hε], by linarith only [(D.uc_eps μ hμ).2, hux_in.2, D.hε]⟩
        have hrem := (hCR μ hμ N (uc μ + ux) hs_in).2
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.mul_zero, pow_zero, one_mul,
          Nat.mul_one, show max (2 * 1 + 1) 2 = 3 from rfl] at hrem
        have hdisp := D.disp μ hμ α (Icc_subset_Icc (by linarith only [M.hδ2_le0]) M.hδ2_le0 hαI) ux hux_in
        have hq_eq : weberQQ F μ N X (uc μ + ux) h - qqM ux h =
            -(F.Bh μ h (uc μ + ux) - (F.B 0 μ (uc μ + ux) + h ^ 2 * F.B 2 μ (uc μ + ux))) := by
          simp only [weberQQ, h, ↓reduceIte]; dsimp only [qqM, pcQ2, α]; linarith only [hdisp]
        rw [hq_eq, abs_neg]
        exact hrem.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have hlat_diff : ∀ i : Fin 2,
          |defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
              (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h i -
            defectRow ppM qqM (fun x _ => g0PC μ α x) (fun _ _ => 0)
              (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h i| ≤
          (2 * CP * M.Bg0 * Bp' + CR' * M.Bg0) * h ^ 3 := by
        intro i
        have hPi := M.hPi_bd μ hμ α hαI ux ⟨by linarith only [hux_in.1, M.hεc], by linarith only [hux_in.2, M.hεc]⟩ h hhδp 0 i
        have hgp' : |g0PC μ α (ux + h)| ≤ M.Bg0 := by rw [abs_of_pos (lt_of_lt_of_le M.hgm_pos hgp.1)]; exact hgp.2
        have hgm' : |g0PC μ α (ux - h)| ≤ M.Bg0 := by rw [abs_of_pos (lt_of_lt_of_le M.hgm_pos hgm.1)]; exact hgm.2
        have hg0' : |g0PC μ α ux| ≤ M.Bg0 := by rw [abs_of_pos (lt_of_lt_of_le M.hgm_pos hg0.1)]; exact hg0.2
        have hPiP' : |pcPiP (D.zeta μ α) μhM ux h 0 i| ≤ Bp' := hPi.1.trans (le_max_left _ _)
        have hPiM' : |pcPiM (D.zeta μ α) μhM ux h 0 i| ≤ Bp' := hPi.2.trans (le_max_left _ _)
        have := M.hBg0_nn
        have t1 : |(pcPP F μ N (uc μ + (ux + h / 2)) h - ppM (ux + h / 2) h) *
              (g0PC μ α (ux + h) * pcPiP (D.zeta μ α) μhM ux h 0 i)| ≤ CP * M.Bg0 * Bp' * h ^ 3 := by
          rw [abs_mul, abs_mul]
          calc _ ≤ (CP * h ^ 3) * (M.Bg0 * Bp') := mul_le_mul hpp_p (mul_le_mul hgp' hPiP' (abs_nonneg _) M.hBg0_nn) (by positivity) (by positivity)
            _ = _ := by ring
        have t2 : |(pcPP F μ N (uc μ + (ux - h / 2)) h - ppM (ux - h / 2) h) *
              (g0PC μ α (ux - h) * pcPiM (D.zeta μ α) μhM ux h 0 i)| ≤ CP * M.Bg0 * Bp' * h ^ 3 := by
          rw [abs_mul, abs_mul]
          calc _ ≤ (CP * h ^ 3) * (M.Bg0 * Bp') := mul_le_mul hpp_m (mul_le_mul hgm' hPiM' (abs_nonneg _) M.hBg0_nn) (by positivity) (by positivity)
            _ = _ := by ring
        have h12 := abs_add_le
          ((pcPP F μ N (uc μ + (ux + h / 2)) h - ppM (ux + h / 2) h) * (g0PC μ α (ux + h) * pcPiP (D.zeta μ α) μhM ux h 0 i))
          ((pcPP F μ N (uc μ + (ux - h / 2)) h - ppM (ux - h / 2) h) * (g0PC μ α (ux - h) * pcPiM (D.zeta μ α) μhM ux h 0 i))
        have h12_bd : |(pcPP F μ N (uc μ + (ux + h / 2)) h - ppM (ux + h / 2) h) *
              (g0PC μ α (ux + h) * pcPiP (D.zeta μ α) μhM ux h 0 i) +
            (pcPP F μ N (uc μ + (ux - h / 2)) h - ppM (ux - h / 2) h) *
              (g0PC μ α (ux - h) * pcPiM (D.zeta μ α) μhM ux h 0 i)| ≤ 2 * CP * M.Bg0 * Bp' * h ^ 3 := by
          linarith only [h12, t1, t2]
        fin_cases i
        · have h12_0 := h12_bd
          dsimp only [Fin.isValue] at h12_0
          change |defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
              (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 0 -
            defectRow ppM qqM (fun x _ => g0PC μ α x) (fun _ _ => 0)
              (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 0| ≤ _
          have e : defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
                (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 0 -
              defectRow ppM qqM (fun x _ => g0PC μ α x) (fun _ _ => 0)
                (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 0 =
              ((pcPP F μ N (uc μ + (ux + h / 2)) h - ppM (ux + h / 2) h) * (g0PC μ α (ux + h) * pcPiP (D.zeta μ α) μhM ux h 0 0) +
               (pcPP F μ N (uc μ + (ux - h / 2)) h - ppM (ux - h / 2) h) * (g0PC μ α (ux - h) * pcPiM (D.zeta μ α) μhM ux h 0 0)) -
              (weberQQ F μ N X (uc μ + ux) h - qqM ux h) * g0PC μ α ux := by
            simp only [defectRow, vrow, rowMul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring
          have t3 : |(weberQQ F μ N X (uc μ + ux) h - qqM ux h) * g0PC μ α ux| ≤ CR' * M.Bg0 * h ^ 3 := by
            rw [abs_mul]; calc _ ≤ (CR' * h ^ 3) * M.Bg0 := mul_le_mul hqq_e hg0' (abs_nonneg _) (by positivity)
              _ = _ := by ring
          rw [e]
          calc _ ≤ _ := abs_sub _ _
            _ ≤ 2 * CP * M.Bg0 * Bp' * h ^ 3 + CR' * M.Bg0 * h ^ 3 := add_le_add h12_0 t3
            _ = (2 * CP * M.Bg0 * Bp' + CR' * M.Bg0) * h ^ 3 := by ring
        · have h12_1 := h12_bd
          dsimp only [Fin.isValue] at h12_1
          change |defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
              (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 1 -
            defectRow ppM qqM (fun x _ => g0PC μ α x) (fun _ _ => 0)
              (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 1| ≤ _
          have e : defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
                (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 1 -
              defectRow ppM qqM (fun x _ => g0PC μ α x) (fun _ _ => 0)
                (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 1 =
              (pcPP F μ N (uc μ + (ux + h / 2)) h - ppM (ux + h / 2) h) * (g0PC μ α (ux + h) * pcPiP (D.zeta μ α) μhM ux h 0 1) +
              (pcPP F μ N (uc μ + (ux - h / 2)) h - ppM (ux - h / 2) h) * (g0PC μ α (ux - h) * pcPiM (D.zeta μ α) μhM ux h 0 1) := by
            simp only [defectRow, vrow, rowMul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring
          rw [e]
          have hnn : 0 ≤ CR' * M.Bg0 * h ^ 3 := by positivity
          calc _ ≤ 2 * CP * M.Bg0 * Bp' * h ^ 3 + CR' * M.Bg0 * h ^ 3 := le_trans h12_1 (le_add_of_nonneg_right hnn)
            _ = (2 * CP * M.Bg0 * Bp' + CR' * M.Bg0) * h ^ 3 := by ring
      have hrho_ge_h : h ≤ softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
        rw [hrho_eq]
        linarith only [abs_nonneg (D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)), abs_nonneg (D.zeta μ α ux)]
      have hrho_nn : 0 ≤ softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := (softRho_pos hh j1 k).le
      have hrho_ge_z : |D.zeta μ α ux ^ 2 - 4 * D.mu0 μ α| + |D.zeta μ α ux| ≤
          (1 + 4 * M.Cmu2) * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
        rw [hrho_eq]
        have hmu2' := M.hmu2_bd μ hμ α hα_bd
        have hsq : h ^ 2 ≤ h := by nlinarith only [hh, hh1]
        have htri : |D.zeta μ α ux ^ 2 - 4 * D.mu0 μ α| ≤
            |D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)| + 4 * M.Cmu2 * h := by
          have e : D.zeta μ α ux ^ 2 - 4 * D.mu0 μ α =
              (D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)) + 4 * h ^ 2 * mu2 μ α := by ring
          calc _ = |(D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)) + 4 * h ^ 2 * mu2 μ α| := by rw [← e]
            _ ≤ _ := abs_add_le _ _
            _ = |D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)| + 4 * h ^ 2 * |mu2 μ α| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg h)]
            _ ≤ |D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)| + 4 * h * M.Cmu2 := by
                nlinarith only [hmu2', hsq, hh, abs_nonneg (mu2 μ α)]
            _ = _ := by ring
        nlinarith only [htri, M.hCmu2, hh, abs_nonneg (D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)), abs_nonneg (D.zeta μ α ux)]
      change |defectRow (pcPP F μ N) (weberQQ F μ N X) (fun u _ => g0PC μ α (u - uc μ)) (fun _ _ => 0)
          (pcPiP (fun u => D.zeta μ α (u - uc μ)) μh) (pcPiM (fun u => D.zeta μ α (u - uc μ)) μh) (uNode h k) h 0| ≤ _ ∧
        |defectRow (pcPP F μ N) (weberQQ F μ N X) (fun u _ => g0PC μ α (u - uc μ)) (fun _ _ => 0)
          (pcPiP (fun u => D.zeta μ α (u - uc μ)) μh) (pcPiM (fun u => D.zeta μ α (u - uc μ)) μh) (uNode h k) h 1| ≤ _
      rw [defectRow_pc_shift_sub, defectRow_pc_shift_sub, hμh_eq]
      have := M.hBg0_nn; have := M.hC_A2_nn; have := M.hCmu2; have := F.L_pos
      refine ⟨?_, ?_⟩
      · have hmod0 := M.hdef0_m_bd μ hμ α hαI ux hux_in h hhδdef0
        rw [abs_of_pos hh] at hmod0
        have hld := hlat_diff 0
        have htri := abs_sub_le
          (defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
            (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 0)
          (defectRow ppM qqM (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 0) 0
        simp only [sub_zero] at htri
        have hrem_le : M.Cdef0_rem * h ^ 3 ≤ Cdef0_rem' * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
          have h1 : M.Cdef0_rem * h ^ 3 ≤ Cdef0_rem' * h ^ 3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          have h2 : Cdef0_rem' * h ^ 3 ≤ Cdef0_rem' * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
            calc Cdef0_rem' * h ^ 3 = (Cdef0_rem' * h ^ 2) * h := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hrho_ge_h (by positivity)
          exact h1.trans h2
        have hA2_le : M.C_A2_rho * (|D.zeta μ α ux ^ 2 - 4 * D.mu0 μ α| + |D.zeta μ α ux|) * h ^ 2 ≤
            M.C_A2_rho * (1 + 4 * M.Cmu2) * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
          calc _ = (M.C_A2_rho * h ^ 2) * (|D.zeta μ α ux ^ 2 - 4 * D.mu0 μ α| + |D.zeta μ α ux|) := by ring
            _ ≤ (M.C_A2_rho * h ^ 2) * ((1 + 4 * M.Cmu2) * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k) :=
                mul_le_mul_of_nonneg_left hrho_ge_z (by positivity)
            _ = _ := by ring
        have hld_le : (2 * CP * M.Bg0 * Bp' + CR' * M.Bg0) * h ^ 3 ≤
            (2 * CP * M.Bg0 * Bp' + CR' * M.Bg0) * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
          calc _ = ((2 * CP * M.Bg0 * Bp' + CR' * M.Bg0) * h ^ 2) * h := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hrho_ge_h (by positivity)
        have hc1_nn : 0 ≤ Cdef1_m' * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by positivity
        dsimp only [KDPC]
        linarith only [htri, hld, hmod0, hrem_le, hA2_le, hld_le, hc1_nn]
      · have hmod1 := M.hdef1_m_bd μ hμ α hαI ux hux_in h hhδdef1
        rw [abs_of_pos hh] at hmod1
        have hld := hlat_diff 1
        have htri := abs_sub_le
          (defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
            (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 1)
          (defectRow ppM qqM (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 1) 0
        simp only [sub_zero] at htri
        have hmod1_le : M.Cdef1_m * h ^ 3 ≤ Cdef1_m' * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
          have h1 : M.Cdef1_m * h ^ 3 ≤ Cdef1_m' * h ^ 3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          have h2 : Cdef1_m' * h ^ 3 ≤ Cdef1_m' * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
            calc Cdef1_m' * h ^ 3 = (Cdef1_m' * h ^ 2) * h := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hrho_ge_h (by positivity)
          exact h1.trans h2
        have hld_le : (2 * CP * M.Bg0 * Bp' + CR' * M.Bg0) * h ^ 3 ≤
            (2 * CP * M.Bg0 * Bp' + CR' * M.Bg0) * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
          calc _ = ((2 * CP * M.Bg0 * Bp' + CR' * M.Bg0) * h ^ 2) * h := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hrho_ge_h (by positivity)
        have hrest_nn : 0 ≤ (M.C_A2_rho * (1 + 4 * M.Cmu2) + Cdef0_rem') * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
          positivity
        dsimp only [KDPC]
        linarith only [htri, hld, hmod1, hmod1_le, hld_le, hrest_nn]
    · intro k hk
      have h1 : uNode h j1 ≤ uNode h k := SoftEdgeChart.uNode_mono_le hh.le (Finset.mem_Icc.mp hk).1
      have h2 : uNode h k ≤ uNode h nr := SoftEdgeChart.uNode_mono_le hh.le (Finset.mem_Icc.mp hk).2
      have hux_in : uNode h k - uc μ ∈ Icc (-2 * η) (2 * η) := ⟨by linarith only [hu_j1_gt, h1, hhη, hη], by linarith only [h2, hu_nr_le]⟩
      have hb := M.hg0_bd μ hμ α hαI (uNode h k - uc μ) ⟨by linarith only [hux_in.1, M.hεc], by linarith only [hux_in.2, M.hεc]⟩
      rw [abs_of_pos (lt_of_lt_of_le M.hgm_pos hb.1)]; exact hb.2
  -- Step 2: Left-forbidden geometry, Weber coordinate & defect, and `exists_softEdgeCore`
  obtain ⟨δg, hδg, hgeom0⟩ := exists_soft_geom F hK hH hR2 hη uc huc_spec huc_in
  set δ := min M.δ2 δg
  have hδ : 0 < δ := lt_min M.hδ2 hδg
  have hδ_le2 : δ ≤ M.δ2 := min_le_left _ _
  have hδ_leg : δ ≤ δg := min_le_right _ _
  have hδ_le0 : δ ≤ D.δ0 := hδ_le2.trans M.hδ2_le0
  have hgeom : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ → ∀ u ∈ Icc 0 (uc μ - η / 2),
      Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u :=
    fun μ hμ X hX u hu => hgeom0 μ hμ X (hX.trans hδ_leg) u hu
  set Fstar : ℝ := 1
  have hFstar : 0 < Fstar := one_pos
  obtain ⟨Yw, cF, CY, _, hcF, _, _, hYw_forb, hYw_le, hYw_match, hYw_cont, _⟩ :=
    exists_soft_weber_coord F hK hH hR3 hη hδ hFstar uc huc_spec huc_in hgeom
  set Y : Par → ℝ → ℝ → ℝ := softWeberYExt F uc η Fstar
  set g0W : Par → ℝ → ℝ → ℝ := softG0W F uc η Fstar
  have hY_eq_Yw : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ → ∀ u ∈ Icc 0 (uc μ - η / 2), Y μ X u = Yw μ X u := by
    intro μ hμ X hX u hu
    have hY_ext : Y μ X u = softWeberY F uc η Fstar μ X u := hestenes4Both_eq_on hu
    rw [hY_ext]
    have hsub : Icc (0 : ℝ) (uc μ - η / 2) ⊆ Icc 0 F.L := Icc_subset_Icc le_rfl (huc_in μ hμ).2.le
    have hGpos : ∀ v ∈ Icc (0 : ℝ) (uc μ - η / 2), 0 < F.G 0 μ v := fun v hv => by
      obtain ⟨g, hHg⟩ := hH; exact lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb v (hsub hv))
    have hA_pos : 0 < softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u :=
      lt_of_lt_of_le hFstar (softA_ge_Fstar hu.1 hu.2 (huc_in μ hμ).2
        ((hR2.1.1 μ hμ).continuousOn.mono hsub) ((hR2.2.1 μ hμ).continuousOn.mono hsub) hGpos (hgeom μ hμ X hX))
    have hspec_s := softWeberY_spec F uc η Fstar hu.1 hA_pos
    have hA_eq : softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u =
        Fstar + ∫ v in u..(uc μ - η / 2), arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) :=
      softA_eq_integral hu.1 hu.2 (huc_in μ hμ).2
        ((hR2.1.1 μ hμ).continuousOn.mono hsub) ((hR2.2.1 μ hμ).continuousOn.mono hsub) hGpos (hgeom μ hμ X hX)
    have hYw_f := hYw_forb μ hμ X hX u hu
    have hYw_gt : 2 * Real.sqrt u < Yw μ X u := by
      have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu.1]; norm_num
      nlinarith [hYw_f.1, hYw_f.2, hcF, Real.sqrt_nonneg u]
    have hYw_Fmod : Fmod u (Yw μ X u) = softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u := by
      rw [← integral_arccoshR_eq_Fmod hu.1 hYw_f.2 (by linarith [hYw_f.1]), hYw_match μ hμ X hX u hu, ← hA_eq]
    exact (existsUnique_Fmod_eq hu.1 hA_pos).unique hspec_s ⟨hYw_gt, hYw_Fmod⟩
  have hLR : LatticeRem2 F K := latticeRem2_of_EK hK hEK
  obtain ⟨cmW, KDW, KAW, KBW, cgW, BgW, N1_W, hcmW, hKDW, hKAW, hKBW, hcgW, _,
      hg0W_bd, hW_def⟩ := softWeber_lattice_defect F hK hH hR4 hη hδ hFstar uc huc_spec huc_in hgeom hLR
  have huc_lb : ∃ u0 : ℝ, 0 < u0 ∧ ∀ μ ∈ K, u0 ≤ uc μ - 2 * η := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, fun _ h => h.elim⟩
    obtain ⟨μmin, hμmin, hmin⟩ := hK.exists_isMinOn hKne (huc_cont.sub continuousOn_const)
    exact ⟨uc μmin - 2 * η, (hucη μmin hμmin).1, fun μ hμ => hmin hμ⟩
  have huc_ub : ∃ u1 : ℝ, 0 < u1 ∧ ∀ μ ∈ K, uc μ + 2 * η + u1 ≤ F.L := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, fun _ h => h.elim⟩
    obtain ⟨μmin, hμmin, hmin⟩ := hK.exists_isMinOn hKne ((continuousOn_const (c := F.L)).sub (huc_cont.add (continuousOn_const (c := 2 * η))))
    exact ⟨F.L - (uc μmin + 2 * η), sub_pos.mpr (hucη μmin hμmin).2, fun μ hμ => by
      have := hmin hμ; simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.add_apply] at this; linarith⟩
  have hforb_nn : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ → ∀ v ∈ Ioc (0 : ℝ) (uc μ - η / 2),
      0 ≤ arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) := by
    intro μ hμ X hX v hv
    obtain ⟨g, hHg⟩ := hH
    have hE0_pos : 0 < E0 F.L (F.G 0 μ) v := by
      unfold E0
      have hg := lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb v ⟨hv.1.le, hv.2.trans (huc_in μ hμ).2.le⟩)
      have h1 : 0 < v := hv.1; have h2 : 0 < F.L - v := by linarith [hv.2, (huc_in μ hμ).2]
      positivity
    have hge := hgeom μ hμ X hX v ⟨hv.1.le, hv.2⟩
    have hgt1 : 1 ≤ (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) := by
      rw [one_le_div (by positivity)]
      have hsq : (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) ^ 2 = 4 * E0 F.L (F.G 0 μ) v := by
        rw [mul_pow, Real.sq_sqrt hE0_pos.le]; norm_num
      have hT := hge.1; unfold Tfun at hT
      nlinarith [hge.2, Real.sqrt_nonneg (E0 F.L (F.G 0 μ) v)]
    exact arccoshR_nonneg hgt1
  have hforb_int : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ → ∀ u ∈ Ioc (0 : ℝ) (uc μ - η / 2),
      IntervalIntegrable (fun v => arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))))
        volume u (uc μ - η / 2) := by
    intro μ hμ X hX u hu
    obtain ⟨g, hHg⟩ := hH
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hu.2]
    have hG0c : ContinuousOn (F.G 0 μ) (Icc u (uc μ - η / 2)) :=
      (hR2.1.1 μ hμ).continuousOn.mono (Icc_subset_Icc hu.1.le (huc_in μ hμ).2.le)
    have hB0c : ContinuousOn (F.B 0 μ) (Icc u (uc μ - η / 2)) :=
      (hR2.2.1 μ hμ).continuousOn.mono (Icc_subset_Icc hu.1.le (huc_in μ hμ).2.le)
    have hE0_pos : ∀ v ∈ Icc u (uc μ - η / 2), 0 < E0 F.L (F.G 0 μ) v := fun v hv => by
      unfold E0
      have hg := lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb v ⟨hu.1.le.trans hv.1, hv.2.trans (huc_in μ hμ).2.le⟩)
      have h1 : 0 < v := lt_of_lt_of_le hu.1 hv.1; have h2 : 0 < F.L - v := by linarith [hv.2, (huc_in μ hμ).2]
      positivity
    have hrat : ContinuousOn (fun v => (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) (Icc u (uc μ - η / 2)) :=
      (continuousOn_const.sub hB0c).div
        (continuousOn_const.mul (((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hG0c).sqrt))
        (fun v hv => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hE0_pos v hv)).ne')
    unfold arccoshR
    refine ContinuousOn.log (hrat.add ((hrat.pow 2).sub continuousOn_const).sqrt) fun v hv => ?_
    have hge := hgeom μ hμ X hX v ⟨hu.1.le.trans hv.1, hv.2⟩
    have h1 : 0 < (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) :=
      div_pos hge.2 (by have := hE0_pos v hv; positivity)
    linarith [Real.sqrt_nonneg (((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) ^ 2 - 1)]
  have hforb_bd : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ →
      ∀ v ∈ Icc (uc μ - 3 * η / 2) (uc μ - η / 2),
        arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) ≤ Mf := by
    obtain ⟨g, hHg⟩ := hH
    set Sbd := {p : Par × ℝ × ℝ | p ∈ softDomain F K uc η δ ∧ uc p.1 - 3 * η / 2 ≤ p.2.2}
    have hSbd_comp : IsCompact Sbd := by
      have hDom := isCompact_softDomain F hK uc η δ huc_cont hhi_cont huc_in
      have hc : ContinuousOn (fun p : Par × ℝ × ℝ => (uc p.1 - 3 * η / 2) - p.2.2) (softDomain F K uc η δ) :=
        ((huc_cont.comp (continuousOn_fst (s := softDomain F K uc η δ)) (fun p hp => hp.1)).sub continuousOn_const).sub
          (continuous_snd.comp continuous_snd).continuousOn
      have : CompactSpace (softDomain F K uc η δ) := isCompact_iff_compactSpace.mp hDom
      have hsub_c : IsCompact {p : softDomain F K uc η δ | (uc p.1.1 - 3 * η / 2) - p.1.2.2 ≤ 0} :=
        (isClosed_le (hc.comp_continuous continuous_subtype_val (fun p => p.2)) continuous_const).isCompact
      have himg : Subtype.val '' {p : softDomain F K uc η δ | (uc p.1.1 - 3 * η / 2) - p.1.2.2 ≤ 0} = Sbd := by
        ext p; simp [Sbd, and_comm]
      rw [← himg]; exact hsub_c.image continuous_subtype_val
    have hG0c : ContinuousOn (fun p : Par × ℝ => F.G 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
      simpa only [iteratedDerivWithin_zero] using hR2.1.2 0 (by norm_num)
    have hB0c : ContinuousOn (fun p : Par × ℝ => F.B 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
      simpa only [iteratedDerivWithin_zero] using hR2.2.2 0 (by norm_num)
    have hE0_pos : ∀ p ∈ Sbd, 0 < E0 F.L (F.G 0 p.1) p.2.2 := fun p hp => by
      unfold E0
      have hv1 : 0 < p.2.2 := by linarith [hp.2, (hucη p.1 hp.1.1).1]
      have hv2 : 0 < F.L - p.2.2 := by linarith [hp.1.2.2.2, (huc_in p.1 hp.1.1).2]
      have hg := lt_of_lt_of_le (hHg p.1 hp.1.1).gstar_pos
        ((hHg p.1 hp.1.1).G0_lb p.2.2 ⟨hv1.le, hp.1.2.2.2.trans (huc_in p.1 hp.1.1).2.le⟩)
      positivity
    have hcont_f : ContinuousOn (fun p : Par × ℝ × ℝ =>
        arccoshR ((p.2.1 - F.B 0 p.1 p.2.2) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) p.2.2)))) Sbd := by
      have hmap : ContinuousOn (fun p : Par × ℝ × ℝ => (p.1, p.2.2)) Sbd :=
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      have hB : ContinuousOn (fun p : Par × ℝ × ℝ => F.B 0 p.1 p.2.2) Sbd :=
        hB0c.comp hmap fun p hp => ⟨hp.1.1, hp.1.2.2.1, hp.1.2.2.2.trans (huc_in p.1 hp.1.1).2.le⟩
      have hG : ContinuousOn (fun p : Par × ℝ × ℝ => F.G 0 p.1 p.2.2) Sbd :=
        hG0c.comp hmap fun p hp => ⟨hp.1.1, hp.1.2.2.1, hp.1.2.2.2.trans (huc_in p.1 hp.1.1).2.le⟩
      have hv : ContinuousOn (fun p : Par × ℝ × ℝ => p.2.2) Sbd := (continuous_snd.comp continuous_snd).continuousOn
      have hX : ContinuousOn (fun p : Par × ℝ × ℝ => p.2.1) Sbd := (continuous_fst.comp continuous_snd).continuousOn
      have hrat : ContinuousOn (fun p : Par × ℝ × ℝ =>
          (p.2.1 - F.B 0 p.1 p.2.2) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) p.2.2))) Sbd :=
        (hX.sub hB).div (continuousOn_const.mul (((hv.mul (continuousOn_const.sub hv)).mul hG).sqrt))
          (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hE0_pos p hp)).ne')
      unfold arccoshR
      refine ContinuousOn.log (hrat.add ((hrat.pow 2).sub continuousOn_const).sqrt) fun p hp => ?_
      have hge := hgeom p.1 hp.1.1 p.2.1 hp.1.2.1 p.2.2 hp.1.2.2
      have h1 : 0 < (p.2.1 - F.B 0 p.1 p.2.2) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) p.2.2)) :=
        div_pos hge.2 (by have := hE0_pos p hp; positivity)
      linarith [Real.sqrt_nonneg (((p.2.1 - F.B 0 p.1 p.2.2) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) p.2.2))) ^ 2 - 1)]
    obtain ⟨Mf, hMf⟩ := hSbd_comp.exists_bound_of_continuousOn hcont_f
    refine ⟨max Mf 0, le_max_right _ _, fun μ hμ X hX v hv => ?_⟩
    have hv0 : 0 < v := by linarith [hv.1, (hucη μ hμ).1]
    have hmem : (μ, X, v) ∈ Sbd := ⟨⟨hμ, hX, hv0.le, hv.2⟩, hv.1⟩
    have h1 := hMf (μ, X, v) hmem
    rw [Real.norm_of_nonneg (hforb_nn μ hμ X hX v ⟨hv0, hv.2⟩)] at h1
    exact h1.trans (le_max_left _ _)
  set Cmu_tot := max D.Cmu M.Cmu2
  have hcoord : SoftCoordInputs F K δ η D.dm D.dp Fstar cF D.cZ Cmu_tot D.cz1 D.cmu0 D.Cmu0 D.cT uc Y D.zeta muS :=
    { consts_pos := ⟨hδ, hη, D.hdm, D.hdmp, hFstar, hcF, D.hcZ⟩
      consts_pos2 := ⟨le_trans D.hCmu (le_max_left _ _), D.hcz1⟩
      consts_pos5 := ⟨D.hcmu0, D.hCmu0⟩
      cT_pos := D.hcT
      delta0_small := by
        have := D.delta0_small
        have : 0 ≤ 2 * D.cZ ^ 2 * D.Cmu0 := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (D.hcmu0.le.trans D.hCmu0)
        nlinarith
      uc_spec := huc_spec
      ucη_in := hucη
      zeta_deriv := fun μ hμ α hα x hx => D.zeta_deriv μ hμ α (hα.trans hδ_le0) x hx
      zeta_diff := fun μ hμ α hα x hx =>
        ((D.zeta_jet.1 (μ, α) ⟨hμ, abs_le.mp (hα.trans hδ_le0)⟩).contDiffAt
          (Icc_mem_nhds (by linarith [(abs_le.mp hx).1, D.hε]) (by linarith [(abs_le.mp hx).2, D.hε]))).differentiableAt (by simp)
      zeta_alpha := fun μ hμ α hα => D.zeta_alpha μ hμ α (hα.trans hδ_le0)
      muS_bd := fun r hr μ hμ α hα => by
        obtain ⟨_, hr1⟩ := Finset.mem_Icc.mp hr
        interval_cases r
        · simp only [muS, ↓reduceIte]; exact (D.mu0_bd μ hμ α (hα.trans hδ_le0)).trans (le_max_left _ _)
        · simp only [muS, one_ne_zero, ↓reduceIte]; exact (M.hmu2_bd μ hμ α (hα.trans hδ_le2)).trans (le_max_right _ _)
      zeta_far := fun μ hμ α hα x hx hxq => by simpa [muS] using D.zeta_far μ hμ α (hα.trans hδ_le0) x hx hxq
      zeta_far_out := fun μ hμ α hα x hx2 h0 hL => by simpa [muS] using D.zeta_far_out μ hμ α (hα.trans hδ_le0) x hx2 h0 hL
      zeta_sign_out := fun μ hμ α hα x hxq h0 hL => D.zeta_sign_out μ hμ α (hα.trans hδ_le0) x hxq h0 hL
      mu0_zero := fun μ hμ => by simpa [muS] using D.mu0_zero μ hμ
      mu0_deriv := fun μ hμ => by simpa [muS] using D.mu0_deriv μ hμ
      mu0_S0 := fun μ hμ X hX1 hX2 => by simpa [muS] using D.mu0_S0 μ hμ X hX1 (hX2.trans hδ_le0)
      mu0_slope := fun μ hμ α hα => by simpa [muS] using D.mu0_slope μ hμ α (hα.trans hδ_le0)
      zeta_T := fun μ hμ α hα x hx h0 hL hT => by simpa [muS] using D.zeta_T μ hμ α (hα.trans hδ_le0) x hx h0 hL hT
      Y_forb := fun μ hμ X hX u hu => by rw [hY_eq_Yw μ hμ X hX u hu]; exact hYw_forb μ hμ X hX u hu
      Y_le := ⟨CY, fun μ hμ X hX u hu => by rw [hY_eq_Yw μ hμ X hX u hu]; exact hYw_le μ hμ X hX u hu⟩
      matchF_soft := fun μ hμ X hX u hu => by rw [hY_eq_Yw μ hμ X hX u hu]; exact hYw_match μ hμ X hX u hu
      forb_int := hforb_int
      forb_nn := hforb_nn
      forb_bd := hforb_bd
      Y_contX := fun μ hμ u hu => by
        have hcont_Yw : ContinuousOn (fun X => Yw μ X u) {X | |X - F.bandHi μ| ≤ δ} :=
          hYw_cont.comp ((continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const)))
            (fun X hX => ⟨hμ, hX, hu⟩)
        exact hcont_Yw.congr fun X hX => hY_eq_Yw μ hμ X hX u hu
      zeta_contA := fun μ hμ x hx =>
        (D.zeta_jet.cont.comp (((continuousOn_const (s := {α : ℝ | |α| ≤ δ})).prodMk continuousOn_id).prodMk continuousOn_const)
          (fun α hα => ⟨⟨hμ, abs_le.mp (hα.trans hδ_le0)⟩,
            by linarith [(abs_le.mp hx).1, D.hε], by linarith [(abs_le.mp hx).2, D.hε]⟩)).congr (fun _ _ => rfl)
      mu1_contA := fun μ hμ => by
        have h1 : ContinuousOn (fun α => mu2 μ α) {α | |α| ≤ δ} :=
          (M.hmu2_cont.comp ((continuousOn_const (s := {α : ℝ | |α| ≤ δ})).prodMk continuousOn_id)
            (fun α hα => ⟨hμ, abs_le.mp (hα.trans hδ_le2)⟩)).congr (fun _ _ => rfl)
        exact h1.congr fun α _ => by simp [muS] }
  have hlead : SoftLeadCorrInputs F K δ η uc g0W g0PC cgW M.gm M.Lg :=
    { consts_pos := ⟨hcgW, M.hgm_pos, M.hLg_nn⟩
      g0W_lb := fun μ hμ X hX u hu => (hg0W_bd μ hμ X hX u hu).1
      g0PC_lb := fun μ hμ α hα x hx =>
        (M.hg0_bd μ hμ α (abs_le.mp (hα.trans hδ_le2)) x ⟨by linarith [(abs_le.mp hx).1, M.hεc], by linarith [(abs_le.mp hx).2, M.hεc]⟩).1
      g0PC_lip := fun μ hμ α hα x y hx hy => M.hg0_lip μ hμ α (hα.trans hδ_le2) x y hx hy
      g0W_contX := fun μ hμ u hu => by
        have hc := softG0W_continuousOn_X F hK hH hR4 hη hδ hFstar uc huc_spec huc_in hgeom hμ hu
        have heq : {X | |X - F.bandHi μ| ≤ δ} = Icc (F.bandHi μ - δ) (F.bandHi μ + δ) := by
          ext X; simp only [Set.mem_ofPred_eq, mem_Icc, abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        rwa [heq]
      g0PC_contA := fun μ hμ x hx => (M.hg0_contA μ hμ x hx).mono (fun α hα => hα.trans hδ_le2) }
  set cm := min cmW (1 / 2 : ℝ)
  set KD := max KDW KDPC
  set KA := max KAW M.Bg0
  set KB := KBW
  obtain ⟨N2_step, hN2_step⟩ := exists_step_le F (by linarith : 0 < η / 4)
  set N1 := max (max N1_W N1_PC) N2_step
  have hdef : SoftDefectInputs F K δ
      (fun μ X N => weberChain F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N)
      (fun μ X N => softChain F (uc μ) η (Y μ X) (g0W μ X) (D.zeta μ (F.bandHi μ - X))
        (fun r => muS r μ (F.bandHi μ - X)) (g0PC μ (F.bandHi μ - X)) μ X N)
      cm KD KA KB N1 := by
    have hmono_j1 : ∀ μ ∈ K, ∀ N ≥ N1, weberNR (uc μ - η) (F.step N) ≤ weberNR (uc μ - η / 2) (F.step N) - 1 := by
      intro μ hμ N hN
      have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
      have hhη : F.step N ≤ η / 4 := hN2_step N ((le_max_right _ _).trans hN)
      have h1 := uNode_weberNR_le (c := uc μ - η) hh
      have h2 := lt_uNode_weberNR_succ (c := uc μ - η / 2) hh
      have h3 : uNode (F.step N) (weberNR (uc μ - η) (F.step N) + 2) < uNode (F.step N) (weberNR (uc μ - η / 2) (F.step N) + 1) := by
        unfold uNode at h1 h2 ⊢; push_cast at h2 ⊢; linarith
      unfold uNode at h3
      have h4 : ((weberNR (uc μ - η) (F.step N) + 2 : ℤ) : ℝ) < ((weberNR (uc μ - η / 2) (F.step N) + 1 : ℤ) : ℝ) := by nlinarith
      have h5 : weberNR (uc μ - η) (F.step N) + 2 < weberNR (uc μ - η / 2) (F.step N) + 1 := by exact_mod_cast h4
      omega
    have hJ2 : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ → ∀ N ≥ N1,
        weberNR (uc μ - η) (F.step N) + 1 ≤ softJ2 (D.zeta μ (F.bandHi μ - X)) (uc μ) η (F.step N) ∧
        softJ2 (D.zeta μ (F.bandHi μ - X)) (uc μ) η (F.step N) ≤ weberNR (uc μ + 2 * η) (F.step N) - 2 := by
      intro μ hμ X hX N hN
      have hα0 : |F.bandHi μ - X| ≤ D.δ0 := by rw [abs_sub_comm]; exact hX.trans hδ_le0
      have ⟨hj12, hj2nr, _, _, _, _⟩ := softJ2_spec (ζf := D.zeta μ (F.bandHi μ - X)) (uc := uc μ)
        (show 0 < F.step N from FormalResearch.JB.stepSize_pos F.L_pos N) hη
        (hN2_step N ((le_max_right _ _).trans hN))
        (fun x hx => by
          have hs := (D.zeta_sign_out μ hμ (F.bandHi μ - X) hα0 x
            (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])
            (by linarith [(hucη μ hμ).1, hx.1]) (by linarith [(hucη μ hμ).2, hx.2])).1 (by linarith [hx.2])
          have hf := D.zeta_far μ hμ (F.bandHi μ - X) hα0 x
            (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
            (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])
          have hne : D.zeta μ (F.bandHi μ - X) x ≠ 0 := by intro h0; rw [h0] at hf; nlinarith [D.hcz1, le_max_right (D.mu0 μ (F.bandHi μ - X)) 0]
          exact lt_of_le_of_ne hs hne)
        (fun x hx => by
          have hs := (D.zeta_sign_out μ hμ (F.bandHi μ - X) hα0 x
            (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1])
            (by linarith [(hucη μ hμ).1, hx.1]) (by linarith [(hucη μ hμ).2, hx.2])).2 (by linarith [hx.1])
          have hf := D.zeta_far μ hμ (F.bandHi μ - X) hα0 x
            (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
            (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1])
          have hne : D.zeta μ (F.bandHi μ - X) x ≠ 0 := by intro h0; rw [h0] at hf; nlinarith [D.hcz1, le_max_right (D.mu0 μ (F.bandHi μ - X)) 0]
          exact lt_of_le_of_ne hs hne.symm)
      exact ⟨by omega, by omega⟩
    refine
      { cas_lbW := fun μ hμ X hX N hN =>
          weberChain_casLb_of F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N
            (fun j hj => by
              have hw := (hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).1 j hj
              have hsj : ((j : ℝ) + 1 / 2) * F.step N + F.step N / 2 = sNode (F.step N) j := by unfold sNode; ring
              rw [hsj]; exact (min_le_left _ _).trans hw)
        defect0W := fun μ hμ X hX N hN =>
          weberChain_defect0_of F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N
            (fun k hk =>
              ((hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).2.1 k hk).1.trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
        defect1W := fun μ hμ X hX N hN =>
          weberChain_defect1_of F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N
            (fun k hk =>
              ((hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).2.1 k hk).2.trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
        A_bdW := fun μ hμ X hX N hN =>
          weberChain_aBd_of F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N
            (fun k hk =>
              ((hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).2.2 k hk).1.trans
                (le_max_left _ _))
        B_bdW := fun μ hμ X hX N hN =>
          weberChain_bBd F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N KB hKBW
        cas_lb := fun μ hμ X hX N hN p hp j hj => by
          have hpI := Finset.mem_Icc.mp hp
          simp only [softChain] at hpI hj ⊢
          have hj1_le := hmono_j1 μ hμ N hN
          have hw := (hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).1
          have hpc := (hPC_def μ hμ X (hX.trans hδ_le2) N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))).1
          have ⟨hj12, hj2nr⟩ := hJ2 μ hμ X hX N hN
          have hsj : ((j : ℝ) + 1 / 2) * F.step N + F.step N / 2 = sNode (F.step N) j := by unfold sNode; ring
          obtain ⟨hp1, hp3⟩ := hpI; interval_cases p
          · simp only [↓reduceIte, Finset.mem_Icc] at hj ⊢
            rw [hsj]; exact (min_le_left _ _).trans (hw j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hj ⊢
            rw [hsj]; exact (min_le_right _ _).trans (hpc j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hj ⊢
            rw [hsj]; exact (min_le_right _ _).trans (hpc j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        defect0 := fun μ hμ X hX N hN p hp k hk => by
          have hpI := Finset.mem_Icc.mp hp
          simp only [softChain, eqLo, one_add_one_eq_two] at hpI hk ⊢
          have hj1_le := hmono_j1 μ hμ N hN
          have hw := (hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).2.1
          have hpc := (hPC_def μ hμ X (hX.trans hδ_le2) N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))).2.1
          have ⟨hj12, hj2nr⟩ := hJ2 μ hμ X hX N hN
          obtain ⟨hp1, hp3⟩ := hpI; interval_cases p
          · simp only [↓reduceIte, Finset.mem_Icc] at hk ⊢
            have hrho : softRho (D.zeta μ (F.bandHi μ - X)) (uc μ)
                (muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N)) (F.step N)
                (weberNR (uc μ - η) (F.step N)) k = 1 := ite_eq_left hk.2
            rw [hrho, mul_one]
            exact (hw k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1.trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hk ⊢
            have hrho_nn := (softRho_pos (ζf := D.zeta μ (F.bandHi μ - X)) (uc := uc μ)
              (μtilde := muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N))
              (FormalResearch.JB.stepSize_pos F.L_pos N) (weberNR (uc μ - η) (F.step N)) k).le
            exact (hpc k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1.trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hrho_nn)
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hk ⊢
            have hrho_nn := (softRho_pos (ζf := D.zeta μ (F.bandHi μ - X)) (uc := uc μ)
              (μtilde := muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N))
              (FormalResearch.JB.stepSize_pos F.L_pos N) (weberNR (uc μ - η) (F.step N)) k).le
            exact (hpc k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1.trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hrho_nn)
        defect1 := fun μ hμ X hX N hN p hp k hk => by
          have hpI := Finset.mem_Icc.mp hp
          simp only [softChain, eqLo, one_add_one_eq_two] at hpI hk ⊢
          have hj1_le := hmono_j1 μ hμ N hN
          have hw := (hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).2.1
          have hpc := (hPC_def μ hμ X (hX.trans hδ_le2) N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))).2.1
          have ⟨hj12, hj2nr⟩ := hJ2 μ hμ X hX N hN
          obtain ⟨hp1, hp3⟩ := hpI; interval_cases p
          · simp only [↓reduceIte, Finset.mem_Icc] at hk ⊢
            have hrho : softRho (D.zeta μ (F.bandHi μ - X)) (uc μ)
                (muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N)) (F.step N)
                (weberNR (uc μ - η) (F.step N)) k = 1 := ite_eq_left hk.2
            rw [hrho, mul_one]
            exact (hw k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hk ⊢
            have hrho_nn := (softRho_pos (ζf := D.zeta μ (F.bandHi μ - X)) (uc := uc μ)
              (μtilde := muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N))
              (FormalResearch.JB.stepSize_pos F.L_pos N) (weberNR (uc μ - η) (F.step N)) k).le
            exact (hpc k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hrho_nn)
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hk ⊢
            have hrho_nn := (softRho_pos (ζf := D.zeta μ (F.bandHi μ - X)) (uc := uc μ)
              (μtilde := muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N))
              (FormalResearch.JB.stepSize_pos F.L_pos N) (weberNR (uc μ - η) (F.step N)) k).le
            exact (hpc k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hrho_nn)
        A_bd := fun μ hμ X hX N hN p hp k hk => by
          have hpI := Finset.mem_Icc.mp hp
          simp only [softChain] at hpI hk ⊢
          have hj1_le := hmono_j1 μ hμ N hN
          have hw := (hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).2.2
          have hpc := (hPC_def μ hμ X (hX.trans hδ_le2) N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))).2.2
          have ⟨hj12, hj2nr⟩ := hJ2 μ hμ X hX N hN
          obtain ⟨hp1, hp3⟩ := hpI; interval_cases p
          · simp only [↓reduceIte, Finset.mem_Icc] at hk ⊢
            exact (hw k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1.trans (le_max_left _ _)
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hk ⊢
            exact (hpc k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans (le_max_right _ _)
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hk ⊢
            exact (hpc k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans (le_max_right _ _)
        B_bd := fun _ _ _ _ _ _ _ _ _ _ => by simp [softChain, KB, hKBW] }
  obtain ⟨C, _, hCη, hCuc, _, hCzeta, hCmuS, _, hCchain⟩ := exists_softEdgeCore hcoord hlead huc_lb huc_ub
    ⟨cm, KD, KA, KB, N1, lt_min hcmW (by norm_num), le_trans hKDW (le_max_left _ _),
      le_trans hKAW (le_max_left _ _), hKBW, hdef⟩
  exact ⟨C, hCη, hCuc, hCzeta, hCmuS, hCchain⟩

/-! ### Section 3: `SoftMirrorCorr` and the mirror-equivariant pair constructor -/

/-- Any mirror pair `(CL, CR)` whose chains are the explicit `softChain`s built from `D` and
`D.mirror hη` satisfies `SoftMirrorCorr` on `pairChartL` / `pairChartR`. -/
theorem softMirrorCorr_of_explicit_chain {Par : Type*} [TopologicalSpace Par]
    {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {η : ℝ} (hη : 0 < η) {uc : (Par × ℝ) → ℝ}
    (D : SoftPCCoordC6Data Fz P η uc) (muS : ℕ → (Par × ℝ) → ℝ → ℝ)
    (CL : SoftEdgeCore Fz P 1 2 pcU pcV (fun _ => 1))
    (CR : SoftEdgeCore (mirrorFamily Fz) P 1 2 pcU pcV (fun _ => 1))
    (hM : CL.Mirror CR) (hL : CL.FamilyInputs)
    (hCL_chain : ∀ p X N, CL.chain p X N =
      softChain Fz (uc p) η (softWeberYExt Fz uc η 1 p X) (softG0W Fz uc η 1 p X)
        (D.zeta p (Fz.bandHi p - X)) (fun r => muS r p (Fz.bandHi p - X))
        (pcG0 (pcP0 Fz uc p) (D.zeta p (Fz.bandHi p - X)) (D.mu0 p (Fz.bandHi p - X))) p X N)
    (hCR_chain : ∀ p X N, CR.chain p X N =
      softChain (mirrorFamily Fz) (Fz.L - uc p) η
        (softWeberYExt (mirrorFamily Fz) (fun q => Fz.L - uc q) η 1 p X)
        (softG0W (mirrorFamily Fz) (fun q => Fz.L - uc q) η 1 p X)
        ((D.mirror hη).zeta p ((mirrorFamily Fz).bandHi p - X))
        (fun r => muS r p ((mirrorFamily Fz).bandHi p - X))
        (pcG0 (pcP0 (mirrorFamily Fz) (fun q => Fz.L - uc q) p)
          ((D.mirror hη).zeta p ((mirrorFamily Fz).bandHi p - X))
          ((D.mirror hη).mu0 p ((mirrorFamily Fz).bandHi p - X))) p X N) :
    SoftMirrorCorr (CL.pairChartL CR hM hL) (CL.pairChartR CR hM hL) := by
  intro p hp X hX N hN n hn
  have heL : (CL.pairChartL CR hM hL).chain = CL.chain := by
    simpa only [SoftEdgeCore.pairChartL, SoftEdgeCore.raiseN0] using
      congrArg SoftEdgeCore.chain (SoftEdgeChart.ofCore_core CL hL _ (le_max_left _ _))
  have heR : (CL.pairChartR CR hM hL).chain = CR.chain := by
    simpa only [SoftEdgeCore.pairChartR, SoftEdgeCore.raiseN0] using
      congrArg SoftEdgeCore.chain (SoftEdgeChart.ofCore_core CR (SoftEdgeCore.familyInputs_of_mirror hM hL) _ (le_max_right _ _))
  rw [heL, heR, hCL_chain, hCR_chain]
  simp only [softChain, OfNat.ofNat_ne_one, ↓reduceIte, neg_zero, and_true]
  rw [bandHi_mirror]
  have hu : uNode (Fz.step N) ((N : ℤ) - n) = Fz.L - uNode (Fz.step N) n := by
    unfold uNode SymbolFamily.step FormalResearch.JB.stepSize
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hN1]; ring
  rw [hu]
  have e : Fz.L - uNode (Fz.step N) n - (Fz.L - uc p) = -(uNode (Fz.step N) n - uc p) := by ring
  rw [e]
  dsimp only [SoftPCCoordC6Data.mirror]
  simpa only [neg_neg] using
    pcG0_mirror Fz uc p (D.zeta p (Fz.bandHi p - X)) (D.mu0 p (Fz.bandHi p - X)) (-(uNode (Fz.step N) n - uc p))

/-- Mirror pair of soft-edge cores built from a supplied `SoftPCCoordC6Data`, additionally
exporting `CL.muS 0 = D.mu0`. -/
theorem exists_softEdgeCore_mirror_pair_of_coordC6 {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} {r : ℕ} (hK : IsCompact K) (hH : HypOn F K) (hEK : EK F K 1 r)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (D : SoftPCCoordC6Data F K η uc) :
    ∃ (mu2 : Par → ℝ → ℝ) (δ2 Cmu2 : ℝ)
      (CL : SoftEdgeCore F K 1 2 pcU pcV (fun _ => 1))
      (CR : SoftEdgeCore (mirrorFamily F) K 1 2 pcU pcV (fun _ => 1)),
      0 < δ2 ∧ δ2 ≤ D.δ0 ∧ δ2 ≤ 1 / (4 * D.Cmu0 * D.dp ^ 2) ∧
      (∀ μ ∈ K, ∀ α, |α| ≤ δ2 → |mu2 μ α| ≤ Cmu2) ∧
      CL.δ0 ≤ δ2 ∧ CR.δ0 ≤ δ2 ∧
      CL.Mirror CR ∧ CL.FamilyInputs ∧ CL.η = η ∧ CL.uc = uc ∧ CL.zeta = D.zeta ∧ CL.muS 0 = D.mu0 ∧
      CR.η = η ∧ CR.uc = (fun μ => F.L - uc μ) ∧ CR.zeta = (D.mirror hη).zeta ∧
      (∀ μ X N, CL.chain μ X N =
        softChain F (uc μ) η (softWeberYExt F uc η 1 μ X) (softG0W F uc η 1 μ X)
          (D.zeta μ (F.bandHi μ - X))
          (fun j => if j = 0 then D.mu0 μ (F.bandHi μ - X) else if j = 1 then mu2 μ (F.bandHi μ - X) else 0)
          (pcG0 (pcP0 F uc μ) (D.zeta μ (F.bandHi μ - X)) (D.mu0 μ (F.bandHi μ - X))) μ X N) ∧
      (∀ μ X N, CR.chain μ X N =
        softChain (mirrorFamily F) (F.L - uc μ) η
          (softWeberYExt (mirrorFamily F) (fun q => F.L - uc q) η 1 μ X)
          (softG0W (mirrorFamily F) (fun q => F.L - uc q) η 1 μ X)
          ((D.mirror hη).zeta μ ((mirrorFamily F).bandHi μ - X))
          (fun j => if j = 0 then (D.mirror hη).mu0 μ ((mirrorFamily F).bandHi μ - X)
            else if j = 1 then mu2 μ ((mirrorFamily F).bandHi μ - X) else 0)
          (pcG0 (pcP0 (mirrorFamily F) (fun q => F.L - uc q) μ)
            ((D.mirror hη).zeta μ ((mirrorFamily F).bandHi μ - X))
            ((D.mirror hη).mu0 μ ((mirrorFamily F).bandHi μ - X))) μ X N) := by
  have hr : 18 ≤ r := by have := hEK.budget; unfold regBudget at this; omega
  have hR11 : PrincipalReg F K 11 := principalReg_mono (hEK.reg 0 (by omega)) (by omega)
  have hR2 : PrincipalReg F K 2 := principalReg_mono hR11 (by norm_num)
  obtain ⟨δ2, εc, Cmu2, Bg0, gm, Lg, Bp, δp, Ccas_m, δcas, Cdef1_m, δdef1, Cdef0_rem, δdef0, C_A2_rho, mu2,
      hδ2, hδ2_le0, hδ2_μ, hεc, hεc_le, hCmu2, hBg0_nn, hgm_pos, hLg_nn, hδp, hδcas, hδdef1, hδdef0, hC_A2_nn,
      hmu2_bd, hmu2_cont, hg0_bd, hg0_lip, hg0_contA, hPi_bd, hcas_m_bd, hdef1_m_bd, hdef0_m_bd⟩ :=
    pc_model_uniform F hK hH hEK hη uc huc_spec D
  let ML : PCModelUniformData F K η uc D mu2 :=
    { δ2, εc, Cmu2, Bg0, gm, Lg, Bp, δp, Ccas_m, δcas, Cdef1_m, δdef1, Cdef0_rem, δdef0, C_A2_rho,
      hδ2, hδ2_le0, hεc, hεc_le, hCmu2, hBg0_nn, hgm_pos, hLg_nn, hδp, hδcas, hδdef1, hδdef0, hC_A2_nn,
      hmu2_bd, hmu2_cont, hg0_bd, hg0_lip, hg0_contA, hPi_bd, hcas_m_bd, hdef1_m_bd, hdef0_m_bd }
  let MR := ML.mirror hη
  obtain ⟨CL0, hCL0_η, hCL0_uc, hCL0_ζ, hCL0_muS, hCL0_chain⟩ :=
    exists_softEdgeCore_of_model F hK hH hEK hη uc huc_spec D mu2 ML
  have hucR_spec : ∀ μ ∈ K, 0 < F.L - uc μ ∧ F.L - uc μ < (mirrorFamily F).L ∧
      fPlus (mirrorFamily F).L ((mirrorFamily F).G 0 μ) ((mirrorFamily F).B 0 μ) (F.L - uc μ) =
        (mirrorFamily F).bandHi μ := fun μ hμ => by
    refine ⟨by linarith [(huc_spec μ hμ).2.1], by change F.L - uc μ < F.L; linarith [(huc_spec μ hμ).1], ?_⟩
    rw [bandHi_mirror]
    change fPlus F.L (fun s => F.G 0 μ (F.L - s)) (fun s => F.B 0 μ (F.L - s)) (F.L - uc μ) = F.bandHi μ
    rw [fPlus_mirror_eq, sub_sub_cancel]
    exact (huc_spec μ hμ).2.2
  obtain ⟨CR0, hCR0_η, hCR0_uc, hCR0_ζ, hCR0_muS, hCR0_chain⟩ :=
    exists_softEdgeCore_of_model (mirrorFamily F) hK (hypOn_mirror hH) (ek_mirror hEK) hη
      (fun μ => F.L - uc μ) hucR_spec (D.mirror hη) mu2 MR
  obtain ⟨δs, hδs, hgeom_far⟩ := exists_soft_geom_far F hK hH hR2 hη uc huc_spec
  set δ := min CL0.δ0 (min CR0.δ0 (min (δs / 2) δ2))
  have hδ_pos : 0 < δ := lt_min CL0.consts_pos.1 (lt_min CR0.consts_pos.1 (lt_min (half_pos hδs) hδ2))
  have hδ_le_δs2 : δ ≤ δs / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_δ2 : δ ≤ δ2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set N0 := max CL0.N0 CR0.N0
  let CL := (CL0.shrinkδ0 hδ_pos (min_le_left _ _)).raiseN0 N0
  let CR := (CR0.shrinkδ0 hδ_pos ((min_le_right _ _).trans (min_le_left _ _))).raiseN0 N0
  have hM : CL.Mirror CR := by
    refine ⟨fun μ _ => by change CR0.uc μ = F.L - CL0.uc μ; rw [hCR0_uc, hCL0_uc],
      fun μ _ α x => by
        change CR0.zeta μ α (-x) = -CL0.zeta μ α x
        rw [hCR0_ζ, hCL0_ζ]; simp [SoftPCCoordC6Data.mirror],
      fun r μ _ α => by change CR0.muS r μ α = CL0.muS r μ α; rw [hCR0_muS, hCL0_muS]; simp [SoftPCCoordC6Data.mirror],
      by change CR0.η = CL0.η; rw [hCR0_η, hCL0_η], rfl,
      by change max CR0.N0 (max CL0.N0 CR0.N0) = max CL0.N0 (max CL0.N0 CR0.N0)
         rw [max_eq_right (le_max_right _ _), max_eq_right (le_max_left _ _)]⟩
  have hL : CL.FamilyInputs :=
    CL.familyInputs_of_hyp hK hH hEK hδs hδ_le_δs2
      (fun μ hμ δ0' h0 hle X hX u hu hfar => by
        have hfar' : η / 4 ≤ |u - uc μ| := by
          have : CL.η = η := hCL0_η
          have : CL.uc = uc := hCL0_uc
          rwa [← ‹CL.η = η›, ← ‹CL.uc = uc›]
        exact hgeom_far μ hμ δ0' h0 hle X hX u hu hfar')
  have hCL_muS0 : CL.muS 0 = D.mu0 := by
    funext μ α; change CL0.muS 0 μ α = D.mu0 μ α; rw [hCL0_muS]; rfl
  exact ⟨mu2, δ2, Cmu2, CL, CR, hδ2, hδ2_le0, hδ2_μ, hmu2_bd, hδ_le_δ2, hδ_le_δ2,
    hM, hL, hCL0_η, hCL0_uc, hCL0_ζ, hCL_muS0, hCR0_η, hCR0_uc, hCR0_ζ, hCL0_chain, hCR0_chain⟩

theorem exists_softEdgeCore_mirror_pair {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} {r : ℕ} (hK : IsCompact K) (hH : HypOn F K) (hEK : EK F K 1 r)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (hucη : ∀ μ ∈ K, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < F.L) :
    ∃ (D : SoftPCCoordC6Data F K η uc) (mu2 : Par → ℝ → ℝ) (δ2 Cmu2 : ℝ)
      (CL : SoftEdgeCore F K 1 2 pcU pcV (fun _ => 1))
      (CR : SoftEdgeCore (mirrorFamily F) K 1 2 pcU pcV (fun _ => 1)),
      0 < δ2 ∧ δ2 ≤ D.δ0 ∧ δ2 ≤ 1 / (4 * D.Cmu0 * D.dp ^ 2) ∧
      (∀ μ ∈ K, ∀ α, |α| ≤ δ2 → |mu2 μ α| ≤ Cmu2) ∧
      CL.δ0 ≤ δ2 ∧ CR.δ0 ≤ δ2 ∧
      CL.Mirror CR ∧ CL.FamilyInputs ∧ CL.η = η ∧ CL.uc = uc ∧ CL.zeta = D.zeta ∧
      CR.η = η ∧ CR.uc = (fun μ => F.L - uc μ) ∧ CR.zeta = (D.mirror hη).zeta ∧
      (∀ μ X N, CL.chain μ X N =
        softChain F (uc μ) η (softWeberYExt F uc η 1 μ X) (softG0W F uc η 1 μ X)
          (D.zeta μ (F.bandHi μ - X))
          (fun j => if j = 0 then D.mu0 μ (F.bandHi μ - X) else if j = 1 then mu2 μ (F.bandHi μ - X) else 0)
          (pcG0 (pcP0 F uc μ) (D.zeta μ (F.bandHi μ - X)) (D.mu0 μ (F.bandHi μ - X))) μ X N) ∧
      (∀ μ X N, CR.chain μ X N =
        softChain (mirrorFamily F) (F.L - uc μ) η
          (softWeberYExt (mirrorFamily F) (fun q => F.L - uc q) η 1 μ X)
          (softG0W (mirrorFamily F) (fun q => F.L - uc q) η 1 μ X)
          ((D.mirror hη).zeta μ ((mirrorFamily F).bandHi μ - X))
          (fun j => if j = 0 then (D.mirror hη).mu0 μ ((mirrorFamily F).bandHi μ - X)
            else if j = 1 then mu2 μ ((mirrorFamily F).bandHi μ - X) else 0)
          (pcG0 (pcP0 (mirrorFamily F) (fun q => F.L - uc q) μ)
            ((D.mirror hη).zeta μ ((mirrorFamily F).bandHi μ - X))
            ((D.mirror hη).mu0 μ ((mirrorFamily F).bandHi μ - X))) μ X N) := by
  have hr : 18 ≤ r := by have := hEK.budget; unfold regBudget at this; omega
  have hR11 : PrincipalReg F K 11 := principalReg_mono (hEK.reg 0 (by omega)) (by omega)
  obtain ⟨D⟩ := softPCCoordC6_of_reg F hK hH hR11 hη uc huc_spec hucη
  obtain ⟨mu2, δ2, Cmu2, CL, CR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, h12, h13, h14, h15, h16⟩ :=
    exists_softEdgeCore_mirror_pair_of_coordC6 F hK hH hEK hη uc huc_spec D
  exact ⟨D, mu2, δ2, Cmu2, CL, CR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.softMirrorCorr_of_explicit_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms softMirrorCorr_of_explicit_chain

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_softEdgeCore_mirror_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_softEdgeCore_mirror_pair

end FormalResearch.JacobiEigenvectors.Charts
