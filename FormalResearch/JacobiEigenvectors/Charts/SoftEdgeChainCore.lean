module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeChain
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeChainEnv
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeTheta
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeCore
public import FormalResearch.JacobiEigenvectors.Charts.SoftLamCont
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberChainCore

/-!
# Paper J, charts: `SoftEdgeCore` constructor (`lamL_cont`, `exists_softEdgeCore`)

Source: Paper J `charts.tex` `thm:cha-PC`, `lem:cha-PCcoord`, `eq:cha-weberOlver`; `thmA.tex` `prop:tha-W2`;
`app_thmA.tex` Steps 1–3, Step 6 (`lamL_cont`).

* `softChain_lamL_cont`: continuity of `λ_L(X)` across `a = 0` on `|X - X_s^+| ≤ δ_0` via
  `lamL_continuousOn_of_coeff` (`SoftLamCont.lean`) and `ladder_S1` (`cas_lb`);
* `exists_softEdgeCore`: builds `SoftEdgeCore F P 1 2 pcU pcV (fun _ => 1)` from `SoftCoordInputs`,
  `SoftLeadCorrInputs`, and `SoftDefectInputs`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Engine

/-! ## Section 2: Continuity of `λ_L` (`lamL_cont`) -/

private lemma softChain_jj_1 {Par : Type*} (F : SymbolFamily Par) (uc η : ℝ)
    (Yf g0W ζf : ℝ → ℝ) (muS : ℕ → ℝ) (g0PC : ℝ → ℝ) (μ : Par) (X : ℝ) (N : ℕ) :
    (softChain F uc η Yf g0W ζf muS g0PC μ X N).jj 1 = weberNR (uc - η) (F.step N) := rfl

private lemma softChain_A {Par : Type*} (F : SymbolFamily Par) (uc η : ℝ)
    (Yf g0W ζf : ℝ → ℝ) (muS : ℕ → ℝ) (g0PC : ℝ → ℝ) (μ : Par) (X : ℝ) (N : ℕ) :
    (softChain F uc η Yf g0W ζf muS g0PC μ X N).A = F.bondA μ N := rfl

private lemma softChain_phi_1 {Par : Type*} (F : SymbolFamily Par) (uc η : ℝ)
    (Yf g0W ζf : ℝ → ℝ) (muS : ℕ → ℝ) (g0PC : ℝ → ℝ) (μ : Par) (X : ℝ) (N : ℕ) (n : ℤ) :
    (softChain F uc η Yf g0W ζf muS g0PC μ X N).phi (F.step N) 0 1 n =
      g0W (uNode (F.step N) n) * ut pcU (-((n : ℝ) + 1 / 2)) (Yf (uNode (F.step N) n) / Real.sqrt (F.step N)) := by
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  unfold LadderData.phi ladderSeq
  change dot (vrow (fun u _ => g0W u) (fun _ _ => 0) (uNode (F.step N) n) (F.step N))
      (wWeb Yf 0 (((n : ℝ) + 1 / 2) * F.step N) (F.step N)) = _
  rw [wWeb_zero_apply Yf hh ((n : ℝ) + 1 / 2)]
  simp [dot, vrow, uNode]

private lemma softChain_phi_2 {Par : Type*} (F : SymbolFamily Par) (uc η : ℝ)
    (Yf g0W ζf : ℝ → ℝ) (muS : ℕ → ℝ) (g0PC : ℝ → ℝ) (μ : Par) (X : ℝ) (N : ℕ) (α : Fin 2) (n : ℤ) :
    (softChain F uc η Yf g0W ζf muS g0PC μ X N).phi (F.step N) α 2 n =
      ladderSeq (fun u _ => g0PC (u - uc)) (fun _ _ => 0)
        (wPC (fun α' a' => pcMinus pcU pcV a' α') (fun u => ζf (u - uc)) (muEvenPoly muS 2))
        (1 / 2) (F.step N) α n := rfl

private lemma softChain_phi_2_val {Par : Type*} (F : SymbolFamily Par) (uc η : ℝ)
    (Yf g0W ζf : ℝ → ℝ) (muS : ℕ → ℝ) (g0PC : ℝ → ℝ) (μ : Par) (X : ℝ) (N : ℕ) (α : Fin 2) (n : ℤ) :
    (softChain F uc η Yf g0W ζf muS g0PC μ X N).phi (F.step N) α 2 n =
      g0PC (uNode (F.step N) n - uc) *
        pcMinus pcU pcV (-(muEvenPoly muS 2 (F.step N) / F.step N)) α
          (ζf (uNode (F.step N) n - uc) / Real.sqrt (F.step N)) := by
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  rw [softChain_phi_2]
  unfold ladderSeq
  simp [dot, vrow, wPC, not_le.mpr hh, uNode]

/-- **Continuity of `λ_L` across `a = 0`** (`SoftEdgeCore.lamL_cont`) for `softChain`:
follows from `lamL_continuousOn_of_coeff` (`SoftLamCont.lean`) and `ladder_S1` (`cas_lb`). -/
theorem softChain_lamL_cont {Par : Type*} (F : SymbolFamily Par) {uc η δ0 cm : ℝ}
    (Yf ζf : ℝ → ℝ → ℝ) (muS : ℕ → ℝ → ℝ) (g0W g0PC : ℝ → ℝ → ℝ) (μ : Par) (N : ℕ)
    (hcm : 0 < cm)
    (hj1_ge : 0 ≤ weberNR (uc - η) (F.step N))
    (hj1_lt : weberNR (uc - η) (F.step N) < (N : ℤ))
    (hYc : ∀ n ∈ ({weberNR (uc - η) (F.step N), weberNR (uc - η) (F.step N) + 1} : Finset ℤ),
      ContinuousOn (fun X => Yf X (uNode (F.step N) n)) {X | |X - F.bandHi μ| ≤ δ0})
    (hgWc : ∀ n ∈ ({weberNR (uc - η) (F.step N), weberNR (uc - η) (F.step N) + 1} : Finset ℤ),
      ContinuousOn (fun X => g0W X (uNode (F.step N) n)) {X | |X - F.bandHi μ| ≤ δ0})
    (hζc : ∀ n ∈ ({weberNR (uc - η) (F.step N), weberNR (uc - η) (F.step N) + 1} : Finset ℤ),
      ContinuousOn (fun X => ζf (F.bandHi μ - X) (uNode (F.step N) n - uc)) {X | |X - F.bandHi μ| ≤ δ0})
    (hgPCc : ∀ n ∈ ({weberNR (uc - η) (F.step N), weberNR (uc - η) (F.step N) + 1} : Finset ℤ),
      ContinuousOn (fun X => g0PC (F.bandHi μ - X) (uNode (F.step N) n - uc)) {X | |X - F.bandHi μ| ≤ δ0})
    (hmu0c : ContinuousOn (fun X => muS 0 (F.bandHi μ - X)) {X | |X - F.bandHi μ| ≤ δ0})
    (hmu1c : ContinuousOn (fun X => muS 1 (F.bandHi μ - X)) {X | |X - F.bandHi μ| ≤ δ0})
    (hcas : ∀ X, |X - F.bandHi μ| ≤ δ0 →
      cm ≤ |Fcas (pcPP F μ N) (fun u _ => g0PC (F.bandHi μ - X) (u - uc)) (fun _ _ => 0)
        (pcPiM (fun u => ζf (F.bandHi μ - X) (u - uc)) (muEvenPoly (fun r => muS r (F.bandHi μ - X)) 2))
        (((weberNR (uc - η) (F.step N) : ℝ) + 1 / 2) * F.step N + F.step N / 2) (F.step N)|) :
    ContinuousOn (fun X =>
      let D := softChain F uc η (Yf X) (g0W X) (ζf (F.bandHi μ - X)) (fun r => muS r (F.bandHi μ - X))
        (g0PC (F.bandHi μ - X)) μ X N
      cas D.A (D.phi (F.step N) 0 1) (D.phi (F.step N) 1 2) (D.jj 1) /
      cas D.A
        (fun n => D.phi (F.step N) 0 2 n / kappaBal (aPC muS 2 (F.step N) (F.bandHi μ - X)))
        (D.phi (F.step N) 1 2) (D.jj 1))
      {X | |X - F.bandHi μ| ≤ δ0} := by
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  set j1 := weberNR (uc - η) (F.step N)
  set I : Set ℝ := {X | |X - F.bandHi μ| ≤ δ0}
  have ha_eq : ∀ X, aPC muS 2 (F.step N) (F.bandHi μ - X) =
      -(1 / F.step N) * (muS 0 (F.bandHi μ - X) + F.step N ^ 2 * muS 1 (F.bandHi μ - X)) := fun X => by
    unfold aPC
    have e : Finset.Icc 1 (2 / 2) = {1} := by decide
    rw [e, Finset.sum_singleton, mul_one]
  have ha_cont : ContinuousOn (fun X => aPC muS 2 (F.step N) (F.bandHi μ - X)) I := by
    refine ContinuousOn.congr ?_ (fun X _ => ha_eq X)
    exact continuousOn_const.mul (hmu0c.add (continuousOn_const.mul hmu1c))
  have ha_mu : ∀ X, -(muEvenPoly (fun r => muS r (F.bandHi μ - X)) 2 (F.step N) / F.step N) =
      aPC muS 2 (F.step N) (F.bandHi μ - X) := fun X => by
    rw [ha_eq X]
    unfold muEvenPoly
    have e : Finset.Icc 1 (2 / 2) = {1} := by decide
    rw [e, Finset.sum_singleton, mul_one]
    ring
  let ψW : ℝ → ℤ → ℝ := fun X n =>
    g0W X (uNode (F.step N) n) * ut pcU (-((n : ℝ) + 1 / 2)) (Yf X (uNode (F.step N) n) / Real.sqrt (F.step N))
  let φ1 : ℝ → ℤ → ℝ := fun X n =>
    g0PC (F.bandHi μ - X) (uNode (F.step N) n - uc) *
      pcU (aPC muS 2 (F.step N) (F.bandHi μ - X)) (-(ζf (F.bandHi μ - X) (uNode (F.step N) n - uc) / Real.sqrt (F.step N)))
  let φA : ℝ → ℤ → ℝ := fun X n => g0PC (F.bandHi μ - X) (uNode (F.step N) n - uc)
  let φB : ℝ → ℤ → ℝ := fun _ _ => 0
  let ζs : ℝ → ℤ → ℝ := fun X n => ζf (F.bandHi μ - X) (uNode (F.step N) n - uc)
  let as_fn : ℝ → ℤ → ℝ := fun X _ => aPC muS 2 (F.step N) (F.bandHi μ - X)
  have hψW_eq : ∀ X n,
      (softChain F uc η (Yf X) (g0W X) (ζf (F.bandHi μ - X)) (fun r => muS r (F.bandHi μ - X))
        (g0PC (F.bandHi μ - X)) μ X N).phi (F.step N) 0 1 n = ψW X n := fun X n =>
    softChain_phi_1 F uc η (Yf X) (g0W X) (ζf (F.bandHi μ - X)) (fun r => muS r (F.bandHi μ - X))
      (g0PC (F.bandHi μ - X)) μ X N n
  have hφ1_eq : ∀ X n,
      (softChain F uc η (Yf X) (g0W X) (ζf (F.bandHi μ - X)) (fun r => muS r (F.bandHi μ - X))
        (g0PC (F.bandHi μ - X)) μ X N).phi (F.step N) 0 2 n /
        kappaBal (aPC muS 2 (F.step N) (F.bandHi μ - X)) = φ1 X n := fun X n => by
    rw [softChain_phi_2_val, ha_mu]
    dsimp only [φ1, pcMinus]
    split_ifs
    · unfold ut
      have hk := (kappaBal_pos (aPC muS 2 (F.step N) (F.bandHi μ - X))).ne'
      field_simp [hk]
    · have hk := (kappaBal_pos (aPC muS 2 (F.step N) (F.bandHi μ - X))).ne'
      field_simp [hk]
  have hφ2_eq : ∀ X n,
      (softChain F uc η (Yf X) (g0W X) (ζf (F.bandHi μ - X)) (fun r => muS r (F.bandHi μ - X))
        (g0PC (F.bandHi μ - X)) μ X N).phi (F.step N) 1 2 n
        = φA X n * pcMinus pcU pcV (as_fn X 0) 1 (ζs X n / Real.sqrt (F.step N)) +
          F.step N * φB X n * (Real.sqrt (F.step N) * deriv (pcMinus pcU pcV (as_fn X 0) 1) (ζs X n / Real.sqrt (F.step N))) := fun X n => by
    rw [softChain_phi_2_val, ha_mu]
    dsimp only [φA, φB, ζs, as_fn]
    change _ = _ * _ + F.step N * 0 * _
    ring
  have hcU : Continuous (fun p : ℝ × ℝ => pcU p.1 p.2) := pcSmoothFacts.cont_U
  have hcont_ψW : ∀ n ∈ ({j1, j1 + 1} : Finset ℤ), ContinuousOn (fun X => ψW X n) I := fun n hn => by
    dsimp only [ψW, ut]
    have hg : ContinuousOn (fun X => g0W X (uNode (F.step N) n)) I := hgWc n hn
    have hY : ContinuousOn (fun X => Yf X (uNode (F.step N) n)) I := hYc n hn
    have hU : ContinuousOn (fun X => pcU (-((n : ℝ) + 1 / 2)) (Yf X (uNode (F.step N) n) / Real.sqrt (F.step N))) I :=
      hcU.comp_continuousOn (f := fun X => (-((n : ℝ) + 1 / 2), Yf X (uNode (F.step N) n) / Real.sqrt (F.step N)))
        (continuousOn_const.prodMk (hY.div_const _))
    exact hg.mul (continuousOn_const.mul hU)
  have hcont_φ1 : ∀ n ∈ ({j1, j1 + 1} : Finset ℤ), ContinuousOn (fun X => φ1 X n) I := fun n hn => by
    dsimp only [φ1]
    have hg : ContinuousOn (fun X => g0PC (F.bandHi μ - X) (uNode (F.step N) n - uc)) I := hgPCc n hn
    have hζ : ContinuousOn (fun X => ζf (F.bandHi μ - X) (uNode (F.step N) n - uc)) I := hζc n hn
    have hU : ContinuousOn (fun X => pcU (aPC muS 2 (F.step N) (F.bandHi μ - X))
        (-(ζf (F.bandHi μ - X) (uNode (F.step N) n - uc) / Real.sqrt (F.step N)))) I :=
      hcU.comp_continuousOn (f := fun X => (aPC muS 2 (F.step N) (F.bandHi μ - X),
        -(ζf (F.bandHi μ - X) (uNode (F.step N) n - uc) / Real.sqrt (F.step N))))
        (ha_cont.prodMk (hζ.div_const _).neg)
    exact hg.mul hU
  have hden : ∀ X ∈ I,
      cas (F.bondA μ N) (φ1 X) (fun n => φA X n * pcMinus pcU pcV (as_fn X 0) 1 (ζs X n / Real.sqrt (F.step N)) +
        F.step N * φB X n * (Real.sqrt (F.step N) * deriv (pcMinus pcU pcV (as_fn X 0) 1) (ζs X n / Real.sqrt (F.step N)))) j1 ≠ 0 := by
    intro X hX
    set D := softChain F uc η (Yf X) (g0W X) (ζf (F.bandHi μ - X)) (fun r => muS r (F.bandHi μ - X))
      (g0PC (F.bandHi μ - X)) μ X N
    have hcas_scale : cas (F.bondA μ N) (φ1 X)
        (fun n => φA X n * pcMinus pcU pcV (as_fn X 0) 1 (ζs X n / Real.sqrt (F.step N)) +
          F.step N * φB X n * (Real.sqrt (F.step N) * deriv (pcMinus pcU pcV (as_fn X 0) 1) (ζs X n / Real.sqrt (F.step N)))) j1
        = (kappaBal (aPC muS 2 (F.step N) (F.bandHi μ - X)))⁻¹ * cas (F.bondA μ N) (D.phi (F.step N) 0 2) (D.phi (F.step N) 1 2) j1 := by
      simp only [cas, ← hφ1_eq, ← hφ2_eq]
      ring
    rw [hcas_scale]
    refine mul_ne_zero (inv_ne_zero (kappaBal_pos _).ne') ?_
    have hL2 := pcMinus_symplecticLadder (γ := 1 / 2) (fun u => ζf (F.bandHi μ - X) (u - uc))
      (muEvenPoly (fun r => muS r (F.bandHi μ - X)) 2) (muEvenPoly_neg _ 2)
      (pp := pcPP F μ N) (qq := weberQQ F μ N X)
    have hS1 := ladder_S1 hL2 (AA := fun u _ => g0PC (F.bandHi μ - X) (u - uc)) (BB := fun _ _ => 0)
      (c := cm) (h := F.step N) hh (k := j1) hj1_ge (hcas X hX)
    have hA_eq : ladderA ddPC (pcPP F μ N) (1 / 2) (F.step N) j1 = F.bondA μ N j1 := by
      simp only [ladderA, bondUp, Dp, ddPC, mul_one]
      have e : ((j1 : ℝ) + 1 / 2) * F.step N + F.step N / 2 = ((j1 : ℝ) + 1) * F.step N := by ring
      rw [e]
      exact pcPP_lattice F μ N (by omega) hj1_lt
    have hcas_eq : cas (F.bondA μ N) (D.phi (F.step N) 0 2) (D.phi (F.step N) 1 2) j1
        = cas (ladderA ddPC (pcPP F μ N) (1 / 2) (F.step N))
            (ladderSeq (fun u _ => g0PC (F.bandHi μ - X) (u - uc)) (fun _ _ => 0)
              (wPC (fun α a' => pcMinus pcU pcV a' α) (fun u => ζf (F.bandHi μ - X) (u - uc))
                (muEvenPoly (fun r => muS r (F.bandHi μ - X)) 2)) (1 / 2) (F.step N) 0)
            (ladderSeq (fun u _ => g0PC (F.bandHi μ - X) (u - uc)) (fun _ _ => 0)
              (wPC (fun α a' => pcMinus pcU pcV a' α) (fun u => ζf (F.bandHi μ - X) (u - uc))
                (muEvenPoly (fun r => muS r (F.bandHi μ - X)) 2)) (1 / 2) (F.step N) 1) j1 := by
      have h0a := softChain_phi_2 F uc η (Yf X) (g0W X) (ζf (F.bandHi μ - X)) (fun r => muS r (F.bandHi μ - X))
        (g0PC (F.bandHi μ - X)) μ X N 0 j1
      have h0b := softChain_phi_2 F uc η (Yf X) (g0W X) (ζf (F.bandHi μ - X)) (fun r => muS r (F.bandHi μ - X))
        (g0PC (F.bandHi μ - X)) μ X N 0 (j1 + 1)
      have h1a := softChain_phi_2 F uc η (Yf X) (g0W X) (ζf (F.bandHi μ - X)) (fun r => muS r (F.bandHi μ - X))
        (g0PC (F.bandHi μ - X)) μ X N 1 j1
      have h1b := softChain_phi_2 F uc η (Yf X) (g0W X) (ζf (F.bandHi μ - X)) (fun r => muS r (F.bandHi μ - X))
        (g0PC (F.bandHi μ - X)) μ X N 1 (j1 + 1)
      unfold cas
      rw [hA_eq]
      dsimp only [D]
      rw [h0a, h0b, h1a, h1b]
    rw [hcas_eq]
    have hpos : 0 < |Real.sqrt (F.step N)| * cm := mul_pos (abs_pos.mpr (Real.sqrt_pos.mpr hh).ne') hcm
    exact abs_pos.mp (lt_of_lt_of_le hpos hS1)
  have hmain := lamL_continuousOn_of_coeff (I := I) (A := fun _ => F.bondA μ N)
    (ψW := ψW) (φ1 := φ1) (φA := φA) (φB := φB) (ζ := ζs) (a := as_fn)
    hh j1 continuousOn_const
    (hcont_ψW j1 (by simp)) (hcont_ψW (j1 + 1) (by simp))
    (hcont_φ1 j1 (by simp)) (hcont_φ1 (j1 + 1) (by simp))
    (hgPCc j1 (by simp)) (hgPCc (j1 + 1) (by simp))
    continuousOn_const continuousOn_const
    (hζc j1 (by simp)) (hζc (j1 + 1) (by simp))
    ha_cont hden
  refine hmain.congr fun X _ => ?_
  dsimp only
  rw [softChain_jj_1, softChain_A]
  unfold cas
  dsimp only
  have e1 := hψW_eq X j1
  have e2 := hψW_eq X (j1 + 1)
  have e3 := hφ1_eq X j1
  have e4 := hφ1_eq X (j1 + 1)
  have e5 := hφ2_eq X j1
  have e6 := hφ2_eq X (j1 + 1)
  change _ * (_ * _ - _ * _) / (_ * (_ * _ - _ * _)) = _
  rw [e1, e2, e3, e4, e5, e6]

/-! ## Section 3: `SoftCoordInputs`, `SoftLeadCorrInputs`, and `exists_softEdgeCore` -/

/-- **Coordinate inputs for the soft-edge core at `m = 1, q = 2`**:
packages the WP3a Weber coordinate `Y`, the WP4 PC coordinate `ζ` and shifts `mu_0, mu_2`,
their continuity in `X`/`α` (for `lamL_cont`), and the forbidden-action integrability/bounds
(for `W_mono` and `exists_softChain_envRows`). -/
structure SoftCoordInputs {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par) (P : Set Par)
    (δ0 η dm dp Fstar cF cZ Cmu cz1 cmu0 Cmu0 cT : ℝ)
    (uc : Par → ℝ) (Y ζ : Par → ℝ → ℝ → ℝ) (muS : ℕ → Par → ℝ → ℝ) : Prop where
  consts_pos : 0 < δ0 ∧ 0 < η ∧ 0 < dm ∧ dm ≤ dp ∧ 0 < Fstar ∧ 0 < cF ∧ 0 < cZ
  consts_pos2 : 0 ≤ Cmu ∧ 0 < cz1
  consts_pos5 : 0 < cmu0 ∧ cmu0 ≤ Cmu0
  cT_pos : 0 < cT
  delta0_small : 2 * cZ ^ 2 * Cmu0 * δ0 ≤ cmu0 ^ 2
  uc_spec : ∀ μ ∈ P, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ
  ucη_in : ∀ μ ∈ P, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < F.L
  zeta_deriv : ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → dm ≤ deriv (ζ μ α) x ∧ deriv (ζ μ α) x ≤ dp
  zeta_diff : ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → DifferentiableAt ℝ (ζ μ α) x
  zeta_alpha : ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → |ζ μ α 0| ≤ cZ * |α|
  muS_bd : ∀ r ∈ Finset.Icc 0 1, ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → |muS r μ α| ≤ Cmu
  zeta_far : ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → η / 4 ≤ |x| →
    4 * max (muS 0 μ α) 0 + cz1 ≤ ζ μ α x ^ 2
  zeta_far_out : ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → ∀ x, 2 * η ≤ |x| → 0 ≤ uc μ + x → uc μ + x ≤ F.L →
    4 * max (muS 0 μ α) 0 + cz1 ≤ ζ μ α x ^ 2
  zeta_sign_out : ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → ∀ x, η / 4 ≤ |x| → 0 ≤ uc μ + x → uc μ + x ≤ F.L →
    (x < 0 → ζ μ α x ≤ 0) ∧ (0 < x → 0 ≤ ζ μ α x)
  mu0_zero : ∀ μ ∈ P, muS 0 μ 0 = 0
  mu0_deriv : ∀ μ ∈ P, ContDiff ℝ 1 (muS 0 μ) ∧ 0 < deriv (muS 0 μ) 0
  mu0_S0 : ∀ μ ∈ P, ∀ X, X ≤ F.bandHi μ → F.bandHi μ - X ≤ δ0 →
    Real.pi * muS 0 μ (F.bandHi μ - X) =
      ∫ u in (0 : ℝ)..F.L, Real.arccos ((X - F.B 0 μ u) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)))
  mu0_slope : ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → cmu0 ≤ deriv (muS 0 μ) α ∧ deriv (muS 0 μ) α ≤ Cmu0
  zeta_T : ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → 0 ≤ uc μ + x → uc μ + x ≤ F.L →
    Tfun F.L (F.G 0 μ) (F.B 0 μ) (F.bandHi μ - α) (uc μ + x) ≤ 0 →
    cT * (-Tfun F.L (F.G 0 μ) (F.B 0 μ) (F.bandHi μ - α) (uc μ + x)) ≤ ζ μ α x ^ 2 / 4 - muS 0 μ α
  Y_forb : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Set.Icc 0 (uc μ - η / 2), 4 * u + cF ≤ Y μ X u ^ 2 ∧ 0 < Y μ X u
  Y_le : ∃ CY : ℝ, ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Set.Icc 0 (uc μ - η / 2), Y μ X u ≤ CY
  matchF_soft : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Set.Icc 0 (uc μ - η / 2),
    (∫ v in u..(Y μ X u ^ 2 / 4), arccoshR (Y μ X u / (2 * Real.sqrt v)))
      = Fstar + ∫ v in u..(uc μ - η / 2), arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))
  forb_int : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Set.Ioc (0 : ℝ) (uc μ - η / 2),
    IntervalIntegrable (fun v => arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))))
      MeasureTheory.volume u (uc μ - η / 2)
  forb_nn : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ v ∈ Set.Ioc (0 : ℝ) (uc μ - η / 2),
    0 ≤ arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))
  forb_bd : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 →
    ∀ v ∈ Set.Icc (uc μ - 3 * η / 2) (uc μ - η / 2),
      arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) ≤ Mf
  Y_contX : ∀ μ ∈ P, ∀ u ∈ Set.Icc 0 (uc μ - η / 2), ContinuousOn (fun X => Y μ X u) {X | |X - F.bandHi μ| ≤ δ0}
  zeta_contA : ∀ μ ∈ P, ∀ x, |x| ≤ 2 * η → ContinuousOn (fun α => ζ μ α x) {α | |α| ≤ δ0}
  mu1_contA : ∀ μ ∈ P, ContinuousOn (fun α => muS 1 μ α) {α | |α| ≤ δ0}

/-- **Leading-corrector inputs** (`g0W`, `g0PC`) for `exists_softEdgeCore` at `m = 1`:
positivity, Lipschitz bound for `g0PC` (gives `AA2_ratio`), and continuity in `X`/`α` (for `lamL_cont`). -/
structure SoftLeadCorrInputs {Par : Type*} (F : SymbolFamily Par) (P : Set Par) (δ0 η : ℝ)
    (uc : Par → ℝ) (g0W g0PC : Par → ℝ → ℝ → ℝ) (cgW gm Lg : ℝ) : Prop where
  consts_pos : 0 < cgW ∧ 0 < gm ∧ 0 ≤ Lg
  g0W_lb : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Set.Icc 0 (uc μ - η / 2), cgW ≤ g0W μ X u
  g0PC_lb : ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → gm ≤ g0PC μ α x
  g0PC_lip : ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → ∀ x y, |x| ≤ 2 * η → |y| ≤ 2 * η →
    |g0PC μ α x - g0PC μ α y| ≤ Lg * |x - y|
  g0W_contX : ∀ μ ∈ P, ∀ u ∈ Set.Icc 0 (uc μ - η / 2), ContinuousOn (fun X => g0W μ X u) {X | |X - F.bandHi μ| ≤ δ0}
  g0PC_contA : ∀ μ ∈ P, ∀ x, |x| ≤ 2 * η → ContinuousOn (fun α => g0PC μ α x) {α | |α| ≤ δ0}

/-- Mean-value theorem for `ζ` on `[-2η, 2η]` from `SoftCoordInputs`. -/
private lemma softCoord_zeta_mvt {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {P : Set Par}
    {δ0 η dm dp Fstar cF cZ Cmu cz1 cmu0 Cmu0 cT : ℝ} {uc : Par → ℝ} {Y ζ : Par → ℝ → ℝ → ℝ} {muS : ℕ → Par → ℝ → ℝ}
    (hcoord : SoftCoordInputs F P δ0 η dm dp Fstar cF cZ Cmu cz1 cmu0 Cmu0 cT uc Y ζ muS)
    {μ : Par} (hμ : μ ∈ P) {α : ℝ} (hα : |α| ≤ δ0) {x1 x2 : ℝ}
    (h1 : -(2 * η) ≤ x1) (h12 : x1 ≤ x2) (h2 : x2 ≤ 2 * η) :
    dm * (x2 - x1) ≤ ζ μ α x2 - ζ μ α x1 ∧ ζ μ α x2 - ζ μ α x1 ≤ dp * (x2 - x1) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp
  have hcont : ContinuousOn (ζ μ α) (Set.Icc x1 x2) := fun x hx =>
    (hcoord.zeta_diff μ hμ α hα x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (ζ μ α) (Set.Ioo x1 x2) := fun x hx =>
    (hcoord.zeta_diff μ hμ α hα x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)).differentiableWithinAt
  obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (ζ μ α) hlt hcont hdiff
  have hξ_abs : |ξ| ≤ 2 * η := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  obtain ⟨hd1, hd2⟩ := hcoord.zeta_deriv μ hμ α hα ξ hξ_abs
  have hsub : 0 < x2 - x1 := sub_pos.mpr hlt
  rw [eq_div_iff hsub.ne'] at hEq
  constructor <;> nlinarith

set_option maxHeartbeats 600000 in
/-- **Core constructor `exists_softEdgeCore`**: builds `SoftEdgeCore F P 1 2 pcU pcV (fun _ => 1)`
from `SoftCoordInputs`, `SoftLeadCorrInputs`, and `SoftDefectInputs`. -/
theorem exists_softEdgeCore {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {P : Set Par}
    {δ0 η dm dp Fstar cF cZ Cmu cz1 cmu0 Cmu0 cT : ℝ}
    {uc : Par → ℝ} {Y ζ : Par → ℝ → ℝ → ℝ} {muS : ℕ → Par → ℝ → ℝ}
    {g0W g0PC : Par → ℝ → ℝ → ℝ} {cgW gm Lg : ℝ}
    (hcoord : SoftCoordInputs F P δ0 η dm dp Fstar cF cZ Cmu cz1 cmu0 Cmu0 cT uc Y ζ muS)
    (hlead : SoftLeadCorrInputs F P δ0 η uc g0W g0PC cgW gm Lg)
    (huc_lb : ∃ u0 : ℝ, 0 < u0 ∧ ∀ μ ∈ P, u0 ≤ uc μ - 2 * η)
    (huc_ub : ∃ u1 : ℝ, 0 < u1 ∧ ∀ μ ∈ P, uc μ + 2 * η + u1 ≤ F.L)
    (hdef : ∃ (cm KD KA KB : ℝ) (N1 : ℕ), 0 < cm ∧ 0 ≤ KD ∧ 0 ≤ KA ∧ 0 ≤ KB ∧
      SoftDefectInputs F P δ0
        (fun μ X N => weberChain F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N)
        (fun μ X N => softChain F (uc μ) η (Y μ X) (g0W μ X) (ζ μ (F.bandHi μ - X))
          (fun r => muS r μ (F.bandHi μ - X)) (g0PC μ (F.bandHi μ - X)) μ X N)
        cm KD KA KB N1) :
    ∃ C : SoftEdgeCore F P 1 2 pcU pcV (fun _ => 1),
      C.δ0 = δ0 ∧ C.η = η ∧ C.uc = uc ∧ C.Y = Y ∧ C.zeta = ζ ∧ C.muS = muS ∧
      (∀ μ X N, C.chainW μ X N =
        weberChain F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N) ∧
      (∀ μ X N, C.chain μ X N =
        softChain F (uc μ) η (Y μ X) (g0W μ X) (ζ μ (F.bandHi μ - X))
          (fun r => muS r μ (F.bandHi μ - X)) (g0PC μ (F.bandHi μ - X)) μ X N) := by
  obtain ⟨hδ0, hη, hdm, hdmp, hFstar, hcF, hcZ⟩ := hcoord.consts_pos
  obtain ⟨hCmu, hcz1⟩ := hcoord.consts_pos2
  obtain ⟨hcmu0, hCmu0⟩ := hcoord.consts_pos5
  obtain ⟨hcgW, hgm, hLg⟩ := hlead.consts_pos
  obtain ⟨u0, hu0, huc0⟩ := huc_lb
  obtain ⟨u1, hu1, huc1⟩ := huc_ub
  obtain ⟨CY0, hYle0⟩ := hcoord.Y_le
  obtain ⟨Mf, hMf, hforb_bd⟩ := hcoord.forb_bd
  set CY := max CY0 0
  have hCY : 0 ≤ CY := le_max_right _ _
  have hdp : 0 < dp := hdm.trans_le hdmp
  set CZ := cZ * δ0 + 2 * η * dp
  have hCZ : 0 < CZ := by positivity
  obtain ⟨cm, KD, KA, KB, N1, hcm, hKD, hKA, hKB, hdef'⟩ := hdef
  obtain ⟨KwW, hKwW_pos, hKwW⟩ := weber_env_row F.L CY F.L
  obtain ⟨KwS, hKwS_pos, hKwS⟩ := exists_softChain_envRows F hη hcF hCY hCZ.le hCmu hcz1 hdp hMf
  set Kw := max KwW KwS
  have hKw_pos : 0 < Kw := lt_of_lt_of_le hKwW_pos (le_max_left _ _)
  let cs : ChainConsts :=
    { Λ := 1, CE := 1, cm := cm, KD := KD, Kw := Kw, KA := KA, KB := KB,
      Λ_ge := le_rfl, cm_pos := hcm, KD_nonneg := hKD, Kw_nonneg := hKw_pos.le,
      KA_nonneg := hKA, KB_nonneg := hKB }
  set hthresh := min (min (min 1 F.L) (min (η / 4) (2 * u0 / 5)))
    (min (u1 / 2) (Real.sqrt (cz1 / (8 * (Cmu + 1)))))
  have hthresh_pos : 0 < hthresh := by
    have : 0 < Real.sqrt (cz1 / (8 * (Cmu + 1))) := Real.sqrt_pos.mpr (by positivity)
    have : 0 < F.L := F.L_pos
    positivity
  obtain ⟨N2, hN2⟩ := exists_step_le F hthresh_pos
  set N0 := max N1 N2
  have hstep_all : ∀ N, N0 ≤ N →
      N1 ≤ N ∧ 0 < F.step N ∧ F.step N ≤ 1 ∧ F.step N ≤ F.L ∧ F.step N ≤ η / 4 ∧
        5 / 2 * F.step N ≤ u0 ∧ F.step N ≤ u1 / 2 ∧ 4 * F.step N ^ 2 * Cmu ≤ cz1 / 2 := by
    intro N hN
    have h1 := hN2 N ((le_max_right _ _).trans hN)
    simp only [hthresh, le_min_iff] at h1
    have hsq : F.step N ^ 2 ≤ cz1 / (8 * (Cmu + 1)) := by
      have hh := (FormalResearch.JB.stepSize_pos F.L_pos N).le
      calc F.step N ^ 2 ≤ (Real.sqrt (cz1 / (8 * (Cmu + 1)))) ^ 2 :=
            pow_le_pow_left₀ hh h1.2.2 2
        _ = cz1 / (8 * (Cmu + 1)) := Real.sq_sqrt (by positivity)
    have h4 : 4 * F.step N ^ 2 * Cmu ≤ cz1 / 2 := by
      have hdiv : 4 * (cz1 / (8 * (Cmu + 1))) * Cmu ≤ cz1 / 2 := by
        have hpos : 0 < Cmu + 1 := by linarith
        rw [show 4 * (cz1 / (8 * (Cmu + 1))) * Cmu = (cz1 / 2) * (Cmu / (Cmu + 1)) by field_simp; ring]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hpos).mpr (by linarith))
      nlinarith
    exact ⟨(le_max_left _ _).trans hN, FormalResearch.JB.stepSize_pos F.L_pos N, h1.1.1.1, h1.1.1.2,
      h1.1.2.1, by linarith [h1.1.2.2], h1.2.1, h4⟩
  have hζ_abs : ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → |ζ μ α x| ≤ CZ := by
    intro μ hμ α hα x hx
    have h0 : |ζ μ α 0| ≤ cZ * δ0 := (hcoord.zeta_alpha μ hμ α hα).trans (mul_le_mul_of_nonneg_left hα hcZ.le)
    have hx' := abs_le.mp hx
    rcases le_total 0 x with hx0 | hx0
    · obtain ⟨_, h2⟩ := softCoord_zeta_mvt hcoord hμ hα (by linarith) hx0 hx'.2
      have : |ζ μ α x - ζ μ α 0| ≤ 2 * η * dp := by rw [abs_le]; constructor <;> nlinarith
      calc |ζ μ α x| = |(ζ μ α x - ζ μ α 0) + ζ μ α 0| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    · obtain ⟨_, h2⟩ := softCoord_zeta_mvt hcoord hμ hα hx'.1 hx0 (by linarith)
      have : |ζ μ α 0 - ζ μ α x| ≤ 2 * η * dp := by rw [abs_le]; constructor <;> nlinarith
      calc |ζ μ α x| = |ζ μ α 0 - (ζ μ α 0 - ζ μ α x)| := by ring_nf
        _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have hζ_neg : ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → ∀ x ∈ Set.Icc (-(2 * η)) (-(η / 4)), ζ μ α x < 0 := by
    intro μ hμ α hα x hx
    have hx_neg : x < 0 := by linarith [hx.2]
    have hx_abs : |x| ≤ 2 * η := abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩
    have hx_far : η / 4 ≤ |x| := by rw [abs_of_neg hx_neg]; linarith [hx.2]
    have hle := (hcoord.zeta_sign_out μ hμ α hα x hx_far (by linarith [(hcoord.ucη_in μ hμ).1, hx.1])
      (by linarith [(hcoord.ucη_in μ hμ).2, hx.2])).1 hx_neg
    have hfar := hcoord.zeta_far μ hμ α hα x hx_abs hx_far
    have hne : ζ μ α x ≠ 0 := by
      intro he; rw [he] at hfar; linarith [le_max_right (muS 0 μ α) 0]
    exact lt_of_le_of_ne hle hne
  have hζ_pos : ∀ μ ∈ P, ∀ α, |α| ≤ δ0 → ∀ x ∈ Set.Icc (η / 4) (2 * η), 0 < ζ μ α x := by
    intro μ hμ α hα x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_abs : |x| ≤ 2 * η := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hx_far : η / 4 ≤ |x| := by rw [abs_of_pos hx_pos]; linarith [hx.1]
    have hge := (hcoord.zeta_sign_out μ hμ α hα x hx_far (by linarith [(hcoord.ucη_in μ hμ).1, hx.1])
      (by linarith [(hcoord.ucη_in μ hμ).2, hx.2])).2 hx_pos
    have hfar := hcoord.zeta_far μ hμ α hα x hx_abs hx_far
    have hne : ζ μ α x ≠ 0 := by
      intro he; rw [he] at hfar; linarith [le_max_right (muS 0 μ α) 0]
    exact lt_of_le_of_ne hge hne.symm
  have hmu_eq_aPC : ∀ μ X N, -(muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N) / F.step N) =
      aPC (fun r α' => muS r μ α') 2 (F.step N) (F.bandHi μ - X) := fun μ X N => by
    unfold muEvenPoly aPC
    have e : Finset.Icc 1 (2 / 2) = {1} := by decide
    rw [e, Finset.sum_singleton, mul_one]
    ring
  refine ⟨{
    cs := cs
    N0 := N0
    δ0 := δ0, η := η, dm := dm, dp := dp, Fstar := Fstar, cF := cF
    Csum := softThetaCsum F.L η dm cF CZ Cmu
    cZ := cZ
    consts_pos := ⟨hδ0, hη, hdm, hdmp, hFstar, hcF,
      softThetaCsum_nonneg F.L_pos hη hdm hcF hCZ.le hCmu, hcZ⟩
    Cmu := Cmu, cz1 := cz1
    consts_pos2 := ⟨hCmu, hcz1⟩
    uc := uc, zeta := ζ, muS := muS, Y := Y
    chainW := fun μ X N =>
      weberChain F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N
    chain := fun μ X N =>
      softChain F (uc μ) η (Y μ X) (g0W μ X) (ζ μ (F.bandHi μ - X))
        (fun r => muS r μ (F.bandHi μ - X)) (g0PC μ (F.bandHi μ - X)) μ X N
    uc_spec := hcoord.uc_spec
    ucη_in := hcoord.ucη_in
    zeta_deriv := hcoord.zeta_deriv
    zeta_alpha := hcoord.zeta_alpha
    muS_bd := fun r hr μ hμ α hα => hcoord.muS_bd r (by simpa using hr) μ hμ α hα
    zeta_far := hcoord.zeta_far
    zeta_far_out := hcoord.zeta_far_out
    mu0_zero := hcoord.mu0_zero
    mu0_deriv := hcoord.mu0_deriv
    mu0_S0 := hcoord.mu0_S0
    Y_forb := hcoord.Y_forb
    matchF_soft := hcoord.matchF_soft
    shapeW := fun μ hμ X hX N hN => by
      obtain ⟨_, hh, _, _, _, hhu0, _, _⟩ := hstep_all N hN
      have hNR := two_le_weberNR (c := uc μ - η / 2) hh (by linarith [huc0 μ hμ])
      exact ⟨rfl, rfl, by change 0 ≤ weberNR _ _; omega, uNode_weberNR_le hh, lt_uNode_weberNR_succ hh⟩
    validW := fun μ hμ X hX N hN => by
      obtain ⟨hN1, hh, _, _, _, hhu0, hhu1, _⟩ := hstep_all N hN
      have hNR := two_le_weberNR (c := uc μ - η / 2) hh (by linarith [huc0 μ hμ])
      have hnode : ∀ k ∈ Finset.Icc (0 : ℤ) (weberNR (uc μ - η / 2) (F.step N)),
          0 ≤ uNode (F.step N) k ∧ uNode (F.step N) k ≤ uc μ - η / 2 :=
        fun k hk => uNode_mem_weberNR hh (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      refine weberChain_valid F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X)
        μ X N cs hNR
        (weberPP_chain_lattice F (c := uc μ - η / 2) (σ := u1 / 2) (by linarith [huc1 μ hμ]) μ hhu1)
        (fun k _ => weberQQ_lattice F μ N X k) ?_ ?_
        (hdef'.cas_lbW μ hμ X hX N hN1) (hdef'.defect0W μ hμ X hX N hN1)
        (hdef'.defect1W μ hμ X hX N hN1) (hdef'.A_bdW μ hμ X hX N hN1) (hdef'.B_bdW μ hμ X hX N hN1)
      · intro k hk j hj hkj
        change _ ≤ (1 : ℝ) * _
        rw [one_mul]
        have hnk := hnode k hk
        have hnj := hnode j hj
        have hmono := ewell_soft_mono hh (uc := uc μ) (η := η) (cF := cF) (Fstar := Fstar) (Yf := Y μ X)
          (f := fun v => arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))))
          (hcoord.Y_forb μ hμ X hX) hcF (hcoord.matchF_soft μ hμ X hX)
          (hcoord.forb_int μ hμ X hX) (hcoord.forb_nn μ hμ X hX)
          (x := uNode (F.step N) k) (y := uNode (F.step N) j)
          (by unfold uNode
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              have hh' : 0 < F.step N := hh
              positivity)
          (SoftEdgeChart.uNode_mono_le hh.le hkj) hnj.2
        simpa only [weberChain, neg_half_eq hh] using hmono
      · have hKw_le : WeberEnvRowBound Kw (uc μ - η / 2) CY F.L := by
          intro h' y' k' hh' hhL' hk' hy'
          have h1 := hKwW h' y' k' hh' hhL' (hk'.trans (by linarith [huc1 μ hμ])) hy'
          have hEw := (Ewell_pos (-((k' : ℝ) + 1 / 2)) |y' / Real.sqrt h'|).le
          have hMm := (Mbal_pos (-((k' : ℝ) + 1 / 2)) (y' / Real.sqrt h')).le
          exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hEw) hMm),
            h1.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hEw)) hMm),
            h1.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hEw) hMm),
            h1.2.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hEw)) hMm)⟩
        exact weberChain_envRows F (uc μ - η / 2) _ Kw (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X)
          μ X N hKw_le fun k hk => by
            have hu := hnode k hk
            rw [abs_of_pos (hcoord.Y_forb μ hμ X hX _ hu).2]
            exact (hYle0 μ hμ X hX _ hu).trans (le_max_left _ _)
    A_bondW := fun _ _ _ _ _ _ _ _ => rfl
    Q_diagW := fun _ _ _ _ _ _ _ _ => rfl
    dd_sqrtW := fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
    omega_sqrtW := fun _ _ _ _ _ _ => rfl
    wfW_eq := fun μ hμ X hX N hN k hk => by
      have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
      have hu : uNode (F.step N) k = ((k : ℝ) + 1 / 2) * F.step N := rfl
      have hdu : ∀ a z : ℝ, deriv (ut pcU a) z = kappaBal a * deriv (pcU a) z := fun a z => by
        change deriv (fun w => kappaBal a * pcU a w) z = _; rw [deriv_const_mul_field']
      have hdv : ∀ a z : ℝ, deriv (vt pcV a) z = Real.sqrt (Real.pi / 2) * (kappaBal a)⁻¹ * deriv (pcV a) z := fun a z => by
        change deriv (fun w => Real.sqrt (Real.pi / 2) * (kappaBal a)⁻¹ * pcV a w) z = _; rw [deriv_const_mul_field']
      refine ⟨?_, ?_⟩
      · change wWeb (Y μ X) 0 (uNode (F.step N) k) (F.step N) = _
        rw [hu, wWeb_zero_apply _ hh, hdu]
      · change wWeb (Y μ X) 1 (uNode (F.step N) k) (F.step N) = _
        rw [hu, wWeb_one_apply _ hh, hdv]
    theta_leW := fun μ hμ X hX N hN => by
      obtain ⟨_, hh, _, _, _, hhu0, _, _⟩ := hstep_all N hN
      have hNR := two_le_weberNR (c := uc μ - η / 2) hh (by linarith [huc0 μ hμ])
      have hth := softChainW_theta_le F (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N hcF
        (by linarith [huc1 μ hμ]) (by omega) fun k hk =>
          (hcoord.Y_forb μ hμ X hX _ (uNode_mem_weberNR hh (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)).1
      rw [mul_one]
      have hle : 2 * F.L / Real.sqrt cF ≤ softThetaCsum F.L η dm cF CZ Cmu := by
        unfold softThetaCsum
        have h1 : 2 * F.L / Real.sqrt cF ≤ 2 * (F.L + 1) / Real.sqrt cF :=
          div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        have h2 : 0 ≤ 4 * (4 * η + 2) * Real.sqrt (CZ ^ 2 / 4 + 2 * Cmu) := by positivity
        have h3 : 0 ≤ 4 * η + 2 := by positivity
        have h4 : 0 ≤ max (2 * (CZ / dm + 1)) ((8 / dm) * (Real.sqrt (2 * Cmu) + CZ / 2) + 4 * CZ) :=
          le_max_of_le_left (by positivity)
        linarith
      exact hth.trans hle
    W_defW := fun _ _ _ _ _ _ _ _ => rfl
    M_defW := fun _ _ _ _ _ _ _ _ => rfl
    patch1_eq := fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    shape := fun μ hμ X hX N hN => by
      obtain ⟨_, hh, _, _, hhη, _, _, _⟩ := hstep_all N hN
      have hα : |F.bandHi μ - X| ≤ δ0 := by rw [abs_sub_comm]; exact hX
      obtain ⟨_, _, hζ2_le, hζ2_gt, _, _⟩ := softJ2_spec (uc := uc μ) hh hη hhη
        (hζ_neg μ hμ _ hα) (hζ_pos μ hμ _ hα)
      exact ⟨rfl, rfl, uNode_weberNR_le hh, lt_uNode_weberNR_succ hh,
        div_nonpos_of_nonpos_of_nonneg hζ2_le (Real.sqrt_nonneg _),
        div_pos hζ2_gt (Real.sqrt_pos.mpr hh),
        uNode_weberNR_le hh, lt_uNode_weberNR_succ hh⟩
    switch_in := fun μ hμ X hX N hN => by
      obtain ⟨_, hh, _, _, hhη, hhu0, hhu1, _⟩ := hstep_all N hN
      have hα : |F.bandHi μ - X| ≤ δ0 := by rw [abs_sub_comm]; exact hX
      have hj1_2 := two_le_weberNR (c := uc μ - η) hh (by linarith [huc0 μ hμ])
      have hnr_lt := weberNR_lt hh (step_L_eq F N) (c := uc μ + 2 * η) (σ := u1 / 2) (by linarith [huc1 μ hμ]) hhu1
      obtain ⟨hj12, hj2_nr, _, _, h2a, h2b⟩ := softJ2_spec (uc := uc μ) hh hη hhη
        (hζ_neg μ hμ _ hα) (hζ_pos μ hμ _ hα)
      refine ⟨?_, ?_, h2a, h2b⟩
      · change 0 ≤ softJ2 (ζ μ (F.bandHi μ - X)) (uc μ) η (F.step N); omega
      · change softJ2 (ζ μ (F.bandHi μ - X)) (uc μ) η (F.step N) + 1 ≤ (N : ℤ); omega
    valid := fun μ hμ X hX N hN => by
      obtain ⟨hN1, hh, hh1, hhL, hhη, hhu0, hhu1, hhcz⟩ := hstep_all N hN
      have hα : |F.bandHi μ - X| ≤ δ0 := by rw [abs_sub_comm]; exact hX
      have hWmono := softChain_W_mono F (uc := uc μ) (η := η) (cF := cF) (Fstar := Fstar)
        (Yf := Y μ X) (g0W := g0W μ X) (ζf := ζ μ (F.bandHi μ - X))
        (muS := fun r => muS r μ (F.bandHi μ - X)) (g0PC := g0PC μ (F.bandHi μ - X))
        (f := fun v => arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))))
        (μ := μ) (X := X) (N := N) hη hhη hcF (hcoord.Y_forb μ hμ X hX)
        (hcoord.matchF_soft μ hμ X hX) (hcoord.forb_int μ hμ X hX) (hcoord.forb_nn μ hμ X hX)
        (fun x1 hx1 x2 hx2 h12 => by
          have := (softCoord_zeta_mvt hcoord hμ hα hx1.1 h12 hx2.2).1; nlinarith)
        (hζ_neg μ hμ _ hα) (hζ_pos μ hμ _ hα)
      have henvS := hKwS (uc μ) Fstar (Y μ X) (g0W μ X) (ζ μ (F.bandHi μ - X)) (g0PC μ (F.bandHi μ - X))
        (fun v => arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))))
        (fun r => muS r μ (F.bandHi μ - X)) μ X N
        hh1 hhL hhη (hcoord.ucη_in μ hμ).1 (by linarith [huc1 μ hμ]) (by linarith [huc0 μ hμ])
        (fun u hu => ⟨(hcoord.Y_forb μ hμ X hX u hu).1, (hcoord.Y_forb μ hμ X hX u hu).2,
          (hYle0 μ hμ X hX u hu).trans (le_max_left _ _)⟩)
        (hcoord.matchF_soft μ hμ X hX) (hcoord.forb_int μ hμ X hX) (hcoord.forb_nn μ hμ X hX)
        (hforb_bd μ hμ X hX)
        (fun x hx => hζ_abs μ hμ _ hα x (abs_le.mpr hx))
        (fun x1 hx1 x2 hx2 h12 =>
          have hm := softCoord_zeta_mvt hcoord hμ hα hx1.1 h12 hx2.2
          ⟨by nlinarith, hm.2⟩)
        (hζ_neg μ hμ _ hα) (hζ_pos μ hμ _ hα)
        (hcoord.muS_bd 0 (by decide) μ hμ _ hα) (hcoord.muS_bd 1 (by decide) μ hμ _ hα)
        (fun x hx => by
          have hx_abs : |x| ≤ 2 * η := abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩
          have hx_far : η / 4 ≤ |x| := by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
          have hfar := hcoord.zeta_far μ hμ _ hα x hx_abs hx_far
          have hmu1 := hcoord.muS_bd 1 (by decide) μ hμ _ hα
          have hμe : muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N)
              = muS 0 μ (F.bandHi μ - X) + F.step N ^ 2 * muS 1 μ (F.bandHi μ - X) := by
            unfold muEvenPoly
            have e : Finset.Icc 1 (2 / 2) = {1} := by decide
            rw [e, Finset.sum_singleton, mul_one]
          rw [hμe]
          have hle0 : muS 0 μ (F.bandHi μ - X) ≤ max (muS 0 μ (F.bandHi μ - X)) 0 := le_max_left _ _
          have hle1 : F.step N ^ 2 * muS 1 μ (F.bandHi μ - X) ≤ F.step N ^ 2 * Cmu :=
            mul_le_mul_of_nonneg_left (abs_le.mp hmu1).2 (sq_nonneg _)
          linarith)
      set lam := softLamVal (F.step N) (weberNR (uc μ - η) (F.step N))
          (Y μ X (uNode (F.step N) (weberNR (uc μ - η) (F.step N))))
          (-(muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N) / F.step N))
          (ζ μ (F.bandHi μ - X) (uNode (F.step N) (weberNR (uc μ - η) (F.step N)) - uc μ))
      have hlam_pos : 0 < lam := div_pos (Ewell_pos _ _) (Eminus_pos _ _)
      have henv : ((softChain F (uc μ) η (Y μ X) (g0W μ X) (ζ μ (F.bandHi μ - X))
          (fun r => muS r μ (F.bandHi μ - X)) (g0PC μ (F.bandHi μ - X)) μ X N).rescale1 lam).EnvRows Kw (F.step N) := by
        intro p hp k hk
        have h1 := henvS p hp k hk
        have hle := le_max_right KwW KwS
        set D := (softChain F (uc μ) η (Y μ X) (g0W μ X) (ζ μ (F.bandHi μ - X))
          (fun r => muS r μ (F.bandHi μ - X)) (g0PC μ (F.bandHi μ - X)) μ X N).rescale1 lam
        have hWnn : 0 ≤ D.W k := by
          dsimp only [D, LadderData.rescale1, softChain]
          split_ifs
          · exact (div_pos (Ewell_pos _ _) hlam_pos).le
          · exact (Eminus_pos _ _).le
          · exact (Eswap_pos _ _).le
        have hMnn : 0 ≤ D.M k := by
          dsimp only [D, LadderData.rescale1, softChain]
          split_ifs <;> exact (Mbal_pos _ _).le
        have hρnn : 0 ≤ D.ρt k := (softRho_pos hh (weberNR (uc μ - η) (F.step N)) k).le
        exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hWnn) hMnn),
          h1.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hWnn)) hMnn),
          h1.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle hρnn) hWnn) hMnn),
          h1.2.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle hρnn) (inv_nonneg.mpr hWnn)) hMnn)⟩
      have hpv := softChain_preValid F cs hη hhη (by linarith [huc0 μ hμ]) (by linarith [huc1 μ hμ])
        (hζ_neg μ hμ _ hα) (hζ_pos μ hμ _ hα) (by simpa [cs] using hWmono) henv
        (hdef'.cas_lb μ hμ X hX N hN1) (hdef'.defect0 μ hμ X hX N hN1)
        (hdef'.defect1 μ hμ X hX N hN1) (hdef'.A_bd μ hμ X hX N hN1) (hdef'.B_bd μ hμ X hX N hN1)
      have hjj1 : (softChain F (uc μ) η (Y μ X) (g0W μ X) (ζ μ (F.bandHi μ - X))
          (fun r => muS r μ (F.bandHi μ - X)) (g0PC μ (F.bandHi μ - X)) μ X N).jj 1
          = weberNR (uc μ - η) (F.step N) := rfl
      rw [hjj1]
      simpa only [hmu_eq_aPC] using hpv
    A_bond := fun _ _ _ _ _ _ _ _ => rfl
    Q_diag := fun _ _ _ _ _ _ _ _ => rfl
    shared_PC := fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    d2_PC := fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, rfl⟩
    wf2_eq := fun μ _ X _ N _ k _ α => by
      have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
      change wPC (fun α' a' => pcMinus pcU pcV a' α') (fun u => ζ μ (F.bandHi μ - X) (u - uc μ))
        (muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2) α (uNode (F.step N) k) (F.step N) = _
      simp only [wPC, not_le.mpr hh, ↓reduceIte, hmu_eq_aPC]
    wf3_eq := fun μ _ X _ N _ k _ α => by
      have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
      change wPC (fun α' a' => pcSwap pcU pcV a' α') (fun u => ζ μ (F.bandHi μ - X) (u - uc μ))
        (muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2) α (uNode (F.step N) k) (F.step N) = _
      simp only [wPC, not_le.mpr hh, ↓reduceIte, hmu_eq_aPC]
    W1_def := fun μ _ X _ N _ k hk => by
      simp only [softChain, Finset.mem_Icc, Nat.one_ne_zero, ↓reduceIte] at hk
      have hkj1 : k ≤ weberNR (uc μ - η) (F.step N) := hk.2
      have hjj1 : (softChain F (uc μ) η (Y μ X) (g0W μ X) (ζ μ (F.bandHi μ - X))
          (fun r => muS r μ (F.bandHi μ - X)) (g0PC μ (F.bandHi μ - X)) μ X N).jj 1
          = weberNR (uc μ - η) (F.step N) := rfl
      rw [hjj1]
      change (if k ≤ _ then _ else _) = _
      simp only [hkj1, ↓reduceIte, hmu_eq_aPC]
    M1_def := fun μ _ X _ N _ k hk => by
      simp only [softChain, Finset.mem_Icc, Nat.one_ne_zero, ↓reduceIte] at hk
      have hkj1 : k ≤ weberNR (uc μ - η) (F.step N) := hk.2
      change (if k ≤ _ then _ else _) = _
      simp only [hkj1, ↓reduceIte]
    W2_def := fun μ _ X _ N _ k hk => by
      simp only [softChain, Finset.mem_Icc, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hk
      have hkj1 : ¬ k ≤ weberNR (uc μ - η) (F.step N) := by omega
      have hkj2 : k ≤ softJ2 (ζ μ (F.bandHi μ - X)) (uc μ) η (F.step N) := hk.2
      change (if k ≤ _ then _ else if k ≤ _ then _ else _) = _
      simp only [hkj1, hkj2, ↓reduceIte, hmu_eq_aPC]
    W3_def := fun μ hμ X hX N hN k hk => by
      obtain ⟨_, hh, _, _, hhη, _, _, _⟩ := hstep_all N hN
      have hα : |F.bandHi μ - X| ≤ δ0 := by rw [abs_sub_comm]; exact hX
      obtain ⟨hj12, _, _, _, _, _⟩ := softJ2_spec (uc := uc μ) hh hη hhη
        (hζ_neg μ hμ _ hα) (hζ_pos μ hμ _ hα)
      simp only [softChain, Finset.mem_Icc, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hk
      have hkj1 : ¬ k ≤ weberNR (uc μ - η) (F.step N) := by omega
      have hkj2 : ¬ k ≤ softJ2 (ζ μ (F.bandHi μ - X)) (uc μ) η (F.step N) := by omega
      change (if k ≤ _ then _ else if k ≤ _ then _ else _) = _
      simp only [hkj1, hkj2, ↓reduceIte, hmu_eq_aPC]
    M2_def := fun μ _ X _ N _ k hk => by
      simp only [softChain, Finset.mem_Icc, Nat.one_ne_zero, ↓reduceIte] at hk
      have hkj1 : ¬ k ≤ weberNR (uc μ - η) (F.step N) := by omega
      change (if k ≤ _ then _ else _) = _
      simp only [hkj1, ↓reduceIte, hmu_eq_aPC]
    theta_le := fun μ hμ X hX N hN => by
      obtain ⟨_, hh, hh1, _, hhη, hhu0, _, _⟩ := hstep_all N hN
      have hα : |F.bandHi μ - X| ≤ δ0 := by rw [abs_sub_comm]; exact hX
      have hj1_2 := two_le_weberNR (c := uc μ - η) hh (by linarith [huc0 μ hμ])
      obtain ⟨hj12, hj2_nr, hζ2_le, hζ2_gt, _, _⟩ := softJ2_spec (uc := uc μ) hh hη hhη
        (hζ_neg μ hμ _ hα) (hζ_pos μ hμ _ hα)
      rw [mul_one]
      refine softChain_theta_le F (Y μ X) (g0W μ X) (ζ μ (F.bandHi μ - X))
        (fun r => muS r μ (F.bandHi μ - X)) (g0PC μ (F.bandHi μ - X)) μ X N
        hη hdm hcF hCZ.le hCmu hh1 (hcoord.ucη_in μ hμ).2 (by omega) hj12 hj2_nr ?_ ?_ ?_ hζ2_le hζ2_gt
        (hcoord.muS_bd 0 (by decide) μ hμ _ hα) (hcoord.muS_bd 1 (by decide) μ hμ _ hα)
      · intro k hk
        have hu := uNode_mem_weberNR hh (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
        exact (hcoord.Y_forb μ hμ X hX _ ⟨hu.1, by linarith [hu.2]⟩).1
      · intro k hk
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        have hu1 := lt_uNode_weberNR_succ (c := uc μ - η) hh
        have hu2 := uNode_weberNR_le (c := uc μ + 2 * η) hh
        have hlo := SoftEdgeChart.uNode_mono_le hh.le h1
        have hhi := SoftEdgeChart.uNode_mono_le hh.le (by omega : k ≤ weberNR (uc μ + 2 * η) (F.step N))
        exact hζ_abs μ hμ _ hα _ (abs_le.mpr ⟨by linarith, by linarith⟩)
      · intro k hk
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        have hu1 := lt_uNode_weberNR_succ (c := uc μ - η) hh
        have hu2 := uNode_weberNR_le (c := uc μ + 2 * η) hh
        have hlo := SoftEdgeChart.uNode_mono_le hh.le h1
        have hhi := SoftEdgeChart.uNode_mono_le hh.le (by omega : k + 1 ≤ weberNR (uc μ + 2 * η) (F.step N))
        have hstep_k : uNode (F.step N) (k + 1) = uNode (F.step N) k + F.step N := by
          unfold uNode; push_cast; ring
        have hmvt := (softCoord_zeta_mvt hcoord hμ hα (x1 := uNode (F.step N) k - uc μ)
          (x2 := uNode (F.step N) (k + 1) - uc μ) (by linarith) (by linarith) (by linarith)).1
        have e : uNode (F.step N) (k + 1) - uc μ - (uNode (F.step N) k - uc μ) = F.step N := by linarith
        rw [e] at hmvt
        exact hmvt
    Lm_one := fun _ _ _ => le_rfl
    Lm_small := fun ε hε => ⟨ε, hε, fun h _ hhε => by linarith⟩
    gm := gm, CBc := 0
    consts_pos4 := ⟨hgm, le_rfl⟩
    corr_PC := fun μ hμ X hX N hN k _ _ hx => by
      have hα : |F.bandHi μ - X| ≤ δ0 := by rw [abs_sub_comm]; exact hX
      exact ⟨hlead.g0PC_lb μ hμ _ hα _ hx, by simp [softChain]⟩
    zeta_sign_out := hcoord.zeta_sign_out
    cmu0 := cmu0, Cmu0 := Cmu0
    consts_pos5 := hcoord.consts_pos5
    mu0_slope := hcoord.mu0_slope
    delta0_small := hcoord.delta0_small
    lamL_cont := fun μ hμ N hN => by
      obtain ⟨hN1, hh, _, _, hhη, hhu0, hhu1, _⟩ := hstep_all N hN
      have hj1_2 : 2 ≤ weberNR (uc μ - η) (F.step N) := two_le_weberNR hh (by linarith [huc0 μ hμ])
      have hj1_lt : weberNR (uc μ - η) (F.step N) < (N : ℤ) :=
        weberNR_lt hh (step_L_eq F N) (c := uc μ - η) (σ := u1 / 2) (by linarith [huc1 μ hμ]) hhu1
      have hsub_cont : ContinuousOn (fun X : ℝ => F.bandHi μ - X) {X | |X - F.bandHi μ| ≤ δ0} :=
        continuousOn_const.sub continuousOn_id
      have hmaps : Set.MapsTo (fun X : ℝ => F.bandHi μ - X)
          {X | |X - F.bandHi μ| ≤ δ0} {α | |α| ≤ δ0} := fun X hX => by
        simpa [abs_sub_comm] using hX
      have hnode_W : ∀ n ∈ ({weberNR (uc μ - η) (F.step N), weberNR (uc μ - η) (F.step N) + 1} : Finset ℤ),
          uNode (F.step N) n ∈ Set.Icc 0 (uc μ - η / 2) := fun n hn => by
        have hu1 := uNode_weberNR_le (c := uc μ - η) hh
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl
        · refine ⟨?_, by linarith⟩
          unfold uNode
          have h0 : (0 : ℝ) ≤ (weberNR (uc μ - η) (F.step N) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ _)
          exact mul_nonneg (by linarith) hh.le
        · have e : uNode (F.step N) (weberNR (uc μ - η) (F.step N) + 1) =
              uNode (F.step N) (weberNR (uc μ - η) (F.step N)) + F.step N := by unfold uNode; push_cast; ring
          refine ⟨?_, by linarith⟩
          unfold uNode
          have h0 : (0 : ℝ) ≤ ((weberNR (uc μ - η) (F.step N) + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ _)
          exact mul_nonneg (by linarith) hh.le
      have hnode_PC : ∀ n ∈ ({weberNR (uc μ - η) (F.step N), weberNR (uc μ - η) (F.step N) + 1} : Finset ℤ),
          |uNode (F.step N) n - uc μ| ≤ 2 * η := fun n hn => by
        have hu1 := uNode_weberNR_le (c := uc μ - η) hh
        have hu1' := lt_uNode_weberNR_succ (c := uc μ - η) hh
        have e : uNode (F.step N) (weberNR (uc μ - η) (F.step N) + 1) =
            uNode (F.step N) (weberNR (uc μ - η) (F.step N)) + F.step N := by unfold uNode; push_cast; ring
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
      refine softChain_lamL_cont F (Y μ) (ζ μ) (fun r => muS r μ) (g0W μ) (g0PC μ) μ N hcm
        (by omega) hj1_lt
        (fun n hn => hcoord.Y_contX μ hμ _ (hnode_W n hn))
        (fun n hn => hlead.g0W_contX μ hμ _ (hnode_W n hn))
        (fun n hn => (hcoord.zeta_contA μ hμ _ (hnode_PC n hn)).comp hsub_cont hmaps)
        (fun n hn => (hlead.g0PC_contA μ hμ _ (hnode_PC n hn)).comp hsub_cont hmaps)
        ((hcoord.mu0_deriv μ hμ).1.continuous.continuousOn.comp hsub_cont hmaps)
        ((hcoord.mu1_contA μ hμ).comp hsub_cont hmaps)
        (fun X hX => by
          have hα : |F.bandHi μ - X| ≤ δ0 := by rw [abs_sub_comm]; exact hX
          obtain ⟨hj12, _, _, _, _, _⟩ := softJ2_spec (uc := uc μ) hh hη hhη
            (hζ_neg μ hμ _ hα) (hζ_pos μ hμ _ hα)
          have hc := hdef'.cas_lb μ hμ X hX N hN1 2 (by simp [softChain])
            (weberNR (uc μ - η) (F.step N)) (by
              simp only [softChain, Finset.mem_Icc, OfNat.ofNat_ne_zero, ↓reduceIte,
                Nat.reduceSub, Nat.one_ne_zero, OfNat.ofNat_ne_one]
              omega)
          simpa [softChain] using hc)
    cT := cT, cT_pos := hcoord.cT_pos
    zeta_T := hcoord.zeta_T
    Y_le := hcoord.Y_le
    corr_leadW := ⟨cgW, 0, hcgW, g0W, fun μ hμ X hX N hN k hk => by
      have hh := FormalResearch.JB.stepSize_pos F.L_pos N
      have hu := uNode_mem_weberNR hh (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      exact ⟨hlead.g0W_lb μ hμ X hX _ hu, by simp [weberChain], by simp [weberChain]⟩⟩
    AA2_ratio := ⟨Lg / gm, div_nonneg hLg hgm.le, fun μ hμ X hX N hN k _ _ hx1 hx2 => by
      have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
      have hα : |F.bandHi μ - X| ≤ δ0 := by rw [abs_sub_comm]; exact hX
      have hg1 := hlead.g0PC_lb μ hμ _ hα _ hx1
      have hg2 := hlead.g0PC_lb μ hμ _ hα _ hx2
      have hdiff : uNode (F.step N) (k + 1) - uc μ - (uNode (F.step N) k - uc μ) = F.step N := by
        unfold uNode; push_cast; ring
      have hlip := hlead.g0PC_lip μ hμ _ hα _ _ hx2 hx1
      rw [hdiff, abs_of_pos hh] at hlip
      have h1 := (abs_le.mp hlip).2
      have h2 := (abs_le.mp hlip).1
      change g0PC μ _ _ ≤ (1 + Lg / gm * F.step N) * g0PC μ _ _ ∧
        g0PC μ _ _ ≤ (1 + Lg / gm * F.step N) * g0PC μ _ _
      constructor
      · have : Lg * F.step N ≤ Lg / gm * F.step N * g0PC μ (F.bandHi μ - X) (uNode (F.step N) k - uc μ) := by
          have e : Lg / gm * F.step N * g0PC μ (F.bandHi μ - X) (uNode (F.step N) k - uc μ) =
              Lg * F.step N * (g0PC μ (F.bandHi μ - X) (uNode (F.step N) k - uc μ) / gm) := by ring
          rw [e]
          exact le_mul_of_one_le_right (by positivity) ((one_le_div hgm).mpr hg1)
        linarith
      · have : Lg * F.step N ≤ Lg / gm * F.step N * g0PC μ (F.bandHi μ - X) (uNode (F.step N) (k + 1) - uc μ) := by
          have e : Lg / gm * F.step N * g0PC μ (F.bandHi μ - X) (uNode (F.step N) (k + 1) - uc μ) =
              Lg * F.step N * (g0PC μ (F.bandHi μ - X) (uNode (F.step N) (k + 1) - uc μ) / gm) := by ring
          rw [e]
          exact le_mul_of_one_le_right (by positivity) ((one_le_div hgm).mpr hg2)
        linarith⟩
  }, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_softEdgeCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_softEdgeCore

end FormalResearch.JacobiEigenvectors.Charts
