module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkRowRegModel
public import FormalResearch.JacobiEigenvectors.Charts.BulkRowRegRow
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberChainCore
public import FormalResearch.JacobiEigenvectors.Charts.BulkRowRegLattice

/-!
# Paper J, Phase III P5a: the five `BulkRowReg` bounds for the explicit bulk Weber chain

Source: `thmB.tex` *Local residual* ("divide its smooth defect coefficients by `h^{m+1}`"), `thm:cha-I`.

`WeberRowBounds F c μ X N Cp CA1 CPi CD1` is the five-bullet statement of `BulkRowReg` for the chain `weberChain F c (bulkWeberYExt F μ X)
(bulkG0 F μ X) (weberPP F μ N) (weberQQ F μ N X)` written out for its fields (`pp 1 = weberPP`, `AA 1 = g₀`, `BB = 0`, `PiP 1 = weberPiP`,
`qq 1 = weberQQ`).  `bulk_rowreg_explicit` proves it uniformly in `μ ∈ K`, `X ∈ [J_lo, J_hi]`, `N ≥ N₂`, from the bulk hypotheses of
`exists_bulkWeberCore_unconditional` and `(E_K)` with `K ≥ 1`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
open FormalResearch.JacobiEigenvectors.Engine

variable {Par : Type*} [TopologicalSpace Par]

/-- The five bullets of `BulkRowReg` for the chain `weberChain F c (bulkWeberYExt F μ X) (bulkG0 F μ X) (weberPP F μ N) (weberQQ F μ N X)`,
with `m = 1` (so the last bound is `CD1 h³`). -/
def WeberRowBounds (F : SymbolFamily Par) (c : ℝ) (μ : Par) (X : ℝ) (N : ℕ) (Cp CA1 CPi CD1 : ℝ) : Prop :=
  (∀ n : ℤ, 0 ≤ n → n < weberNR c (F.step N) →
    |weberPP F μ N (uNode (F.step N) n + F.step N / 2) (F.step N)| ≤ Cp) ∧
  (∀ n : ℤ, 0 ≤ n → n < weberNR c (F.step N) →
    |bulkG0 F μ X (uNode (F.step N) (n + 1)) - bulkG0 F μ X (uNode (F.step N) n)| ≤ CA1 * F.step N) ∧
  (∀ n : ℤ, 0 ≤ n → n < weberNR c (F.step N) → ∀ i j : Fin 2,
    |weberPiP (bulkWeberYExt F μ X) (uNode (F.step N) n) (F.step N) i j| ≤ CPi) ∧
  (∀ n : ℤ, 0 ≤ n → n + 1 < weberNR c (F.step N) → ∀ i j : Fin 2,
    |weberPiP (bulkWeberYExt F μ X) (uNode (F.step N) (n + 1)) (F.step N) i j -
      weberPiP (bulkWeberYExt F μ X) (uNode (F.step N) n) (F.step N) i j| ≤ CPi * F.step N) ∧
  (∀ n : ℤ, 0 ≤ n → n < weberNR c (F.step N) → ∀ α : Fin 2,
    |defectRow (weberPP F μ N) (weberQQ F μ N X) (fun u _ => bulkG0 F μ X u) (fun _ _ => 0)
        (weberPiP (bulkWeberYExt F μ X)) (weberPiM (bulkWeberYExt F μ X)) (uNode (F.step N) (n + 1)) (F.step N) α -
      defectRow (weberPP F μ N) (weberQQ F μ N X) (fun u _ => bulkG0 F μ X u) (fun _ _ => 0)
        (weberPiP (bulkWeberYExt F μ X)) (weberPiM (bulkWeberYExt F μ X)) (uNode (F.step N) n) (F.step N) α| ≤
      CD1 * F.step N ^ (1 + 2))

/-- Nodes `0 ≤ n`, `n < N_R`: `0 ≤ u_n` and `u_n + h ≤ c`. -/
lemma node_facts {c h : ℝ} (hh : 0 < h) {n : ℤ} (hn : 0 ≤ n) (hnR : n < weberNR c h) :
    h / 2 ≤ uNode h n ∧ uNode h n + h ≤ c := by
  have h1 : uNode h (n + 1) ≤ uNode h (weberNR c h) := by
    unfold uNode
    have : ((n + 1 : ℤ) : ℝ) ≤ ((weberNR c h : ℤ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ weberNR c h)
    nlinarith
  have h2 := uNode_weberNR_le (c := c) hh
  have h3 : uNode h (n + 1) = uNode h n + h := by unfold uNode; push_cast; ring
  refine ⟨?_, by linarith⟩
  unfold uNode
  have : (0 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- The constant of the remainder part of the defect-row step: `row_total_diff` with `E₂ = E2c h²`, `E₃ = E3c h³`, `D_g = Lg h`, `D_p = Lp h`. -/
def rowK5 (E2c E3c Bg Lg Bp Lp : ℝ) : ℝ :=
  2 * (E3c * (Bg * Bp) + E2c * (Lg * Bp + Bg * Lp)) + (E3c * Bg + E2c * Lg)

omit [TopologicalSpace Par] in
/-- **Bullet 5 at one node** (`BulkRowReg`, `m = 1`): the one-step row difference of the lattice defect row is `(CD + K₅) h³`, from the model row
step `CD h³`, the `O(h²)` closeness of the lattice symbols and the `O(h³)` one-step difference of their remainders. -/
lemma rowreg_bullet5 (F : SymbolFamily Par) (μ : Par) (X : ℝ) (N : ℕ)
    {c T δ Bg Lg Bp Lp CD E2c E3c u : ℝ} (hh : 0 < F.step N) (hhδ : F.step N < δ) (hcT : c < T)
    (hhT : F.step N ≤ T - c) (hu0 : F.step N / 2 ≤ u) (huc : u + F.step N ≤ c) (hBg : 0 ≤ Bg)
    (hg : ∀ x ∈ Icc (-δ) (c + δ), |bulkG0 F μ X x| ≤ Bg)
    (hgL : ∀ x ∈ Icc (-δ) (c + δ), ∀ y ∈ Icc (-δ) (c + δ), |bulkG0 F μ X y - bulkG0 F μ X x| ≤ Lg * |y - x|)
    (hPi : ∀ u ∈ Icc 0 c, ∀ h : ℝ, 0 < h → h < δ → ∀ i j : Fin 2,
      |weberPiP (bulkWeberYExt F μ X) u h i j| ≤ Bp ∧ |weberPiM (bulkWeberYExt F μ X) u h i j| ≤ Bp ∧
      |weberPiP (bulkWeberYExt F μ X) (u + h) h i j - weberPiP (bulkWeberYExt F μ X) u h i j| ≤ Lp * h ∧
      |weberPiM (bulkWeberYExt F μ X) (u + h) h i j - weberPiM (bulkWeberYExt F μ X) u h i j| ≤ Lp * h)
    (hrow : ∀ u ∈ Icc 0 c, ∀ h : ℝ, 0 < h → h < δ → ∀ k : Fin 2,
      |defectRow (fun s _ => bulkP0Ext F μ s) (fun u _ => bulkQQ0 F μ X u) (fun u _ => bulkG0 F μ X u)
          (fun _ _ => 0) (weberPiP (bulkWeberYExt F μ X)) (weberPiM (bulkWeberYExt F μ X)) (u + h) h k -
        defectRow (fun s _ => bulkP0Ext F μ s) (fun u _ => bulkQQ0 F μ X u) (fun u _ => bulkG0 F μ X u)
          (fun _ _ => 0) (weberPiP (bulkWeberYExt F μ X)) (weberPiM (bulkWeberYExt F μ X)) u h k| ≤ CD * h ^ 3)
    (hQ0 : ∀ u ∈ Icc 0 T, bulkQQ0 F μ X u = X - F.B 0 μ u)
    (hP2 : ∀ s ∈ Icc 0 T, |weberPP F μ N s (F.step N) - bulkP0Ext F μ s| ≤ E2c * F.step N ^ 2)
    (hQ2 : ∀ u ∈ Icc 0 T, |weberQQ F μ N X u (F.step N) - (X - F.B 0 μ u)| ≤ E2c * F.step N ^ 2)
    (hP3 : ∀ s : ℝ, 0 ≤ s → s + F.step N ≤ T →
      |(weberPP F μ N (s + F.step N) (F.step N) - bulkP0Ext F μ (s + F.step N)) -
        (weberPP F μ N s (F.step N) - bulkP0Ext F μ s)| ≤ E3c * F.step N ^ 3)
    (hQ3 : ∀ u : ℝ, 0 ≤ u → u + F.step N ≤ T →
      |(weberQQ F μ N X (u + F.step N) (F.step N) - (X - F.B 0 μ (u + F.step N))) -
        (weberQQ F μ N X u (F.step N) - (X - F.B 0 μ u))| ≤ E3c * F.step N ^ 3) (k : Fin 2) :
    |defectRow (weberPP F μ N) (weberQQ F μ N X) (fun u _ => bulkG0 F μ X u) (fun _ _ => 0)
        (weberPiP (bulkWeberYExt F μ X)) (weberPiM (bulkWeberYExt F μ X)) (u + F.step N) (F.step N) k -
      defectRow (weberPP F μ N) (weberQQ F μ N X) (fun u _ => bulkG0 F μ X u) (fun _ _ => 0)
        (weberPiP (bulkWeberYExt F μ X)) (weberPiM (bulkWeberYExt F μ X)) u (F.step N) k| ≤
      (CD + rowK5 E2c E3c Bg Lg Bp Lp) * F.step N ^ 3 := by
  set h := F.step N with hhdef
  have hmem : ∀ x : ℝ, -h ≤ x → x ≤ c + h → x ∈ Icc (-δ) (c + δ) := fun x h1 h2 => ⟨by linarith, by linarith⟩
  have huc' : u ∈ Icc 0 c := ⟨by linarith, by linarith⟩
  have huc'' : u + h ∈ Icc 0 c := ⟨by linarith, huc⟩
  have hT' : ∀ x : ℝ, 0 ≤ x → x ≤ c + h / 2 → x ∈ Icc 0 T := fun x h1 h2 => ⟨h1, by linarith⟩
  have hPa := hPi u huc' h hh hhδ 0 k
  have hPb := hPi (u + h) huc'' h hh hhδ 0 k
  have hmodel := hrow u huc' h hh hhδ k
  have hfm : ∀ (pp qq : ℝ → ℝ → ℝ) (x : ℝ), defectRow pp qq (fun u _ => bulkG0 F μ X u) (fun _ _ => 0)
      (weberPiP (bulkWeberYExt F μ X)) (weberPiM (bulkWeberYExt F μ X)) x h k =
      rowF (fun s => pp s h) (bulkG0 F μ X) (fun u => weberPiP (bulkWeberYExt F μ X) u h 0 k)
        (fun u => weberPiM (bulkWeberYExt F μ X) u h 0 k) (fun u => qq u h) (if k = 0 then 1 else 0) h x := by
    intro pp qq x
    rw [defectRow_g_formula]
    rfl
  rw [hfm, hfm]
  rw [hfm, hfm] at hmodel
  have he : |(if k = 0 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have key := row_total_diff (p0 := fun s => bulkP0Ext F μ s) (pP := fun s => weberPP F μ N s h)
    (q0 := fun u => bulkQQ0 F μ X u) (qQ := fun u => weberQQ F μ N X u h) (g := bulkG0 F μ X)
    (a := fun u => weberPiP (bulkWeberYExt F μ X) u h 0 k) (b := fun u => weberPiM (bulkWeberYExt F μ X) u h 0 k)
    (e := if k = 0 then 1 else 0) (h := h) (u := u) (E2 := E2c * h ^ 2) (E3 := E3c * h ^ 3) (Bg := Bg)
    (Dg := Lg * h) (Bp := Bp) (Dp := Lp * h) (D := CD * h ^ 3) hBg he hmodel
    (hP2 (u - h / 2) (hT' (u - h / 2) (by linarith) (by linarith)))
    (hP2 (u + h / 2) (hT' (u + h / 2) (by linarith) (by linarith)))
    (by
      show |weberQQ F μ N X u h - bulkQQ0 F μ X u| ≤ _
      rw [hQ0 u (hT' u (by linarith) (by linarith))]
      exact hQ2 u (hT' u (by linarith) (by linarith)))
    (by
      have := hP3 (u - h / 2) (by linarith) (by linarith)
      rwa [show u - h / 2 + h = u + h / 2 by ring] at this)
    (by
      have := hP3 (u + h / 2) (by linarith) (by linarith)
      rwa [show u + h / 2 + h = u + h + h / 2 by ring] at this)
    (by
      have := hQ3 u (by linarith) (by linarith)
      show |(weberQQ F μ N X (u + h) h - bulkQQ0 F μ X (u + h)) - (weberQQ F μ N X u h - bulkQQ0 F μ X u)| ≤ _
      rw [hQ0 u (hT' u (by linarith) (by linarith)), hQ0 (u + h) (hT' (u + h) (by linarith) (by linarith))]
      exact this)
    (hg u (hmem _ (by linarith) (by linarith))) (hg _ (hmem _ (by linarith) (by linarith)))
    (hg _ (hmem _ (by linarith) (by linarith))) (hg _ (hmem _ (by linarith) (by linarith)))
    (by
      have := hgL u (hmem _ (by linarith) (by linarith)) (u + h) (hmem _ (by linarith) (by linarith))
      rwa [show u + h - u = h by ring, abs_of_pos hh] at this)
    (by
      have := hgL (u + h) (hmem _ (by linarith) (by linarith)) (u + h + h) (hmem _ (by linarith) (by linarith))
      rwa [show u + h + h - (u + h) = h by ring, abs_of_pos hh] at this)
    (by
      have := hgL (u - h) (hmem _ (by linarith) (by linarith)) u (hmem _ (by linarith) (by linarith))
      rwa [show u - (u - h) = h by ring, abs_of_pos hh] at this)
    hPa.1 hPb.1 hPb.2.1 hPa.2.2.1 hPa.2.2.2
  refine key.trans (le_of_eq ?_)
  unfold rowK5
  ring

/-- **The five `BulkRowReg` bounds for the explicit bulk Weber chain** (module docstring): for `N ≥ N₂`, uniformly in `μ ∈ K`, `X ∈ [J_lo, J_hi]`.
Extra hypothesis relative to `exists_bulkWeberCore_unconditional`: `1 ≤ K` in `(E_K)` (the order-`h⁴` lattice remainder, which makes the
remainder of the symbols change by `O(h³)` along one step). -/
theorem bulk_rowreg_explicit {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ} {Kidx r : ℕ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hEK : EK F K Kidx r) (hk : 1 ≤ Kidx) :
    ∃ Cp CA1 CPi CD1 : ℝ, ∃ N2 : ℕ, 0 < Cp ∧ 0 ≤ CA1 ∧ 0 ≤ CPi ∧ 0 ≤ CD1 ∧
      ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ N : ℕ, N2 ≤ N → WeberRowBounds F c μ X N Cp CA1 CPi CD1 := by
  classical
  by_cases hKe : K = ∅
  · subst hKe
    exact ⟨1, 0, 0, 0, 0, one_pos, le_rfl, le_rfl, le_rfl, fun μ hμ => (Set.notMem_empty _ hμ).elim⟩
  obtain ⟨μ0, hμ0⟩ := Set.nonempty_iff_ne_empty.mpr hKe
  obtain ⟨gs, hgs⟩ := id hhyp
  have hgspos : 0 < gs := (hgs μ0 hμ0).gstar_pos
  have hGlb : ∀ μ ∈ K, ∀ s ∈ Icc 0 F.L, gs ≤ F.G 0 μ s := fun μ hμ s hs => (hgs μ hμ).G0_lb s hs
  obtain ⟨δ, Bg, Lg, BP, Bp, Lp, CD, hδ, hδ1, hBg, hLg, hBP, hBp, hLp, hCD, H⟩ :=
    bulk_row_model hK hhyp hreg hband hgeom hoverlap
  obtain ⟨CE, hCE⟩ := latticeRem2_of_EK hK hEK
  obtain ⟨CQ, hCQ0, hCQ⟩ := weberQQ_shift hK hEK hk
  have hσ : 0 < σ := hgeom.2.2.1
  have hcT : c < c + σ / 2 := by linarith
  have hTL : c + σ / 2 < F.L := by linarith [hgeom.2.2.2]
  obtain ⟨CP3, δ0, hδ0, hCP3, hCPs⟩ := weberPP_shift hK hEK hk hGlb hgspos hTL
  have hCEG : ∀ μ ∈ K, ∀ N : ℕ, ∀ s ∈ Icc 0 F.L, |F.Gh μ (F.step N) s - F.G 0 μ s| ≤ CE * F.step N ^ 2 :=
    fun μ hμ N s hs => (hCE μ hμ N s hs).1
  have hCEB : ∀ μ ∈ K, ∀ N : ℕ, ∀ s ∈ Icc 0 F.L, |F.Bh μ (F.step N) s - F.B 0 μ s| ≤ CE * F.step N ^ 2 :=
    fun μ hμ N s hs => (hCE μ hμ N s hs).2
  obtain ⟨CP2, hCP2⟩ : ∃ CP2, CP2 = F.L * |CE| / Real.sqrt ((F.L - (c + σ / 2)) * gs) := ⟨_, rfl⟩
  have hCP2p : 0 ≤ CP2 := by
    rw [hCP2]; have := F.L_pos; positivity
  obtain ⟨E2c, hE2c⟩ : ∃ E2c, E2c = max CP2 |CE| := ⟨_, rfl⟩
  obtain ⟨E3c, hE3c⟩ : ∃ E3c, E3c = max CP3 CQ := ⟨_, rfl⟩
  have ht : 0 < min (min (δ / 2) (δ0 / 2)) (σ / 2) :=
    lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  obtain ⟨N2, hN2⟩ := exists_step_le F ht
  have hK5 : 0 ≤ rowK5 E2c E3c Bg Lg Bp Lp := by
    have h2 : 0 ≤ E2c := (abs_nonneg CE).trans ((le_max_right _ _).trans_eq hE2c.symm)
    have h3 : 0 ≤ E3c := hCP3.trans ((le_max_left _ _).trans_eq hE3c.symm)
    unfold rowK5; positivity
  refine ⟨CP2 + BP + 1, Lg, max Bp Lp, CD + rowK5 E2c E3c Bg Lg Bp Lp, N2, by positivity, hLg,
    (hBp.trans (le_max_left _ _)), by positivity, fun μ hμ X hX N hN => ?_⟩
  have hst := hN2 N hN
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hhδ : F.step N < δ := by
    have := hst.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have hhδ0 : F.step N < δ0 := by
    have := hst.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hhσ : F.step N ≤ c + σ / 2 - c := by
    have := hst.trans (min_le_right _ _); linarith
  have hh1 : F.step N ≤ 1 := by linarith
  obtain ⟨hgB, hP0B, hgL, hPi, hrow⟩ := H μ hμ X hX
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn hnR
    obtain ⟨hu0, huc⟩ := node_facts hh hn hnR
    have hs : uNode (F.step N) n + F.step N / 2 ∈ Icc 0 (c + σ / 2) := ⟨by linarith, by linarith⟩
    have h1 := weberPP_close F hGlb hgspos hTL hCEG hμ N hs
    rw [← hCP2] at h1
    have h2 := hP0B (uNode (F.step N) n + F.step N / 2) ⟨by linarith, by linarith⟩
    have h3 : CP2 * F.step N ^ 2 ≤ CP2 := by
      have : F.step N ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have := abs_le_of_close h1 h2
    linarith
  · intro n hn hnR
    obtain ⟨hu0, huc⟩ := node_facts hh hn hnR
    have e : uNode (F.step N) (n + 1) = uNode (F.step N) n + F.step N := by unfold uNode; push_cast; ring
    have := hgL (uNode (F.step N) n) ⟨by linarith, by linarith⟩ (uNode (F.step N) n + F.step N)
      ⟨by linarith, by linarith⟩
    rw [e]
    rwa [show uNode (F.step N) n + F.step N - uNode (F.step N) n = F.step N by ring, abs_of_pos hh] at this
  · intro n hn hnR i j
    obtain ⟨hu0, huc⟩ := node_facts hh hn hnR
    exact ((hPi _ ⟨by linarith, by linarith⟩ _ hh hhδ i j).1).trans (le_max_left _ _)
  · intro n hn hnR i j
    obtain ⟨hu0, huc⟩ := node_facts (c := c) hh hn (by omega : n < weberNR c (F.step N))
    have e : uNode (F.step N) (n + 1) = uNode (F.step N) n + F.step N := by unfold uNode; push_cast; ring
    rw [e]
    exact ((hPi _ ⟨by linarith, by linarith⟩ _ hh hhδ i j).2.2.1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
  · intro n hn hnR α
    obtain ⟨hu0, huc⟩ := node_facts hh hn hnR
    have e : uNode (F.step N) (n + 1) = uNode (F.step N) n + F.step N := by unfold uNode; push_cast; ring
    rw [e, show (1 + 2 : ℕ) = 3 from rfl]
    refine rowreg_bullet5 F μ X N hh hhδ hcT hhσ hu0 huc hBg hgB hgL hPi hrow
      (fun u hu => bulkQQ0_eq hK hhyp hreg hband hgeom hoverlap hμ hX hu) ?_ ?_ ?_ ?_ α
    · intro s hs
      refine (weberPP_close F hGlb hgspos hTL hCEG hμ N hs).trans ?_
      rw [← hCP2, hE2c]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · intro u hu
      refine (weberQQ_close F hCEB hμ N X ⟨hu.1, hu.2.trans hTL.le⟩).trans ?_
      rw [hE2c]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    · intro s hs hsT
      refine (hCPs μ hμ N hhδ0 s hs hsT).trans ?_
      rw [hE3c]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · intro u hu huT
      refine (hCQ μ hμ N hh1 X u ⟨hu, by linarith⟩ ⟨by linarith, by linarith⟩).trans ?_
      rw [hE3c]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.rowreg_bullet5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rowreg_bullet5

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulk_rowreg_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulk_rowreg_explicit

end FormalResearch.JacobiEigenvectors.Charts
