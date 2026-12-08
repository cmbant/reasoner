module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSoftSeamD

/-!
# Paper J, Theorem B, proof of `thm:B`, "Soft seam": the inputs of `lem:thb-seams` (soft case)

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, proof of `thm:B` (`sec:thb-proof`), paragraph **Soft seam**; it discharges the soft seam hypotheses
`hd1`, `hd2`, `hu1`, `hu2`, `hd` of `thb_seams_soft_final` (`ThbSeams.lean`, `lem:thb-seams`, `eq:thb-seam-weights`) from the soft charts, in the way `ThbBulkSeam.lean`
does for the bulk.  The mathematics is split over the modules `ThbSoftSeamAux` (real lemmas), `ThbSoftSeamCore` (label, `hd1`, envelopes, one corrected step),
`ThbSoftSeamU` (`hu1`, `hu2`), `ThbSoftSeamD` (`hd2`, the premise `SoftMirrorCorr`); this module proves `hd` and assembles.
Claim class: **proved under the explicit premise `SoftMirrorCorr`** (`ThbSoftSeamD.lean`); nothing else beyond the chart hypotheses of the statements
(`ParabolicCylinderFacts`, `1 ≤ m`, `SoftMirror`, `StdAssump`).

## Statements formalised

* `softSeam_hd_of_entries`: `‖d_{r}‖₂ + ‖d_{r+1}‖₂ ≤ 2 C √(2 √L) h^m` from the entry bound `C h^m h^{1/4} p_k^{-1/4}` (`sum_inv_sqrt_le`).
* `softSeam_inputs`: for `p ∈ P`, `N ≥ max N₀`, `h = step N ≤ h₀`, an eigen-system `(Xs, Um)`, a block `S` of columns with `|X_k - X_s^+| ≤ δ₀`, seams `r : σ → Fin N` with
  `|u_{r s} - u_c| ≤ h/2`, `d0 s k = softSeamD … (r s)`, `d1 s k = softSeamD … (r s + 1)`, `p_k = 1 + k`, `near j := |X_j - X_s^+| ≤ δ₀`: the five hypotheses
  `hd1`, `hd2`, `hd`, `hu1`, `hu2` hold with constants `C_{d1}, C_{d2}, C_d, C_{u1}, C_{u2}, h₀` depending only on the charts.
* `thb_seams_soft_of_charts`: `thb_seams_soft_final` with these inputs plugged in (weights `IsFwdOrRev` forward).

## Remaining hypotheses and scope

* `SoftMirrorCorr CL CR` (mirror correctors; see `ThbSoftSeamD.lean`): used only by `hd2`.
* The far separation `hfar`, the local residual `hR`, `hR0`, the bond bound `ha`, the column norms and the gaps stay hypotheses of `thb_seams_soft_of_charts`, as in `thb_seams_bulk_of_charts`.
* Upper soft edge only (forward weights `p_k = 1 + k`); the lower edge follows in the paper by spectral reversal and the staggered row gauge (reverse weights), not formalised here.
* The seams are arbitrary rows within `h/2` of `u_c` (the paper's `r = n_c = nearestRow h u_c` is one); `near` uses the chart threshold `δ₀` (the paper's "slightly enlarged soft interval"
  is the paper's way of saying `δ₀` is the chart threshold).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts
  FormalResearch.JacobiEigenvectors.TheoremA
open scoped Classical Matrix.Norms.L2Operator
open Matrix FormalResearch.MatrixAnalysis

variable {Par : Type*} [TopologicalSpace Par]

section Hd

/-- **The block norm `hd`** (the paper: "`‖d_i‖₂ ≤ C h^m` since `h^{1/2} ∑_{k ≤ N} (1+k)^{-1/2} ≤ C`"): a block `S ⊆ Fin (N+1)` of columns with entries
`|a_k| + |b_k| ≤ C h^m h^{1/4} p_k^{-1/4}`, `p_k = 1 + k`, has `‖a‖₂ + ‖b‖₂ ≤ 2 C √(2 √L) h^m` for `h (N+1) = L` (`sum_inv_sqrt_le`). -/
theorem softSeam_hd_of_entries {N : ℕ} {S : Finset (Fin (N + 1))} (a b : S → ℝ) (C h L : ℝ) (m : ℕ) (hh : 0 < h)
    (hC : 0 ≤ C) (hL : h * ((N : ℝ) + 1) = L)
    (hab : ∀ k : S, |a k| + |b k| ≤
      C * (h ^ m * h ^ (1 / 4 : ℝ) * (((1 + ((k : Fin (N + 1)) : ℕ) : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)))) :
    Real.sqrt (∑ k, a k ^ 2) + Real.sqrt (∑ k, b k ^ 2) ≤ 2 * C * Real.sqrt (2 * Real.sqrt L) * h ^ m := by
  have hL0 : 0 ≤ L := by rw [← hL]; positivity
  have hy : 0 < h ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hh _
  have hwsum : ∑ k : S, (1 + (((k : Fin (N + 1)) : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := by
    have e1 : ∑ k : S, (1 + (((k : Fin (N + 1)) : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) =
        ∑ j ∈ S, (1 + ((j : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      Finset.sum_coe_sort S (fun j : Fin (N + 1) => (1 + ((j : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)))
    have e2 : ∑ j ∈ S, (1 + ((j : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
        ∑ j : Fin (N + 1), (1 + ((j : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun j _ _ => Real.rpow_nonneg (by positivity) _)
    have e3 : ∑ j : Fin (N + 1), (1 + ((j : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) =
        ∑ i ∈ Finset.range (N + 1), (1 + (i : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => (1 + (i : ℝ)) ^ (-(1 / 2 : ℝ))) (N + 1)
    have e4 := sum_inv_sqrt_le (N + 1)
    push_cast at e4
    linarith only [e1, e2, e3, e4]
  have key : ∀ c : S → ℝ, (∀ k : S, |c k| ≤
      C * (h ^ m * h ^ (1 / 4 : ℝ) * (((1 + ((k : Fin (N + 1)) : ℕ) : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)))) →
      Real.sqrt (∑ k, c k ^ 2) ≤ C * Real.sqrt (2 * Real.sqrt L) * h ^ m := by
    intro c hc
    have hq : ∀ k : S, ((((1 + ((k : Fin (N + 1)) : ℕ) : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ))) ^ 2 =
        (1 + (((k : Fin (N + 1)) : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      intro k
      have hx : (0 : ℝ) ≤ 1 + (((k : Fin (N + 1)) : ℕ) : ℝ) := by positivity
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
    have h1 : ∑ k, c k ^ 2 ≤ (C * h ^ m * h ^ (1 / 4 : ℝ)) ^ 2 * (2 * Real.sqrt ((N : ℝ) + 1)) := by
      calc ∑ k, c k ^ 2 ≤ ∑ k : S, (C * h ^ m * h ^ (1 / 4 : ℝ)) ^ 2 *
            (1 + (((k : Fin (N + 1)) : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← sq_abs (c k), ← hq k, ← mul_pow]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            have := hc k
            calc |c k| ≤ _ := this
              _ = _ := by ring
        _ = (C * h ^ m * h ^ (1 / 4 : ℝ)) ^ 2 * ∑ k : S, (1 + (((k : Fin (N + 1)) : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hwsum (sq_nonneg _)
    have e5 : (h ^ (1 / 4 : ℝ)) ^ 2 * Real.sqrt ((N : ℝ) + 1) = Real.sqrt L := by
      rw [rpow_quarter_sq hh, ← hL, Real.sqrt_mul hh.le, Real.sqrt_eq_rpow h]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc ∑ k, c k ^ 2 ≤ (C * h ^ m * h ^ (1 / 4 : ℝ)) ^ 2 * (2 * Real.sqrt ((N : ℝ) + 1)) := h1
      _ = (C * h ^ m) ^ 2 * (2 * ((h ^ (1 / 4 : ℝ)) ^ 2 * Real.sqrt ((N : ℝ) + 1))) := by ring
      _ = (C * Real.sqrt (2 * Real.sqrt L) * h ^ m) ^ 2 := by
          rw [e5, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have ha := key a fun k => (le_add_of_nonneg_right (abs_nonneg _)).trans (hab k)
  have hb := key b fun k => (le_add_of_nonneg_left (abs_nonneg _)).trans (hab k)
  linarith

end Hd

section Inputs

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : SoftEdgeChart Fz P m q U V (fun _ => 1)) (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1))

/-- **The soft-seam hypotheses of `lem:thb-seams`** (`thb_seams_soft_final`: `hd1`, `hd2`, `hu1`, `hu2`, `hd`) from the charts: constants `C_{u1}, C_{u2}, C_{d1}, C_{d2}, C_d, h_0`
independent of `N`, `p ∈ P`, the block `S`, the seam family and the columns.  For the upper soft edge, weights `p_k = 1 + k`, seams `r : σ → Fin N` with `|u_{r s} - u_c| ≤ h/2`
(for instance `r s = nearestRow h u_c`), a block `S` of columns with `|X_k - X_s^+| ≤ δ₀`, `d0 s k = d_{r s, k}`, `d1 s k = d_{r s + 1, k}` (`softSeamD`),
`near j := |X_j - X_s^+| ≤ δ₀`, and `h = Fz.step N`: the five hypotheses hold. -/
theorem softSeam_inputs {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (hm : 1 ≤ m) (hM : SoftMirror CL CR)
    (hMC : SoftMirrorCorr CL CR) {r0 : ℕ} (hr0 : StdAssump Fz P (q / 2) r0) :
    ∃ Cu1 Cu2 Cd1 Cd2 Cd h0 : ℝ, 0 ≤ Cu1 ∧ 0 ≤ Cu2 ∧ 0 ≤ Cd1 ∧ 0 ≤ Cd2 ∧ 0 ≤ Cd ∧ 0 < h0 ∧
      ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
      ∀ (S : Finset (Fin (N + 1))), (∀ k ∈ S, |Xs k - Fz.bandHi p| ≤ CL.δ0) →
      ∀ (σ : Type) (r : σ → Fin N), (∀ s, |uNode (Fz.step N) ((r s : ℕ) : ℤ) - CL.uc p| ≤ Fz.step N / 2) →
        (∀ s (k : S), |softSeamD CL CR p (Xs k) N ((r s : ℕ) : ℤ)| + |softSeamD CL CR p (Xs k) N (((r s : ℕ) : ℤ) + 1)| ≤
            Cd1 * (Fz.step N ^ m * Fz.step N ^ (1 / 4 : ℝ) * (((1 + ((k : Fin (N + 1)) : ℕ) : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)))) ∧
        (∀ s (k : S), |softSeamD CL CR p (Xs k) N (((r s : ℕ) : ℤ) + 1) - softSeamD CL CR p (Xs k) N ((r s : ℕ) : ℤ)| ≤
            Cd2 * (Fz.step N ^ m * Fz.step N ^ (3 / 4 : ℝ) * (((1 + ((k : Fin (N + 1)) : ℕ) : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) ∧
        (∀ s, Real.sqrt (∑ k : S, softSeamD CL CR p (Xs k) N ((r s : ℕ) : ℤ) ^ 2) +
            Real.sqrt (∑ k : S, softSeamD CL CR p (Xs k) N (((r s : ℕ) : ℤ) + 1) ^ 2) ≤ Cd * Fz.step N ^ m) ∧
        (∀ s (j : Fin (N + 1)), |Xs j - Fz.bandHi p| ≤ CL.δ0 →
            |Um (r s).castSucc j| + |Um (r s).succ j| ≤
              Cu1 * (Fz.step N ^ (1 / 4 : ℝ) * (((1 + (j : ℕ) : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)))) ∧
        (∀ s (j : Fin (N + 1)), |Xs j - Fz.bandHi p| ≤ CL.δ0 →
            |Um (r s).succ j - Um (r s).castSucc j| ≤
              Cu2 * (Fz.step N ^ (3 / 4 : ℝ) * (((1 + (j : ℕ) : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) := by
  obtain ⟨Cd1, h1, hCd1, hh1, Hd1⟩ := softSeam_d1 CL CR hf hm hM hr0
  obtain ⟨Cd2, h2, hCd2, hh2, Hd2⟩ := softSeam_d2 CL CR hf hm hM hMC hr0
  obtain ⟨Cu1, Cu2, h3, hCu1, hCu2, hh3, Hu⟩ := softSeam_U CL CR hf hm hM hr0
  refine ⟨Cu1, Cu2, Cd1, Cd2, 2 * Cd1 * Real.sqrt (2 * Real.sqrt Fz.L), min h1 (min h2 h3), hCu1, hCu2, hCd1, hCd2,
    by positivity, lt_min hh1 (lt_min hh2 hh3), ?_⟩
  intro p hp N hN hs Xs Um hE S hS σ r hr
  have hst : 0 < Fz.step N := SoftEdgeChart.step_pos (F := Fz) N
  have s1 : Fz.step N ≤ h1 := hs.trans (min_le_left _ _)
  have s2 : Fz.step N ≤ h2 := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s3 : Fz.step N ≤ h3 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrows : ∀ s, ((r s : ℕ) : ℤ) ∈ rowsOf N ∧ ((r s : ℕ) : ℤ) + 1 ∈ rowsOf N := by
    intro s
    have := (r s).2
    unfold rowsOf
    refine ⟨Finset.mem_Icc.2 ⟨by positivity, by omega⟩, Finset.mem_Icc.2 ⟨by positivity, by omega⟩⟩
  have hd1 : ∀ s (k : S), |softSeamD CL CR p (Xs k) N ((r s : ℕ) : ℤ)| +
      |softSeamD CL CR p (Xs k) N (((r s : ℕ) : ℤ) + 1)| ≤
        Cd1 * (Fz.step N ^ m * Fz.step N ^ (1 / 4 : ℝ) * (((1 + ((k : Fin (N + 1)) : ℕ) : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ))) :=
    fun s k => Hd1 p hp N hN s1 Xs Um hE k (hS k k.2) _ (hr s)
  refine ⟨hd1, fun s k => ?_, fun s => ?_, fun s j hj => ?_, fun s j hj => ?_⟩
  · exact Hd2 p hp N hN s2 Xs Um hE k (hS k k.2) _ (hr s)
  · exact softSeam_hd_of_entries _ _ Cd1 (Fz.step N) Fz.L m hst hCd1 (step_mul_succ Fz N) (fun k => hd1 s k)
  · have := (Hu p hp N hN s3 Xs Um hE j hj _ (hr s) (hrows s).1 (hrows s).2).1
    rw [eigVec_castSucc, eigVec_succ] at this
    exact this
  · have := (Hu p hp N hN s3 Xs Um hE j hj _ (hr s) (hrows s).1 (hrows s).2).2
    rw [eigVec_castSucc, eigVec_succ] at this
    exact this

/-- **`thb_seams_soft_final` from the charts** (`lem:thb-seams`, soft case, with the five seam hypotheses `hd`, `hd1`, `hd2`, `hu1`, `hu2` discharged by `softSeam_inputs`):
the constants `C_{u1}, C_{u2}, C_{d1}, C_{d2}, C_d, h_0` come from the charts alone, the weights are `p_k = 1 + k` (`IsFwdOrRev`, upper soft edge), `near j := |X_j - X_s^+| ≤ δ₀`,
`d0 s k = d_{r s, k}`, `d1 s k = d_{r s + 1, k}` (`softSeamD`), and the seams are any `r : σ → Fin N` with `|u_{r s} - u_c| ≤ h/2` (e.g. `nearestRow h u_c`).  The remaining
hypotheses are those of `thb_seams_soft_final` (the local residual `hR`, `hR0`, the bond bound `ha`, the column norms `hcol`, the gaps `hX`, the closeness `hhat`, the far separation
`hfar`, smallness).  The only chart-side premise beyond the bulk case is `SoftMirrorCorr` (mirror correctors; used by the `d`-difference bound). -/
theorem thb_seams_soft_of_charts {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (hm : 1 ≤ m) (hM : SoftMirror CL CR)
    (hMC : SoftMirrorCorr CL CR) {r0 : ℕ} (hr0 : StdAssump Fz P (q / 2) r0) {c : ℝ} (hc : 0 < c) :
    ∃ Cu1 Cu2 Cd1 Cd2 Cd h0 : ℝ, 0 ≤ Cu1 ∧ 0 ≤ Cu2 ∧ 0 ≤ Cd1 ∧ 0 ≤ Cd2 ∧ 0 ≤ Cd ∧ 0 < h0 ∧
      ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
      (∀ j : Fin N, c * Fz.step N ≤ Xs j.castSucc - Xs j.succ) →
      ∀ (S : Finset (Fin (N + 1))), (∀ k ∈ S, |Xs k - Fz.bandHi p| ≤ CL.δ0) → ∀ (Xh : S → ℝ),
      (∀ k : S, |Xh k - Xs k| ≤ c * Fz.step N / 4) →
      ∀ (σ : Type) [Fintype σ] (r : σ → Fin N),
        (∀ s, |uNode (Fz.step N) ((r s : ℕ) : ℤ) - CL.uc p| ≤ Fz.step N / 2) →
      ∀ (G R0 : Matrix (Fin (N + 1)) S ℝ) (a : σ → ℝ),
        Fz.jacobiMat p N * G - G * Matrix.diagonal Xh = R0 + ∑ s, seamMat (r s) (a s)
          (fun k : S => softSeamD CL CR p (Xs k) N ((r s : ℕ) : ℤ))
          (fun k : S => softSeamD CL CR p (Xs k) N (((r s : ℕ) : ℤ) + 1)) →
      ∀ {C0 Ca cs Cg : ℝ}, 0 ≤ Ca → 0 < cs → 0 ≤ Cg → (∀ k : S, √(∑ i, G i k ^ 2) ≤ Cg) →
        ‖R0‖ ≤ C0 * Fz.step N ^ (m + 1) * (1 + ‖G‖) → (∀ s, |a s| ≤ Ca) →
        (∀ j, ¬ (|Xs j - Fz.bandHi p| ≤ CL.δ0) → ∀ k : S, cs ≤ |Xs j - Xh k|) →
        (thbCf * C0 / c + Fintype.card σ * (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c) + Cd / cs))) *
          Fz.step N ^ m ≤ 1 / 2 →
        ‖G‖ ≤ 2 * Cg + 1 ∧ ‖Umᵀ * G - matchDiag (Umᵀ * G)‖ ≤
          (thbCf * C0 / c + Fintype.card σ * (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c) + Cd / cs))) *
            Fz.step N ^ m * (2 * Cg + 2) := by
  obtain ⟨Cu1, Cu2, Cd1, Cd2, Cd, h0, hCu1, hCu2, hCd1, hCd2, hCd, hh0, H⟩ := softSeam_inputs CL CR hf hm hM hMC hr0
  refine ⟨Cu1, Cu2, Cd1, Cd2, Cd, h0, hCu1, hCu2, hCd1, hCd2, hCd, hh0, ?_⟩
  intro p hp N hN hs Xs Um hE hX S hS Xh hhat σ _ r hr G R0 a hR C0 Ca cs Cg hCa hcs hCg hcol hR0 ha hfar hsmall
  have hst : 0 < Fz.step N := SoftEdgeChart.step_pos (F := Fz) N
  obtain ⟨hd1, hd2, hd, hu1, hu2⟩ := H p hp N hN hs Xs Um hE S hS σ r hr
  exact thb_seams_soft_final hc hst m hE.orth hE.eig hX hhat G R0 r a _ _ hR hCa hCd hCu1 hCu2 hCd1 hCd2 hcs hCg hcol hR0 ha
    hd (fun j => |Xs j - Fz.bandHi p| ≤ CL.δ0) hfar (p := fun j : Fin (N + 1) => 1 + (j : ℕ)) (Or.inl fun _ => rfl)
    hd1 hd2 (fun s j hj => hu1 s j hj) (fun s j hj => hu2 s j hj) hsmall

end Inputs

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softSeam_hd_of_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.softSeam_hd_of_entries

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softSeam_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.softSeam_inputs

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_soft_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_soft_of_charts

end FormalResearch.JacobiEigenvectors.TheoremB
