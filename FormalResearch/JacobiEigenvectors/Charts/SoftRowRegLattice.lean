module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftRowRegModel
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgePCDefect

/-!
# Paper J, charts (soft row regularity): lattice defect rows versus the model rows

Source: `thmB.tex` *Local residual*, `eq:cha-defect-odd`, `thm:cha-PC`.

`soft_lat_diff`: for the lattice symbols `pcPP F μ N`, `weberQQ F μ N X` of the soft PC patch, the lattice defect row at a collar
node differs from the model row `pcRowM` (symbols `P₀ + h² P₂`, `Q₀ + h² Q₂`) by `O(h⁴)`: the interior symbols have `O(h⁴)`
remainders (`pcPP_taylor2_err`, `(E_K)` with `K = 1`, and the dispersion identity `D.disp`).  Hence the lattice row and its
one-step difference inherit the bounds `O(h²)` and `O(h³)` of the model rows (`soft_row_model`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.Engine
open FormalResearch.JacobiEigenvectors.TheoremA

variable {Par : Type*} [TopologicalSpace Par]

set_option maxHeartbeats 600000 in
/-- **Lattice defect row `=` model row `+ O(h⁴)`** on the collar (module docstring). -/
theorem soft_lat_diff (F : SymbolFamily Par) {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) {r : ℕ} (hEK : EK F K 1 r)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (D : SoftPCCoordC6Data F K η uc) {mu2 : Par → ℝ → ℝ} {δ2 εc Bg Bp : ℝ} (hδ2_le0 : δ2 ≤ D.δ0)
    (hεc : 0 < εc) (hεcD : εc ≤ D.ε / 2) (hBg : 0 ≤ Bg) (hBp : 0 ≤ Bp) :
    ∃ Cd h1 : ℝ, 0 ≤ Cd ∧ 0 < h1 ∧ ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ X : ℝ, ∀ N : ℕ, F.step N < h1 →
      (∀ x ∈ Icc (-2 * η - εc) (2 * η + εc), |pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x| ≤ Bg) →
      (∀ x ∈ Icc (-2 * η - εc) (2 * η + εc), ∀ i j : Fin 2,
        |pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) x (F.step N) i j| ≤ Bp ∧
        |pcPiM (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) x (F.step N) i j| ≤ Bp) →
      F.bandHi μ - X = α →
      ∀ ux ∈ Icc (-2 * η) (2 * η), ∀ i : Fin 2,
        |defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
            (fun x _ => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x) (fun _ _ => 0)
            (pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)))
            (pcPiM (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α))) ux (F.step N) i -
          pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ ux (F.step N) i| ≤
          Cd * F.step N ^ 3 := by
  have hR6 : PrincipalReg F K 6 := principalReg_mono (EK.one_reg hEK).1 (by norm_num)
  have hR2 : PrincipalReg F K 2 := principalReg_mono hR6 (by norm_num)
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  obtain ⟨CP, h0P, hCP0, hh0P, hPP_err⟩ := pcPP_taylor2_err F hK hH hEK hη D.hε uc huc_cont D.uc_eps
  obtain ⟨CR, hCR⟩ := hEK.rem
  set CR' : ℝ := max CR 0 with hCR'
  have hCR'0 : 0 ≤ CR' := le_max_right _ _
  refine ⟨2 * CP * Bg * Bp + CR' * Bg, min h0P (εc / 2), by positivity, lt_min hh0P (by positivity), ?_⟩
  intro μ hμ α hα X N hN hg hPi hαX ux hux i
  set h := F.step N with hhdef
  have hh : 0 < h := FormalResearch.JB.stepSize_pos F.L_pos N
  have hh0P' : h ≤ h0P := (hN.trans_le (min_le_left _ _)).le
  have hhε : h ≤ εc / 2 := (hN.trans_le (min_le_right _ _)).le
  have hux_th : ux ∈ Icc (-2 * η - εc) (2 * η + εc) := ⟨by linarith [hux.1], by linarith [hux.2]⟩
  have huxp_th : ux + h ∈ Icc (-2 * η - εc) (2 * η + εc) := ⟨by linarith [hux.1], by linarith [hux.2]⟩
  have huxm_th : ux - h ∈ Icc (-2 * η - εc) (2 * η + εc) := ⟨by linarith [hux.1], by linarith [hux.2]⟩
  have hgp : |pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (ux + h)| ≤ Bg := hg _ huxp_th
  have hgm : |pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (ux - h)| ≤ Bg := hg _ huxm_th
  have hg0 : |pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) ux| ≤ Bg := hg _ hux_th
  have hpp_p := hPP_err μ hμ N hh0P' (ux + h / 2)
    ⟨by linarith [hux.1, D.hε], by linarith [hux.2, D.hε]⟩
  have hpp_m := hPP_err μ hμ N hh0P' (ux - h / 2)
    ⟨by linarith [hux.1, D.hε], by linarith [hux.2, D.hε]⟩
  have hqq_e : |weberQQ F μ N X (uc μ + ux) h -
      pcQQM F uc (D.zeta μ α) (D.mu0 μ α) μ ux h| ≤ CR' * h ^ 3 := by
    have hs_in : uc μ + ux ∈ Icc 0 F.L :=
      ⟨by linarith only [(D.uc_eps μ hμ).1, hux.1, D.hε], by linarith only [(D.uc_eps μ hμ).2, hux.2, D.hε]⟩
    have hrem := (hCR μ hμ N (uc μ + ux) hs_in).2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.mul_zero, pow_zero, one_mul,
      Nat.mul_one, show max (2 * 1 + 1) 2 = 3 from rfl] at hrem
    have hdisp := D.disp μ hμ α (Icc_subset_Icc (by linarith only [hδ2_le0, hα.1, hα.2, D.hδ0]) hδ2_le0 hα) ux hux
    have hq_eq : weberQQ F μ N X (uc μ + ux) h - pcQQM F uc (D.zeta μ α) (D.mu0 μ α) μ ux h =
        -(F.Bh μ h (uc μ + ux) - (F.B 0 μ (uc μ + ux) + h ^ 2 * F.B 2 μ (uc μ + ux))) := by
      simp only [weberQQ, h, ↓reduceIte]
      dsimp only [pcQQM, pcQ2]
      rw [hdisp]
      linarith only [hαX]
    rw [hq_eq, abs_neg]
    exact hrem.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpow : 0 ≤ h ^ 3 := by positivity
  have hPiu := hPi ux hux_th
  have hgp' := hgp
  have t3 : |(weberQQ F μ N X (uc μ + ux) h - pcQQM F uc (D.zeta μ α) (D.mu0 μ α) μ ux h) *
      pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) ux| ≤ CR' * Bg * h ^ 3 := by
    rw [abs_mul]
    calc _ ≤ (CR' * h ^ 3) * Bg := mul_le_mul hqq_e hg0 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have key : ∀ j : Fin 2,
      |(pcPP F μ N (uc μ + (ux + h / 2)) h - pcPPM F uc μ (ux + h / 2) h) *
          (pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (ux + h) *
            pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) ux h 0 j) +
        (pcPP F μ N (uc μ + (ux - h / 2)) h - pcPPM F uc μ (ux - h / 2) h) *
          (pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (ux - h) *
            pcPiM (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) ux h 0 j)| ≤ 2 * CP * Bg * Bp * h ^ 3 := by
    intro j
    have hPj := hPi ux hux_th 0 j
    have t1 : |(pcPP F μ N (uc μ + (ux + h / 2)) h - pcPPM F uc μ (ux + h / 2) h) *
        (pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (ux + h) *
          pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) ux h 0 j)| ≤ CP * Bg * Bp * h ^ 3 := by
      rw [abs_mul, abs_mul]
      calc _ ≤ (CP * h ^ 3) * (Bg * Bp) :=
            mul_le_mul hpp_p (mul_le_mul hgp hPj.1 (abs_nonneg _) hBg) (by positivity) (by positivity)
        _ = _ := by ring
    have t2 : |(pcPP F μ N (uc μ + (ux - h / 2)) h - pcPPM F uc μ (ux - h / 2) h) *
        (pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (ux - h) *
          pcPiM (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) ux h 0 j)| ≤ CP * Bg * Bp * h ^ 3 := by
      rw [abs_mul, abs_mul]
      calc _ ≤ (CP * h ^ 3) * (Bg * Bp) :=
            mul_le_mul hpp_m (mul_le_mul hgm hPj.2 (abs_nonneg _) hBg) (by positivity) (by positivity)
        _ = _ := by ring
    have h12 := abs_add_le
      ((pcPP F μ N (uc μ + (ux + h / 2)) h - pcPPM F uc μ (ux + h / 2) h) *
        (pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (ux + h) * pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) ux h 0 j))
      ((pcPP F μ N (uc μ + (ux - h / 2)) h - pcPPM F uc μ (ux - h / 2) h) *
        (pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (ux - h) * pcPiM (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) ux h 0 j))
    linarith only [h12, t1, t2]
  fin_cases i
  · have e : defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
          (fun x _ => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x) (fun _ _ => 0)
          (pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)))
          (pcPiM (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α))) ux h 0 -
        pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ ux h 0 =
        ((pcPP F μ N (uc μ + (ux + h / 2)) h - pcPPM F uc μ (ux + h / 2) h) *
          (pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (ux + h) *
            pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) ux h 0 0) +
        (pcPP F μ N (uc μ + (ux - h / 2)) h - pcPPM F uc μ (ux - h / 2) h) *
          (pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (ux - h) *
            pcPiM (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) ux h 0 0)) -
        (weberQQ F μ N X (uc μ + ux) h - pcQQM F uc (D.zeta μ α) (D.mu0 μ α) μ ux h) *
          pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) ux := by
      simp only [pcRowM, defectRow, vrow, rowMul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring
    show |defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
          (fun x _ => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x) (fun _ _ => 0)
          (pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)))
          (pcPiM (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α))) ux h 0 -
        pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ ux h 0| ≤ _
    rw [e]
    calc _ ≤ _ := abs_sub _ _
      _ ≤ (2 * CP * Bg * Bp + CR' * Bg) * h ^ 3 := by linarith only [key 0, t3]
  · have e : defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
          (fun x _ => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x) (fun _ _ => 0)
          (pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)))
          (pcPiM (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α))) ux h 1 -
        pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ ux h 1 =
        ((pcPP F μ N (uc μ + (ux + h / 2)) h - pcPPM F uc μ (ux + h / 2) h) *
          (pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (ux + h) *
            pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) ux h 0 1) +
        (pcPP F μ N (uc μ + (ux - h / 2)) h - pcPPM F uc μ (ux - h / 2) h) *
          (pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (ux - h) *
            pcPiM (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) ux h 0 1)) := by
      simp only [pcRowM, defectRow, vrow, rowMul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring
    show |defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
          (fun x _ => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x) (fun _ _ => 0)
          (pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)))
          (pcPiM (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α))) ux h 1 -
        pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ ux h 1| ≤ _
    rw [e]
    have hnn : 0 ≤ CR' * Bg * h ^ 3 := by positivity
    linarith only [key 1, hnn]

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.soft_lat_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms soft_lat_diff

end FormalResearch.JacobiEigenvectors.Charts
