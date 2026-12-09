module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgePCModel

/-!
# Paper J, charts (Phase III, soft S3a-ii): PC lattice defect on patches 2--3

Source: `charts.tex` `thm:cha-PC`, `eq:cha-defect-odd`; `app_engine.tex` (`app:cha-PC`).

* `pc_lattice_defect`: combines `pc_model_uniform` and `pcPP_taylor2_err` (`Charts/SoftEdgePCModel.lean`)
  with the `O(h⁴)` diagonal remainder from `EK F K 1 r` to discharge all five `softChain` defect fields
  (`cas_lb`, `defect0`, `defect1`, `A_bd`, `B_bd`) on patches 2--3 (`j₁ .. N_R`) with `ρ = ρ̃ = softRho`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.Engine
open FormalResearch.JacobiEigenvectors.TheoremA

/-- **PC lattice defect on patches 2--3** (`thm:cha-PC`, `eq:cha-defect-odd`):
restores the `O(h⁴)` lattice remainders of `pcPP` and `weberQQ` from `EK F K 1 r` on top of
`pc_model_uniform` (`Charts/SoftEdgePCModel.lean`), discharging all five `softChain` defect fields
(`cas_lb`, `defect0`, `defect1`, `A_bd`, `B_bd`) on patches 2--3 together with the `SoftLeadCorrInputs`
bounds for `g0PC`. -/
theorem pc_lattice_defect {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) {r : ℕ} (hEK : EK F K 1 r)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (D : SoftPCCoordC6Data F K η uc) :
    ∃ (δ2 Cmu2 cmPC KDPC KAPC gm Lg : ℝ) (N1 : ℕ) (mu2 : Par → ℝ → ℝ),
      0 < δ2 ∧ δ2 ≤ D.δ0 ∧ δ2 ≤ 1 / (4 * D.Cmu0 * D.dp ^ 2) ∧ 0 ≤ Cmu2 ∧ 0 < cmPC ∧ 0 ≤ KDPC ∧ 0 ≤ KAPC ∧ 0 < gm ∧ 0 ≤ Lg ∧
      (∀ μ ∈ K, ∀ α, |α| ≤ δ2 → |mu2 μ α| ≤ Cmu2) ∧
      ContinuousOn (fun p : Par × ℝ => mu2 p.1 p.2) (K ×ˢ Icc (-δ2) δ2) ∧
      (let g0PC := fun μ α x => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x
       let muS := fun r μ α => if r = 0 then D.mu0 μ α else if r = 1 then mu2 μ α else 0
       (∀ μ ∈ K, ∀ α, |α| ≤ δ2 → ∀ x, |x| ≤ 2 * η → gm ≤ g0PC μ α x) ∧
       (∀ μ ∈ K, ∀ α, |α| ≤ δ2 → ∀ x y, |x| ≤ 2 * η → |y| ≤ 2 * η → |g0PC μ α x - g0PC μ α y| ≤ Lg * |x - y|) ∧
       (∀ μ ∈ K, ∀ x, |x| ≤ 2 * η → ContinuousOn (fun α => g0PC μ α x) {α | |α| ≤ δ2}) ∧
       (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ2 → ∀ N ≥ N1,
         let h := F.step N
         let α := F.bandHi μ - X
         let j1 := weberNR (uc μ - η) h
         let nr := weberNR (uc μ + 2 * η) h
         let μh := muEvenPoly (fun r => muS r μ α) 2
         (∀ j ∈ Finset.Icc j1 nr,
           cmPC ≤ |Fcas (pcPP F μ N) (fun u _ => g0PC μ α (u - uc μ)) (fun _ _ => 0)
             (pcPiM (fun u => D.zeta μ α (u - uc μ)) μh) (sNode h j) h|) ∧
         (∀ k ∈ Finset.Icc (j1 + 1) (nr - 1),
           |defectRow (pcPP F μ N) (weberQQ F μ N X) (fun u _ => g0PC μ α (u - uc μ)) (fun _ _ => 0)
             (pcPiP (fun u => D.zeta μ α (u - uc μ)) μh) (pcPiM (fun u => D.zeta μ α (u - uc μ)) μh)
             (uNode h k) h 0| ≤ KDPC * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k ∧
           |defectRow (pcPP F μ N) (weberQQ F μ N X) (fun u _ => g0PC μ α (u - uc μ)) (fun _ _ => 0)
             (pcPiP (fun u => D.zeta μ α (u - uc μ)) μh) (pcPiM (fun u => D.zeta μ α (u - uc μ)) μh)
             (uNode h k) h 1| ≤ KDPC * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k) ∧
         (∀ k ∈ Finset.Icc j1 nr, |g0PC μ α (uNode h k - uc μ)| ≤ KAPC))) := by
  have hR6 : PrincipalReg F K 6 := principalReg_mono (EK.one_reg hEK).1 (by norm_num)
  have hR2 : PrincipalReg F K 2 := principalReg_mono hR6 (by norm_num)
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  obtain ⟨δ2, εc, Cmu2, Bg0, gm, Lg, Bp, δp, Ccas_m, δcas, Cdef1_m, δdef1, Cdef0_rem, δdef0, C_A2_rho, mu2,
      hδ2, hδ2_le0, hδ2_μ, hεc, hεc_le, hCmu2, hBg0_nn, hgm_pos, hLg_nn, hδp, hδcas, hδdef1, hδdef0, hC_A2_nn,
      hmu2_bd, hmu2_cont, hg0_bd, hg0_lip, hg0_contA, hPi_bd, hcas_m_bd, hdef1_m_bd, hdef0_m_bd⟩ :=
    pc_model_uniform F hK hH hEK hη uc huc_spec D
  obtain ⟨CP, h0P, hCP0, hh0P, hPP_err⟩ := pcPP_taylor2_err F hK hH hEK hη D.hε uc huc_cont D.uc_eps
  obtain ⟨CR, hCR⟩ := hEK.rem
  set CR' : ℝ := max CR 0
  set Bp' : ℝ := max Bp 0
  set Ccas_m' : ℝ := max Ccas_m 0
  set Cdef1_m' : ℝ := max Cdef1_m 0
  set Cdef0_rem' : ℝ := max Cdef0_rem 0
  set Ccas_tot : ℝ := CP * Bg0 ^ 2 * Bp' * F.L ^ 2 + Ccas_m'
  set h_thresh : ℝ := min (min (min 1 F.L) (min h0P (min (η / 2) (εc / 2))))
    (min (min (δp / 2) (δcas / 2)) (min (min (δdef1 / 2) (δdef0 / 2)) (Real.sqrt (1 / (2 * (Ccas_tot + 1))))))
  have hL_pos : 0 < F.L := F.L_pos
  have hh_thresh : 0 < h_thresh := by
    have : 0 < Real.sqrt (1 / (2 * (Ccas_tot + 1))) := Real.sqrt_pos.mpr (by positivity)
    positivity
  obtain ⟨N1, hN1⟩ := exists_step_le F hh_thresh
  set KDPC : ℝ := C_A2_rho * (1 + 4 * Cmu2) + Cdef0_rem' + Cdef1_m' + (2 * CP * Bg0 * Bp' + CR' * Bg0) * F.L
  set g0PC : Par → ℝ → ℝ → ℝ := fun μ α x => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x
  set muS_f : ℕ → Par → ℝ → ℝ := fun r μ α => if r = 0 then D.mu0 μ α else if r = 1 then mu2 μ α else 0
  refine ⟨δ2, Cmu2, 1 / 2, KDPC, Bg0, gm, Lg, N1, mu2,
    hδ2, hδ2_le0, hδ2_μ, hCmu2, by norm_num, by positivity, hBg0_nn, hgm_pos, hLg_nn,
    hmu2_bd, hmu2_cont,
    fun μ hμ α hα x hx => (hg0_bd μ hμ α (abs_le.mp hα) x ⟨by linarith [(abs_le.mp hx).1, hεc], by linarith [(abs_le.mp hx).2, hεc]⟩).1,
    hg0_lip, hg0_contA, ?_⟩
  intro μ hμ X hX N hN
  set h := F.step N
  set α := F.bandHi μ - X
  set j1 := weberNR (uc μ - η) h
  set nr := weberNR (uc μ + 2 * η) h
  set μh := muEvenPoly (fun r => muS_f r μ α) 2
  have hh : 0 < h := FormalResearch.JB.stepSize_pos F.L_pos N
  have hle_th : h ≤ h_thresh := hN1 N hN
  have hh1 : h ≤ 1 := hle_th.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hhL : h ≤ F.L := hle_th.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hh0P' : h ≤ h0P := hle_th.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hhη : h ≤ η / 2 := hle_th.trans (((min_le_left _ _).trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hhεc : h ≤ εc / 2 := hle_th.trans (((min_le_left _ _).trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hhδp : |h| < δp := by rw [abs_of_pos hh]; linarith [hle_th.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))]
  have hhδcas : |h| < δcas := by rw [abs_of_pos hh]; linarith [hle_th.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))]
  have hhδdef1 : |h| < δdef1 := by rw [abs_of_pos hh]; linarith [hle_th.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _))]
  have hhδdef0 : |h| < δdef0 := by rw [abs_of_pos hh]; linarith [hle_th.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _))]
  have hh_cas : Ccas_tot * h ^ 2 ≤ 1 / 2 := by
    have h1 : h ≤ Real.sqrt (1 / (2 * (Ccas_tot + 1))) :=
      hle_th.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have h2 : h ^ 2 ≤ 1 / (2 * (Ccas_tot + 1)) := by
      calc h ^ 2 ≤ (Real.sqrt (1 / (2 * (Ccas_tot + 1)))) ^ 2 := pow_le_pow_left₀ hh.le h1 2
        _ = 1 / (2 * (Ccas_tot + 1)) := Real.sq_sqrt (by positivity)
    have hpos : (0 : ℝ) < 2 * (Ccas_tot + 1) := by positivity
    have h3 := (le_div_iff₀ hpos).mp h2
    nlinarith only [h3, sq_nonneg h]
  have hα_bd : |α| ≤ δ2 := by dsimp only [α]; rwa [abs_sub_comm]
  have hαI : α ∈ Icc (-δ2) δ2 := abs_le.mp hα_bd
  have hμh_eq : μh = fun t => D.mu0 μ α + t ^ 2 * mu2 μ α := by
    funext t; dsimp only [μh]; rw [muEvenPoly_two]; simp [muS_f]
  have hu_j1_gt : uc μ - η - h < uNode h j1 := by
    have h1 : uc μ - η < uNode h (j1 + 1) := lt_uNode_weberNR_succ hh
    have h2 : uNode h (j1 + 1) = uNode h j1 + h := by unfold uNode; push_cast; ring
    linarith only [h1, h2]
  have hu_nr_le : uNode h nr ≤ uc μ + 2 * η := uNode_weberNR_le hh
  let ppM : ℝ → ℝ → ℝ := fun x t => pcP0 F uc μ x + t ^ 2 * pcP2 F uc μ x
  let qqM : ℝ → ℝ → ℝ := fun x t => pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x + t ^ 2 * pcQ2 F uc μ x
  let μhM : ℝ → ℝ := fun t => D.mu0 μ α + t ^ 2 * mu2 μ α
  refine ⟨?_, ?_, ?_⟩
  · -- `cas_lb` on `j ∈ [j1, nr]`
    intro j hj
    have hj1 : j1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjnr : j ≤ nr := (Finset.mem_Icc.mp hj).2
    have hu_j : uNode h j1 ≤ uNode h j := SoftEdgeChart.uNode_mono_le hh.le hj1
    have hu_j_nr : uNode h j ≤ uNode h nr := SoftEdgeChart.uNode_mono_le hh.le hjnr
    have e1 : sNode h j = uNode h j + h / 2 := by unfold sNode uNode; ring
    have e2 : sNode h j + h / 2 = uNode h j + h := by unfold sNode uNode; ring
    set sx := sNode h j - uc μ
    have hs_x : sx ∈ Icc (-2 * η - εc) (2 * η + εc) :=
      ⟨by dsimp only [sx]; linarith only [hu_j1_gt, hu_j, e1, hhη, hη, hεc],
       by dsimp only [sx]; linarith only [hu_j_nr, hu_nr_le, e1, hhεc, hεc]⟩
    have hs_xp : sx + h / 2 ∈ Icc (-2 * η - εc) (2 * η + εc) :=
      ⟨by linarith only [hs_x.1, hh], by dsimp only [sx]; linarith only [hu_j_nr, hu_nr_le, e2, hhεc, hεc]⟩
    have hs_xm : sx - h / 2 ∈ Icc (-2 * η - εc) (2 * η + εc) :=
      ⟨by dsimp only [sx]; linarith only [hu_j1_gt, hu_j, e1, hhη, hη, hεc], by linarith only [hs_x.2, hh]⟩
    change 1 / 2 ≤ |Fcas (pcPP F μ N) (fun u _ => g0PC μ α (u - uc μ)) (fun _ _ => 0)
      (pcPiM (fun u => D.zeta μ α (u - uc μ)) μh) (sNode h j) h|
    rw [Fcas_pc_shift_sub, hμh_eq]
    have hmod := hcas_m_bd μ hμ α hαI sx hs_x h hhδcas
    have hpp_e := hPP_err μ hμ N hh0P' sx ⟨by linarith only [hs_x.1, hεc_le, D.hε], by linarith only [hs_x.2, hεc_le, D.hε]⟩
    have hgp := hg0_bd μ hμ α hαI (sx + h / 2) hs_xp
    have hgm := hg0_bd μ hμ α hαI (sx - h / 2) hs_xm
    have hpm := (hPi_bd μ hμ α hαI (sx + h / 2) hs_xp h hhδp 0 1).2
    have hdiff : |Fcas (fun x h' => pcPP F μ N (uc μ + x) h') (fun x _ => g0PC μ α x) (fun _ _ => 0)
          (pcPiM (D.zeta μ α) μhM) sx h -
        Fcas ppM (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiM (D.zeta μ α) μhM) sx h| ≤
        CP * Bg0 ^ 2 * Bp' * F.L ^ 2 * h ^ 2 := by
      rw [Fcas_g_formula, Fcas_g_formula, ← sub_mul, abs_mul, abs_mul, abs_mul]
      have h1 : |g0PC μ α (sx + h / 2)| ≤ Bg0 := by rw [abs_of_pos (lt_of_lt_of_le hgm_pos hgp.1)]; exact hgp.2
      have h2 : |g0PC μ α (sx - h / 2)| ≤ Bg0 := by rw [abs_of_pos (lt_of_lt_of_le hgm_pos hgm.1)]; exact hgm.2
      have h3 : |pcPiM (D.zeta μ α) μhM (sx + h / 2) h 0 1| ≤ Bp' := hpm.trans (le_max_left _ _)
      have h4 : h ^ 4 ≤ F.L ^ 2 * h ^ 2 := by
        have hsq : h ^ 2 ≤ F.L ^ 2 := pow_le_pow_left₀ hh.le hhL 2
        nlinarith only [hsq, sq_nonneg h]
      calc _ ≤ (CP * h ^ 4) * (Bg0 * (Bg0 * Bp')) :=
            mul_le_mul hpp_e (mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) hBg0_nn)
              (by positivity) hBg0_nn) (by positivity) (by positivity)
        _ = CP * Bg0 ^ 2 * Bp' * h ^ 4 := by ring
        _ ≤ CP * Bg0 ^ 2 * Bp' * (F.L ^ 2 * h ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    have hmod' : |Fcas ppM (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiM (D.zeta μ α) μhM) sx h - (-1)| ≤ Ccas_m' * h ^ 2 := by
      rw [sq_abs] at hmod
      exact hmod.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have htri := abs_sub_le
      (Fcas (fun x h' => pcPP F μ N (uc μ + x) h') (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiM (D.zeta μ α) μhM) sx h)
      (Fcas ppM (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiM (D.zeta μ α) μhM) sx h) (-1)
    have htot : |Fcas (fun x h' => pcPP F μ N (uc μ + x) h') (fun x _ => g0PC μ α x) (fun _ _ => 0)
          (pcPiM (D.zeta μ α) μhM) sx h - (-1)| ≤ 1 / 2 := by
      have : CP * Bg0 ^ 2 * Bp' * F.L ^ 2 * h ^ 2 + Ccas_m' * h ^ 2 = Ccas_tot * h ^ 2 := by dsimp only [Ccas_tot]; ring
      linarith only [htri, hdiff, hmod', this, hh_cas]
    have hneg_le := (abs_le.mp htot).2
    have hle_neg : (1 / 2 : ℝ) ≤ -(Fcas (fun x h' => pcPP F μ N (uc μ + x) h') (fun x _ => g0PC μ α x) (fun _ _ => 0)
          (pcPiM (D.zeta μ α) μhM) sx h) := by linarith only [hneg_le]
    exact hle_neg.trans (neg_le_abs _)
  · -- `defect0` and `defect1` on `k ∈ [j1 + 1, nr - 1]`
    intro k hk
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
    have hgp := hg0_bd μ hμ α hαI (ux + h) ⟨by linarith only [huxp_in.1, hεc], by linarith only [huxp_in.2, hεc]⟩
    have hgm := hg0_bd μ hμ α hαI (ux - h) ⟨by linarith only [huxm_in.1, hεc], by linarith only [huxm_in.2, hεc]⟩
    have hg0 := hg0_bd μ hμ α hαI ux ⟨by linarith only [hux_in.1, hεc], by linarith only [hux_in.2, hεc]⟩
    have hpp_p := hPP_err μ hμ N hh0P' (ux + h / 2) ⟨by linarith only [hux_in.1, hh, D.hε], by linarith only [huxp_in.2, hh, D.hε]⟩
    have hpp_m := hPP_err μ hμ N hh0P' (ux - h / 2) ⟨by linarith only [huxm_in.1, hh, D.hε], by linarith only [hux_in.2, hh, D.hε]⟩
    have hqq_e : |weberQQ F μ N X (uc μ + ux) h - qqM ux h| ≤ CR' * h ^ 4 := by
      have hs_in : uc μ + ux ∈ Icc 0 F.L :=
        ⟨by linarith only [(D.uc_eps μ hμ).1, hux_in.1, D.hε], by linarith only [(D.uc_eps μ hμ).2, hux_in.2, D.hε]⟩
      have hrem := (hCR μ hμ N (uc μ + ux) hs_in).2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.mul_zero, pow_zero, one_mul,
        Nat.mul_one, show 2 * 1 + 2 = 4 from rfl] at hrem
      have hdisp := D.disp μ hμ α (Icc_subset_Icc (by linarith only [hδ2_le0]) hδ2_le0 hαI) ux hux_in
      have hq_eq : weberQQ F μ N X (uc μ + ux) h - qqM ux h =
          -(F.Bh μ h (uc μ + ux) - (F.B 0 μ (uc μ + ux) + h ^ 2 * F.B 2 μ (uc μ + ux))) := by
        simp only [weberQQ, h, ↓reduceIte]
        dsimp only [qqM, pcQ2, α]; linarith only [hdisp]
      rw [hq_eq, abs_neg]
      exact hrem.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hlat_diff : ∀ i : Fin 2,
        |defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
            (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h i -
          defectRow ppM qqM (fun x _ => g0PC μ α x) (fun _ _ => 0)
            (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h i| ≤
        (2 * CP * Bg0 * Bp' + CR' * Bg0) * F.L * h ^ 3 := by
      intro i
      have hPi := hPi_bd μ hμ α hαI ux ⟨by linarith only [hux_in.1, hεc], by linarith only [hux_in.2, hεc]⟩ h hhδp 0 i
      have hgp' : |g0PC μ α (ux + h)| ≤ Bg0 := by rw [abs_of_pos (lt_of_lt_of_le hgm_pos hgp.1)]; exact hgp.2
      have hgm' : |g0PC μ α (ux - h)| ≤ Bg0 := by rw [abs_of_pos (lt_of_lt_of_le hgm_pos hgm.1)]; exact hgm.2
      have hg0' : |g0PC μ α ux| ≤ Bg0 := by rw [abs_of_pos (lt_of_lt_of_le hgm_pos hg0.1)]; exact hg0.2
      have hPiP' : |pcPiP (D.zeta μ α) μhM ux h 0 i| ≤ Bp' := hPi.1.trans (le_max_left _ _)
      have hPiM' : |pcPiM (D.zeta μ α) μhM ux h 0 i| ≤ Bp' := hPi.2.trans (le_max_left _ _)
      have hpow4 : h ^ 4 ≤ F.L * h ^ 3 := by nlinarith only [hhL, pow_nonneg hh.le 3]
      have t1 : |(pcPP F μ N (uc μ + (ux + h / 2)) h - ppM (ux + h / 2) h) *
            (g0PC μ α (ux + h) * pcPiP (D.zeta μ α) μhM ux h 0 i)| ≤ CP * Bg0 * Bp' * h ^ 4 := by
        rw [abs_mul, abs_mul]
        calc _ ≤ (CP * h ^ 4) * (Bg0 * Bp') := mul_le_mul hpp_p (mul_le_mul hgp' hPiP' (abs_nonneg _) hBg0_nn) (by positivity) (by positivity)
          _ = _ := by ring
      have t2 : |(pcPP F μ N (uc μ + (ux - h / 2)) h - ppM (ux - h / 2) h) *
            (g0PC μ α (ux - h) * pcPiM (D.zeta μ α) μhM ux h 0 i)| ≤ CP * Bg0 * Bp' * h ^ 4 := by
        rw [abs_mul, abs_mul]
        calc _ ≤ (CP * h ^ 4) * (Bg0 * Bp') := mul_le_mul hpp_m (mul_le_mul hgm' hPiM' (abs_nonneg _) hBg0_nn) (by positivity) (by positivity)
          _ = _ := by ring
      have h12 := abs_add_le
        ((pcPP F μ N (uc μ + (ux + h / 2)) h - ppM (ux + h / 2) h) * (g0PC μ α (ux + h) * pcPiP (D.zeta μ α) μhM ux h 0 i))
        ((pcPP F μ N (uc μ + (ux - h / 2)) h - ppM (ux - h / 2) h) * (g0PC μ α (ux - h) * pcPiM (D.zeta μ α) μhM ux h 0 i))
      have h12_bd : |(pcPP F μ N (uc μ + (ux + h / 2)) h - ppM (ux + h / 2) h) *
            (g0PC μ α (ux + h) * pcPiP (D.zeta μ α) μhM ux h 0 i) +
          (pcPP F μ N (uc μ + (ux - h / 2)) h - ppM (ux - h / 2) h) *
            (g0PC μ α (ux - h) * pcPiM (D.zeta μ α) μhM ux h 0 i)| ≤ 2 * CP * Bg0 * Bp' * h ^ 4 := by
        linarith only [h12, t1, t2]
      fin_cases i
      · have h12_0 : |(pcPP F μ N (uc μ + (ux + h / 2)) h - ppM (ux + h / 2) h) *
              (g0PC μ α (ux + h) * pcPiP (D.zeta μ α) μhM ux h 0 0) +
            (pcPP F μ N (uc μ + (ux - h / 2)) h - ppM (ux - h / 2) h) *
              (g0PC μ α (ux - h) * pcPiM (D.zeta μ α) μhM ux h 0 0)| ≤ 2 * CP * Bg0 * Bp' * h ^ 4 := h12_bd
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
        have t3 : |(weberQQ F μ N X (uc μ + ux) h - qqM ux h) * g0PC μ α ux| ≤ CR' * Bg0 * h ^ 4 := by
          rw [abs_mul]; calc _ ≤ (CR' * h ^ 4) * Bg0 := mul_le_mul hqq_e hg0' (abs_nonneg _) (by positivity)
            _ = _ := by ring
        rw [e]
        calc _ ≤ _ := abs_sub _ _
          _ ≤ (2 * CP * Bg0 * Bp' + CR' * Bg0) * h ^ 4 := by linarith only [h12_0, t3]
          _ ≤ (2 * CP * Bg0 * Bp' + CR' * Bg0) * (F.L * h ^ 3) := mul_le_mul_of_nonneg_left hpow4 (by positivity)
          _ = _ := by ring
      · have h12_1 : |(pcPP F μ N (uc μ + (ux + h / 2)) h - ppM (ux + h / 2) h) *
              (g0PC μ α (ux + h) * pcPiP (D.zeta μ α) μhM ux h 0 1) +
            (pcPP F μ N (uc μ + (ux - h / 2)) h - ppM (ux - h / 2) h) *
              (g0PC μ α (ux - h) * pcPiM (D.zeta μ α) μhM ux h 0 1)| ≤ 2 * CP * Bg0 * Bp' * h ^ 4 := h12_bd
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
        have hnn : 0 ≤ CR' * Bg0 * h ^ 4 := by positivity
        calc _ ≤ (2 * CP * Bg0 * Bp' + CR' * Bg0) * h ^ 4 := by linarith only [h12_1, hnn]
          _ ≤ (2 * CP * Bg0 * Bp' + CR' * Bg0) * (F.L * h ^ 3) := mul_le_mul_of_nonneg_left hpow4 (by positivity)
          _ = _ := by ring
    have hrho_ge_h : h ≤ softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
      rw [hrho_eq]
      linarith only [abs_nonneg (D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)), abs_nonneg (D.zeta μ α ux)]
    have hrho_nn : 0 ≤ softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := (softRho_pos hh j1 k).le
    have hrho_ge_z : |D.zeta μ α ux ^ 2 - 4 * D.mu0 μ α| + |D.zeta μ α ux| ≤
        (1 + 4 * Cmu2) * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
      rw [hrho_eq]
      have hmu2' := hmu2_bd μ hμ α hα_bd
      have hsq : h ^ 2 ≤ h := by nlinarith only [hh, hh1]
      have htri : |D.zeta μ α ux ^ 2 - 4 * D.mu0 μ α| ≤
          |D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)| + 4 * Cmu2 * h := by
        have e : D.zeta μ α ux ^ 2 - 4 * D.mu0 μ α =
            (D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)) + 4 * h ^ 2 * mu2 μ α := by ring
        calc _ = |(D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)) + 4 * h ^ 2 * mu2 μ α| := by rw [← e]
          _ ≤ _ := abs_add_le _ _
          _ = |D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)| + 4 * h ^ 2 * |mu2 μ α| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg h)]
          _ ≤ |D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)| + 4 * h * Cmu2 := by
              nlinarith only [hmu2', hsq, hh, abs_nonneg (mu2 μ α)]
          _ = _ := by ring
      nlinarith only [htri, hCmu2, hh, abs_nonneg (D.zeta μ α ux ^ 2 - 4 * (D.mu0 μ α + h ^ 2 * mu2 μ α)), abs_nonneg (D.zeta μ α ux)]
    change |defectRow (pcPP F μ N) (weberQQ F μ N X) (fun u _ => g0PC μ α (u - uc μ)) (fun _ _ => 0)
        (pcPiP (fun u => D.zeta μ α (u - uc μ)) μh) (pcPiM (fun u => D.zeta μ α (u - uc μ)) μh) (uNode h k) h 0| ≤ _ ∧
      |defectRow (pcPP F μ N) (weberQQ F μ N X) (fun u _ => g0PC μ α (u - uc μ)) (fun _ _ => 0)
        (pcPiP (fun u => D.zeta μ α (u - uc μ)) μh) (pcPiM (fun u => D.zeta μ α (u - uc μ)) μh) (uNode h k) h 1| ≤ _
    rw [defectRow_pc_shift_sub, defectRow_pc_shift_sub, hμh_eq]
    refine ⟨?_, ?_⟩
    · have hmod0 := hdef0_m_bd μ hμ α hαI ux hux_in h hhδdef0
      rw [abs_of_pos hh] at hmod0
      have hld := hlat_diff 0
      have htri := abs_sub_le
        (defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
          (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 0)
        (defectRow ppM qqM (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 0) 0
      simp only [sub_zero] at htri
      have hrem_le : Cdef0_rem * h ^ 3 ≤ Cdef0_rem' * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
        have h1 : Cdef0_rem * h ^ 3 ≤ Cdef0_rem' * h ^ 3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have h2 : Cdef0_rem' * h ^ 3 ≤ Cdef0_rem' * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
          calc Cdef0_rem' * h ^ 3 = (Cdef0_rem' * h ^ 2) * h := by ring
            _ ≤ (Cdef0_rem' * h ^ 2) * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k :=
                mul_le_mul_of_nonneg_left hrho_ge_h (by positivity)
        exact h1.trans h2
      have hA2_le : C_A2_rho * (|D.zeta μ α ux ^ 2 - 4 * D.mu0 μ α| + |D.zeta μ α ux|) * h ^ 2 ≤
          C_A2_rho * (1 + 4 * Cmu2) * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
        calc _ = (C_A2_rho * h ^ 2) * (|D.zeta μ α ux ^ 2 - 4 * D.mu0 μ α| + |D.zeta μ α ux|) := by ring
          _ ≤ (C_A2_rho * h ^ 2) * ((1 + 4 * Cmu2) * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k) :=
              mul_le_mul_of_nonneg_left hrho_ge_z (by positivity)
          _ = _ := by ring
      have hld_le : (2 * CP * Bg0 * Bp' + CR' * Bg0) * F.L * h ^ 3 ≤
          (2 * CP * Bg0 * Bp' + CR' * Bg0) * F.L * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
        calc _ = ((2 * CP * Bg0 * Bp' + CR' * Bg0) * F.L * h ^ 2) * h := by ring
          _ ≤ ((2 * CP * Bg0 * Bp' + CR' * Bg0) * F.L * h ^ 2) * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k :=
              mul_le_mul_of_nonneg_left hrho_ge_h (by positivity)
      have hc1_nn : 0 ≤ Cdef1_m' * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by positivity
      dsimp only [KDPC]
      linarith only [htri, hld, hmod0, hrem_le, hA2_le, hld_le, hc1_nn]
    · have hmod1 := hdef1_m_bd μ hμ α hαI ux hux_in h hhδdef1
      rw [abs_of_pos hh] at hmod1
      have hld := hlat_diff 1
      have htri := abs_sub_le
        (defectRow (fun x h' => pcPP F μ N (uc μ + x) h') (fun x h' => weberQQ F μ N X (uc μ + x) h')
          (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 1)
        (defectRow ppM qqM (fun x _ => g0PC μ α x) (fun _ _ => 0) (pcPiP (D.zeta μ α) μhM) (pcPiM (D.zeta μ α) μhM) ux h 1) 0
      simp only [sub_zero] at htri
      have hmod1_le : Cdef1_m * h ^ 3 ≤ Cdef1_m' * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
        have h1 : Cdef1_m * h ^ 3 ≤ Cdef1_m' * h ^ 3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have h2 : Cdef1_m' * h ^ 3 ≤ Cdef1_m' * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
          calc Cdef1_m' * h ^ 3 = (Cdef1_m' * h ^ 2) * h := by ring
            _ ≤ (Cdef1_m' * h ^ 2) * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k :=
                mul_le_mul_of_nonneg_left hrho_ge_h (by positivity)
        exact h1.trans h2
      have hld_le : (2 * CP * Bg0 * Bp' + CR' * Bg0) * F.L * h ^ 3 ≤
          (2 * CP * Bg0 * Bp' + CR' * Bg0) * F.L * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
        calc _ = ((2 * CP * Bg0 * Bp' + CR' * Bg0) * F.L * h ^ 2) * h := by ring
          _ ≤ ((2 * CP * Bg0 * Bp' + CR' * Bg0) * F.L * h ^ 2) * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k :=
              mul_le_mul_of_nonneg_left hrho_ge_h (by positivity)
      have hrest_nn : 0 ≤ (C_A2_rho * (1 + 4 * Cmu2) + Cdef0_rem') * h ^ 2 * softRho (D.zeta μ α) (uc μ) (μh h) h j1 k := by
        positivity
      dsimp only [KDPC]
      linarith only [htri, hld, hmod1, hmod1_le, hld_le, hrest_nn]
  · -- `A_bd` on `k ∈ [j1, nr]`
    intro k hk
    have hk1 : j1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hknr : k ≤ nr := (Finset.mem_Icc.mp hk).2
    have h1 : uNode h j1 ≤ uNode h k := SoftEdgeChart.uNode_mono_le hh.le hk1
    have h2 : uNode h k ≤ uNode h nr := SoftEdgeChart.uNode_mono_le hh.le hknr
    have hux_in : uNode h k - uc μ ∈ Icc (-2 * η) (2 * η) := ⟨by linarith only [hu_j1_gt, h1, hhη, hη], by linarith only [h2, hu_nr_le]⟩
    have hb := hg0_bd μ hμ α hαI (uNode h k - uc μ) ⟨by linarith only [hux_in.1, hεc], by linarith only [hux_in.2, hεc]⟩
    rw [abs_of_pos (lt_of_lt_of_le hgm_pos hb.1)]; exact hb.2

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.pc_lattice_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pc_lattice_defect

end FormalResearch.JacobiEigenvectors.Charts
