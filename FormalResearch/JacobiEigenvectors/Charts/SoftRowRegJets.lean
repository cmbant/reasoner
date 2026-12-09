module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgePCModel

/-!
# Paper J, charts (soft row regularity): `BSB` data of the PC model on a thick collar

Source: `charts.tex` `thm:cha-PC`, `lem:cha-PCcoord`; `thmB.tex` *Local residual*.

`soft_thick_data` extracts, from `SoftPCCoordC6Data` and `EK F K 1 8` alone (no `mu2`), the uniform smoothness bounds
(`BSB`) of `ζ`, `g₀ = pcG0`, `P₀`, `P₂`, `Q₂` on the collar `[-2η - ε₁/2, 2η + ε₁/2]`, together with
pointwise `C⁴`/`C³` regularity and `V̄₀ > 0` there.  It is the `mu2`-free part of the proof of `pc_model_uniform`
(`Charts/SoftEdgePCModel.lean`); the row-regularity analysis (`Charts/SoftRowRegModel.lean`) is generic in `μ₂`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.Engine
open FormalResearch.JacobiEigenvectors.TheoremA

set_option maxHeartbeats 600000 in
/-- **Thick-collar smoothness data of the PC model** (module docstring). -/
theorem soft_thick_data {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hEK : EK F K 1 8)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (D : SoftPCCoordC6Data F K η uc) {δ2 : ℝ} (hδ2 : 0 < δ2) (hδ2_le0 : δ2 ≤ D.δ0)
    (hδ2_μ : δ2 ≤ 1 / (4 * D.Cmu0 * D.dp ^ 2)) :
    ∃ ε1 B : ℝ, 0 < ε1 ∧ ε1 ≤ D.ε ∧ 0 ≤ B ∧ ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2,
      BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 4 B (D.zeta μ α) ∧
      BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B (fun x => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x) ∧
      BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B (pcP0 F uc μ) ∧
      BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B (pcP2 F uc μ) ∧
      BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B (pcQ2 F uc μ) ∧
      BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) 3 B
        (fun x => pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x) ∧
      ∀ x ∈ Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2),
        ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (D.zeta μ α) x ∧
        ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (pcP0 F uc μ) x ∧
        ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (pcP2 F uc μ) x ∧
        0 < pcV0bar (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨D.ε, 1, D.hε, le_rfl, zero_le_one, fun _ h => h.elim⟩
  have hR6 : PrincipalReg F K 6 := principalReg_mono (hEK.reg 0 (by omega)) (by norm_num)
  have hR2 : PrincipalReg F K 2 := principalReg_mono hR6 (by norm_num)
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  have hdp : 0 < D.dp := lt_of_lt_of_le D.hdm D.hdmp
  have hCmu0 : 0 < D.Cmu0 := lt_of_lt_of_le D.hcmu0 D.hCmu0
  set Cmu2' : ℝ := D.Cmu0 * δ2
  have hCmu2'_dp : Cmu2' * (2 * D.dp) ^ 2 ≤ 1 := by
    have h1 : δ2 ≤ 1 / (4 * D.Cmu0 * D.dp ^ 2) := hδ2_μ
    rw [le_div_iff₀ (by positivity)] at h1; dsimp only [Cmu2']; linarith
  have hmu0_bd2 : ∀ μ ∈ K, ∀ α, |α| ≤ δ2 → |D.mu0 μ α| ≤ Cmu2' := by
    intro μ hμ α hα
    rcases eq_or_ne α 0 with rfl | hα0
    · rw [D.mu0_zero μ hμ, abs_zero]; positivity
    have hcd := (D.mu0_deriv μ hμ).1
    have hdiff : ∀ t : ℝ, DifferentiableAt ℝ (D.mu0 μ) t := fun t => hcd.differentiable one_ne_zero t
    rcases lt_or_gt_of_ne hα0 with hneg | hpos
    · obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (D.mu0 μ) hneg (hcd.continuous.continuousOn)
        (fun t _ => (hdiff t).differentiableWithinAt)
      rw [D.mu0_zero μ hμ, zero_sub, zero_sub, neg_div_neg_eq] at hEq
      have hd := D.mu0_slope μ hμ ξ (abs_le.mpr ⟨by linarith [(abs_le.mp hα).1, hξ.1, hδ2_le0], by linarith [hξ.2, D.hδ0]⟩)
      have heq' : D.mu0 μ α = deriv (D.mu0 μ) ξ * α := ((eq_div_iff hα0).mp hEq).symm
      rw [heq', abs_mul, abs_of_pos (lt_of_lt_of_le D.hcmu0 hd.1)]
      exact mul_le_mul hd.2 hα (abs_nonneg _) hCmu0.le
    · obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (D.mu0 μ) hpos (hcd.continuous.continuousOn)
        (fun t _ => (hdiff t).differentiableWithinAt)
      rw [D.mu0_zero μ hμ, sub_zero, sub_zero] at hEq
      have hd := D.mu0_slope μ hμ ξ (abs_le.mpr ⟨by linarith [hξ.1, D.hδ0], by linarith [(abs_le.mp hα).2, hξ.2, hδ2_le0]⟩)
      have heq' : D.mu0 μ α = deriv (D.mu0 μ) ξ * α := ((eq_div_iff hα0).mp hEq).symm
      rw [heq', abs_mul, abs_of_pos (lt_of_lt_of_le D.hcmu0 hd.1)]
      exact mul_le_mul hd.2 hα (abs_nonneg _) hCmu0.le
  set KP2 := K ×ˢ Icc (-δ2) δ2
  have hsub20 : KP2 ⊆ K ×ˢ Icc (-D.δ0) D.δ0 := prod_mono Subset.rfl (Icc_subset_Icc (by linarith) hδ2_le0)
  have hKP2_comp : IsCompact KP2 := hK.prod isCompact_Icc
  have hζ_jet2 := D.zeta_jet.mono_set hsub20
  obtain ⟨ε1, hε1, hε1_le, hζ_d_thick⟩ := exists_thick_collar_deriv hK hη D.hε D.hdm D.hdmp hζ_jet2
    (fun μ hμ α hα x hx => D.zeta_deriv μ hμ α ((abs_le.mpr hα).trans hδ2_le0) x (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))
  set η' : ℝ := η + ε1 / 2
  set ε' : ℝ := D.ε - ε1
  have hη' : 0 < η' := by dsimp only [η']; linarith
  have hε' : 0 < ε' := by dsimp only [ε']; linarith [D.hε]
  have hE_eq : Icc (-2 * η' - ε') (2 * η' + ε') = Icc (-2 * η - D.ε) (2 * η + D.ε) := by
    congr 1 <;> dsimp only [η', ε'] <;> ring
  have hI2e_eq : Icc (-2 * η') (2 * η') = Icc (-2 * η - ε1) (2 * η + ε1) := by
    congr 1 <;> dsimp only [η'] <;> ring
  have huc_eps' : ∀ μ ∈ K, 0 < uc μ - 2 * η' - ε' ∧ uc μ + 2 * η' + ε' < F.L := fun μ hμ => by
    dsimp only [η', ε']; constructor <;> linarith [(D.uc_eps μ hμ).1, (D.uc_eps μ hμ).2]
  have hζ_jet2' : JetFam KP2 (Icc (-2 * η' - ε') (2 * η' + ε')) 6 (fun p => D.zeta p.1 p.2) := by
    rw [hE_eq]; exact hζ_jet2
  obtain ⟨hV0_J5, hG0_J5, hV0_pos⟩ := pcV0bar_pcG0_jetFam F hη' hε' (by linarith [D.hdm] : 0 < D.dm / 2)
    hH hR6 uc huc_cont huc_eps' hζ_jet2'
    (fun μ hμ α hα x hx => hζ_d_thick μ hμ α hα x (by rwa [← hI2e_eq]))
    (D.mu0_cont.mono hsub20)
    (fun μ hμ α hα => (le_abs_self _).trans (hmu0_bd2 μ hμ α (abs_le.mpr hα))) hCmu2'_dp
  set I2 := Icc (-2 * η) (2 * η)
  set I2e := Icc (-2 * η') (2 * η')
  set I2m := Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)
  have hI2_lt : -2 * η < 2 * η := by linarith
  have hI2e_lt : -2 * η' < 2 * η' := by linarith
  have hI2m_lt : -2 * η - ε1 / 2 < 2 * η + ε1 / 2 := by linarith
  have hI2_sub_I2m : I2 ⊆ I2m := Icc_subset_Icc (by linarith) (by linarith)
  have hI2m_sub_I2e : I2m ⊆ I2e := Icc_subset_Icc (by dsimp only [η']; linarith) (by dsimp only [η']; linarith)
  have hI2_sub_I2e : I2 ⊆ I2e := hI2_sub_I2m.trans hI2m_sub_I2e
  set g0PC : Par → ℝ → ℝ → ℝ := fun μ α x => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x
  -- `BSB` bounds on `I2m ⊂ Ioo (-2η') (2η')` via `bsb_of_jetFam`
  have hI2e_u : UniqueDiffOn ℝ I2e := uniqueDiffOn_Icc hI2e_lt
  have hI2m_u : UniqueDiffOn ℝ I2m := uniqueDiffOn_Icc hI2m_lt
  have hmem_e : ∀ μ ∈ K, ∀ x ∈ I2e, uc μ + x ∈ Ioo 0 F.L := fun μ hμ x hx =>
    ⟨by linarith [(huc_eps' μ hμ).1, hx.1], by linarith [(huc_eps' μ hμ).2, hx.2]⟩
  have hP0_pos_e := pcP0_pos_on F hε' hH uc huc_eps'
  have hP0_Je : JetFam KP2 I2e 3 (fun p => pcP0 F uc p.1) := by
    have hG0s : JetFam KP2 I2e 3 (fun p x => F.G 0 p.1 (uc p.1 + x)) :=
      JetFam.shift_uc F.L_pos hI2e_lt 3 huc_cont
        ⟨fun μ hμ => (hR6.1.1 μ hμ).of_le (by norm_num), fun j hj => hR6.1.2 j (by omega)⟩ hmem_e
    have huc_J : JetFam KP2 I2e 3 (fun p x => uc p.1 + x) :=
      ((JetFam.const hI2e_u (huc_cont.comp (continuousOn_fst (s := KP2)) (fun p hp => hp.1)) 3).add hI2e_u (JetFam.id hI2e_u 3)).congr
        fun _ _ _ _ => rfl
    have hLsub_J : JetFam KP2 I2e 3 (fun p x => F.L - (uc p.1 + x)) :=
      ((JetFam.const hI2e_u continuousOn_const 3 (c := fun _ => F.L)).sub hI2e_u huc_J).congr fun _ _ _ _ => rfl
    have hE0_J : JetFam KP2 I2e 3 (fun p x => E0 F.L (F.G 0 p.1) (uc p.1 + x)) :=
      ((huc_J.mul hI2e_u 3 hLsub_J).mul hI2e_u 3 hG0s).congr fun _ _ _ _ => by unfold E0; ring
    have hW : IsOpen {v : Fin 1 → ℝ | 0 < v 0} := isOpen_lt continuous_const (continuous_apply 0)
    have hΘ : ContDiffOn ℝ 3 (fun v : Fin 1 → ℝ => Real.sqrt (v 0)) {v : Fin 1 → ℝ | 0 < v 0} :=
      ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn).sqrt (fun v hv => ne_of_gt hv)
    let φE0 : Fin 1 → (Par × ℝ) → ℝ → ℝ := fun _ p x => E0 F.L (F.G 0 p.1) (uc p.1 + x)
    exact (JetFam.comp hI2e_u 3 hW hΘ (φ := φE0) (fun _ => hE0_J)
      (fun p hp x hx => Real.sqrt_pos.mp (hP0_pos_e p.1 hp.1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩))).congr
      fun _ _ _ _ => rfl
  have hG2_Je : JetFam KP2 I2e 3 (fun p x => F.G 2 p.1 (uc p.1 + x)) :=
    JetFam.shift_uc F.L_pos hI2e_lt 3 huc_cont
      ⟨fun μ hμ => ((hEK.reg 1 (by omega)).1.1 μ hμ).of_le (by norm_num),
       fun j hj => (hEK.reg 1 (by omega)).1.2 j (by omega)⟩ hmem_e
  have hB2_Je : JetFam KP2 I2e 3 (fun p x => F.B 2 p.1 (uc p.1 + x)) :=
    JetFam.shift_uc F.L_pos hI2e_lt 3 huc_cont
      ⟨fun μ hμ => ((hEK.reg 1 (by omega)).2.1 μ hμ).of_le (by norm_num),
       fun j hj => (hEK.reg 1 (by omega)).2.2 j (by omega)⟩ hmem_e
  have hQ2_Je : JetFam KP2 I2e 3 (fun p => pcQ2 F uc p.1) := hB2_Je.neg
  have hP2_Je : JetFam KP2 I2e 3 (fun p => pcP2 F uc p.1) := by
    have huc_J : JetFam KP2 I2e 3 (fun p x => uc p.1 + x) :=
      ((JetFam.const hI2e_u (huc_cont.comp (continuousOn_fst (s := KP2)) (fun p hp => hp.1)) 3).add hI2e_u (JetFam.id hI2e_u 3)).congr
        fun _ _ _ _ => rfl
    have hLsub_J : JetFam KP2 I2e 3 (fun p x => F.L - (uc p.1 + x)) :=
      ((JetFam.const hI2e_u continuousOn_const 3 (c := fun _ => F.L)).sub hI2e_u huc_J).congr fun _ _ _ _ => rfl
    have hnum := (huc_J.mul hI2e_u 3 hLsub_J).mul hI2e_u 3 hG2_Je
    have hW : IsOpen {v : Fin 1 → ℝ | 0 < v 0} := isOpen_lt continuous_const (continuous_apply 0)
    have hΘ : ContDiffOn ℝ 3 (fun v : Fin 1 → ℝ => (2 * v 0)⁻¹) {v : Fin 1 → ℝ | 0 < v 0} :=
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)).contDiffOn.inv (fun v hv => by
        change 0 < v 0 at hv; linarith)
    let φP0 : Fin 1 → (Par × ℝ) → ℝ → ℝ := fun _ p x => pcP0 F uc p.1 x
    have hinv := JetFam.comp hI2e_u 3 hW hΘ (φ := φP0) (fun _ => hP0_Je)
      (fun p hp x hx => hP0_pos_e p.1 hp.1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact (hnum.mul hI2e_u 3 hinv).congr fun _ _ _ _ => by dsimp only [φP0]; unfold pcP2; ring
  have hI2m_nhds : ∀ x ∈ I2m, I2e ∈ 𝓝 x := fun x hx =>
    Icc_mem_nhds (by dsimp only [η']; linarith [hx.1]) (by dsimp only [η']; linarith [hx.2])
  have hBSB_ex : ∃ B : ℝ, 0 ≤ B ∧ ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2,
      BSB I2m 4 B (D.zeta μ α) ∧ BSB I2m 3 B (g0PC μ α) ∧
      BSB I2m 3 B (pcP0 F uc μ) ∧ BSB I2m 3 B (pcP2 F uc μ) ∧ BSB I2m 3 B (pcQ2 F uc μ) ∧
      BSB I2m 3 B (fun x => pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x) := by
    have hLang_J : JetFam KP2 I2e 3 (fun p x => pcLanger0 (pcP0 F uc p.1) (D.zeta p.1 p.2) (D.mu0 p.1 p.2) x) := by
      have hζ_J3 : JetFam KP2 I2e 3 (fun p => D.zeta p.1 p.2) :=
        (hζ_jet2'.mono_order (by omega)).restrict (uniqueDiffOn_Icc (by linarith)) hI2e_u
          (Icc_subset_Icc (by linarith) (by linarith))
      have hζ1_J3 : JetFam KP2 I2e 3 (fun p x => deriv (D.zeta p.1 p.2) x) := by
        have h := JetFam.iterate_deriv_interior (by linarith) hI2e_lt (by linarith) (by linarith) 1
          (hζ_jet2'.mono_order (by omega : 3 + 1 ≤ 6))
        exact h.congr fun _ _ _ _ => by simp
      have hμ0_J3 : JetFam KP2 I2e 3 (fun p _ => D.mu0 p.1 p.2) :=
        JetFam.const hI2e_u (D.mu0_cont.mono hsub20) 3
      have hq_J3 : JetFam KP2 I2e 3 (fun p x => D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2) := by
        have hsq := hζ_J3.mul hI2e_u 3 hζ_J3
        have hdiv := hsq.mul hI2e_u 3 (JetFam.const hI2e_u continuousOn_const 3 (c := fun _ => (1 / 4 : ℝ)))
        exact (hdiv.sub hI2e_u hμ0_J3).congr fun _ _ _ _ => by ring
      have harg_J3 : JetFam KP2 I2e 3 (fun p x => (D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2) * deriv (D.zeta p.1 p.2) x ^ 2) :=
        (hq_J3.mul hI2e_u 3 (hζ1_J3.mul hI2e_u 3 hζ1_J3)).congr fun _ _ _ _ => by ring
      let φarg : Fin 1 → (Par × ℝ) → ℝ → ℝ := fun _ p x =>
        (D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2) * deriv (D.zeta p.1 p.2) x ^ 2
      have hF1_J3 : JetFam KP2 I2e 3 (fun p x => weberF1 ((D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2) * deriv (D.zeta p.1 p.2) x ^ 2)) :=
        (JetFam.comp hI2e_u 3 isOpen_univ (weberF1_contDiff.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)).contDiffOn
          (φ := φarg) (fun _ => harg_J3) (fun _ _ _ _ => mem_univ _)).congr fun _ _ _ _ => rfl
      exact (((JetFam.const hI2e_u continuousOn_const 3 (c := fun _ => (2 : ℝ))).mul hI2e_u 3
        (hP0_Je.mono_order (le_refl 3))).mul hI2e_u 3 hF1_J3).congr fun _ _ _ _ => by
          unfold pcLanger0 weberFlowA; ring
    have hζ_Jm : JetFam KP2 I2m 4 (fun p => D.zeta p.1 p.2) :=
      (hζ_jet2'.mono_order (by omega)).restrict (uniqueDiffOn_Icc (by linarith)) hI2m_u
        (Icc_subset_Icc (by dsimp only [η']; linarith) (by dsimp only [η']; linarith))
    have hG0_Jm : JetFam KP2 I2m 3 (fun p => g0PC p.1 p.2) :=
      (hG0_J5.mono_order (by omega)).restrict hI2e_u hI2m_u hI2m_sub_I2e
    obtain ⟨Bζ, hBζ0, hBζ⟩ := bsb_of_jetFam hKP2_comp hI2m_lt hζ_Jm (fun p hp x hx =>
      ((hζ_jet2'.1 p hp).of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 6)).contDiffAt
        (Icc_mem_nhds (by dsimp only [η']; linarith [hx.1]) (by dsimp only [η']; linarith [hx.2])))
    obtain ⟨Bg, _, hBg⟩ := bsb_of_jetFam hKP2_comp hI2m_lt hG0_Jm (fun p hp x hx =>
      ((hG0_J5.1 p hp).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 5)).contDiffAt (hI2m_nhds x hx))
    obtain ⟨BP0, _, hBP0_b⟩ := bsb_of_jetFam hKP2_comp hI2m_lt (hP0_Je.restrict hI2e_u hI2m_u hI2m_sub_I2e)
      (fun p hp x hx => (hP0_Je.1 p hp).contDiffAt (hI2m_nhds x hx))
    obtain ⟨BP2, _, hBP2_b⟩ := bsb_of_jetFam hKP2_comp hI2m_lt (hP2_Je.restrict hI2e_u hI2m_u hI2m_sub_I2e)
      (fun p hp x hx => (hP2_Je.1 p hp).contDiffAt (hI2m_nhds x hx))
    obtain ⟨BQ2, _, hBQ2_b⟩ := bsb_of_jetFam hKP2_comp hI2m_lt (hQ2_Je.restrict hI2e_u hI2m_u hI2m_sub_I2e)
      (fun p hp x hx => (hQ2_Je.1 p hp).contDiffAt (hI2m_nhds x hx))
    obtain ⟨BL, _, hBL_b⟩ := bsb_of_jetFam hKP2_comp hI2m_lt (hLang_J.restrict hI2e_u hI2m_u hI2m_sub_I2e)
      (fun p hp x hx => (hLang_J.1 p hp).contDiffAt (hI2m_nhds x hx))
    set B := max (max Bζ Bg) (max BP0 (max BP2 (max BQ2 BL)))
    have monoB : ∀ {N : ℕ} {B1 : ℝ} {f : ℝ → ℝ}, BSB I2m N B1 f → B1 ≤ B → BSB I2m N B f :=
      fun h hle => ⟨h.1, fun i hi x hx => (h.2 i hi x hx).trans hle⟩
    refine ⟨B, le_trans hBζ0 ((le_max_left _ _).trans (le_max_left _ _)), fun μ hμ α hα =>
      ⟨monoB (hBζ (μ, α) ⟨hμ, hα⟩) ((le_max_left _ _).trans (le_max_left _ _)),
       monoB (hBg (μ, α) ⟨hμ, hα⟩) ((le_max_right _ _).trans (le_max_left _ _)),
       monoB (hBP0_b (μ, α) ⟨hμ, hα⟩) ((le_max_left _ _).trans (le_max_right _ _)),
       monoB (hBP2_b (μ, α) ⟨hμ, hα⟩) ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
       monoB (hBQ2_b (μ, α) ⟨hμ, hα⟩)
         ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
       monoB (hBL_b (μ, α) ⟨hμ, hα⟩)
         ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))⟩⟩
  obtain ⟨B, hB0, hBSB⟩ := hBSB_ex
  refine ⟨ε1, B, hε1, by linarith [hε1_le, D.hε], hB0, fun μ hμ α hα => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hBSB μ hμ α hα
  refine ⟨h1, h2, h3, h4, h5, h6, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ((hζ_jet2'.1 (μ, α) ⟨hμ, hα⟩).of_le (by norm_num : ((4 : ℕ) : WithTop ℕ∞) ≤ 6)).contDiffAt
      (Icc_mem_nhds (by dsimp only [η']; linarith [hx.1]) (by dsimp only [η']; linarith [hx.2]))
  · exact (hP0_Je.1 (μ, α) ⟨hμ, hα⟩).contDiffAt (hI2m_nhds x hx)
  · exact (hP2_Je.1 (μ, α) ⟨hμ, hα⟩).contDiffAt (hI2m_nhds x hx)
  · exact hV0_pos μ hμ α hα x (hI2m_sub_I2e hx)

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.soft_thick_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms soft_thick_data

end FormalResearch.JacobiEigenvectors.Charts
