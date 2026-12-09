module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkActionBddPhi

/-!
# Paper J, Milestone M2 (bulk action bound): the partials of `S_0` as weighted integrals

The Beta-weighted integrals `fxA`, `ftA` of `PhiX`, `Phit` have uniform `C^2` jet bounds on `Q`
(`bj_fxft`), and equal `∂_X S_0`, `∂_t S_0` (`fxA_eq`, `ftA_eq`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology MeasureTheory FormalResearch.JacobiEigenvectors.Setting
  FormalResearch.JacobiEigenvectors.Charts

variable {Par : Type*} [TopologicalSpace Par]

/-- `∂_X S_0` as a Beta-weighted integral. -/
def fxA (G : SymbolFamily Par) (μ : Par) (p : ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (Real.sqrt (s * (1 - s)))⁻¹ * PhiX G μ (p, s)

/-- `∂_t S_0` as a Beta-weighted integral. -/
def ftA (G : SymbolFamily Par) (μ : Par) (p : ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (Real.sqrt (s * (1 - s)))⁻¹ * Phit G μ (p, s)

/-- Uniform `C^2` jet bounds of `fxA` and `ftA` on `Q`. -/
lemma bj_fxft {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hQU : Q ⊆ URect t_big Jlo Jhi ε) :
    BJ 2 (fxA G) K' Q ∧ BJ 2 (ftA G) K' Q := by
  obtain ⟨hX, ht⟩ := bj_Phi h hQ hQU
  exact ⟨BJ.integral (X := ℝ × ℝ) inv_sqrt_mul_one_sub_integrable hX,
    BJ.integral (X := ℝ × ℝ) inv_sqrt_mul_one_sub_integrable ht⟩

/-- The weighted integral `fxA` is the `X`-partial of the action (exact formula). -/
lemma fxA_eq {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {μ : Par} (hμ : μ ∈ K') {p : ℝ × ℝ}
    (hp : p ∈ URect t_big Jlo Jhi ε) :
    fxA G μ p = -∫ u in (aT G μ p)..(bT G μ p),
      (Real.sqrt (Tfun (frozenFamily (truncSM G 1) 1).L ((frozenFamily (truncSM G 1) 1).G 0 (μ, p.2))
        ((frozenFamily (truncSM G 1) 1).B 0 (μ, p.2)) p.1 u))⁻¹ := by
  set Fz := frozenFamily (truncSM G 1) 1 with hFz
  obtain ⟨d1, d2, d3, -⟩ := root_data h hμ hp
  have hba_pos : 0 < bT G μ p - aT G μ p := by unfold aT bT; linarith
  unfold fxA
  rw [← intervalIntegral.integral_neg]
  have hsub_int := intervalIntegral.integral_comp_mul_add
    (f := fun u => -(Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 u))⁻¹)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := bT G μ p - aT G μ p) (d := aT G μ p) hba_pos.ne'
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub_int
  have hsub_eq : ∫ x in aT G μ p..bT G μ p,
      -(Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 x))⁻¹ =
      (bT G μ p - aT G μ p) * ∫ x in (0 : ℝ)..1,
        -(Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1
          ((bT G μ p - aT G μ p) * x + aT G μ p)))⁻¹ := by
    rw [hsub_int, mul_inv_cancel_left₀ hba_pos.ne']
  rw [hsub_eq]
  have hsmul : (bT G μ p - aT G μ p) * ∫ x in (0 : ℝ)..1,
      -(Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1
        ((bT G μ p - aT G μ p) * x + aT G μ p)))⁻¹ =
      ∫ x in (0 : ℝ)..1, (bT G μ p - aT G μ p) *
        -(Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1
          ((bT G μ p - aT G μ p) * x + aT G μ p)))⁻¹ :=
    (intervalIntegral.integral_const_mul _ _).symm
  rw [hsmul]
  refine intervalIntegral.integral_congr_ae ?_
  have h01 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 := by
    have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hne] with s hs hmem
    rw [uIoc_of_le zero_le_one] at hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
  filter_upwards [h01] with s hs hmem
  have hs_oo := hs hmem
  have hs_cc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs_oo
  have hfac := hadamardH_factor h.hsub h.hD h.hH h.hband hμ hp hs_cc
  have hHpos := hadamardH_pos h.hsub h.hD h.hH h.hband hμ hp hs_cc
  have hs1s_pos : 0 < s * (1 - s) := mul_pos hs_oo.1 (sub_pos.mpr hs_oo.2)
  have hsqrt_T : Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1
      ((bT G μ p - aT G μ p) * s + aT G μ p)) =
      Real.sqrt (s * (1 - s)) * Real.sqrt (hadamardH G μ p s) := by
    rw [show (bT G μ p - aT G μ p) * s + aT G μ p = aT G μ p + (bT G μ p - aT G μ p) * s by ring]
    have hfac' : Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1
        (aT G μ p + (bT G μ p - aT G μ p) * s) = s * (1 - s) * hadamardH G μ p s := hfac
    rw [hfac', Real.sqrt_mul hs1s_pos.le]
  simp only [PhiX]
  rw [hsqrt_T]
  have h1 : Real.sqrt (s * (1 - s)) ≠ 0 := (Real.sqrt_pos.mpr hs1s_pos).ne'
  have h2 : Real.sqrt (hadamardH G μ p s) ≠ 0 := (Real.sqrt_pos.mpr hHpos).ne'
  have h3 : bT G μ p - aT G μ p ≠ 0 := hba_pos.ne'
  field_simp [h1, h2, h3]

/-- The weighted integral `ftA` is the `t`-partial of the action (exact formula). -/
lemma ftA_eq {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {μ : Par} (hμ : μ ∈ K') {p : ℝ × ℝ}
    (hp : p ∈ URect t_big Jlo Jhi ε) :
    ftA G μ p = ∫ u in (aT G μ p)..(bT G μ p),
      (G.B 1 μ u + (p.1 - (frozenFamily (truncSM G 1) 1).B 0 (μ, p.2) u) * G.G 1 μ u /
          (2 * (frozenFamily (truncSM G 1) 1).G 0 (μ, p.2) u)) /
        Real.sqrt (Tfun (frozenFamily (truncSM G 1) 1).L ((frozenFamily (truncSM G 1) 1).G 0 (μ, p.2))
          ((frozenFamily (truncSM G 1) 1).B 0 (μ, p.2)) p.1 u) := by
  set Fz := frozenFamily (truncSM G 1) 1 with hFz
  obtain ⟨d1, d2, d3, -⟩ := root_data h hμ hp
  have hba_pos : 0 < bT G μ p - aT G μ p := by unfold aT bT; linarith
  unfold ftA
  have hsub_int := intervalIntegral.integral_comp_mul_add
    (f := fun u => (G.B 1 μ u + (p.1 - Fz.B 0 (μ, p.2) u) * G.G 1 μ u / (2 * Fz.G 0 (μ, p.2) u)) /
      Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 u))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := bT G μ p - aT G μ p) (d := aT G μ p) hba_pos.ne'
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub_int
  have hsub_eq : ∫ x in aT G μ p..bT G μ p,
      (G.B 1 μ x + (p.1 - Fz.B 0 (μ, p.2) x) * G.G 1 μ x / (2 * Fz.G 0 (μ, p.2) x)) /
        Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 x) =
      (bT G μ p - aT G μ p) * ∫ x in (0 : ℝ)..1,
        (G.B 1 μ ((bT G μ p - aT G μ p) * x + aT G μ p) +
          (p.1 - Fz.B 0 (μ, p.2) ((bT G μ p - aT G μ p) * x + aT G μ p)) *
          G.G 1 μ ((bT G μ p - aT G μ p) * x + aT G μ p) /
          (2 * Fz.G 0 (μ, p.2) ((bT G μ p - aT G μ p) * x + aT G μ p))) /
          Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1
            ((bT G μ p - aT G μ p) * x + aT G μ p)) := by
    rw [hsub_int, mul_inv_cancel_left₀ hba_pos.ne']
  rw [hsub_eq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have h01 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 := by
    have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hne] with s hs hmem
    rw [uIoc_of_le zero_le_one] at hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
  filter_upwards [h01] with s hs hmem
  have hs_oo := hs hmem
  have hs_cc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs_oo
  have hu_cc : uT G μ (p, s) ∈ Icc 0 G.L := uT_mem h hμ hp hs_cc
  have hG0_eq : hestenesBoth G.L (G.G 0 μ) (uT G μ (p, s)) = G.G 0 μ (uT G μ (p, s)) :=
    hestenesBoth_eq_of_mem hu_cc
  have hB0_eq : hestenesBoth G.L (G.B 0 μ) (uT G μ (p, s)) = G.B 0 μ (uT G μ (p, s)) :=
    hestenesBoth_eq_of_mem hu_cc
  have hG1_eq : hestenesBoth G.L (G.G 1 μ) (uT G μ (p, s)) = G.G 1 μ (uT G μ (p, s)) :=
    hestenesBoth_eq_of_mem hu_cc
  have hB1_eq : hestenesBoth G.L (G.B 1 μ) (uT G μ (p, s)) = G.B 1 μ (uT G μ (p, s)) :=
    hestenesBoth_eq_of_mem hu_cc
  have hfac := hadamardH_factor h.hsub h.hD h.hH h.hband hμ hp hs_cc
  have hHpos := hadamardH_pos h.hsub h.hD h.hH h.hband hμ hp hs_cc
  have hs1s_pos : 0 < s * (1 - s) := mul_pos hs_oo.1 (sub_pos.mpr hs_oo.2)
  have hu_eq : (bT G μ p - aT G μ p) * s + aT G μ p = uT G μ (p, s) := by
    unfold uT; ring
  have hsqrt_T : Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 (uT G μ (p, s))) =
      Real.sqrt (s * (1 - s)) * Real.sqrt (hadamardH G μ p s) := by
    have hfac' : Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1
        (aT G μ p + (bT G μ p - aT G μ p) * s) = s * (1 - s) * hadamardH G μ p s := hfac
    have hu_eq' : uT G μ (p, s) = aT G μ p + (bT G μ p - aT G μ p) * s := rfl
    rw [hu_eq', hfac', Real.sqrt_mul hs1s_pos.le]
  have hG_eq : GtE G μ (p, s) = Fz.G 0 (μ, p.2) (uT G μ (p, s)) := by
    unfold GtE; rw [hG0_eq, hG1_eq, frozen_truncSM_G0]
  have hB_eq : BtE G μ (p, s) = Fz.B 0 (μ, p.2) (uT G μ (p, s)) := by
    unfold BtE; rw [hB0_eq, hB1_eq, frozen_truncSM_B0]
  simp only [Phit]
  rw [hB1_eq, hG1_eq, hG_eq, hB_eq, hu_eq, hsqrt_T]
  have h1 : Real.sqrt (s * (1 - s)) ≠ 0 := (Real.sqrt_pos.mpr hs1s_pos).ne'
  have h2 : Real.sqrt (hadamardH G μ p s) ≠ 0 := (Real.sqrt_pos.mpr hHpos).ne'
  have h3 : bT G μ p - aT G μ p ≠ 0 := hba_pos.ne'
  field_simp [h1, h2, h3]

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bj_fxft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bj_fxft

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.fxA_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fxA_eq

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.ftA_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ftA_eq

end FormalResearch.JacobiEigenvectors.TheoremA

end
