module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkActionBddAct

/-!
# Paper J, Milestone M2 (bulk action bound): uniform `C^3` bound on a standing context

Under the standing context `BCtx` on a slightly enlarged rectangle (`t_big > t0`, margin `ε > 0`), the
`C^3` norms of `(X, t) ↦ S_0(μ; X, t)` on `[Jlo, Jhi] × [-t0, t0]` are bounded uniformly in `μ ∈ K'`
(`actionBdd_of_ctx`): the partials are the Beta-weighted integrals `fxA`, `ftA`, whose `C^2` jets are
uniformly bounded (`bj_fxft`), and `|S_0| ≤ π L`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology MeasureTheory FormalResearch.JacobiEigenvectors.Setting
  FormalResearch.JacobiEigenvectors.Charts

variable {Par : Type*} [TopologicalSpace Par]

omit [TopologicalSpace Par] in
/-- `|S_0| ≤ π L`. -/
lemma norm_actionS0_le (F : SymbolFamily Par) (μ : Par) (X : ℝ) :
    ‖actionS0 F μ X‖ ≤ Real.pi * F.L := by
  unfold actionS0
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := F.L)
    (C := Real.pi) (f := fun u => Real.arccos ((X - F.B 0 μ u) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) u))))
    (fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.arccos_nonneg _)]
      exact Real.arccos_le_pi _)
  rwa [sub_zero, abs_of_pos F.L_pos] at h

/-- Uniform `C^3` bound of the frozen action on `[Jlo, Jhi] × [-t0, t0]` from a standing context. -/
lemma actionBdd_of_ctx {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε t0 : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) (hε : 0 < ε) (ht0 : 0 < t0) (ht0b : t0 < t_big)
    (hJ : Jlo < Jhi) :
    ∃ C : ℝ, ∀ μ ∈ K', ∀ i ≤ 3, ∀ p ∈ Icc Jlo Jhi ×ˢ Icc (-t0) t0,
      ‖iteratedFDerivWithin ℝ i
        (fun q : ℝ × ℝ => actionS0 (frozenFamily (truncSM G 1) 1) (μ, q.2) q.1)
        (Icc Jlo Jhi ×ˢ Icc (-t0) t0) p‖ ≤ C := by
  set Fz := frozenFamily (truncSM G 1) 1 with hFz
  set t1 : ℝ := (t0 + t_big) / 2 with ht1
  set Q : Set (ℝ × ℝ) := Icc (Jlo - ε / 2) (Jhi + ε / 2) ×ˢ Icc (-t1) t1 with hQdef
  set U' : Set (ℝ × ℝ) := Ioo (Jlo - ε / 2) (Jhi + ε / 2) ×ˢ Ioo (-t1) t1 with hUdef
  set Kp : Set (ℝ × ℝ) := Icc Jlo Jhi ×ˢ Icc (-t0) t0 with hKp
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hUo : IsOpen U' := isOpen_Ioo.prod isOpen_Ioo
  have hUQ : U' ⊆ Q := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hKU : Kp ⊆ U' := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hQU : Q ⊆ URect t_big Jlo Jhi ε := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hUR : U' ⊆ URect t_big Jlo Jhi ε := hUQ.trans hQU
  have hKD : UniqueDiffOn ℝ Kp := (uniqueDiffOn_Icc hJ).prod (uniqueDiffOn_Icc (by linarith))
  obtain ⟨hfx, hft⟩ := bj_fxft h hQc hQU
  obtain ⟨Cx, hCx⟩ := hfx.2
  obtain ⟨Ct, hCt⟩ := hft.2
  set M : ℝ := max (max Cx Ct) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMf0 : 0 ≤ Real.pi * Fz.L := mul_nonneg Real.pi_pos.le Fz.L_pos.le
  refine ⟨max (Real.pi * Fz.L) (2 * M), fun μ hμ => ?_⟩
  have hbx : ∀ p ∈ Kp, ‖fxA G μ p‖ ≤ M ∧ ‖fderiv ℝ (fxA G μ) p‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ (fxA G μ)) p‖ ≤ M := fun p hp => by
    have hpQ : p ∈ Q := hUQ (hKU hp)
    have h0 := hCx μ hμ p hpQ 0 (by norm_num)
    have h1 := hCx μ hμ p hpQ 1 (by norm_num)
    have h2 := hCx μ hμ p hpQ 2 le_rfl
    rw [norm_iteratedFDeriv_zero] at h0
    rw [norm_iteratedFDeriv_one_eq] at h1
    rw [norm_iteratedFDeriv_two_eq] at h2
    have hle : Cx ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    exact ⟨h0.trans hle, h1.trans hle, h2.trans hle⟩
  have hbt : ∀ p ∈ Kp, ‖ftA G μ p‖ ≤ M ∧ ‖fderiv ℝ (ftA G μ) p‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ (ftA G μ)) p‖ ≤ M := fun p hp => by
    have hpQ : p ∈ Q := hUQ (hKU hp)
    have h0 := hCt μ hμ p hpQ 0 (by norm_num)
    have h1 := hCt μ hμ p hpQ 1 (by norm_num)
    have h2 := hCt μ hμ p hpQ 2 le_rfl
    rw [norm_iteratedFDeriv_zero] at h0
    rw [norm_iteratedFDeriv_one_eq] at h1
    rw [norm_iteratedFDeriv_two_eq] at h2
    have hle : Ct ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨h0.trans hle, h1.trans hle, h2.trans hle⟩
  have hfx_d : ∀ p ∈ U', HasDerivAt (fun x => actionS0 Fz (μ, p.2) x) (fxA G μ p) p.1 := by
    intro p hp
    rw [fxA_eq h hμ (hUR hp)]
    exact actionS0_frozen_hasDerivAt_X h.hsub h.hD h.hH h.hband hμ (hUR hp)
  have hft_d : ∀ p ∈ U', HasDerivAt (fun y => actionS0 Fz (μ, y) p.1) (ftA G μ p) p.2 := by
    intro p hp
    rw [ftA_eq h hμ (hUR hp)]
    exact actionS0_frozen_hasDerivAt_t h.hsub h.hD h.hH h.hband hμ (hUR hp)
  have hfx_cd : ContDiffOn ℝ 2 (fxA G μ) U' := fun p hp =>
    (hfx.1 μ hμ p (hUQ hp)).contDiffWithinAt
  have hft_cd : ContDiffOn ℝ 2 (ftA G μ) U' := fun p hp =>
    (hft.1 μ hμ p (hUQ hp)).contDiffWithinAt
  have hMf : ∀ p ∈ Kp, ‖actionS0 Fz (μ, p.2) p.1‖ ≤ Real.pi * Fz.L :=
    fun p _ => norm_actionS0_le Fz (μ, p.2) p.1
  have key := contDiffOn_C3_of_partials_C2 hUo hKU hKD
    (f := fun q : ℝ × ℝ => actionS0 Fz (μ, q.2) q.1) hfx_d hft_d hfx_cd hft_cd hMf0 hM0 hMf hbx hbt
  intro i hi p hp
  exact key.2 i hi p hp

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.actionBdd_of_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actionBdd_of_ctx

end FormalResearch.JacobiEigenvectors.TheoremA

end
