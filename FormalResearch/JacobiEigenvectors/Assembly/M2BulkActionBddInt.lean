module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2ParamInt
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkActionBddCalc

/-!
# Paper J, Milestone M2 (bulk action bound): uniform jet bounds of weighted parametric integrals

`BJ.integral`: if `Ψ μ (x, s)` has a uniform `C^2` jet bound on `S × [0, 1]`, so does
`x ↦ ∫_0^1 w(s) Ψ μ (x, s) ds` on `S` (`w` interval integrable).
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace FormalResearch.JacobiEigenvectors.TheoremA

variable {Par : Type*}

lemma norm_iteratedFDeriv_one_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 1 f x‖ = ‖fderiv ℝ f x‖ := by
  have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := 0)
  rw [norm_iteratedFDeriv_zero] at this
  exact this.symm

lemma norm_iteratedFDeriv_two_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := 1)
  rw [norm_iteratedFDeriv_one_eq] at h1
  exact h1.symm

/-- Pointwise `C^2` regularity and norm bounds for the weighted integral `x ↦ ∫ w(s) Ψ(x,s) ds`,
where `Ψ` is `C^2` on a neighbourhood of `{x} × [0, 1]`. -/
lemma integral_C2_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1) {Ψ : X × ℝ → ℝ} {x : X}
    (hΨ : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 Ψ (x, s)) {C : ℝ}
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i ≤ 2, ‖iteratedFDeriv ℝ i Ψ (x, s)‖ ≤ C) :
    ContDiffAt ℝ 2 (fun p => ∫ s in (0 : ℝ)..1, w s * Ψ (p, s)) x ∧
      ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun p => ∫ s in (0 : ℝ)..1, w s * Ψ (p, s)) x‖ ≤
        (∫ s in (0 : ℝ)..1, |w s|) * (max C 0 * (1 + ‖ContinuousLinearMap.inl ℝ X ℝ‖) *
          (1 + ‖(ContinuousLinearMap.compL ℝ X (X × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ X ℝ)‖)) := by
  set O : Set (X × ℝ) := {y | ContDiffAt ℝ 2 Ψ y} with hO
  have hOo : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact hy.eventually (by simp)
  have hsub : ({x} : Set X) ×ˢ Icc (0 : ℝ) 1 ⊆ O := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    have hy' : y = x := hy
    subst hy'
    exact hΨ s hs
  obtain ⟨U, V, hU, hV, hxU, hIV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hOo hsub
  have hΨ2 : ContDiffOn ℝ 2 Ψ (U ×ˢ V) := fun y hy => (hUV hy).contDiffWithinAt
  have hx : x ∈ U := hxU rfl
  have hUVo : IsOpen (U ×ˢ V) := hU.prod hV
  let inl : X →L[ℝ] X × ℝ := ContinuousLinearMap.inl ℝ X ℝ
  let Φ1 : X → ℝ → X →L[ℝ] ℝ := fun p s => (fderiv ℝ Ψ (p, s)).comp inl
  let post : ((X × ℝ) →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ X (X × ℝ) ℝ).flip inl
  let Φ2 : X → ℝ → X →L[ℝ] (X →L[ℝ] ℝ) := fun p s => post.comp ((fderiv ℝ (fderiv ℝ Ψ) (p, s)).comp inl)
  have hΨ1_cd : ContDiffOn ℝ 1 (fderiv ℝ Ψ) (U ×ˢ V) := by
    intro q hq
    exact ((hΨ2.contDiffAt (hUVo.mem_nhds hq)).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffWithinAt
  have hΨ2_c : ContinuousOn (fderiv ℝ (fderiv ℝ Ψ)) (U ×ˢ V) := by
    intro q hq
    exact ((hΨ1_cd.contDiffAt (hUVo.mem_nhds hq)).fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.continuousWithinAt
  have hsub' : U ×ˢ Icc (0 : ℝ) 1 ⊆ U ×ˢ V := Set.prod_mono subset_rfl hIV
  have hΦc : ContinuousOn (fun q : X × ℝ => Ψ (q.1, q.2)) (U ×ˢ Icc 0 1) := hΨ2.continuousOn.mono hsub'
  have hΦ1c : ContinuousOn (fun q : X × ℝ => Φ1 q.1 q.2) (U ×ˢ Icc 0 1) :=
    (post.continuous.comp_continuousOn hΨ1_cd.continuousOn).mono hsub'
  have hΦ2c : ContinuousOn (fun q : X × ℝ => Φ2 q.1 q.2) (U ×ˢ Icc 0 1) :=
    (continuousOn_const.clm_comp (hΨ2_c.clm_comp continuousOn_const)).mono hsub'
  have hd1 : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun x => Ψ (x, s)) (Φ1 p s) p := by
    intro p hp s hs
    have hq : (p, s) ∈ U ×ˢ V := ⟨hp, hIV hs⟩
    have hd := (hΨ2.contDiffAt (hUVo.mem_nhds hq)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hin : HasFDerivAt (fun x : X => (x, s)) inl p := (hasFDerivAt_id p).prodMk (hasFDerivAt_const s p)
    exact hd.comp p hin
  have hd2 : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun x => Φ1 x s) (Φ2 p s) p := by
    intro p hp s hs
    have hq : (p, s) ∈ U ×ˢ V := ⟨hp, hIV hs⟩
    have hd := (hΨ1_cd.contDiffAt (hUVo.mem_nhds hq)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hin : HasFDerivAt (fun x : X => (x, s)) inl p := (hasFDerivAt_id p).prodMk (hasFDerivAt_const s p)
    exact (post.hasFDerivAt.comp p (hd.comp p hin))
  obtain ⟨hcd, hf1, hf2⟩ := contDiffOn_weighted_intervalIntegral_C2 hw hU hΦc hΦ1c hΦ2c hd1 hd2
  refine ⟨hcd.contDiffAt (hU.mem_nhds hx), fun i hi => ?_⟩
  set W : ℝ := ∫ s in (0 : ℝ)..1, |w s|
  set C0 : ℝ := max C 0
  have hC0 : 0 ≤ C0 := le_max_right _ _
  have hinl : 0 ≤ ‖inl‖ := ContinuousLinearMap.opNorm_nonneg _
  have hpost : 0 ≤ ‖post‖ := ContinuousLinearMap.opNorm_nonneg _
  have hΨb : ∀ s ∈ Icc (0 : ℝ) 1, ‖Ψ (x, s)‖ ≤ C0 := fun s hs => by
    have := hC s hs 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hΨ1b : ∀ s ∈ Icc (0 : ℝ) 1, ‖Φ1 x s‖ ≤ C0 * ‖inl‖ := fun s hs => by
    have h1 := hC s hs 1 (by norm_num)
    rw [norm_iteratedFDeriv_one_eq] at h1
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) hinl)
  have hΨ2b : ∀ s ∈ Icc (0 : ℝ) 1, ‖Φ2 x s‖ ≤ ‖post‖ * (C0 * ‖inl‖) := fun s hs => by
    have h1 := hC s hs 2 le_rfl
    rw [norm_iteratedFDeriv_two_eq] at h1
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hpost)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) hinl
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg zero_le_one fun s _ => abs_nonneg _
  have hB1 : C0 * (1 + ‖inl‖) * (1 + ‖post‖) ≥ C0 := by nlinarith only [hC0, hinl, hpost, mul_nonneg hC0 hinl, mul_nonneg hC0 hpost, mul_nonneg (mul_nonneg hC0 hinl) hpost]
  have hB2 : C0 * (1 + ‖inl‖) * (1 + ‖post‖) ≥ C0 * ‖inl‖ := by nlinarith only [hC0, hinl, hpost, mul_nonneg hC0 hinl, mul_nonneg hC0 hpost, mul_nonneg (mul_nonneg hC0 hinl) hpost]
  have hB3 : C0 * (1 + ‖inl‖) * (1 + ‖post‖) ≥ ‖post‖ * (C0 * ‖inl‖) := by nlinarith only [hC0, hinl, hpost, mul_nonneg hC0 hinl, mul_nonneg hC0 hpost, mul_nonneg (mul_nonneg hC0 hinl) hpost]
  have hBn : 0 ≤ C0 * (1 + ‖inl‖) * (1 + ‖post‖) := by positivity
  interval_cases i
  · rw [norm_iteratedFDeriv_zero]
    have := norm_weighted_intervalIntegral_le hw (g := fun s => Ψ (x, s)) hΨb
    simp only [smul_eq_mul] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hW)
    rw [max_eq_left hC0] 
    exact hB1
  · rw [norm_iteratedFDeriv_one_eq, hf1 x hx]
    have := norm_weighted_intervalIntegral_le hw (g := fun s => Φ1 x s) hΨ1b
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hW)
    rw [max_eq_left (mul_nonneg hC0 hinl)]
    exact hB2
  · rw [norm_iteratedFDeriv_two_eq, hf2 x hx]
    have := norm_weighted_intervalIntegral_le hw (g := fun s => Φ2 x s) hΨ2b
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hW)
    rw [max_eq_left (mul_nonneg hpost (mul_nonneg hC0 hinl))]
    exact hB3

/-- `BJ.integral`: uniform `C^2` jet bound of a weighted parametric integral. -/
lemma BJ.integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1) {Ψ : Par → X × ℝ → ℝ} {K : Set Par}
    {S : Set X} (hΨ : BJ 2 Ψ K (S ×ˢ Icc (0 : ℝ) 1)) :
    BJ 2 (fun μ x => ∫ s in (0 : ℝ)..1, w s * Ψ μ (x, s)) K S := by
  obtain ⟨C, hC⟩ := hΨ.2
  refine ⟨fun μ hμ x hx => (integral_C2_bound hw (fun s hs => hΨ.1 μ hμ (x, s) ⟨hx, hs⟩)
    (fun s hs i hi => hC μ hμ (x, s) ⟨hx, hs⟩ i hi)).1, ?_⟩
  refine ⟨(∫ s in (0 : ℝ)..1, |w s|) * (max C 0 * (1 + ‖ContinuousLinearMap.inl ℝ X ℝ‖) *
          (1 + ‖(ContinuousLinearMap.compL ℝ X (X × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ X ℝ)‖)),
    fun μ hμ x hx i hi => ?_⟩
  exact (integral_C2_bound hw (fun s hs => hΨ.1 μ hμ (x, s) ⟨hx, hs⟩)
    (fun s hs i hi => hC μ hμ (x, s) ⟨hx, hs⟩ i hi)).2 i hi

/-- Continuity of a parametric double integral over `[0,1]²` on a set `A`. -/
lemma continuousOn_double_integral {X : Type*} [TopologicalSpace X] {A : Set X}
    {φ : X → ℝ → ℝ → ℝ}
    (hφ : ContinuousOn (fun z : X × ℝ × ℝ => φ z.1 z.2.1 z.2.2) (A ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) :
    ContinuousOn (fun x => ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, φ x σ τ) A := by
  let c : ℝ → ℝ := fun σ => max 0 (min σ 1)
  have hc : Continuous c := by fun_prop
  have hcI : ∀ σ, c σ ∈ Icc (0 : ℝ) 1 := fun σ => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcid : ∀ σ ∈ Icc (0 : ℝ) 1, c σ = σ := fun σ hσ => by
    simp only [c]; rw [min_eq_left hσ.2, max_eq_right hσ.1]
  let φ' : A × ℝ × ℝ → ℝ := fun z => φ z.1.1 (c z.2.1) (c z.2.2)
  have hφ' : Continuous φ' := by
    have hg : Continuous (fun z : A × ℝ × ℝ => (z.1.1, (c z.2.1, c z.2.2))) := by fun_prop
    have := hφ.comp_continuous hg (fun z => ⟨z.1.2, hcI _, hcI _⟩)
    exact this
  have hinner : Continuous (fun z : A × ℝ => ∫ τ in (0 : ℝ)..1, φ' (z.1, z.2, τ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (z : A × ℝ) τ => φ' (z.1, z.2, τ)) (by
        have : Continuous (fun p : (A × ℝ) × ℝ => φ' (p.1.1, p.1.2, p.2)) := by fun_prop
        exact this) 0 1
  have houter : Continuous (fun z : A => ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, φ' (z, σ, τ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (z : A) σ => ∫ τ in (0 : ℝ)..1, φ' (z, σ, τ)) (by
        have : Continuous (fun p : A × ℝ => ∫ τ in (0 : ℝ)..1, φ' (p.1, p.2, τ)) := hinner
        exact this) 0 1
  rw [continuousOn_iff_continuous_domRestrict]
  refine houter.congr fun z => ?_
  simp only [Set.domRestrict_apply, φ']
  refine intervalIntegral.integral_congr fun σ hσ => intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le zero_le_one] at hσ hτ
  simp only [hcid σ hσ, hcid τ hτ]

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.BJ.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BJ.integral

end FormalResearch.JacobiEigenvectors.TheoremA

end
