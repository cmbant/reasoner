module

public import Mathlib

/-!
# Paper J, Milestone M2 (bulk action bound): derivative bounds for implicit roots

For `T : (ℝ × ℝ) × ℝ → ℝ` and `η : ℝ × ℝ → ℝ` with `T (p, η p) = 0` near `p` and `∂_u T (p, η p) ≠ 0`,
the first two derivatives of `η` at `p` are bounded by the first two derivatives of `T` at `(p, η p)`
and `1 / |∂_u T|` (`root_bound`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FormalResearch.JacobiEigenvectors.TheoremA

/-- The vertical direction `e = ((0,0),1)` of `(ℝ × ℝ) × ℝ`. -/
def eU : (ℝ × ℝ) × ℝ := ((0, 0), 1)

lemma fderiv_vert (T : (ℝ × ℝ) × ℝ → ℝ) (q : (ℝ × ℝ) × ℝ) (α : ℝ) :
    fderiv ℝ T q ((0, 0), α) = α * fderiv ℝ T q eU := by
  have : ((0, 0), α) = α • eU := by simp [eU]
  rw [this, map_smul, smul_eq_mul]

/-- First implicit-derivative identity. -/
lemma root_fderiv_eq {T : (ℝ × ℝ) × ℝ → ℝ} {η : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hT : ContDiffAt ℝ 1 T (p, η p)) (hη : ContDiffAt ℝ 1 η p)
    (hz : ∀ᶠ p' in 𝓝 p, T (p', η p') = 0) (v : ℝ × ℝ) :
    fderiv ℝ T (p, η p) (v, 0) + fderiv ℝ η p v * fderiv ℝ T (p, η p) eU = 0 := by
  have hTd : HasFDerivAt T (fderiv ℝ T (p, η p)) (p, η p) :=
    (hT.differentiableAt (by norm_num)).hasFDerivAt
  have hηd : HasFDerivAt η (fderiv ℝ η p) p := (hη.differentiableAt (by norm_num)).hasFDerivAt
  have hpair : HasFDerivAt (fun p' => (p', η p')) ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ η p)) p :=
    (hasFDerivAt_id p).prodMk hηd
  have hcomp := hTd.comp p hpair
  have hzero : HasFDerivAt (fun p' => T (p', η p')) (0 : (ℝ × ℝ) →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (hz.mono fun p' h => h)
  have := hcomp.unique hzero
  have h2 := congrArg (fun L => L v) this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply] at h2
  have h3 : (fderiv ℝ η p v, (fderiv ℝ η p v)) = (fderiv ℝ η p v, fderiv ℝ η p v) := rfl
  have h4 : (v, fderiv ℝ η p v) = (v, 0) + ((0, 0), fderiv ℝ η p v) := by simp
  rw [h4, map_add, fderiv_vert] at h2
  linarith


/-- Second implicit-derivative identity. -/
lemma root_fderiv2_eq {T : (ℝ × ℝ) × ℝ → ℝ} {η : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hT : ∀ᶠ p' in 𝓝 p, ContDiffAt ℝ 2 T (p', η p')) (hη : ∀ᶠ p' in 𝓝 p, ContDiffAt ℝ 2 η p')
    (hz : ∀ᶠ p' in 𝓝 p, T (p', η p') = 0) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ T) (p, η p) (w, fderiv ℝ η p w) (v, fderiv ℝ η p v) +
      fderiv ℝ (fderiv ℝ η) p w v * fderiv ℝ T (p, η p) eU = 0 := by
  have hT0 : ContDiffAt ℝ 2 T (p, η p) := hT.self_of_nhds
  have hη0 : ContDiffAt ℝ 2 η p := hη.self_of_nhds
  -- the first identity near `p`
  have hg : ∀ᶠ p' in 𝓝 p, fderiv ℝ T (p', η p') (v, 0) + fderiv ℝ η p' v * fderiv ℝ T (p', η p') eU = 0 := by
    filter_upwards [hT, hη, hz.eventually_nhds] with p' h1 h2 h3
    exact root_fderiv_eq (h1.of_le (by norm_num)) (h2.of_le (by norm_num)) h3 v
  have hdT : HasFDerivAt (fderiv ℝ T) (fderiv ℝ (fderiv ℝ T) (p, η p)) (p, η p) :=
    ((hT0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hηd : HasFDerivAt η (fderiv ℝ η p) p := ((hη0.differentiableAt (by norm_num))).hasFDerivAt
  have hdη : HasFDerivAt (fderiv ℝ η) (fderiv ℝ (fderiv ℝ η) p) p :=
    ((hη0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hpair : HasFDerivAt (fun p' => (p', η p')) ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ η p)) p :=
    (hasFDerivAt_id p).prodMk hηd
  have hF : HasFDerivAt (fun p' => fderiv ℝ T (p', η p'))
      ((fderiv ℝ (fderiv ℝ T) (p, η p)).comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ η p))) p :=
    hdT.comp p hpair
  have hcv : HasFDerivAt (fun _ : ℝ × ℝ => ((v, (0 : ℝ)) : (ℝ × ℝ) × ℝ)) (0 : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ)) p :=
    hasFDerivAt_const _ p
  have hce : HasFDerivAt (fun _ : ℝ × ℝ => eU) (0 : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ)) p := hasFDerivAt_const _ p
  have hA := hF.clm_apply hcv
  have hE := hF.clm_apply hce
  have hcvv : HasFDerivAt (fun _ : ℝ × ℝ => v) (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := hasFDerivAt_const _ p
  have hB := hdη.clm_apply hcvv
  have hGfull := hA.add (hB.mul hE)
  have hzero : HasFDerivAt (fun p' => fderiv ℝ T (p', η p') (v, 0) + fderiv ℝ η p' v * fderiv ℝ T (p', η p') eU)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (hg.mono fun p' h => h)
  have huniq := hGfull.unique hzero
  have h2 := congrArg (fun L => L w) huniq
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    smul_apply, map_zero, zero_add, smul_eq_mul, zero_apply] at h2
  have h4 : (v, fderiv ℝ η p v) = (v, 0) + fderiv ℝ η p v • eU := by simp [eU]
  rw [h4, map_add, map_smul, smul_eq_mul]
  linarith


lemma norm_prod_le_of_bound {E : Type*} [NormedAddCommGroup E] (w : E) (α : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hα : |α| ≤ c * ‖w‖) : ‖(w, α)‖ ≤ (1 + c) * ‖w‖ := by
  rw [Prod.norm_def, max_le_iff]
  have h0 := norm_nonneg w
  rw [Real.norm_eq_abs]
  constructor <;> nlinarith only [h0, hα, hc]

/-- Bounds on the first two derivatives of an implicit root. -/
lemma root_bound {T : (ℝ × ℝ) × ℝ → ℝ} {η : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hT : ∀ᶠ p' in 𝓝 p, ContDiffAt ℝ 2 T (p', η p')) (hη : ∀ᶠ p' in 𝓝 p, ContDiffAt ℝ 2 η p')
    (hz : ∀ᶠ p' in 𝓝 p, T (p', η p') = 0) {m B1 B2 : ℝ} (hm : 0 < m)
    (hTu : m ≤ |fderiv ℝ T (p, η p) eU|) (hB1 : ‖fderiv ℝ T (p, η p)‖ ≤ B1)
    (hB2 : ‖fderiv ℝ (fderiv ℝ T) (p, η p)‖ ≤ B2) :
    ‖fderiv ℝ η p‖ ≤ B1 / m ∧ ‖fderiv ℝ (fderiv ℝ η) p‖ ≤ B2 * (1 + B1 / m) ^ 2 / m := by
  have hB1n : 0 ≤ B1 := (norm_nonneg _).trans hB1
  have hB2n : 0 ≤ B2 := (ContinuousLinearMap.opNorm_nonneg _).trans hB2
  have hT0 : ContDiffAt ℝ 2 T (p, η p) := hT.self_of_nhds
  have hη0 : ContDiffAt ℝ 2 η p := hη.self_of_nhds
  have hTu0 : 0 < |fderiv ℝ T (p, η p) eU| := lt_of_lt_of_le hm hTu
  set Tu := fderiv ℝ T (p, η p) eU with hTu_def
  have hnorm_le : ∀ (L : (ℝ × ℝ) × ℝ →L[ℝ] ℝ) (x : (ℝ × ℝ) × ℝ), |L x| ≤ ‖L‖ * ‖x‖ := fun L x => by
    simpa [Real.norm_eq_abs] using L.le_opNorm x
  have h1 : ‖fderiv ℝ η p‖ ≤ B1 / m := by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hB1n hm.le) fun v => ?_
    have h := root_fderiv_eq (hT0.of_le (by norm_num)) (hη0.of_le (by norm_num)) hz v
    rw [← hTu_def] at h
    have h2 : |fderiv ℝ η p v| * |Tu| = |fderiv ℝ T (p, η p) (v, 0)| := by
      rw [← abs_mul, show fderiv ℝ η p v * Tu = -(fderiv ℝ T (p, η p) (v, 0)) by linarith, abs_neg]
    have h3 : |fderiv ℝ T (p, η p) (v, 0)| ≤ B1 * ‖v‖ := by
      refine (hnorm_le _ _).trans (mul_le_mul hB1 ?_ (norm_nonneg _) hB1n)
      simp [Prod.norm_def]
    rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hm]
    calc |fderiv ℝ η p v| * m ≤ |fderiv ℝ η p v| * |Tu| := mul_le_mul_of_nonneg_left hTu (abs_nonneg _)
      _ ≤ B1 * ‖v‖ := h2 ▸ h3
  refine ⟨h1, ?_⟩
  have hc : 0 ≤ B1 / m := div_nonneg hB1n hm.le
  have hhat : ∀ w : ℝ × ℝ, ‖(w, fderiv ℝ η p w)‖ ≤ (1 + B1 / m) * ‖w‖ := fun w =>
    norm_prod_le_of_bound w _ hc (by
      have := (fderiv ℝ η p).le_opNorm w
      rw [Real.norm_eq_abs] at this
      exact this.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
  have hN : 0 ≤ B2 * (1 + B1 / m) ^ 2 / m := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hN fun w => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h := root_fderiv2_eq hT hη hz v w
  rw [← hTu_def] at h
  have h2 : |fderiv ℝ (fderiv ℝ η) p w v| * |Tu| =
      |fderiv ℝ (fderiv ℝ T) (p, η p) (w, fderiv ℝ η p w) (v, fderiv ℝ η p v)| := by
    rw [← abs_mul, show fderiv ℝ (fderiv ℝ η) p w v * Tu = -(fderiv ℝ (fderiv ℝ T) (p, η p) (w, fderiv ℝ η p w)
      (v, fderiv ℝ η p v)) by linarith, abs_neg]
  have h3 : |fderiv ℝ (fderiv ℝ T) (p, η p) (w, fderiv ℝ η p w) (v, fderiv ℝ η p v)| ≤
      B2 * ((1 + B1 / m) * ‖w‖) * ((1 + B1 / m) * ‖v‖) := by
    have e1 := (fderiv ℝ (fderiv ℝ T) (p, η p)).le_opNorm (w, fderiv ℝ η p w)
    have e2 := ((fderiv ℝ (fderiv ℝ T) (p, η p)) (w, fderiv ℝ η p w)).le_opNorm (v, fderiv ℝ η p v)
    rw [Real.norm_eq_abs] at e2
    calc _ ≤ ‖(fderiv ℝ (fderiv ℝ T) (p, η p)) (w, fderiv ℝ η p w)‖ * ‖(v, fderiv ℝ η p v)‖ := e2
      _ ≤ (B2 * ((1 + B1 / m) * ‖w‖)) * ((1 + B1 / m) * ‖v‖) := by
        refine mul_le_mul ?_ (hhat v) (norm_nonneg _) (by positivity)
        exact e1.trans (mul_le_mul hB2 (hhat w) (norm_nonneg _) hB2n)
  have hv : |fderiv ℝ (fderiv ℝ η) p w v| * m ≤ B2 * (1 + B1 / m) ^ 2 * ‖w‖ * ‖v‖ := by
    calc |fderiv ℝ (fderiv ℝ η) p w v| * m ≤ |fderiv ℝ (fderiv ℝ η) p w v| * |Tu| :=
          mul_le_mul_of_nonneg_left hTu (abs_nonneg _)
      _ ≤ _ := by rw [h2]; refine h3.trans (le_of_eq ?_); ring
  rw [Real.norm_eq_abs, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm]
  exact hv

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.root_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms root_bound

end FormalResearch.JacobiEigenvectors.TheoremA

end
