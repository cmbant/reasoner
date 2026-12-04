module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperXsplitNear
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Bdry
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Ext
public import FormalResearch.ModularBootstrap.Upper.Ramped.LangerTauBounds

/-!
# FIVE-U package E0 (iii): the `τ`-derivatives of `Ψ_δ` on `τ > 0`

For `τ > 0`, `Ψ_δ(τ) = F(x(τ)) h(τ)`, `F = δφ_δ`, `x = τ^{-1}` (`langerTauInv`), `h(τ) = (3π k_tip)^{-1} τ^{-1/2}`.  This file computes the first two
derivatives of `psiDelta δ` on `(0, ∞)` in terms of `F, F', F''` at `x(τ)`, `p = 1/τ'(x)`, `τ''(x)` (`psiDelta_hasDerivAt`).
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open OuterStrip FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

lemma hasDerivAt_dphiOf' (D : OuterStripDatum) {δ y : ℝ} (hy : xiStar < y) :
    HasDerivAt (D.dphi δ) (deriv (D.dphi δ) y) y := by
  obtain ⟨_, -, Θ1, _, hd1, -, -⟩ := D.thetaOutT_data
  have h1 : HasDerivAt (fun τ => -D.thetaOutT τ + gfun (1 - δ) τ) (-Θ1 (tauOfX y) + g1 (1 - δ) (tauOfX y)) (tauOfX y) :=
    (hd1 (tauOfX y)).neg.add (hasDerivAt_gfun _ (tauOfX y))
  have hth : HasDerivAt (fun w => -D.thetaOutT (tauOfX w) + gfun (1 - δ) (tauOfX w))
      ((-Θ1 (tauOfX y) + g1 (1 - δ) (tauOfX y)) * tx y) y :=
    h1.scomp y (hasDerivAt_tauOfX hy) |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hev : ∀ᶠ w in 𝓝 y, xiStar < w := Ioi_mem_nhds hy
  have hF : D.dphi δ =ᶠ[𝓝 y] fun w => -D.thetaOutT (tauOfX w) + gfun (1 - δ) (tauOfX w) :=
    hev.mono fun w hw => dphiOf_eq D hw
  exact (hth.congr_of_eventuallyEq hF).differentiableAt.hasDerivAt

lemma hasDerivAt_dphi' {δ y : ℝ} (hy : xiStar < y) :
    HasDerivAt (dphi δ) (deriv (dphi δ) y) y :=
  hasDerivAt_dphiOf' virasoroOuterStripDatum hy

lemma differentiableAt_deriv_dphiOf' (D : OuterStripDatum) {δ y : ℝ} (hy : xiStar < y) :
    DifferentiableAt ℝ (deriv (D.dphi δ)) y := by
  obtain ⟨_, -, Θ1, Θ2, hd1, hd2, -, -, -, -⟩ := D.thetaOutT_data
  have hev : ∀ᶠ w in 𝓝 y, xiStar < w := Ioi_mem_nhds hy
  have hFd : ∀ w, xiStar < w →
      deriv (D.dphi δ) w = (-Θ1 (tauOfX w) + g1 (1 - δ) (tauOfX w)) * tx w := by
    intro w hw
    have h1 : HasDerivAt (fun τ => -D.thetaOutT τ + gfun (1 - δ) τ)
        (-Θ1 (tauOfX w) + g1 (1 - δ) (tauOfX w)) (tauOfX w) :=
      (hd1 (tauOfX w)).neg.add (hasDerivAt_gfun _ (tauOfX w))
    have hth : HasDerivAt (fun v => -D.thetaOutT (tauOfX v) + gfun (1 - δ) (tauOfX v))
        ((-Θ1 (tauOfX w) + g1 (1 - δ) (tauOfX w)) * tx w) w :=
      h1.scomp w (hasDerivAt_tauOfX hw) |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
    have hF : D.dphi δ =ᶠ[𝓝 w] fun v => -D.thetaOutT (tauOfX v) + gfun (1 - δ) (tauOfX v) :=
      (show ∀ᶠ v in 𝓝 w, xiStar < v from Ioi_mem_nhds hw).mono fun v hv => dphiOf_eq D hv
    exact (hF.deriv_eq).trans hth.deriv
  have heq : deriv (D.dphi δ) =ᶠ[𝓝 y] fun w => (-Θ1 (tauOfX w) + g1 (1 - δ) (tauOfX w)) * tx w :=
    hev.mono fun w hw => hFd w hw
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  have h3 : HasDerivAt (fun w => -Θ1 (tauOfX w) + g1 (1 - δ) (tauOfX w))
      ((-Θ2 (tauOfX y) + g2 (1 - δ) (tauOfX y)) * tx y) y := by
    have h2 : HasDerivAt (fun τ => -Θ1 τ + g1 (1 - δ) τ) (-Θ2 (tauOfX y) + g2 (1 - δ) (tauOfX y)) (tauOfX y) :=
      (hd2 (tauOfX y)).neg.add (hasDerivAt_g1 _ (tauOfX y))
    exact h2.scomp y (hasDerivAt_tauOfX hy) |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
  exact (h3.mul (hasDerivAt_tx hy)).differentiableAt

lemma differentiableAt_deriv_dphi' {δ y : ℝ} (hy : xiStar < y) :
    DifferentiableAt ℝ (deriv (dphi δ)) y :=
  differentiableAt_deriv_dphiOf' virasoroOuterStripDatum hy

lemma langerTauInv_gt {τ : ℝ} (hτ : 0 < τ) : xiStar < langerTauInv τ := by
  have h1 := (langerTauInv_spec hτ.le).1
  rcases h1.eq_or_lt with h | h
  · exfalso
    have := langerTau_langerTauInv hτ.le
    rw [← h, langerTau_xiStar] at this
    linarith
  · exact h

lemma hasDerivAt_deriv_langerTau {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv langerTau) (deriv (deriv langerTau) x) x :=
  ((contDiffOn_deriv_langerTau.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt

/-- `h(τ) = (3π k_tip)^{-1} τ^{-1/2}`. -/
noncomputable def hh (τ : ℝ) : ℝ := tipC⁻¹ * τ ^ (-(1 / 2) : ℝ)

lemma psiPosOf_eq (D : OuterStripDatum) {δ τ : ℝ} (hτ : 0 < τ) :
    psiPosOf D δ τ = D.dphi δ (langerTauInv τ) * hh τ := by
  unfold psiPosOf hh tipC
  rw [Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow]
  have := kTip_pos
  field_simp

lemma psiDelta_eq_of_pos {δ τ : ℝ} (hτ : 0 < τ) : psiDelta δ τ = dphi δ (langerTauInv τ) * hh τ := by
  unfold psiDelta
  simp only [hτ, ↓reduceIte]
  exact psiPosOf_eq virasoroOuterStripDatum hτ

/-- The first derivative formula over any `D : OuterStripDatum`. -/
noncomputable def Psi1Of (D : OuterStripDatum) (δ τ : ℝ) : ℝ :=
  deriv (D.dphi δ) (langerTauInv τ) * (deriv langerTau (langerTauInv τ))⁻¹ * hh τ +
    D.dphi δ (langerTauInv τ) * (tipC⁻¹ * (-(1 / 2) * τ ^ (-(3 / 2) : ℝ)))

/-- The second derivative formula over any `D : OuterStripDatum`. -/
noncomputable def Psi2Of (D : OuterStripDatum) (δ τ : ℝ) : ℝ :=
  let x := langerTauInv τ
  let p := (deriv langerTau x)⁻¹
  deriv (deriv (D.dphi δ)) x * p ^ 2 * hh τ +
    deriv (D.dphi δ) x * (-(deriv (deriv langerTau) x) * p ^ 3) * hh τ +
    2 * (deriv (D.dphi δ) x * p * (tipC⁻¹ * (-(1 / 2) * τ ^ (-(3 / 2) : ℝ)))) +
    D.dphi δ x * (tipC⁻¹ * (3 / 4 * τ ^ (-(5 / 2) : ℝ)))

/-- The first derivative formula. -/
noncomputable abbrev Psi1 (δ τ : ℝ) : ℝ := Psi1Of virasoroOuterStripDatum δ τ

/-- The second derivative formula. -/
noncomputable abbrev Psi2 (δ τ : ℝ) : ℝ := Psi2Of virasoroOuterStripDatum δ τ

lemma hasDerivAt_hh {τ : ℝ} (hτ : 0 < τ) : HasDerivAt hh (tipC⁻¹ * (-(1 / 2) * τ ^ (-(3 / 2) : ℝ))) τ := by
  have := (Real.hasDerivAt_rpow_const (x := τ) (p := -(1 / 2 : ℝ)) (Or.inl hτ.ne')).const_mul tipC⁻¹
  refine this.congr_deriv ?_
  norm_num

lemma hasDerivAt_hh' {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun τ : ℝ => tipC⁻¹ * (-(1 / 2) * τ ^ (-(3 / 2) : ℝ))) (tipC⁻¹ * (3 / 4 * τ ^ (-(5 / 2) : ℝ))) τ := by
  have := ((Real.hasDerivAt_rpow_const (x := τ) (p := -(3 / 2 : ℝ)) (Or.inl hτ.ne')).const_mul (-(1 / 2 : ℝ))).const_mul
    tipC⁻¹
  refine this.congr_deriv ?_
  rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num]
  ring

lemma hasDerivAt_xinv {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt langerTauInv (deriv langerTau (langerTauInv τ))⁻¹ τ := hasDerivAt_langerTauInv hτ

/-- `p = 1/τ'(x(τ))` has derivative `-τ''(x) p³`. -/
lemma hasDerivAt_pp {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun τ => (deriv langerTau (langerTauInv τ))⁻¹)
      (-(deriv (deriv langerTau) (langerTauInv τ)) * ((deriv langerTau (langerTauInv τ))⁻¹) ^ 3) τ := by
  have hx0 : 0 < langerTauInv τ := xiStar_pos.trans (langerTauInv_gt hτ)
  have h1 : HasDerivAt (fun s => deriv langerTau (langerTauInv s))
      (deriv (deriv langerTau) (langerTauInv τ) * (deriv langerTau (langerTauInv τ))⁻¹) τ :=
    (hasDerivAt_deriv_langerTau hx0).comp τ (hasDerivAt_xinv hτ)
  have hne : deriv langerTau (langerTauInv τ) ≠ 0 := (deriv_langerTau_pos hx0).ne'
  have := h1.inv hne
  refine this.congr_deriv ?_
  field_simp

/-- **Derivatives of `psiPosOf D` on `τ > 0` for any `D : OuterStripDatum`** (`E0 (iii)`). -/
theorem psiPosOf_hasDerivAt (D : OuterStripDatum) (δ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (psiPosOf D δ) (Psi1Of D δ τ) τ ∧ HasDerivAt (Psi1Of D δ) (Psi2Of D δ τ) τ := by
  have hx : xiStar < langerTauInv τ := langerTauInv_gt hτ
  have hxd := hasDerivAt_xinv hτ
  have hF0 := (hasDerivAt_dphiOf' D (δ := δ) hx).comp τ hxd
  have hF1 := ((differentiableAt_deriv_dphiOf' D (δ := δ) hx).hasDerivAt).comp τ hxd
  have hp := hasDerivAt_pp hτ
  have hh0 := hasDerivAt_hh hτ
  have hh1 := hasDerivAt_hh' hτ
  have hev : ∀ᶠ s in 𝓝 τ, psiPosOf D δ s = D.dphi δ (langerTauInv s) * hh s := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    exact psiPosOf_eq D hs
  refine ⟨?_, ?_⟩
  · have := hF0.mul hh0
    refine (this.congr_of_eventuallyEq hev).congr_deriv ?_
    unfold Psi1Of
    simp only [Function.comp_apply]
  · have heq : Psi1Of D δ =ᶠ[𝓝 τ] fun s => deriv (D.dphi δ) (langerTauInv s) * (deriv langerTau (langerTauInv s))⁻¹ * hh s +
        D.dphi δ (langerTauInv s) * (tipC⁻¹ * (-(1 / 2) * s ^ (-(3 / 2) : ℝ))) := Filter.Eventually.of_forall fun _ => rfl
    have h3 := (hF1.mul hp).mul (hasDerivAt_hh hτ) |>.add (hF0.mul hh1)
    refine (h3.congr_of_eventuallyEq heq).congr_deriv ?_
    unfold Psi2Of
    simp only [Function.comp_apply, Pi.mul_apply]
    ring

lemma deriv_psiPosOf_eq (D : OuterStripDatum) {δ τ : ℝ} (hτ : 0 < τ) :
    deriv (psiPosOf D δ) τ = Psi1Of D δ τ :=
  (psiPosOf_hasDerivAt D δ hτ).1.deriv

lemma deriv2_psiPosOf_eq (D : OuterStripDatum) {δ τ : ℝ} (hτ : 0 < τ) :
    deriv (deriv (psiPosOf D δ)) τ = Psi2Of D δ τ := by
  have heq : deriv (psiPosOf D δ) =ᶠ[𝓝 τ] Psi1Of D δ := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    exact deriv_psiPosOf_eq D hs
  rw [heq.deriv_eq]
  exact (psiPosOf_hasDerivAt D δ hτ).2.deriv

/-- **Derivatives of `psiDeltaOf D` on `τ > 0` for any `D : OuterTipDatum`.** -/
theorem psiDeltaOf_hasDerivAt (D : OuterTipDatum) (δ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (psiDeltaOf D δ) (Psi1Of D.toOuterStripDatum δ τ) τ ∧
      HasDerivAt (Psi1Of D.toOuterStripDatum δ) (Psi2Of D.toOuterStripDatum δ τ) τ := by
  obtain ⟨h1, h2⟩ := psiPosOf_hasDerivAt D.toOuterStripDatum δ hτ
  have hev : psiDeltaOf D δ =ᶠ[𝓝 τ] psiPosOf D.toOuterStripDatum δ := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    have hs0 : 0 < s := hs
    unfold psiDeltaOf psiPosOf
    simp only [hs0, ↓reduceIte]
  exact ⟨h1.congr_of_eventuallyEq hev, h2⟩

lemma deriv_psiDeltaOf_eq (D : OuterTipDatum) {δ τ : ℝ} (hτ : 0 < τ) :
    deriv (psiDeltaOf D δ) τ = Psi1Of D.toOuterStripDatum δ τ :=
  (psiDeltaOf_hasDerivAt D δ hτ).1.deriv

lemma deriv2_psiDeltaOf_eq (D : OuterTipDatum) {δ τ : ℝ} (hτ : 0 < τ) :
    deriv (deriv (psiDeltaOf D δ)) τ = Psi2Of D.toOuterStripDatum δ τ := by
  have heq : deriv (psiDeltaOf D δ) =ᶠ[𝓝 τ] Psi1Of D.toOuterStripDatum δ := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    exact deriv_psiDeltaOf_eq D hs
  rw [heq.deriv_eq]
  exact (psiDeltaOf_hasDerivAt D δ hτ).2.deriv

/-- **Derivatives of `psiDelta` on `τ > 0`.** -/
theorem psiDelta_hasDerivAt (δ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (psiDelta δ) (Psi1 δ τ) τ ∧ HasDerivAt (Psi1 δ) (Psi2 δ τ) τ := by
  obtain ⟨h1, h2⟩ := psiPosOf_hasDerivAt virasoroOuterStripDatum δ hτ
  have hev : psiDelta δ =ᶠ[𝓝 τ] psiPosOf virasoroOuterStripDatum δ := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    have hs0 : 0 < s := hs
    unfold psiDelta psiPosOf
    simp only [hs0, ↓reduceIte]
    rfl
  exact ⟨h1.congr_of_eventuallyEq hev, h2⟩

lemma deriv_psiDelta_eq {δ τ : ℝ} (hτ : 0 < τ) : deriv (psiDelta δ) τ = Psi1 δ τ :=
  (psiDelta_hasDerivAt δ hτ).1.deriv

lemma deriv2_psiDelta_eq {δ τ : ℝ} (hτ : 0 < τ) : deriv (deriv (psiDelta δ)) τ = Psi2 δ τ := by
  have heq : deriv (psiDelta δ) =ᶠ[𝓝 τ] Psi1 δ := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    exact deriv_psiDelta_eq hs
  rw [heq.deriv_eq]
  exact (psiDelta_hasDerivAt δ hτ).2.deriv

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
