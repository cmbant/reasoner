module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Zero

/-!
# FIVE-U package E0: the split `Ψ_hol = -ψ_0(-τ) + E_δ(τ)` and the `Cδ` size of `E_δ`

`ψ_0 = virasoroPsiEps 0` (`T_M = 0` at `ε = 0`) carries the `δ = 0` phase, `ψ_0(-τ) = √Y_0(τ) T_out(τY_0(τ))/(3π k_tip)`; the remainder
`E_δ(τ) = -√Y_0(τ) A_δ(τ Y_0(τ))/(2 · 3π k_tip)` is holomorphic with `|E_δ| ≤ C δ` and `|E_δ'(0)| ≤ C δ` (Cauchy).
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

lemma virasoroTM_zero {w : ℂ} (hw : ‖w‖ ≤ 1 / 16) : virasoroTM 0 w = 0 := by
  unfold virasoroTM
  simp only [le_refl, true_and, show (0 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceDIte]
  have := (Classical.choose_spec (virasoro_TM_exists 0 le_rfl (by norm_num))).2.2.1 w
    (mem_closedBall_zero_iff.mpr hw)
  have h0 : ‖Classical.choose (virasoro_TM_exists 0 le_rfl (by norm_num)) w‖ ≤ 0 := by simpa using this
  exact norm_le_zero_iff.mp h0

lemma tipC_eq : tipC = 2 * betaTip ^ (3 / 2 : ℝ) := by
  have hbt : betaTip ^ (3 / 2 : ℝ) = (3 / 4 : ℝ) * KTip := by linarith only [four_thirds_betaTip_rpow]
  have hk_eq : KTip = 2 * π * kTip := rfl
  rw [hbt]; unfold tipC; rw [hk_eq]; ring

/-- The remainder `E_δ`. -/
noncomputable def Edel (δ : ℝ) (τ : ℂ) : ℂ :=
  -(psiBase.Y0 τ ^ ((1 / 2 : ℝ) : ℂ)) / (tipC : ℂ) * (aArc δ (τ * psiBase.Y0 τ) / 2)

lemma psi0_eq {ρ0 MY : ℝ} (h : Rad ρ0 MY) {τ : ℂ} (hτ : ‖τ‖ ≤ ρ0) :
    virasoroPsiEps 0 (-τ) = psiBase.Y0 τ ^ ((1 / 2 : ℝ) : ℂ) / (tipC : ℂ) * psiBase.Tout (τ * psiBase.Y0 τ) := by
  unfold virasoroPsiEps
  simp only [le_refl, true_and, show (0 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte]
  simp only [neg_neg]
  rw [virasoroTM_zero (h.norm_w hτ).2, add_zero, tipC_eq]

lemma psiHol_split {δ ρ0 MY : ℝ} (h : Rad ρ0 MY) {τ : ℂ} (hτ : ‖τ‖ ≤ ρ0) :
    psiHol δ τ = -virasoroPsiEps 0 (-τ) + Edel δ τ := by
  rw [psi0_eq h hτ]
  unfold psiHol Edel
  ring

lemma Edel_differentiableOn {δ ρ0 MY : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : Rad ρ0 MY) :
    DifferentiableOn ℂ (Edel δ) (ball (0 : ℂ) ρ0) := by
  intro τ hτ
  have hτn : ‖τ‖ < ρ0 := mem_ball_zero_iff.mp hτ
  have hτY : τ ∈ ball (0 : ℂ) psiBase.rY := by
    rw [mem_ball_zero_iff]; exact hτn.trans h.ltY
  have hY : DifferentiableAt ℂ psiBase.Y0 τ := psiBase.hY0_diff.differentiableAt (isOpen_ball.mem_nhds hτY)
  have hsl : psiBase.Y0 τ ∈ Complex.slitPlane := (psiBase.hY0_pos τ hτY).2
  have hw : DifferentiableAt ℂ (fun τ => τ * psiBase.Y0 τ) τ := differentiableAt_id.mul hY
  have hA : DifferentiableAt ℂ (aArc δ) (τ * psiBase.Y0 τ) :=
    aArc_hasDerivAt hδ0 hδ1 (by have := (h.norm_w hτn.le).2; linarith)
  unfold Edel
  exact ((((hY.cpow_const hsl).neg).div_const _).mul ((hA.comp τ hw).div_const 2)).differentiableWithinAt

/-- `‖E_δ‖ ≤ C_E δ` on the disc. -/
lemma Edel_bound {δ ρ0 MY : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : Rad ρ0 MY) {τ : ℂ} (hτ : ‖τ‖ ≤ ρ0) :
    ‖Edel δ τ‖ ≤ MY ^ (1 / 2 : ℝ) / tipC * δ := by
  have hτY : τ ∈ ball (0 : ℂ) psiBase.rY := by
    rw [mem_ball_zero_iff]; exact hτ.trans_lt h.ltY
  unfold Edel
  rw [norm_mul, norm_div, norm_neg, Complex.norm_cpow_real, Complex.norm_real, Real.norm_of_nonneg tipC_pos.le]
  have h1 : ‖psiBase.Y0 τ‖ ^ (1 / 2 : ℝ) ≤ MY ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) (h.hY τ hτ) (by norm_num)
  have hw := h.norm_w hτ
  have hA : ‖aArc δ (τ * psiBase.Y0 τ)‖ ≤ 2 * δ := by
    have := aArc_norm_le hδ0 hδ1 (ρ := 1 / 16) hw.2 (by norm_num)
    have h3 : δ / (1 - 1 / 16) ≤ 2 * δ := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have h2 : ‖aArc δ (τ * psiBase.Y0 τ) / 2‖ ≤ δ := by
    rw [norm_div]; norm_num; linarith
  calc ‖psiBase.Y0 τ‖ ^ (1 / 2 : ℝ) / tipC * ‖aArc δ (τ * psiBase.Y0 τ) / 2‖
      ≤ MY ^ (1 / 2 : ℝ) / tipC * δ := by
        apply mul_le_mul (div_le_div_of_nonneg_right h1 tipC_pos.le) h2 (norm_nonneg _)
        exact div_nonneg (Real.rpow_nonneg h.hMY.le _) tipC_pos.le

/-- Cauchy: `‖E_δ'(0)‖ ≤ 2 C_E δ/ρ₀`. -/
lemma Edel_deriv_bound {δ ρ0 MY : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : Rad ρ0 MY) :
    ‖deriv (Edel δ) 0‖ ≤ MY ^ (1 / 2 : ℝ) / tipC * δ / (ρ0 / 2) := by
  have hr : 0 < ρ0 / 2 := half_pos h.pos
  have hd : DiffContOnCl ℂ (Edel δ) (ball (0 : ℂ) (ρ0 / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact (Edel_differentiableOn hδ0 hδ1 h).mono (closedBall_subset_ball (by linarith [h.pos]))
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd (fun z hz => ?_)
  have : ‖z‖ ≤ ρ0 := by
    rw [mem_sphere_zero_iff_norm] at hz; linarith [h.pos]
  exact Edel_bound hδ0 hδ1 h this

/-- A function real on the real axis has real derivative at `0`. -/
lemma deriv_real_of_conj {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball (0 : ℂ) r))
    (hc : ∀ a ∈ ball (0 : ℂ) r, f (starRingEnd ℂ a) = starRingEnd ℂ (f a)) : (deriv f 0).im = 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hdf : HasDerivAt f (deriv f 0) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact (hd.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have h1 := hdf.comp_ofReal
  have h2 := (hdf.real_of_complex).ofReal_comp
  have hev : (fun y : ℝ => f (y : ℂ)) =ᶠ[𝓝 (0 : ℝ)] fun y : ℝ => (((f (y : ℂ)).re : ℝ) : ℂ) := by
    have : ∀ᶠ y : ℝ in 𝓝 0, (y : ℂ) ∈ ball (0 : ℂ) r := by
      have hc0 : ContinuousAt (fun y : ℝ => (y : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
      exact hc0.eventually (isOpen_ball.mem_nhds (by simpa using h0))
    filter_upwards [this] with y hy
    have := hc _ hy
    rw [Complex.conj_ofReal] at this
    apply Complex.ext <;> simp [Complex.conj_eq_iff_im.mp this.symm]
  have h3 := h2.congr_of_eventuallyEq hev
  have := h1.unique h3
  rw [this]; simp

/-- `ψ_0'(0) = γ_0`, as a derivative statement. -/
lemma psi0_hasDerivAt : HasDerivAt (virasoroPsiEps 0) (gamma0 : ℂ) 0 := by
  obtain ⟨ρψ, rψ, Mψ, Cψ, rτ, hrψ, hlt, -, -, -, -, hA, -⟩ := virasoroPsiEps_spec
  obtain ⟨hdiff, hconj, -, -, hder⟩ := hA 0 le_rfl (by norm_num)
  have hρ : 0 < ρψ := hrψ.trans hlt
  have him := deriv_real_of_conj hρ hdiff hconj
  have hre : (deriv (virasoroPsiEps 0) 0).re = gamma0 := by
    have : |(deriv (virasoroPsiEps 0) 0).re - gamma0| ≤ 0 := by simpa using hder
    linarith [abs_nonneg ((deriv (virasoroPsiEps 0) 0).re - gamma0), abs_le.mp this]
  have hd : DifferentiableAt ℂ (virasoroPsiEps 0) 0 :=
    hdiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have := hd.hasDerivAt
  have e : deriv (virasoroPsiEps 0) 0 = (gamma0 : ℂ) := by apply Complex.ext <;> simp [him, hre]
  rwa [e] at this

/-! ### Parametrised split `psiHolOf D = -D.psi0(-τ) + Edel` over `D : OuterTipDatum` -/

lemma psi0Of_eq (D : OuterTipDatum) (τ : ℂ) :
    D.psi0 (-τ) = psiBase.Y0 τ ^ ((1 / 2 : ℝ) : ℂ) / (tipC : ℂ) * D.Tout (τ * psiBase.Y0 τ) := by
  unfold OuterTipDatum.psi0
  simp only [neg_neg]
  rw [tipC_eq]

lemma psiHolOf_split (D : OuterTipDatum) (δ : ℝ) (τ : ℂ) :
    psiHolOf D δ τ = -D.psi0 (-τ) + Edel δ τ := by
  rw [psi0Of_eq D τ]
  unfold psiHolOf Edel
  ring

lemma Edel_differentiableOnOf {D : OuterTipDatum} {δ ρ0 MY : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : RadOf D ρ0 MY) :
    DifferentiableOn ℂ (Edel δ) (ball (0 : ℂ) ρ0) := by
  intro τ hτ
  have hτn : ‖τ‖ < ρ0 := mem_ball_zero_iff.mp hτ
  have hτY : τ ∈ ball (0 : ℂ) psiBase.rY := by
    rw [mem_ball_zero_iff]; exact hτn.trans h.ltY
  have hY : DifferentiableAt ℂ psiBase.Y0 τ := psiBase.hY0_diff.differentiableAt (isOpen_ball.mem_nhds hτY)
  have hsl : psiBase.Y0 τ ∈ Complex.slitPlane := (psiBase.hY0_pos τ hτY).2
  have hw : DifferentiableAt ℂ (fun τ => τ * psiBase.Y0 τ) τ := differentiableAt_id.mul hY
  have hA : DifferentiableAt ℂ (aArc δ) (τ * psiBase.Y0 τ) :=
    aArc_hasDerivAt hδ0 hδ1 (by have := (h.norm_w hτn.le).2; linarith)
  unfold Edel
  exact ((((hY.cpow_const hsl).neg).div_const _).mul ((hA.comp τ hw).div_const 2)).differentiableWithinAt

lemma Edel_boundOf {D : OuterTipDatum} {δ ρ0 MY : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : RadOf D ρ0 MY) {τ : ℂ} (hτ : ‖τ‖ ≤ ρ0) :
    ‖Edel δ τ‖ ≤ MY ^ (1 / 2 : ℝ) / tipC * δ := by
  unfold Edel
  rw [norm_mul, norm_div, norm_neg, Complex.norm_cpow_real, Complex.norm_real, Real.norm_of_nonneg tipC_pos.le]
  have h1 : ‖psiBase.Y0 τ‖ ^ (1 / 2 : ℝ) ≤ MY ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) (h.hY τ hτ) (by norm_num)
  have hw := h.norm_w hτ
  have hA : ‖aArc δ (τ * psiBase.Y0 τ)‖ ≤ 2 * δ := by
    have := aArc_norm_le hδ0 hδ1 (ρ := 1 / 16) hw.2 (by norm_num)
    have h3 : δ / (1 - 1 / 16) ≤ 2 * δ := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have h2 : ‖aArc δ (τ * psiBase.Y0 τ) / 2‖ ≤ δ := by rw [norm_div]; norm_num; linarith
  exact mul_le_mul (div_le_div_of_nonneg_right h1 tipC_pos.le) h2 (norm_nonneg _)
    (div_nonneg (Real.rpow_nonneg h.hMY.le _) tipC_pos.le)

lemma Edel_deriv_boundOf {D : OuterTipDatum} {δ ρ0 MY : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : RadOf D ρ0 MY) :
    ‖deriv (Edel δ) 0‖ ≤ MY ^ (1 / 2 : ℝ) / tipC * δ / (ρ0 / 2) := by
  have hr : 0 < ρ0 / 2 := half_pos h.pos
  have hd : DiffContOnCl ℂ (Edel δ) (ball (0 : ℂ) (ρ0 / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact (Edel_differentiableOnOf hδ0 hδ1 h).mono (closedBall_subset_ball (by linarith [h.pos]))
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd (fun z hz => ?_)
  have : ‖z‖ ≤ ρ0 := by rw [mem_sphere_zero_iff_norm] at hz; linarith [h.pos]
  exact Edel_boundOf hδ0 hδ1 h this

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
