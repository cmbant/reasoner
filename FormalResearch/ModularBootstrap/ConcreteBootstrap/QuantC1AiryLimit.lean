module

public import FormalResearch.ModularBootstrap.Blowup.AiryNormLimit
public import FormalResearch.ModularBootstrap.Constants

/-!
# Uniform `C¹` convergence to `f_*/(2 L_*)` for type-(II) Airy densities (`teb:quant_c1` (1))

Source: `CFT/common/two_edge_bootstrap.tex` (recalled in
`CFT/modular_bootstrap/paper/recalled_paper1.tex`), Proposition `TE.0` (`teb:quant_c1`), clause (1)
at `α = 0` (`N = Ai`, `G_0 = f_*/(2 L_*)` where `f_*(u) = Ai(u)²/(a₁ - u)`), type `(II)` slit
envelope.

Rather than duplicating or modifying the widely imported `ConcreteBootstrap/QuantC1Airy.lean`
(whose compactness proof bounds the limit normalisation constant only in `[(4 L_*)⁻¹, (2 L_*)⁻¹]`),
this leaf module deduces uniform `C¹(closedBall 0 R₁)` convergence directly from the
already-proved normal-families identification `Blowup.airy_norm_limit` and
`Blowup.airy_norm_limit_deriv` (`Blowup/AiryNormLimit.lean`), which pin the limit to
`airyProfile = airyExtremal / (2 * LStar)` exactly.

Main export:
* `teb_quant_c1_typeII_c1`: for any `C₀ > 0`, asymptotics `R_dom → ∞`, `ς → 0`, `δ_lobe → 0`,
  radius `R₁`, and tolerance `ε > 0`, there is `c₁ ≥ 2` such that every admissible `(Ψ, u_T)`
  with `c' ≥ c₁` and `a₁ < u_T ≤ R_dom c'` satisfies
  `‖Ψ z - f_*(z)/(2 L_*)‖ ≤ ε` and `‖deriv Ψ z - deriv (f_*/(2 L_*)) z‖ ≤ ε` uniformly on
  `closedBall (0 : ℂ) R₁`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.ConcreteBootstrap

open FormalResearch.Special FormalResearch.ModularBootstrap.Blowup

/-- `Blowup.airyProfile` equals `f_*(u) / (2 L_*)`, where `f_* = airyExtremal`. -/
lemma airyProfile_eq_div_two_LStar (u : ℂ) :
    airyProfile u = airyExtremal u / (2 * (LStar : ℂ)) := by
  have hmass : profileMass airyExtremal = 2 * LStar := by
    have hL := LStar_eq_half_norm_integral
    rw [integral_norm_localExtremalC] at hL
    unfold profileMass
    linarith only [hL]
  change (((profileMass airyExtremal)⁻¹ : ℝ) : ℂ) * airyExtremal u = _
  rw [hmass, div_eq_inv_mul]
  push_cast
  ring

/-- **Proposition `TE.0` (1) at `α = 0`, type `(II)`** (`teb:quant_c1`):
for any `C₀ > 0`, asymptotics `R_dom → ∞`, `ς → 0` (eventually nonnegative), `δ_lobe → 0`,
any radius `R₁ : ℝ`, and any tolerance `ε > 0`, there is `c₁ ≥ 2` such that every admissible
`(Ψ, u_T)` (`a₁ < u_T ≤ R_dom c'`) with `c' ≥ c₁` is `ε`-close to `f_*/(2 L_*)` in
`C¹(closedBall 0 R₁)`. -/
theorem teb_quant_c1_typeII_c1 {C_0 : ℝ} (hC0 : 0 < C_0)
    (R_dom ς δ_lobe : ℝ → ℝ)
    (hR_lim : Tendsto R_dom atTop atTop)
    (hς_nn : ∀ᶠ c in atTop, 0 ≤ ς c)
    (hς_lim : Tendsto ς atTop (𝓝 0))
    (hδ_lim : Tendsto δ_lobe atTop (𝓝 0))
    (R₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ : ℝ, 2 ≤ c₁ ∧ ∀ c' : ℝ, c₁ ≤ c' →
      ∀ (Ψ : ℂ → ℂ) (u_T : ℝ),
        AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) (R_dom c')) →
        (∀ x ∈ Icc (-R_dom c') (R_dom c'), (Ψ (x : ℂ)).im = 0) →
        (∀ u ∈ closedBall (0 : ℂ) (R_dom c'), ¬ (u.im = 0 ∧ u.re ≤ 0) →
          ‖Ψ u‖ ≤ C_0 * airyEnv u * Real.exp (ς c' * (u ^ (1 / 2 : ℂ)).re) *
            ‖u‖ ^ (-(1 / 2 : ℝ)) * ((u ^ (1 / 2 : ℂ)).re)⁻¹) →
        airyZero 1 < u_T → u_T ≤ R_dom c' →
        (∀ x ∈ Icc (-R_dom c') u_T, 0 ≤ (Ψ (x : ℂ)).re) →
        (∫ x in (-R_dom c')..(R_dom c'), ‖Ψ (x : ℂ)‖ ≤ 1) →
        ((1 / 2 : ℝ) - δ_lobe c' ≤ ∫ x in u_T..(R_dom c'), max 0 (-(Ψ (x : ℂ)).re)) →
        (∀ R' ∈ Icc (0 : ℝ) (R_dom c'), -R' ≤ u_T →
          ∫ x in (-R')..(R_dom c'), (Ψ (x : ℂ)).re ≤ δ_lobe c') →
        ∀ z ∈ closedBall (0 : ℂ) R₁,
          ‖Ψ z - airyExtremal z / (2 * (LStar : ℂ))‖ ≤ ε ∧
          ‖deriv Ψ z - deriv (fun u => airyExtremal u / (2 * (LStar : ℂ))) z‖ ≤ ε := by
  simp_rw [← airyProfile_eq_div_two_LStar]
  by_contra h_none
  push Not at h_none
  have hex_seq : ∀ n : ℕ, ∃ c' ≥ max (n : ℝ) 2, ∃ (Ψ : ℂ → ℂ) (u_T : ℝ),
      AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) (R_dom c')) ∧
      (∀ x ∈ Icc (-R_dom c') (R_dom c'), (Ψ (x : ℂ)).im = 0) ∧
      (∀ u ∈ closedBall (0 : ℂ) (R_dom c'), ¬ (u.im = 0 ∧ u.re ≤ 0) →
        ‖Ψ u‖ ≤ C_0 * airyEnv u * Real.exp (ς c' * (u ^ (1 / 2 : ℂ)).re) *
          ‖u‖ ^ (-(1 / 2 : ℝ)) * ((u ^ (1 / 2 : ℂ)).re)⁻¹) ∧
      airyZero 1 < u_T ∧ u_T ≤ R_dom c' ∧
      (∀ x ∈ Icc (-R_dom c') u_T, 0 ≤ (Ψ (x : ℂ)).re) ∧
      (∫ x in (-R_dom c')..(R_dom c'), ‖Ψ (x : ℂ)‖ ≤ 1) ∧
      ((1 / 2 : ℝ) - δ_lobe c' ≤ ∫ x in u_T..(R_dom c'), max 0 (-(Ψ (x : ℂ)).re)) ∧
      (∀ R' ∈ Icc (0 : ℝ) (R_dom c'), -R' ≤ u_T →
        ∫ x in (-R')..(R_dom c'), (Ψ (x : ℂ)).re ≤ δ_lobe c') ∧
      ∃ z ∈ closedBall (0 : ℂ) R₁,
        ε < ‖Ψ z - airyProfile z‖ ∨ ε < ‖deriv Ψ z - deriv airyProfile z‖ := by
    intro n
    obtain ⟨c', hc', Ψ, u_T, h1, h2, h3, h4, h5, h6, h7, h8, h9, hbad⟩ :=
      h_none (max (n : ℝ) 2) (le_max_right _ _)
    refine ⟨c', hc', Ψ, u_T, h1, h2,
      (fun u hu hcut => h3 u hu (fun him => not_le.mp fun hle => hcut ⟨him, hle⟩)),
      h4, h5, h6, h7, h8, h9, ?_⟩
    obtain ⟨z, hz, hne⟩ := hbad
    exact ⟨z, hz, or_iff_not_imp_left.mpr fun h1' => hne (not_lt.mp h1')⟩
  choose c'_seq hc'_ge Ψ_seq uT_seq hspec using hex_seq
  have hc'_atTop : Tendsto c'_seq atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_left (n : ℝ) 2).trans (hc'_ge n)) tendsto_natCast_atTop_atTop
  have hR_seq : Tendsto (fun n => R_dom (c'_seq n)) atTop atTop := hR_lim.comp hc'_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hR_seq (eventually_ge_atTop |airyZero 1|))
  let shift : ℕ → ℕ := fun n => n + N₀
  have hshift_atTop : Tendsto shift atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N₀) tendsto_id
  have hc'_sh : Tendsto (c'_seq ∘ shift) atTop atTop := hc'_atTop.comp hshift_atTop
  have hS : DensitySeq C_0 (fun n => R_dom (c'_seq (shift n)))
      (fun n => ς (c'_seq (shift n))) (fun n => δ_lobe (c'_seq (shift n)))
      (fun n => Ψ_seq (shift n)) (fun n => uT_seq (shift n)) := by
    refine ⟨hC0, hR_lim.comp hc'_sh, hc'_sh.eventually hς_nn,
      hς_lim.comp hc'_sh, hδ_lim.comp hc'_sh, fun n => ?_⟩
    obtain ⟨hAn, hReal, hEnv, huT_gt, huT_le, hPos, hL1, hTail, hTop, _⟩ := hspec (shift n)
    have hR_ge : |airyZero 1| ≤ R_dom (c'_seq (shift n)) := hN₀ (shift n) (Nat.le_add_left N₀ n)
    have ha1_lo : -R_dom (c'_seq (shift n)) ≤ airyZero 1 := by
      have := (abs_le.mp hR_ge).1
      linarith only [this]
    have hneg_uT : -R_dom (c'_seq (shift n)) ≤ uT_seq (shift n) := by
      linarith only [ha1_lo, huT_gt]
    have hR_nn : 0 ≤ R_dom (c'_seq (shift n)) := (abs_nonneg _).trans hR_ge
    refine ⟨hAn, hReal, hEnv, fun x hx hxu => hPos x ⟨hx.1, hxu⟩, hL1, ?_, hTop⟩
    have hc_dom : ContinuousOn (fun x : ℝ => max 0 (-(Ψ_seq (shift n) (x : ℂ)).re))
        (Icc (-R_dom (c'_seq (shift n))) (R_dom (c'_seq (shift n)))) := by
      refine ContinuousOn.sup continuousOn_const ?_
      refine (Complex.continuous_re.comp_continuousOn ?_).neg
      exact hAn.continuousOn.comp continuous_ofReal.continuousOn fun x hx => by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr hx
    have hmono : ∫ x in uT_seq (shift n)..(R_dom (c'_seq (shift n))),
          max 0 (-(Ψ_seq (shift n) (x : ℂ)).re) ≤
        ∫ x in (-R_dom (c'_seq (shift n)))..(R_dom (c'_seq (shift n))),
          max 0 (-(Ψ_seq (shift n) (x : ℂ)).re) := by
      rw [intervalIntegral.integral_of_le huT_le,
        intervalIntegral.integral_of_le (by linarith only [hR_nn])]
      exact setIntegral_mono_set
        (hc_dom.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => le_max_left _ _)
        (Eventually.of_forall fun _ hx => Ioc_subset_Ioc_left hneg_uT hx)
    exact hTail.trans hmono
  have hbd : ∃ x₀ : ℝ, ∀ n : ℕ, x₀ ≤ uT_seq (shift n) :=
    ⟨airyZero 1, fun n => (hspec (shift n)).2.2.2.1.le⟩
  have huT_liminf : ∀ x < airyZero 1, ∀ᶠ n in atTop, x ≤ uT_seq (shift n) := fun x hx =>
    Eventually.of_forall fun n => (hx.trans (hspec (shift n)).2.2.2.1).le
  let m : ℕ := ⌈max R₁ 0⌉₊ + 1
  have hm_gt : R₁ < (m : ℝ) + 1 := by
    have h1 : max R₁ 0 ≤ (⌈max R₁ 0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : R₁ ≤ max R₁ 0 := le_max_left _ _
    have h3 : (m : ℝ) = (⌈max R₁ 0⌉₊ : ℝ) + 1 := by dsimp [m]; push_cast; ring
    linarith only [h1, h2, h3]
  have hsub_ball : closedBall (0 : ℂ) R₁ ⊆ ball (0 : ℂ) ((m : ℝ) + 1) :=
    closedBall_subset_ball hm_gt
  have hsub_cball : closedBall (0 : ℂ) R₁ ⊆ closedBall (0 : ℂ) ((m : ℝ) + 1) :=
    hsub_ball.trans ball_subset_closedBall
  have hU_val : TendstoUniformlyOn (fun n => Ψ_seq (shift n)) airyProfile atTop
      (closedBall (0 : ℂ) R₁) :=
    (airy_norm_limit hS hbd huT_liminf m).mono hsub_cball
  have hU_deriv_loc := airy_norm_limit_deriv hS hbd huT_liminf m
  have hU_deriv : TendstoUniformlyOn (fun n => deriv (Ψ_seq (shift n))) (deriv airyProfile) atTop
      (closedBall (0 : ℂ) R₁) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hU_deriv_loc
      (closedBall (0 : ℂ) R₁) hsub_ball (isCompact_closedBall (0 : ℂ) R₁)
  have hev_val := Metric.tendstoUniformlyOn_iff.mp hU_val ε hε
  have hev_deriv := Metric.tendstoUniformlyOn_iff.mp hU_deriv ε hε
  obtain ⟨n, hn_val, hn_deriv⟩ := (hev_val.and hev_deriv).exists
  obtain ⟨z, hz, hbad⟩ := (hspec (shift n)).2.2.2.2.2.2.2.2.2
  rcases hbad with hbad1 | hbad2
  · have h1 := hn_val z hz
    rw [dist_eq_norm, norm_sub_rev] at h1
    linarith only [h1, hbad1]
  · have h2 := hn_deriv z hz
    rw [dist_eq_norm, norm_sub_rev] at h2
    linarith only [h2, hbad2]

/-- info: 'FormalResearch.ModularBootstrap.ConcreteBootstrap.teb_quant_c1_typeII_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.ConcreteBootstrap.teb_quant_c1_typeII_c1

end FormalResearch.ModularBootstrap.ConcreteBootstrap
