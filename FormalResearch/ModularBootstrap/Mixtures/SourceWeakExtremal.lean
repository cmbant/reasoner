module

public import FormalResearch.ModularBootstrap.Mixtures.SourceBLNorm
public import FormalResearch.ModularBootstrap.Mixtures.SourceNearOptVague

/-!
# One-level weak extremals of common sources

Source: `dual_spectrum_limit.tex`, the use of BL-N in Theorem E'-C
(`dsl:one-level-clusters`) and Proposition E'-M (`dsl:near-opt-mass`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open Blowup ConcreteBootstrap FixedWeight FixedWeightTip Upper.Rigidity
open FormalResearch.Special FormalResearch.SignUncertainty

/-- Normalized source weak extremal at the unconstrained threshold. -/
def IsSourceWeakExtremal (src : ShiftSource) (c : ℝ) (g : ℝ → ℝ) : Prop :=
  TestClass src (c / 12) g ∧ src.cardyNorm (c / 12) g = 1 ∧
    src.gVac (c / 12) g = 0 ∧ ∀ t ≥ src.T_V c, 0 ≤ g t

lemma IsSourceWeakExtremal.slackFeasible {src : ShiftSource} {c : ℝ} {g : ℝ → ℝ}
    (hg : IsSourceWeakExtremal src c g) :
    IsSourceSlackFeasible src (c / 12) (src.T_V c) 0 g := by
  obtain ⟨htc, hM, hvac, hsign⟩ := hg
  unfold ShiftSource.gVac at hvac
  have h := (mul_eq_zero.mp hvac).resolve_left (by have := Real.pi_pos; positivity)
  exact ⟨htc, hM ▸ zero_lt_one, by rw [h, zero_mul], hsign⟩

/-- Attainment at the unconstrained source threshold and complementarity with every
normalized source weak extremal, from `ds:E` and `ds:primal`. -/
lemma source_weakExtremal_primal (C : CommonSource) {c : ℝ} (hc : 12 * C.a₀ ≤ c) :
    (∃ g, IsSourceWeakExtremal C.src c g) ∧
    (∃ m : SourceCrossingMeasure C.src (c / 12), m.ν (Ici (C.src.T_V c))ᶜ = 0) ∧
    ∀ (m : SourceCrossingMeasure C.src (c / 12)), m.ν (Ici (C.src.T_V c))ᶜ = 0 →
      0 < m.ν {C.src.T_V c} ∧
      ∀ {g}, IsSourceWeakExtremal C.src c g → ∀ᵐ t ∂m.ν, C.src.T_V c ≤ t ∧ g t = 0 := by
  have hAt := C.at_ (show C.a₀ ≤ c / 12 by linarith only [hc])
  obtain ⟨heq, hm, _⟩ := theorem_E_b_compact_empty_src hAt (T_V_pos_of_common C hc)
  have h := theorem_primal_src C hc (F := ∅) isCompact_empty (empty_subset _)
  rw [heq, Set.empty_union] at h
  obtain ⟨_, g, ⟨htc, hM, hvac, hsign, _, _, _⟩, _, hatom, _⟩ := h
  refine ⟨⟨g, htc, hM, hvac, hsign⟩, hm, fun m hν => ⟨(hatom m hν).2, ?_⟩⟩
  intro g hg
  exact crossing_ae_zero_floor hAt hg.1 hg.2.2.1 hg.2.2.2 m hν hg.2.2.2

lemma src_T_V_position_tendsto (C : CommonSource) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => (C.src.T_V (c n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3))
      atTop (𝓝 Aopt) := by
  obtain ⟨c₀, Dm, Dp, _, _, _, h⟩ := pmix_o1_common C
  have hc13 : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have hlo : Tendsto (fun n => Aopt + (-Dm) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 Aopt) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hc13)
  have hhi : Tendsto (fun n => Aopt + Dp / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 Aopt) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hc13)
  have bounds : ∀ᶠ n in atTop, Aopt + (-Dm) / (c n) ^ ((1 : ℝ) / 3) ≤
       (C.src.T_V (c n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ∧
       (C.src.T_V (c n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ Aopt + Dp / (c n) ^ ((1 : ℝ) / 3) := by
    filter_upwards [hc.eventually_ge_atTop c₀, hc13.eventually_gt_atTop 0] with n hn hscale
    obtain ⟨h1, h2, h3, _⟩ := h hn
    unfold TStar at h1 h3
    constructor
    · apply (le_div_iff₀ hscale).2
      rw [add_mul, div_mul_cancel₀ _ hscale.ne']
      linarith only [h1, h2]
    · apply (div_le_iff₀ hscale).2
      rw [add_mul, div_mul_cancel₀ _ hscale.ne']
      linarith only [h3]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

lemma src_uAiry_T_V_tendsto (C : CommonSource) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => uAiry (c n) (C.src.T_V (c n))) atTop (𝓝 (airyZero 1)) := by
  have heq : Aopt = -cStar * airyZero 1 := by
    unfold Aopt
    rw [abs_of_neg (airyZero_neg 1)]
    ring
  exact (tendsto_uAiry_of_position hc (heq ▸ src_T_V_position_tendsto C hc)).2

lemma psiTildeSrc_zero_iff {C : CommonSource} {c : ℝ} (hc : 0 < c) (ha : C.a₀ ≤ c / 12)
    {g : ℝ → ℝ} (hg : TestClass C.src (c / 12) g) (hM : 0 < C.src.cardyNorm (c / 12) g)
    {u : ℝ} (hu : |u| ≤ virasoroAC c ^ 2) :
    psiTildeSrc C.src c g (u : ℂ) = 0 ↔ g (virasoroDeltaChart c u) = 0 := by
  have hder := virasoroDeltaChart_deriv_le hc (abs_le.mp hu)
  have hJ : 0 < -deriv (virasoroDeltaChart c) u := by
    have hpos := mul_pos (half_pos cStar_pos) (Real.rpow_pos_of_pos hc (1 / 3 : ℝ))
    linarith only [hder, hpos]
  have hV := (C.at_ ha).pos_V (virasoroDeltaChart_pos hc hu)
  rw [Complex.ext_iff, psiTildeSrc_im_ofReal C.src hc hg hu, Complex.zero_im,
    Complex.zero_re, psiTildeSrc_re_ofReal C.src hc hg hu]
  simp only [and_true, mul_eq_zero, inv_eq_zero, hM.ne', hJ.ne', hV.ne', or_false, false_or]

/-- **The one-level weak-extremal limit for `CommonSource`** (`bl:norm` and
`pmix:rigidity`(a)). Any normalized sequence at the attained source threshold has
the Airy limit in the exact Langer chart. The convergence on every compact disc
also holds for the first and second complex derivatives, as needed for PA2. -/
theorem src_weakExtremal_blnorm (C : CommonSource) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {g : ℕ → ℝ → ℝ} (hg : ∀ᶠ n in atTop, IsSourceWeakExtremal C.src (c n) (g n)) :
    Tendsto (fun n => chartUT (c n) (C.src.T_V (c n))) atTop (𝓝 (airyZero 1)) ∧
    ∀ m : ℕ,
      (∀ᶠ n in atTop, AnalyticOnNhd ℂ (psiTildeSrc C.src (c n) (g n))
        (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      TendstoUniformlyOn (fun n => psiTildeSrc C.src (c n) (g n)) airyProfile atTop
        (closedBall (0 : ℂ) ((m : ℝ) + 1)) ∧
      TendstoUniformlyOn (fun n => deriv (psiTildeSrc C.src (c n) (g n))) (deriv airyProfile)
        atTop (closedBall (0 : ℂ) ((m : ℝ) + 1)) ∧
      TendstoUniformlyOn (fun n => deriv (deriv (psiTildeSrc C.src (c n) (g n))))
        (deriv (deriv airyProfile)) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1)) := by
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  have hT := src_uAiry_T_V_tendsto C hc
  have hchart := chartUT_tendsto_of_uAiry hc (eventually_pos_of_uAiry_tendsto hc hT) hT
  let K := |airyZero 1| + 1
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨_, c₀, _, _, hΔ⟩ := chartUT_sub_uAiry_err hK0
  have hK : ∀ᶠ n in atTop, C.src.T_V (c n) ≤ virasoroDeltaChart (c n) (-K) := by
    filter_upwards [hc.eventually_ge_atTop c₀, hc.eventually_gt_atTop 0,
      eventually_pos_of_uAiry_tendsto hc hT, virasoroAC_sq_eventually_ge hc K,
      hT.abs.eventually (eventually_le_nhds (lt_add_one |airyZero 1|)),
      hchart.abs.eventually (eventually_le_nhds (lt_add_one |airyZero 1|))]
      with n hcn hpos hTpos hR hAiry hUT
    rw [← (hΔ hcn hTpos hAiry).2.1]
    have hball : Icc (-K) K ⊆ Icc (-(virasoroAC (c n) ^ 2)) (virasoroAC (c n) ^ 2) :=
      Icc_subset_Icc (neg_le_neg hR) hR
    exact (virasoroDeltaChart_strictAnti hpos).antitoneOn
      (hball ⟨le_rfl, (neg_nonpos.mpr hK0).trans hK0⟩) (hball (abs_le.mp hUT)) (abs_le.mp hUT).1
  have hsf := hg.mono fun _ h => h.slackFeasible
  have hbl := (hb_blnorm_src Q HermiteBiehlerData.airy hc tendsto_const_nhds
    (Eventually.of_forall fun _ => le_rfl) hsf ⟨K, hK0, hK⟩
    (fun i => hbNodes_airy_isEmpty.elim i)).2
    (fun x hx => hchart.eventually (le_mem_nhds hx))
  have han (R : ℝ) : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (psiTildeSrc C.src (c n) (g n))
      (closedBall (0 : ℂ) R) := by
    filter_upwards [hc.eventually_ge_atTop Q.cQ, (tendsto_chartAC_sq Q.hr1_pos).comp hc
      |>.eventually_ge_atTop R, hg] with n hQ hR htest
    have hcpos : 0 < c n := lt_of_lt_of_le (by norm_num) (Q.c'_ge_10000 hQ)
    change R ≤ Q.AC (c n) ^ 2 at hR
    exact (Q.analytic hQ htest.1).mono
      ((closedBall_subset_closedBall hR).trans (Q.closedBall_subset_psiDom hcpos))
  refine ⟨hchart, fun m => ⟨han _, hbl.2.1 m, ?_⟩⟩
  let U := ball (0 : ℂ) ((m : ℝ) + 2)
  have hloc : TendstoLocallyUniformlyOn (fun n => psiTildeSrc C.src (c n) (g n)) airyProfile atTop U :=
    (hbl.2.1 (m + 1)).tendstoLocallyUniformlyOn.mono (by
      have hr : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [hr]
      exact ball_subset_closedBall)
  have hanU := (han ((m : ℝ) + 2)).mono fun _ h => h.mono (show U ⊆ _ from ball_subset_closedBall)
  have hloc1 := hloc.deriv (hanU.mono fun _ h => h.differentiableOn) isOpen_ball
  have hloc2 := hloc1.deriv (hanU.mono fun _ h => h.deriv.differentiableOn) isOpen_ball
  have hsub : closedBall (0 : ℂ) ((m : ℝ) + 1) ⊆ U :=
    closedBall_subset_ball (show (m : ℝ) + 1 < (m : ℝ) + 2 by linarith)
  exact ⟨(tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc1 _ hsub
    (isCompact_closedBall _ _), (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
      hloc2 _ hsub (isCompact_closedBall _ _)⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_weakExtremal_blnorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_weakExtremal_blnorm

end FormalResearch.ModularBootstrap.Mixtures
