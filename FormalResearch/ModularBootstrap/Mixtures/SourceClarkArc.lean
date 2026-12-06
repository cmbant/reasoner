module

public import FormalResearch.ModularBootstrap.Mixtures.SourceHBArc
public import FormalResearch.ModularBootstrap.ConcreteBootstrap.ClarkDiscBounds
public import FormalResearch.ModularBootstrap.ConcreteBootstrap.ClarkDiscBoundsUniform
public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkNodeSum

/-!
# Clark-uniform arc estimate for `CommonSource` (`wone:ftlfwquad` at the Clark pair `(cos α, -sin α)`)

Source port of `quad_arc_boundHBSrc` (`SourceHBArc.lean`) with the good-circle constant `168 √π` replaced by a free
constant `C₀` (the Clark uniform circle constant of `clark_good_circle_uniform`), so that the arc constant is
`μ = C₀ / (30 √π)` rather than `28/5`.  The circle hypotheses are stated for `N = airyPQN D.P D.Q` and
`M = airyPQM D.P D.Q` of an arbitrary `D` with `D.Q ≠ 0`; `quad_arc_boundClarkSrc` is the statement for
`D = ShellHBData.clark hα`.

* `quad_arc_boundGoodSrc`: the arc estimate on a circle `R` where `N ≠ 0` and `‖M/N ∓ i‖ e ≤ C₀` on the half circles;
  the same argument as `quad_arc_boundHBSrc` with `μ = C₀/(30√π)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set Polynomial
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.Special FormalResearch.TwoEdgeBootstrap
open Crossing PoissonJensen TipFront ConcreteBootstrap FixedWeightTip FixedWeightBand WeightAxioms
open FormalResearch.ModularBootstrap.Chart FormalResearch.SignUncertainty

/-- Arc estimate on a good circle of `N = airyPQN D.P D.Q` with constant `C₀` (the `quad_arc_boundHBSrc` argument with
`168 √π` replaced by `C₀`, `μ = C₀ / (30 √π)`). -/
theorem quad_arc_boundGoodSrc {C : CommonSource} (Q : LemmaQSrcData C) (D : ShellHBData) (hQ : D.Q ≠ 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {c' R T L' ℓ : ℝ}
    (hc' : Q.cQ ≤ c')
    (h_c12 : (3 * π) ^ (12 : ℕ) ≤ c')
    (hς_arc : Q.sigma c' * (3 * π * √R * c' ^ (-(1 / 12 : ℝ)) + 1) ≤ 1)
    (hR_10 : 10 ≤ R) (hR_ub : R + 1 ≤ Q.AC c' ^ 2)
    (hL'_nn : 0 ≤ L') (hℓ_nn : 0 ≤ ℓ) (hℓ_half : ℓ ≤ 1 / 2)
    {η : ℝ} {g : ℝ → ℝ} (hg : C.src.IsSlackFeasible (c' / 12) T η g)
    (hYV : YVEnvBound (psiTildeSrc C.src c' g) c' R L')
    (hN_ne : ∀ u : ℂ, ‖u‖ = R → airyPQN D.P D.Q u ≠ 0)
    (hRp : ∀ w : ℂ, ‖w‖ = R → 0 ≤ w.im →
      ‖airyPQM D.P D.Q w / airyPQN D.P D.Q w - I‖ * airyEnv w ≤ C₀)
    (hRm : ∀ w : ℂ, ‖w‖ = R → w.im ≤ 0 →
      ‖airyPQM D.P D.Q w / airyPQN D.P D.Q w + I‖ * airyEnv w ≤ C₀)
    {k : ℕ} (hk5 : 5 ≤ k) :
    pNodesHBSrc C.src D c' R ℓ g k ≤
      (∫ x in (-R)..R, (shiftedFunSrc C.src c' R ℓ g k (x : ℂ)).re) +
        (C₀ / (30 * √π)) * virasoroArcCov c' R T L' ℓ g k +
        (C₀ / (30 * √π)) * (Q.arcUncConst * c' ^ (-(3 / 8 : ℝ))) := by
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) hc'
  have hR_pos : 0 < R := by linarith
  have ha_pos : 0 < √R := Real.sqrt_pos.mpr hR_pos
  have hsp : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hμ : 0 ≤ C₀ / (30 * √π) := div_nonneg hC₀ (by positivity)
  refine quad_arc_bound_core_src Q hc' h_c12 hς_arc hR_10 hR_ub hL'_nn hℓ_nn hℓ_half hg hYV hk5
    (P := pNodesHBSrc C.src D c' R ℓ g k) (μ := C₀ / (30 * √π)) hμ ?_
  intro hf_diff B hB_int hB_bd
  have hin : ∀ z ∈ hbZerosInDisc D R, ‖z‖ < R := fun z hz => by
    obtain ⟨h0, h1⟩ := (mem_hbZerosInDisc D).mp hz
    exact lt_of_le_of_ne h1 fun heq => hN_ne z heq h0
  have hder : ∀ z ∈ hbZerosInDisc D R, deriv (airyPQN D.P D.Q) z ≠ 0 := fun z hz => by
    obtain ⟨h0, _⟩ := (mem_hbZerosInDisc D).mp hz
    have hzr := airyPQ_zero_eq_ofReal D.hHB h0
    rw [deriv_airyPQN, hzr]
    exact (airyPQ_zero_weight_pos D.hHB hQ (hzr ▸ h0)).2
  obtain ⟨c_seq, s_fin, hCircle, hsum_eq⟩ := cft2_circleData_of_finset
    (differentiable_airyPQN D.P D.Q) hR_pos (hbZerosInDisc D R) hin
    (fun z hz => ((mem_hbZerosInDisc D).mp hz).1) hder
    (fun w hw h0 => (mem_hbZerosInDisc D).mpr ⟨h0, hw⟩)
  have h_def := cft2_defect_ball_split hCircle (differentiable_airyPQM D.P D.Q)
    (by linarith : R < R + 1 / 3) hf_diff airyEnv_pos
    (fun w hw him => hRp w hw him) (fun w hw him => hRm w hw him)
    hB_int hB_bd
  set F := shiftedFunSrc C.src c' R ℓ g k with hF_def
  have hsum_pq : (-(π : ℂ)) * (∑ i ∈ s_fin, F (c_seq i) * airyPQM D.P D.Q (c_seq i) /
        deriv (airyPQN D.P D.Q) (c_seq i)) =
      ∑ z ∈ hbZerosInDisc D R, F z * (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2) := by
    rw [hsum_eq (fun z => F z * airyPQM D.P D.Q z / deriv (airyPQN D.P D.Q) z), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨hz0, _⟩ := (mem_hbZerosInDisc D).mp hz
    have hd := hder z hz
    rw [deriv_airyPQN] at hd ⊢
    rw [← airyPQ_weight_eq D.P D.Q hz0 hd]
    ring
  have h_nodes_re : (∑ z ∈ hbZerosInDisc D R,
      F z * (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)).re = pNodesHBSrc C.src D c' R ℓ g k := by
    unfold pNodesHBSrc hbNodeSum
    rw [Complex.re_sum]
    rfl
  have h_int_eq : (∫ x in (-R)..R, F (x : ℂ)).re = ∫ x in (-R)..R, (F (x : ℂ)).re := by
    have hf_cont_R : ContinuousOn (fun x : ℝ => F (x : ℂ)) (Icc (-R) R) := by
      refine hf_diff.continuousOn.comp continuous_ofReal.continuousOn fun x hx => ?_
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.mpr hx).trans_lt (by linarith)
    exact (Complex.reCLM.intervalIntegral_comp_comm
      (hf_cont_R.intervalIntegrable_of_Icc (by linarith))).symm
  rw [hsum_pq] at h_def
  have hre := (Complex.abs_re_le_norm _).trans h_def
  rw [Complex.sub_re, h_nodes_re, h_int_eq] at hre
  have hmu : (C₀ / 2) * R = C₀ / (30 * √π) * (15 * √π * R) := by
    field_simp
    ring
  rw [hmu] at hre
  linarith [(abs_le.mp hre).2]

/-- For the Clark pair, `airyPQN` and `airyPQM` of `ShellHBData.clark` are `airyNC` and `airyMC` of `(cos α, -sin α)`. -/
lemma clark_airyPQN_eq (α : ℝ) (hα : Real.sin α ≠ 0) (u : ℂ) :
    airyPQN (ShellHBData.clark hα).P (ShellHBData.clark hα).Q u =
      airyNC (Real.cos α) (-Real.sin α) u := by
  show airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) u = _
  unfold airyPQN airyNC
  rw [airyPQc_C, airyPQc_C]

lemma clark_airyPQM_eq (α : ℝ) (hα : Real.sin α ≠ 0) (u : ℂ) :
    airyPQM (ShellHBData.clark hα).P (ShellHBData.clark hα).Q u =
      airyMC (Real.cos α) (-Real.sin α) u := by
  show airyPQM (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) u = _
  unfold airyPQM airyMC
  rw [airyPQc_C, airyPQc_C]

/-- The Clark-uniform arc data for `CommonSource` with constants `σ, μ₀` and index `k₀`: for every `k ≥ k₀` there is a radius
`R ∈ [k, k+1]`, independent of `α`, such that for every `α` with `|sin α| ≥ σ`: no node `z_n(α)` (`n ≥ 1`) equals `-R` when
`z_1(α) < R`, and the arc estimate holds at the node sum of `ShellHBData.clark`. -/
def ClarkArcSrcData {C : CommonSource} (Q : LemmaQSrcData C) (σ μ₀ : ℝ) (k₀ : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∃ R : ℝ, (k : ℝ) ≤ R ∧ R ≤ k + 1 ∧
    (∀ α : ℝ, ∀ _hsin : Real.sin α ≠ 0, σ ≤ |Real.sin α| → clarkNode α 1 < R →
      ∀ n : ℕ, 1 ≤ n → clarkNode α n ≠ -R) ∧
    ∀ α : ℝ, ∀ hsin : Real.sin α ≠ 0, σ ≤ |Real.sin α| →
      ∀ {c' T L' ℓ : ℝ}, Q.cQ ≤ c' → (3 * π) ^ (12 : ℕ) ≤ c' →
        Q.sigma c' * (3 * π * √R * c' ^ (-(1 / 12 : ℝ)) + 1) ≤ 1 → R + 1 ≤ Q.AC c' ^ 2 →
        0 ≤ L' → 0 ≤ ℓ → ℓ ≤ 1 / 2 →
        ∀ {η : ℝ} {g : ℝ → ℝ}, C.src.IsSlackFeasible (c' / 12) T η g →
        YVEnvBound (psiTildeSrc C.src c' g) c' R L' → ∀ {k' : ℕ}, 5 ≤ k' →
        pNodesHBSrc C.src (ShellHBData.clark hsin) c' R ℓ g k' ≤
          (∫ x in (-R)..R, (shiftedFunSrc C.src c' R ℓ g k' (x : ℂ)).re) +
            μ₀ * virasoroArcCov c' R T L' ℓ g k' + μ₀ * (Q.arcUncConst * c' ^ (-(3 / 8 : ℝ)))

/-- **Clark-uniform arc estimate for `CommonSource`** (`wone:ftlfwquad` at the Clark pairs `(cos α, -sin α)`, `|sin α| ≥ σ`):
there are `μ₀ > 0` and `k₀ ≥ 10` with `ClarkArcSrcData Q σ μ₀ k₀`, the constant `μ₀ = C₀ / (30 √π)` from
`clark_good_circle_uniform`. -/
theorem quad_arc_boundClarkSrc {C : CommonSource} (Q : LemmaQSrcData C) {σ : ℝ} (hσ : 0 < σ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∃ k₀ : ℕ, 10 ≤ k₀ ∧ ClarkArcSrcData Q σ μ₀ k₀ := by
  obtain ⟨C₀, hC₀, k₀, hk₀, h⟩ := clark_good_circle_uniform hσ
  refine ⟨C₀ / (30 * √π), by have := Real.sqrt_pos.mpr Real.pi_pos; positivity, k₀, hk₀,
    fun k hk => ?_⟩
  obtain ⟨R, hR1, hR2, hR⟩ := h k hk
  have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk₀.trans hk
  have hR_10 : 10 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  refine ⟨R, hR1, hR2, fun α hsin hσα hz1 n hn hzn => ?_,
    fun α hsin hσα c' T L' ℓ hc' h_c12 hς hR_ub hL' hℓ0 hℓh η g hg hYV k' hk5 => ?_⟩
  · -- a node at `-R` would be a real zero of `N` on the circle `‖u‖ = R`
    have h0 : airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α))
        ((clarkNode α n : ℝ) : ℂ) = 0 :=
      (clarkPQN_zero_iff hsin _).mpr (airyClarkNode_spec (n := n) hn _).2
    rw [hzn] at h0
    have h0' : airyNC (Real.cos α) (-Real.sin α) ((-R : ℝ) : ℂ) = 0 := by
      rw [← clark_airyPQN_eq α hsin]; exact h0
    have h1 := (hR α hσα ((-R : ℝ) : ℂ)
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hR0])).1
    rw [h0', norm_zero] at h1
    have hpos : 0 < σ ^ 2 / (256 * π) * √R * airyEnv ((-R : ℝ) : ℂ) := by
      have := airyEnv_pos ((-R : ℝ) : ℂ)
      have : 0 < √R := Real.sqrt_pos.mpr hR0
      have : 0 < σ ^ 2 / (256 * π) := by positivity
      positivity
    linarith [hpos, h1, show (0 : ℝ) ^ 2 = 0 by norm_num]
  · have hN_ne : ∀ u : ℂ, ‖u‖ = R → airyPQN (ShellHBData.clark hsin).P (ShellHBData.clark hsin).Q u ≠ 0 := by
      intro u hu h0
      rw [clark_airyPQN_eq α hsin] at h0
      have h1 := (hR α hσα u hu).1
      rw [h0, norm_zero] at h1
      have hpos : 0 < σ ^ 2 / (256 * π) * √R * airyEnv u := by
        have := airyEnv_pos u
        have : 0 < √R := Real.sqrt_pos.mpr hR0
        have : 0 < σ ^ 2 / (256 * π) := by positivity
        positivity
      linarith [hpos, h1, show (0 : ℝ) ^ 2 = 0 by norm_num]
    have hRp : ∀ w : ℂ, ‖w‖ = R → 0 ≤ w.im →
        ‖airyPQM (ShellHBData.clark hsin).P (ShellHBData.clark hsin).Q w /
          airyPQN (ShellHBData.clark hsin).P (ShellHBData.clark hsin).Q w - I‖ * airyEnv w ≤ C₀ := by
      intro w hw him
      rw [clark_airyPQM_eq α hsin, clark_airyPQN_eq α hsin]
      exact (hR α hσα w hw).2.1 him
    have hRm : ∀ w : ℂ, ‖w‖ = R → w.im ≤ 0 →
        ‖airyPQM (ShellHBData.clark hsin).P (ShellHBData.clark hsin).Q w /
          airyPQN (ShellHBData.clark hsin).P (ShellHBData.clark hsin).Q w + I‖ * airyEnv w ≤ C₀ := by
      intro w hw him
      rw [clark_airyPQM_eq α hsin, clark_airyPQN_eq α hsin]
      exact (hR α hσα w hw).2.2 him
    have hQ : (ShellHBData.clark hsin).Q ≠ 0 :=
      Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hsin)
    exact quad_arc_boundGoodSrc Q (ShellHBData.clark hsin) hQ hC₀.le hc' h_c12 hς hR_10 hR_ub hL' hℓ0 hℓh
      hg hYV hN_ne hRp hRm hk5

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.quad_arc_boundGoodSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.quad_arc_boundGoodSrc

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.quad_arc_boundClarkSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.quad_arc_boundClarkSrc
