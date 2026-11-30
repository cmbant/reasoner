module

public import FormalResearch.ModularBootstrap.Mixtures.SourceArc
public import FormalResearch.ModularBootstrap.Mixtures.SourceLemmaQ
public import FormalResearch.ModularBootstrap.FixedWeightBand.HBArc

/-!
# Good-circle quadrature and arc estimate at a general strict HB level for Signed Common Sources

Source: `CFT/common/two_edge_bootstrap.tex` (`teb:bootstrap`, hypotheses `hP_le`, `hArc_cov`, `hArc_unc`),
`CFT/modular_bootstrap/paper/lower_o1_two_edge.tex`, Theorem `FT-L.FW` (`wone:ftlfw`), Step 4
(`wone:ftlfwquad`), for `C : CommonSource` and `N = D.P Ai + D.Q Ai'`.

* `pNodesHBSrc src D c' R ℓ g k`: the node sum `hbNodeSum D (psiTildeSrc src c' g) R ℓ k`;
* `quad_arc_boundHBSrc`: on a good circle `R` of `N`, `pNodesHBSrc ≤ I_line + (28/5) Arc_cov + (28/5) Arc_unc`,
  `Arc_unc ≤ Q.arcUncConst c'^{-3/8}`, via the `α`-independent core `quad_arc_bound_core_src` and the same
  `cft2_defect_ball_split` argument as `quad_arc_boundHB`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set Polynomial
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.Special FormalResearch.TwoEdgeBootstrap
open Crossing PoissonJensen TipFront ConcreteBootstrap FixedWeightTip FixedWeightBand WeightAxioms
open FormalResearch.ModularBootstrap.Chart FormalResearch.SignUncertainty

/-- The good-circle node sum of the shifted test `shiftedFunSrc` over the real zeros of
`N = D.P Ai + D.Q Ai'` in `‖z‖ ≤ R`, with the weights `D(z)/N'(z)²`. -/
noncomputable def pNodesHBSrc (src : ShiftSource) (D : ShellHBData) (c' R ℓ : ℝ)
    (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  hbNodeSum D (psiTildeSrc src c' g) R ℓ k

/-- **Quadrature + arc estimate at a general strict HB level for `CommonSource`** (`wone:ftlfwquad`, `hP_le`,
`hArc_cov`, `hArc_unc`): on a good circle `R` of `N = D.P Ai + D.Q Ai'` (`D.Q ≠ 0`),
`P_nodes ≤ I_line + (28/5) Arc_cov + (28/5) Arc_unc`, `Arc_unc ≤ Q.arcUncConst c'^{-3/8}`. -/
theorem quad_arc_boundHBSrc {C : CommonSource} (Q : LemmaQSrcData C) (D : ShellHBData) (hQ : D.Q ≠ 0)
    {c' R T L' ℓ : ℝ}
    (hc' : Q.cQ ≤ c')
    (h_c12 : (3 * π) ^ (12 : ℕ) ≤ c')
    (hς_arc : Q.sigma c' * (3 * π * √R * c' ^ (-(1 / 12 : ℝ)) + 1) ≤ 1)
    (hR_10 : 10 ≤ R) (hR_ub : R + 1 ≤ Q.AC c' ^ 2)
    (hL'_nn : 0 ≤ L') (hℓ_nn : 0 ≤ ℓ) (hℓ_half : ℓ ≤ 1 / 2)
    {g : ℝ → ℝ} (hg : C.src.IsWeaklyFeasible (c' / 12) T g)
    (hYV : YVEnvBound (psiTildeSrc C.src c' g) c' R L')
    (hR_low : HBGoodCircle D R)
    {k : ℕ} (hk5 : 5 ≤ k) :
    pNodesHBSrc C.src D c' R ℓ g k ≤
      (∫ x in (-R)..R, (shiftedFunSrc C.src c' R ℓ g k (x : ℂ)).re) +
        (28 / 5 : ℝ) * virasoroArcCov c' R T L' ℓ g k +
        (28 / 5 : ℝ) * (Q.arcUncConst * c' ^ (-(3 / 8 : ℝ))) := by
  have hR_pos : 0 < R := by linarith
  have ha_pos : 0 < √R := Real.sqrt_pos.mpr hR_pos
  refine quad_arc_bound_core_src Q hc' h_c12 hς_arc hR_10 hR_ub hL'_nn hℓ_nn hℓ_half (Q.isSlackZero hc' hg) hYV hk5
    (P := pNodesHBSrc C.src D c' R ℓ g k) (μ := (28 / 5 : ℝ)) (by norm_num) ?_
  intro hf_diff B hB_int hB_bd
  have hN_sphere : ∀ u : ℂ, ‖u‖ = R → airyPQN D.P D.Q u ≠ 0 := fun u hu h0 => by
    obtain ⟨hWpos, hWlow, _, _⟩ := hR_low u hu
    rw [h0, norm_zero, zero_pow (by decide)] at hWlow
    have hpos : 0 < airyPQW D.P D.Q u ^ 2 * airyEnv u / (64 * π * √R) :=
      div_pos (mul_pos (sq_pos_of_pos hWpos) (airyEnv_pos u)) (mul_pos (by positivity) ha_pos)
    linarith
  have hin : ∀ z ∈ hbZerosInDisc D R, ‖z‖ < R := fun z hz => by
    obtain ⟨h0, h1⟩ := (mem_hbZerosInDisc D).mp hz
    exact lt_of_le_of_ne h1 fun heq => hN_sphere z heq h0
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
    (fun w hw him => (hR_low w hw).2.2.1 him) (fun w hw him => (hR_low w hw).2.2.2 him)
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
  have hmu : (168 * √π) / 2 * R = 28 / 5 * (15 * √π * R) := by ring
  rw [hmu] at hre
  linarith [(abs_le.mp hre).2]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.quad_arc_boundHBSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quad_arc_boundHBSrc

end FormalResearch.ModularBootstrap.Mixtures
