module

public import FormalResearch.ModularBootstrap.Mixtures.SourceHBWeakCore
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBArc
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBAux
public import FormalResearch.ModularBootstrap.FixedWeightBand.HBInstance
public import FormalResearch.ModularBootstrap.FixedWeightBand.HBNodesAllK

/-!
# The weak (vacuum-slack) Hermite--Biehler bootstrap instance for `CommonSource`

Slack port of `bootstrapHB_of_YVForHBSrc` (`Mixtures/SourceHBInstance`) at a general strict HB level `D` with `D.Q ≠ 0`:
the test is slack-feasible with vacuum error `η ≤ C_vac c'^{-1/3}`, the core is `bootstrapWeakHB_core_src`, and the
single-`θ` bound holds for every `k ≤ R/5` (`hb_nodes_theta_allk`) with the explicit constants

* `hbCpow D = exp(-(7/30)|t_{m₀}| - 7/72)` (the terminal power, `hb_pow_tm_allk`),
* `hbANW D = hbCpow D · κ_* w_{m₀} / 2` (the node slope `a_N`),
* `hbThetaW D = min (1/2) (hbCpow D · κ_* w_{m₀} / (4 e^{M_S+1} C₁ (W_top + 1)))` (the step fraction `θ`),

so that the node-one penalty `2 e^{M_S+1} C₁ W_top θ` is at most `hbANW D` (`hbTheta_pen_le`).  The weak instance uses
the `5 C_fb` parameters `bootstrapParamsForHBSrcW`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.Special FormalResearch.TwoEdgeBootstrap
open Crossing PoissonJensen TipFront ConcreteBootstrap FixedWeightTip FixedWeightBand WeightAxioms
open FormalResearch.ModularBootstrap.Chart FormalResearch.SignUncertainty

/-- The terminal power constant `exp(-(7/30)|t_{m₀}| - 7/72)` of `hb_pow_tm_allk`. -/
noncomputable def hbCpow (D : ShellHBData) : ℝ := Real.exp (-(7 / 30 : ℝ) * (-D.tm) - 7 / 72)

/-- The node slope `a_N = c_t κ_* w_{m₀} / 2` of the weak HB instance at every `k ≤ R/5`. -/
noncomputable def hbANW (D : ShellHBData) : ℝ :=
  hbCpow D * ((shellHBQuantData D).1.2.1 * hbWeight D (D.tm : ℂ)) / 2

/-- The step fraction `θ = min (1/2) (c_t κ_* w_{m₀} / (4 e^{M_S+1} C₁ (W_top + 1)))` of the weak HB instance. -/
noncomputable def hbThetaW (D : ShellHBData) : ℝ :=
  min (1 / 2)
    (hbCpow D * ((shellHBQuantData D).1.2.1 * hbWeight D (D.tm : ℂ)) /
      (4 * (Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) * (shellHBQuantData D).1.2.2) *
        (hbTopWeights D + 1)))

lemma hbANW_pos (D : ShellHBData) : 0 < hbANW D := by
  have hκ : 0 < (shellHBQuantData D).1.2.1 := (shellHBQuantData D).2.2.2.1
  have hw : 0 < hbWeight D (D.tm : ℂ) := (hbWeight_eq_real D (D.S_zero D.tm_mem)).2
  unfold hbANW hbCpow
  exact div_pos (mul_pos (Real.exp_pos _) (mul_pos hκ hw)) two_pos

lemma hbThetaW_pos (D : ShellHBData) : 0 < hbThetaW D := by
  have hκ : 0 < (shellHBQuantData D).1.2.1 := (shellHBQuantData D).2.2.2.1
  have hw : 0 < hbWeight D (D.tm : ℂ) := (hbWeight_eq_real D (D.S_zero D.tm_mem)).2
  have hC1 : 0 < (shellHBQuantData D).1.2.2 := (shellHBQuantData D).2.2.2.2.1
  have hW : 0 ≤ hbTopWeights D := hbTopWeights_nonneg D
  unfold hbThetaW hbCpow
  refine lt_min (by norm_num) (div_pos (mul_pos (Real.exp_pos _) (mul_pos hκ hw)) ?_)
  have hM : 0 < Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) := Real.exp_pos _
  have := mul_pos hM hC1
  positivity

lemma hbThetaW_le_half (D : ShellHBData) : hbThetaW D ≤ 1 / 2 := min_le_left _ _

/-- The node-one penalty is at most half the terminal term: `2 e^{M_S+1} C₁ W_top θ ≤ c_t κ_* w_{m₀} / 2`. -/
lemma hbTheta_pen_le (D : ShellHBData) :
    2 * (Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) * (shellHBQuantData D).1.2.2) *
      hbTopWeights D * hbThetaW D ≤ hbCpow D * ((shellHBQuantData D).1.2.1 * hbWeight D (D.tm : ℂ)) / 2 := by
  have hC1 : 0 < (shellHBQuantData D).1.2.2 := (shellHBQuantData D).2.2.2.2.1
  have hW : 0 ≤ hbTopWeights D := hbTopWeights_nonneg D
  have hM : 0 < Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) := Real.exp_pos _
  set A : ℝ := hbCpow D * ((shellHBQuantData D).1.2.1 * hbWeight D (D.tm : ℂ)) with hA_def
  have hA0 : 0 ≤ A := by
    have hκ : 0 < (shellHBQuantData D).1.2.1 := (shellHBQuantData D).2.2.2.1
    have hw : 0 < hbWeight D (D.tm : ℂ) := (hbWeight_eq_real D (D.S_zero D.tm_mem)).2
    rw [hA_def]; exact mul_nonneg (Real.exp_pos _).le (mul_pos hκ hw).le
  set MC : ℝ := Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) * (shellHBQuantData D).1.2.2 with hMC
  have hMC_pos : 0 < MC := mul_pos hM hC1
  set W := hbTopWeights D with hW_def
  have hθ_le : hbThetaW D ≤ A / (4 * MC * (W + 1)) := min_le_right _ _
  have hden : 0 < 4 * MC * (W + 1) := by positivity
  have h1 : 2 * MC * W * hbThetaW D ≤ 2 * MC * W * (A / (4 * MC * (W + 1))) :=
    mul_le_mul_of_nonneg_left hθ_le (by positivity)
  have h2 : 2 * MC * W * (A / (4 * MC * (W + 1))) = A / 2 * (W / (W + 1)) := by
    field_simp
    ring
  have h3 : W / (W + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h4 : A / 2 * (W / (W + 1)) ≤ A / 2 := by
    calc A / 2 * (W / (W + 1)) ≤ A / 2 * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = A / 2 := mul_one _
  have e : 2 * (Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) * (shellHBQuantData D).1.2.2) *
      hbTopWeights D * hbThetaW D = 2 * MC * W * hbThetaW D := by
    rw [hMC]
  rw [e]
  exact h1.trans (h2.le.trans h4)

/-- The concrete `BootstrapParams` for the HB level `D` with the slack constant `C_L = 5 C_fb` of the weak instance
(`bootstrapParamsForHBSrc` with `C_L = 4 C_fb` is the zero-slack one). -/
noncomputable def bootstrapParamsForHBSrcW {C : CommonSource} (Q : LemmaQSrcData C) (D : ShellHBData)
    (b : ℝ) (hb : 0 < b) (C_fb : ℝ) (hC_fb : 1 ≤ C_fb)
    (C_gap κ_gap : ℝ) (hκ_gap : 0 < κ_gap) (C_line D_1 : ℝ) (hD_1 : 0 < D_1) :
    BootstrapParams where
  b := b
  C_a := max ((28 / 5 : ℝ) * virasoroArcCovConst) (C_line + 3 * Q.C0)
  C_unc := (28 / 5 : ℝ) * Q.arcUncConst
  C_1 := Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) * (shellHBQuantData D).1.2.2
  w_star := 1 / hbWeight D (D.tm : ℂ)
  κ_star := (shellHBQuantData D).1.2.1
  C_α := 0
  C_fb := C_fb
  D_1 := D_1
  η_0 := hbZeroGapBelow D
  δ_star := (shellHBQuantData D).1.1
  κ := κ_gap
  C_0 := max 1 C_gap
  C_L := 5 * C_fb
  γ := 1
  k_0 := 5
  hb := hb
  hCa := le_trans (mul_nonneg (by norm_num) virasoroArcCovConst_pos.le) (le_max_left _ _)
  hCunc := mul_nonneg (by norm_num) Q.arcUncConst_pos.le
  hC1 := mul_pos (Real.exp_pos _) (shellHBQuantData D).2.2.2.2.1
  hw_star := one_div_pos.mpr (hbWeight_eq_real D (D.S_zero D.tm_mem)).2
  hκ_star := (shellHBQuantData D).2.2.2.1
  hCα := le_rfl
  hCfb := hC_fb
  hD1 := hD_1.le
  hη0 := hbZeroGapBelow_pos D
  hδ_star := (shellHBQuantData D).2.1
  hκ := hκ_gap
  hC0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  hCL := by linarith
  hγ := zero_le_one
  hk0 := by omega

/-- **The weak (vacuum-slack) Hermite--Biehler bootstrap instance at a general strict HB level `D`** (`wone:ftlfw`,
Steps 0-4, `D.Q ≠ 0`, `ustar = t_{m₀}`, `wone:slack`).  For a slack-feasible `g` at `(c'/12, T)`, `IsSlackFeasible
(c'/12) T η g`, `0 ≤ η ≤ min (1, C_vac c'^{-1/3})`, with violator threshold `Δ(A_{c'}(b)²) < T < Δ(t_{m₀})`, there is a
`BootstrapWeakCore` on `bootstrapParamsForHBSrcW` with `c = c'`, `x̃ = u_T - t_{m₀}`, `η_vac = η`, `C_N = tebLambdaN P W_top`,
`θ = hbThetaW D`, `a_N = hbANW D`, `C_vac`, and `L ≤ C_fb (c^{1/3}(B₁ + B₂) + 1)`.  The single-`θ` bound holds for every
`k ≤ R/5` (`hb_nodes_theta_allk`). -/
noncomputable def bootstrapWeakHB_of_YVForHBSrc {C : CommonSource} (Q : LemmaQSrcData C)
    (D : ShellHBData) (hQ : D.Q ≠ 0)
    {b C_fb c_YV C_gap κ_gap C_line D_1 : ℝ}
    (hC_line : lineCaW (|D.tm| + 1) ≤ C_line)
    (hb_pos : 0 < b) (hb_le : b ≤ Q.bV)
    (hC_fb : 1 ≤ C_fb) (hC_gap : 0 < C_gap) (hκ_gap : 0 < κ_gap) (hD_1 : 0 < D_1)
    (hYVat : YVInputAtForSrcThr C.src (|D.tm| + 1) b (psiTildeSrc C.src) C_fb c_YV)
    {c' T R C_vac η : ℝ} {g : ℝ → ℝ} {u_site : ℝ → ℝ}
    (hc'_Qenv : Q.cQ ≤ c') (hc'_YV : c_YV ≤ c')
    (h_c12 : (3 * π) ^ (12 : ℕ) ≤ c')
    (h_b48 : 48 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ))
    (hς_half : Q.sigma c' ≤ 1 / 2)
    (hς_arc : Q.sigma c' * (3 * π * √2 * b * c' ^ (1 / 4 : ℝ) + 1) ≤ 1)
    (hR_bv : b ^ 2 * c' ^ (2 / 3 : ℝ) ≤ R) (hR_ub1 : R ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) + 1)
    (hR_S : max (D.S.sup' D.S_nonempty (fun s => |s|) + 1) 10 ≤ R)
    (hR_thr : |D.tm| + 2 ≤ R) (hR_tm : 2 * ((5 : ℝ) + 1) * (-D.tm) ≤ R)
    (hR_good : HBGoodCircle D R)
    (hg : C.src.IsSlackFeasible (c' / 12) T η g)
    (hC_vac : 0 ≤ C_vac) (hη_nn : 0 ≤ η) (hη_ub : η ≤ C_vac * c' ^ (-(1 / 3 : ℝ))) (hη1 : η ≤ 1)
    (hdl_bd : deltaLobeSrc C.src Q.r_1 c' g ≤ C_gap * Real.exp (-κ_gap * c'))
    (hdl_half : deltaLobeSrc C.src Q.r_1 c' g < 1 / 2)
    (hT_A2 : virasoroDeltaChart c' (Q.AC c' ^ 2) < T)
    (hT_tm : T < virasoroDeltaChart c' D.tm)
    (hB2 : QuantC1MultilevelB2Holds D (shellHBQuantData D).1.1 (shellHBQuantData D).1.2.1
      (shellHBQuantData D).1.2.2 (hbZeroGapBelow D) (psiTildeSrc C.src c' g) (virasoroUT c' T))
    (hsign : ∀ x ∈ Icc (-(Q.AC c' ^ 2)) (virasoroUT c' T),
      0 ≤ (psiTildeSrc C.src c' g (x : ℂ)).re)
    (hsites : ∀ t ∈ D.S.erase D.tm, |u_site t - t| ≤ D_1 * c' ^ (-(1 / 3 : ℝ)) ∧
      |u_site t| ≤ Q.AC c' ^ 2 ∧ 0 ≤ (psiTildeSrc C.src c' g (u_site t : ℂ)).re)
    (hD1_small : D_1 * c' ^ (-(1 / 3 : ℝ)) ≤ 1 / 4) :
    let P := bootstrapParamsForHBSrcW Q D b hb_pos C_fb hC_fb C_gap κ_gap hκ_gap C_line D_1 hD_1
    { I : BootstrapWeakCore P //
      I.L ≤ P.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1) ∧
      I.c = c' ∧ I.x_tilde = virasoroUT c' T - D.tm ∧ I.C_N = tebLambdaN P (hbTopWeights D) ∧
      I.θ = hbThetaW D ∧ I.a_N = hbANW D ∧ I.C_vac = C_vac } := by
  intro P
  set A_thr : ℝ := |D.tm| + 1 with hA_thr
  have hc'_10000 : 10000 ≤ c' := Q.hcQ_10000.trans hc'_Qenv
  have hc'_pos : 0 < c' := by linarith
  have hc'_ge1 : 1 ≤ c' := by linarith
  have htm_neg : D.tm < 0 := lt_of_le_of_lt D.tm_le_airyZero_one (airyZero_neg 1)
  have hA_pos : 0 < A_thr := by positivity
  have hA1 : 1 ≤ A_thr := by rw [hA_thr]; linarith [abs_nonneg D.tm]
  have hlobe_AC : chartACAt b c' ^ 2 ≤ Q.AC c' ^ 2 := Q.ACAt_sq_le hb_pos.le hb_le hc'_pos.le
  have hdl_bd_full := hdl_bd
  have hdl_half_full := hdl_half
  have hT_A2_full := hT_A2
  have hR_48 : 48 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hR_ub_2b : R ≤ 2 * b ^ 2 * c' ^ (2 / 3 : ℝ) + 1 := by linarith
  have hR_ub_b : R + 1 ≤ chartACAt b c' ^ 2 := by
    rw [chartACAt_sq b c' hc'_pos.le]; linarith
  have hR_ub : R + 1 ≤ Q.AC c' ^ 2 := hR_ub_b.trans hlobe_AC
  have hR_thr' : A_thr ≤ R := by rw [hA_thr]; linarith
  have hδ_le_q : (shellHBQuantData D).1.1 ≤ 1 / 4 := (shellHBQuantData D).2.2.1
  have hx_half : virasoroUT c' T - D.tm ≤ 1 / 2 := by
    have := hB2.uT_sub_le
    have h2 := this.trans (min_le_left _ _)
    linarith
  have hAC4 : 4 ≤ Q.AC c' ^ 2 := by linarith
  have hz_lo_AC : -(Q.AC c' ^ 2) ≤ D.tm := by
    have := neg_abs_le D.tm
    linarith
  have hzR : |D.tm| ≤ R := by linarith
  have hzA : |D.tm| ≤ A_thr := by rw [hA_thr]; linarith
  have hA_AC : A_thr ≤ Q.AC c' ^ 2 := by linarith
  obtain ⟨huT_gt, huT_m1, hT_lo_m1, hT_lo_0, hT_hi_R⟩ := uT_range_of_violatorHB_src Q (R := R) hc'_Qenv
    hz_lo_AC D.tm_le_airyZero_one hAC4 hT_A2_full.le hT_tm hx_half hzR (by linarith)
  obtain ⟨-, -, -, -, hT_hi_AThr⟩ := uT_range_of_violatorHB_src Q (R := A_thr) hc'_Qenv
    hz_lo_AC D.tm_le_airyZero_one hAC4 hT_A2_full.le hT_tm hx_half hzA hA_AC
  set u_T := virasoroUT c' T with hu_T
  have hς_arc' := sigma_arc_of_scale_src Q hb_pos hc'_ge1 hR_ub_b hς_arc
  have hM_S_nn : 0 ≤ D.S.sup' D.S_nonempty (fun s => |s|) :=
    le_trans (abs_nonneg D.tm) (Finset.le_sup' (fun s => |s|) D.tm_mem)
  have hW_nn : 0 ≤ hbTopWeights D := hbTopWeights_nonneg D
  have hAn : AnalyticOnNhd ℂ (psiTildeSrc C.src c' g) (closedBall (0 : ℂ) (Q.AC c' ^ 2)) :=
    (Q.analytic hc'_Qenv hg.1).mono fun z hz => Q.closedBall_subset_psiDom hc'_pos hz
  have hW_eq : 1 / P.w_star = hbWeight D (D.tm : ℂ) := by
    show 1 / (1 / hbWeight D (D.tm : ℂ)) = _
    rw [one_div_one_div]
  have hΛ : tebLambdaN P (hbTopWeights D) =
      2 * (Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) * (shellHBQuantData D).1.2.2) *
        (hbWeight D (D.tm : ℂ) + hbTopWeights D) := by
    unfold tebLambdaN
    rw [hW_eq]; rfl
  obtain ⟨I, hIL, hIc, hIx, hCN, hθI, haNI, hCvI, -⟩ :=
    bootstrapWeakHB_core_src Q P (W_top := hbTopWeights D) (A_thr := A_thr) (θ := hbThetaW D) (aN := hbANW D)
    (b := b) (C_fb := C_fb) (c_YV := c_YV) (C_gap := C_gap) (κ_gap := κ_gap) (C_line := C_line)
    (μ₀ := 28 / 5) (T := T) (x_tilde := u_T - D.tm)
    rfl rfl rfl rfl (le_max_right _ _) (le_max_right _ _) (le_max_left _ _) rfl (by norm_num) hD_1
    (hδ_le_q.trans (by norm_num) : P.δ_star ≤ 1 / 2) rfl hC_fb hC_gap hC_vac hA1 hC_line hb_pos hYVat
    hc'_Qenv hc'_YV hς_half hg hη_nn hη_ub hη1 hdl_half_full hdl_bd_full hT_A2_full hR_48 hR_bv hR_ub_2b hR_ub_b
    hR_ub hR_thr' (by rw [hA_thr]; linarith) huT_m1 hT_lo_m1 hT_lo_0 hT_hi_AThr hT_hi_R
    (by linarith) hB2.uT_sub_le hW_nn (hbThetaW_pos D) (hbThetaW_le_half D) (hbANW_pos D)
    (fun k ℓ => pNodesHBSrc C.src D c' R ℓ g k)
    (fun {k ℓ} hk0 hℓ_nn hℓ_half hYV_env hL0 =>
      quad_arc_boundHBSrc Q D hQ hc'_Qenv h_c12 hς_arc' (by linarith) hR_ub hL0 hℓ_nn hℓ_half
        hg hYV_env
        hR_good (show 5 ≤ k from hk0))
    (fun k ℓ hk0 hkR hℓ_mem => by
      have hnb := hb_nodes_lb D (Ψ := psiTildeSrc C.src c' g) (R_dom := Q.AC c' ^ 2)
        (u_T := u_T) (R := R) (d := D_1 * c' ^ (-(1 / 3 : ℝ))) (ℓ := ℓ) (u_site := u_site)
        hAn hsign (by positivity) hD1_small huT_gt hB2 hR_S hR_ub hsites hℓ_mem.1 hℓ_mem.2 hkR
      show -tebLambdaN P (hbTopWeights D) * ℓ - P.C_α * R ^ (3 / 2 : ℝ) * 0 ≤ _
      rw [hΛ]
      have : P.C_α * R ^ (3 / 2 : ℝ) * 0 = 0 := by ring
      rw [this]
      show _ ≤ hbNodeSum D (psiTildeSrc C.src c' g) R ℓ k
      linarith only [hnb])
    (fun k hk0 hkR hℓ_mem => by
      have hnb := hb_nodes_theta_allk D (Ψ := psiTildeSrc C.src c' g) (R_dom := Q.AC c' ^ 2)
        (u_T := u_T) (R := R) (d := D_1 * c' ^ (-(1 / 3 : ℝ))) (u_site := u_site)
        (θ := hbThetaW D) hAn hsign (by positivity) hD1_small huT_gt hB2 hR_S
        hR_ub hsites (hbThetaW_pos D) (hbThetaW_le_half D) hℓ_mem.1 hℓ_mem.2 hkR (by linarith)
      have hux : 0 ≤ u_T - D.tm := by linarith
      have hpen : 2 * (Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) *
          (shellHBQuantData D).1.2.2) * hbTopWeights D * hbThetaW D ≤
          hbCpow D * ((shellHBQuantData D).1.2.1 * hbWeight D (D.tm : ℂ)) / 2 :=
        hbTheta_pen_le D
      have hcoeff : hbANW D ≤ hbCpow D * ((shellHBQuantData D).1.2.1 * hbWeight D (D.tm : ℂ)) -
          2 * (Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) *
            (shellHBQuantData D).1.2.2) * hbTopWeights D * hbThetaW D := by
        unfold hbANW; linarith only [hpen]
      have hterm := mul_le_mul_of_nonneg_right hcoeff hux
      show hbANW D * (u_T - D.tm) - P.C_α * R ^ (3 / 2 : ℝ) * 0 ≤ _
      have : P.C_α * R ^ (3 / 2 : ℝ) * 0 = 0 := by ring
      rw [this]
      show _ ≤ hbNodeSum D (psiTildeSrc C.src c' g) R (hbThetaW D * (u_T - D.tm)) k
      unfold hbCpow at hnb hterm
      linarith only [hnb, hterm])
  exact ⟨I, le_of_eq hIL, hIc, hIx, hCN, hθI, haNI, hCvI⟩


/-- info: 'FormalResearch.ModularBootstrap.Mixtures.bootstrapWeakHB_of_YVForHBSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.bootstrapWeakHB_of_YVForHBSrc

end FormalResearch.ModularBootstrap.Mixtures
