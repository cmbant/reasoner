module

public import FormalResearch.ModularBootstrap.FixedWeightBand.HBArc
public import FormalResearch.ModularBootstrap.FixedWeightBand.BootstrapClarkHB

/-!
# The Hermite--Biehler `BootstrapHBInstance` at a general strict level `D : ShellHBData`
(Theorem `FT-L.FW`, `wone:ftlfw`, Steps 0-4)

Source: `CFT/modular_bootstrap/paper/lower_o1_two_edge.tex`, Theorem `FT-L.FW` (`wone:ftlfw`), Steps 0-4, and
`CFT/common/two_edge_bootstrap.tex`, Theorem `TE.2(4)` (`teb:bootstrap`), for `N = D.P Ai + D.Q Ai'` with `D.Q ≠ 0`.

* `bootstrapParamsForHB`: concrete `BootstrapParams` at scale `b` (`C_a = max ((28/5) C_a⁰) (C_line + 3 C₀)`,
  `C_unc = (28/5) C_unc⁰`, `C_1 = e^{M_S+1} C₁`, `w_* = 1/w_{m₀}`, `κ_* = κ_*(D)`, `η₀ = hbZeroGapBelow D`,
  `δ_* = δ_*(D)`, `k₀ = 5`, `C_α = 0`), where `(δ_*, κ_*, C₁) = shellHBQuantData D`;
* `uT_range_of_violatorHB`: range of the violator threshold `u_T ∈ (t_{m₀}, t_{m₀} + 1/2]` in the chart;
* `bootstrapHB_of_YVForHB`: the `BootstrapHBInstance P (hbTopWeights D)` (with `(B3)`) for a violator
  `T < Δ(t_{m₀})`, from `YVInputAtForWThr` at the cutoff radius `A_thr = |t_{m₀}| + 1` (the level enters only
  through `A_thr`), the good circle `R` of `N` (`HBGoodCircle`), `hb_nodes_lb`, `hb_nodes_theta`,
  `quad_arc_boundHB` and the `TE.0'` conclusion `QuantC1MultilevelB2Holds`; `x̃ = u_T - t_{m₀}`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FixedWeightBand

open FormalResearch.Special FormalResearch.TwoEdgeBootstrap Crossing PoissonJensen TipFront
  ConcreteBootstrap FixedWeightTip FormalResearch.SignUncertainty

variable {prob : FixedWeightProblem}

/-- Concrete `BootstrapParams` for the HB level `D` at scale `b > 0`: the line constant `C_line` bounds
`lineCaW A_thr` at the cutoff radius in use; `(28/5)` is the good-circle factor `168 √π/(30 √π)`. -/
noncomputable def bootstrapParamsForHB (Q : LemmaQData prob) (D : ShellHBData)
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
  C_L := 4 * C_fb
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

/-- Range of a violator threshold at the HB level `D`: `u_T ∈ (t_{m₀}, t_{m₀} + 1/2]`, so `u_T ≤ -1`, and the chart
inequalities `Δ(-1), Δ(0) ≤ T ≤ Δ(-R)` for `|t_{m₀}| ≤ R ≤ A²`. -/
lemma uT_range_of_violatorHB [Q : LemmaQData prob] {c' T z R : ℝ} (hc' : Q.cQ ≤ c')
    (hz_lo : -(Q.AC c' ^ 2) ≤ z) (hz_a1 : z ≤ airyZero 1)
    (hAC : 4 ≤ Q.AC c' ^ 2)
    (hT_A2 : virasoroDeltaChart c' (Q.AC c' ^ 2) ≤ T)
    (hT_z : T < virasoroDeltaChart c' z) (hx : virasoroUT c' T - z ≤ 1 / 2)
    (hzR : |z| ≤ R) (hR_ub : R ≤ Q.AC c' ^ 2) :
    z < virasoroUT c' T ∧ virasoroUT c' T ≤ -1 ∧ virasoroDeltaChart c' (-1) ≤ T ∧
      virasoroDeltaChart c' 0 ≤ T ∧ T ≤ virasoroDeltaChart c' (-R) := by
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) hc'
  have ha1 := airyZero_one
  have hz_neg : z < 0 := by linarith [ha1.2]
  obtain ⟨huT_gt, huT_AC, huT_Δ⟩ := uT_facts (z := z) hc' hz_lo
    (by linarith [sq_nonneg (Q.AC c')]) hT_A2 hT_z
  set u_T := virasoroUT c' T
  have huT_m1 : u_T ≤ -1 := by linarith [ha1.2]
  have hlo : -(Q.AC c' ^ 2) ≤ u_T := by linarith
  have hanti := Q.deltaChart_strictAnti hc'_pos
  refine ⟨huT_gt, huT_m1, ?_, ?_, ?_⟩
  · rw [← huT_Δ]
    exact hanti.antitoneOn ⟨hlo, huT_AC⟩ ⟨by linarith, by linarith⟩ huT_m1
  · rw [← huT_Δ]
    exact hanti.antitoneOn ⟨hlo, huT_AC⟩ ⟨by linarith, by linarith⟩ (by linarith)
  · rw [← huT_Δ]
    have hzR' : -R ≤ z := by linarith [neg_abs_le z]
    exact hanti.antitoneOn ⟨by linarith, by linarith [sq_nonneg (Q.AC c')]⟩ ⟨hlo, huT_AC⟩
      (by linarith)

variable [Q : LemmaQData prob]

/-- **The concrete `BootstrapHBInstance P (hbTopWeights D)` at a general strict HB level `D`** (`wone:ftlfw`,
Steps 0-4, `D.Q ≠ 0`, `ustar = t_{m₀}`).  For a weakly feasible `g` at `(c'/12, T)` with violator threshold
`Δ(A_{c'}(b)²) < T < Δ(t_{m₀})`, the `TE.0'` conclusion `QuantC1MultilevelB2Holds` for `Ψ̃` at `u_T`,
`Ψ̃ ≥ 0` on `[-A_{c'}(b)², u_T]` and at the chart points `u_site t` of the prescribed sites
(`|u_site t - t| ≤ D₁ c'^{-1/3}`), and a good circle `R` of `N` in `[b² c'^{2/3}, b² c'^{2/3} + 1]` with
`max (M_S + 1) 10 ≤ R`, `|t_{m₀}| + 2 ≤ R`, `12 |t_{m₀}| ≤ R`, there is a `BootstrapHBInstance` with `c = c'`,
`x̃ = u_T - t_{m₀}` and `L ≤ C_fb (c^{1/3} (B₁ + B₂) + 1)`.  The band feedback is `YVInputAtForWThr` at the
cutoff radius `A_thr = |t_{m₀}| + 1`. -/
noncomputable def bootstrapHB_of_YVForHB (D : ShellHBData) (hQ : D.Q ≠ 0)
    {b C_fb c_YV C_gap κ_gap C_line D_1 : ℝ}
    (hC_line : lineCaW (|D.tm| + 1) ≤ C_line)
    (hb_pos : 0 < b) (hb_le : b ≤ Q.bV)
    (hC_fb : 1 ≤ C_fb) (hC_gap : 0 < C_gap) (hκ_gap : 0 < κ_gap) (hD_1 : 0 < D_1)
    (hYVat : YVInputAtForWThr prob (|D.tm| + 1) b (psiTilde prob) C_fb c_YV)
    {c' T R : ℝ} {g : ℝ → ℝ} {u_site : ℝ → ℝ}
    (hc'_Qenv : Q.cQ ≤ c') (hc'_YV : c_YV ≤ c')
    (h_c12 : (3 * π) ^ (12 : ℕ) ≤ c')
    (h_b48 : 48 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ))
    (hς_half : Q.sigma c' ≤ 1 / 2)
    (hς_arc : Q.sigma c' * (3 * π * √2 * b * c' ^ (1 / 4 : ℝ) + 1) ≤ 1)
    (hR_bv : b ^ 2 * c' ^ (2 / 3 : ℝ) ≤ R) (hR_ub1 : R ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) + 1)
    (hR_S : max (D.S.sup' D.S_nonempty (fun s => |s|) + 1) 10 ≤ R)
    (hR_thr : |D.tm| + 2 ≤ R) (hR_tm : 2 * ((5 : ℝ) + 1) * (-D.tm) ≤ R)
    (hR_good : HBGoodCircle D R)
    (hg : prob.IsWeaklyFeasible (c' / 12) T g)
    (hdl_bd : deltaLobeAt prob b c' g ≤ C_gap * Real.exp (-κ_gap * c'))
    (hdl_half : deltaLobeAt prob b c' g < 1 / 2)
    (hT_A2 : virasoroDeltaChart c' (chartACAt b c' ^ 2) < T)
    (hT_tm : T < virasoroDeltaChart c' D.tm)
    (hB2 : QuantC1MultilevelB2Holds D (shellHBQuantData D).1.1 (shellHBQuantData D).1.2.1
      (shellHBQuantData D).1.2.2 (hbZeroGapBelow D) (psiTilde prob c' g) (virasoroUT c' T))
    (hsign : ∀ x ∈ Icc (-(chartACAt b c' ^ 2)) (virasoroUT c' T),
      0 ≤ (psiTilde prob c' g (x : ℂ)).re)
    (hsites : ∀ t ∈ D.S.erase D.tm, |u_site t - t| ≤ D_1 * c' ^ (-(1 / 3 : ℝ)) ∧
      |u_site t| ≤ chartACAt b c' ^ 2 ∧ 0 ≤ (psiTilde prob c' g (u_site t : ℂ)).re)
    (hD1_small : D_1 * c' ^ (-(1 / 3 : ℝ)) ≤ 1 / 4) :
    let P := bootstrapParamsForHB Q D b hb_pos C_fb hC_fb C_gap κ_gap hκ_gap C_line D_1 hD_1
    { I : BootstrapHBInstance P (hbTopWeights D) //
      I.L ≤ P.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1) ∧
      I.c = c' ∧ I.x_tilde = virasoroUT c' T - D.tm } := by
  intro P
  set A_thr : ℝ := |D.tm| + 1 with hA_thr
  have hc'_10000 : 10000 ≤ c' := Q.hcQ_10000.trans hc'_Qenv
  have hc'_pos : 0 < c' := by linarith
  have hc'_ge1 : 1 ≤ c' := by linarith
  have htm_neg : D.tm < 0 := lt_of_le_of_lt D.tm_le_airyZero_one (airyZero_neg 1)
  have hA_pos : 0 < A_thr := by positivity
  have hA1 : 1 ≤ A_thr := by rw [hA_thr]; linarith [abs_nonneg D.tm]
  obtain ⟨hlobe_AC, hdl_bd_full, hdl_half_full, hT_A2_full⟩ :=
    lobe_scale_downW hb_pos hb_le hc'_Qenv hg hdl_bd hdl_half hT_A2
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
  obtain ⟨huT_gt, huT_m1, hT_lo_m1, hT_lo_0, hT_hi_R⟩ := uT_range_of_violatorHB (R := R) hc'_Qenv
    hz_lo_AC D.tm_le_airyZero_one hAC4 hT_A2_full.le hT_tm hx_half hzR (by linarith)
  obtain ⟨-, -, -, -, hT_hi_AThr⟩ := uT_range_of_violatorHB (R := A_thr) hc'_Qenv
    hz_lo_AC D.tm_le_airyZero_one hAC4 hT_A2_full.le hT_tm hx_half hzA hA_AC
  set u_T := virasoroUT c' T with hu_T
  have hς_arc' := Q.sigma_arc_of_scale hb_pos hc'_ge1 hR_ub_b hς_arc
  have hM_S_nn : 0 ≤ D.S.sup' D.S_nonempty (fun s => |s|) :=
    le_trans (abs_nonneg D.tm) (Finset.le_sup' (fun s => |s|) D.tm_mem)
  have hW_nn : 0 ≤ hbTopWeights D := hbTopWeights_nonneg D
  have hAn : AnalyticOnNhd ℂ (psiTilde prob c' g) (closedBall (0 : ℂ) (chartACAt b c' ^ 2)) := by
    have hlobe_le : chartACAt b c' ^ 2 ≤ Q.AC c' ^ 2 := hlobe_AC
    have hM_pos : 0 < prob.cardyNorm (c' / 12) g := Q.cardyNorm_pos hc'_Qenv hg
    have hQ2 := Q.part2 hc'_Qenv hg.1 hM_pos
    exact hQ2.1.mono fun z hz => Q.closedBall_subset_psiDom hc'_pos
      (Metric.closedBall_subset_closedBall hlobe_le hz)
  have hW_eq : 1 / P.w_star = hbWeight D (D.tm : ℂ) := by
    show 1 / (1 / hbWeight D (D.tm : ℂ)) = _
    rw [one_div_one_div]
  have hΛ : tebLambdaN P (hbTopWeights D) =
      2 * (Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) * (shellHBQuantData D).1.2.2) *
        (hbWeight D (D.tm : ℂ) + hbTopWeights D) := by
    unfold tebLambdaN
    rw [hW_eq]; rfl
  obtain ⟨I, hIL, hIc, hIx⟩ := bootstrapHB_core (Q := Q) P (W_top := hbTopWeights D) (A_thr := A_thr)
    (b := b) (C_fb := C_fb) (c_YV := c_YV) (C_gap := C_gap) (κ_gap := κ_gap) (C_line := C_line)
    (μ₀ := 28 / 5) (T := T) (x_tilde := u_T - D.tm)
    rfl rfl rfl rfl (le_max_right _ _) (le_max_right _ _) (le_max_left _ _) rfl (by norm_num) hD_1
    (hδ_le_q.trans (by norm_num) : P.δ_star ≤ 1 / 2) rfl hC_fb hC_gap hA1 hC_line hb_pos hYVat
    hc'_Qenv hc'_YV hς_half hg hdl_half_full hdl_bd_full hT_A2_full hR_48 hR_bv hR_ub_2b hR_ub_b
    hR_ub hR_thr' (by rw [hA_thr]; linarith) huT_m1 hT_lo_m1 hT_lo_0 hT_hi_AThr hT_hi_R
    (by linarith) hB2.uT_sub_le hW_nn
    (fun k ℓ => pNodesHB prob D c' R ℓ g k)
    (fun {k ℓ} hk0 hℓ_nn hℓ_half hYV_env hL0 =>
      quad_arc_boundHB D hQ hc'_Qenv h_c12 hς_arc' (by linarith) hR_ub hL0 hℓ_nn hℓ_half hg hYV_env
        hR_good (show 5 ≤ k from hk0))
    (fun k ℓ hk0 hkR hℓ_mem => by
      have hnb := hb_nodes_lb D (Ψ := psiTilde prob c' g) (R_dom := chartACAt b c' ^ 2)
        (u_T := u_T) (R := R) (d := D_1 * c' ^ (-(1 / 3 : ℝ))) (ℓ := ℓ) (u_site := u_site)
        hAn hsign (by positivity) hD1_small huT_gt hB2 hR_S hR_ub_b hsites hℓ_mem.1 hℓ_mem.2 hkR
      show -tebLambdaN P (hbTopWeights D) * ℓ - P.C_α * R ^ (3 / 2 : ℝ) * 0 ≤ _
      rw [hΛ]
      have : P.C_α * R ^ (3 / 2 : ℝ) * 0 = 0 := by ring
      rw [this]
      show _ ≤ hbNodeSum D (psiTilde prob c' g) R ℓ k
      linarith only [hnb])
    (fun hk0_R hℓ_mem => by
      have hθ0 := tebThetaHB_pos P hW_nn
      have hθ1 := tebThetaHB_le_half P (hbTopWeights D)
      have hnb := hb_nodes_theta D (Ψ := psiTilde prob c' g) (R_dom := chartACAt b c' ^ 2)
        (u_T := u_T) (R := R) (d := D_1 * c' ^ (-(1 / 3 : ℝ))) (u_site := u_site)
        (θ := tebThetaHB P (hbTopWeights D)) hAn hsign (by positivity) hD1_small huT_gt hB2 hR_S
        hR_ub_b hsites hθ0 hθ1 hℓ_mem.1 hℓ_mem.2 (k₀ := 5) hk0_R hR_tm
      have hθ_le : 2 * (Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) *
          (shellHBQuantData D).1.2.2) * hbTopWeights D * tebThetaHB P (hbTopWeights D) ≤
          P.κ_star / (4 * P.w_star) := by
        have h1 : tebThetaHB P (hbTopWeights D) ≤
            P.κ_star / (8 * P.w_star * P.C_1 * (hbTopWeights D + 1)) := by
          unfold tebThetaHB; exact min_le_right _ _
        have hWlt : hbTopWeights D ≤ hbTopWeights D + 1 := by linarith
        have hC1p := P.hC1
        have hw_p := P.hw_star
        have hκ_p := P.hκ_star
        have h2 : 2 * P.C_1 * hbTopWeights D * tebThetaHB P (hbTopWeights D) ≤
            2 * P.C_1 * hbTopWeights D *
              (P.κ_star / (8 * P.w_star * P.C_1 * (hbTopWeights D + 1))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : 2 * P.C_1 * hbTopWeights D *
            (P.κ_star / (8 * P.w_star * P.C_1 * (hbTopWeights D + 1))) ≤
            P.κ_star / (4 * P.w_star) := by
          have hden : 0 < hbTopWeights D + 1 := by linarith
          calc 2 * P.C_1 * hbTopWeights D *
                (P.κ_star / (8 * P.w_star * P.C_1 * (hbTopWeights D + 1)))
              = (P.κ_star / (4 * P.w_star)) * (hbTopWeights D / (hbTopWeights D + 1)) := by
                field_simp [hC1p.ne', hw_p.ne', hden.ne']; ring
            _ ≤ (P.κ_star / (4 * P.w_star)) * 1 := by
                gcongr; exact (div_le_one hden).mpr hWlt
            _ = P.κ_star / (4 * P.w_star) := mul_one _
        exact h2.trans h3
      have hkappa_half : (shellHBQuantData D).1.2.1 * hbWeight D (D.tm : ℂ) / 2 =
          P.κ_star / (2 * P.w_star) := by
        have : P.κ_star = (shellHBQuantData D).1.2.1 := rfl
        rw [← this]
        calc P.κ_star * hbWeight D (D.tm : ℂ) / 2
            = P.κ_star * (1 / P.w_star) / 2 := by rw [hW_eq]
          _ = P.κ_star / (2 * P.w_star) := by ring
      have hdiv : P.κ_star / (2 * P.w_star) - P.κ_star / (4 * P.w_star) =
          P.κ_star / (4 * P.w_star) := by ring
      have hcoeff : P.κ_star / (4 * P.w_star) ≤
          (shellHBQuantData D).1.2.1 * hbWeight D (D.tm : ℂ) / 2 -
            2 * (Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) *
              (shellHBQuantData D).1.2.2) * hbTopWeights D * tebThetaHB P (hbTopWeights D) := by
        linarith only [hθ_le, hkappa_half, hdiv]
      have hux : 0 ≤ u_T - D.tm := by linarith
      have hterm_ge : P.κ_star / (4 * P.w_star) * (u_T - D.tm) ≤
          ((shellHBQuantData D).1.2.1 * hbWeight D (D.tm : ℂ) / 2 -
            2 * (Real.exp (D.S.sup' D.S_nonempty (fun s => |s|) + 1) *
              (shellHBQuantData D).1.2.2) * hbTopWeights D * tebThetaHB P (hbTopWeights D)) *
            (u_T - D.tm) :=
        mul_le_mul_of_nonneg_right hcoeff hux
      show P.κ_star / (4 * P.w_star) * (u_T - D.tm) - P.C_α * R ^ (3 / 2 : ℝ) * 0 ≤ _
      have : P.C_α * R ^ (3 / 2 : ℝ) * 0 = 0 := by ring
      rw [this]
      show _ ≤ hbNodeSum D (psiTilde prob c' g) R
        (tebThetaHB P (hbTopWeights D) * (u_T - D.tm)) 5
      linarith only [hnb, hterm_ge])
  exact ⟨I, le_of_eq hIL, hIc, hIx⟩

/-- info: 'FormalResearch.ModularBootstrap.FixedWeightBand.bootstrapHB_of_YVForHB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bootstrapHB_of_YVForHB

end FormalResearch.ModularBootstrap.FixedWeightBand
