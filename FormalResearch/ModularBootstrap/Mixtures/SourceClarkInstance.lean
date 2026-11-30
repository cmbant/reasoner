module

public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkNodes
public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkArc
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBCore
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBInstance
public import FormalResearch.ModularBootstrap.Mixtures.SourceYVUniform

/-!
# The Clark bootstrap instance for `CommonSource` (item (c) of `genlower_two_src`)

* `exists_clark_count`: for `z_1(α) < R` and no node at `-R`, the count `N` of nodes above `-R` exists.
* `pNodesHBSrc_clark_eq`: the arc node sum of `ShellHBData.clark` is the Clark node sum `pNodesClarkSrc` over `[1, N]`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set Metric
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.FixedWeightBand
  FormalResearch.TwoEdgeBootstrap FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.Chart

/-- The count of Clark nodes above `-R`: for `z_1(α) < R` and no node equal to `-R`, some `N` satisfies
`n ≤ N ↔ -R < z_n` for all `n ≥ 1`. -/
lemma exists_clark_count {α : ℝ} (hα : Real.sin α ≠ 0) {R : ℝ} (hR1 : clarkNode α 1 < R)
    (hne : ∀ n : ℕ, 1 ≤ n → clarkNode α n ≠ -R) :
    ∃ N : ℕ, ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -R < clarkNode α n) := by
  classical
  obtain ⟨n0, hn0, hlt⟩ := exists_airyZero_lt (-R)
  have hex : ∃ m : ℕ, 1 ≤ m ∧ clarkNode α m < -R := by
    refine ⟨n0 + 1, by omega, ?_⟩
    have h := (airyClarkNode_succ_lt (n := n0) (by omega) (Real.cos α / Real.sin α)).1
    exact h.trans hlt
  refine ⟨Nat.find hex - 1, fun n hn => ?_⟩
  have hm1 : 1 ≤ Nat.find hex := (Nat.find_spec hex).1
  constructor
  · intro hle
    have hlt' : n < Nat.find hex := by omega
    have hnot := Nat.find_min hex hlt'
    push Not at hnot
    have h1 : -R ≤ clarkNode α n := hnot hn
    exact lt_of_le_of_ne h1 (fun h => hne n hn h.symm)
  · intro hgt
    by_contra hcon
    have hle : Nat.find hex ≤ n := by omega
    have h1 := clarkNode_anti (α := α) (n := Nat.find hex) (m := n) hm1 hle
    have h2 := (Nat.find_spec hex).2
    linarith

/-- The arc node sum of `ShellHBData.clark` equals the Clark node sum `pNodesClarkSrc` over `[1, N]`. -/
lemma pNodesHBSrc_clark_eq {C : CommonSource} {α : ℝ} (hα : Real.sin α ≠ 0) (src : ShiftSource)
    (c' R ℓ : ℝ) (g : ℝ → ℝ) (k : ℕ) {N : ℕ} (hR1 : clarkNode α 1 < R)
    (hN : ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -R < clarkNode α n))
    (hN_ne : ∀ n : ℕ, 1 ≤ n → clarkNode α n ≠ -R) :
    pNodesHBSrc src (ShellHBData.clark hα) c' R ℓ g k = pNodesClarkSrc src α c' R ℓ g k N := by
  unfold pNodesHBSrc pNodesClarkSrc
  rw [hbNodeSum_clark_eq hα _ R ℓ k hR1 hN hN_ne]
  rfl

/-- The concrete `BootstrapParams` for the Clark pair at scale `b` for a common source (`bootstrapParamsForClark` with
`LemmaQData` replaced by `LemmaQSrcData`). -/
noncomputable def bootstrapParamsClarkSrc {C : CommonSource} (Q : LemmaQSrcData C)
    (b : ℝ) (hb : 0 < b) (C_fb : ℝ) (hC_fb : 1 ≤ C_fb)
    (C_gap κ_gap : ℝ) (hκ_gap : 0 < κ_gap) (C_line μ₀ : ℝ) (hμ₀ : 0 < μ₀)
    (D_1 δ_star Cs ws κs ηs : ℝ) (hD_1 : 0 < D_1) (hδ_star : 0 < δ_star)
    (hCs : 0 < Cs) (hws : 0 < ws) (hκs : 0 < κs) (hηs : 0 < ηs) :
    BootstrapParams where
  b := b
  C_a := max (μ₀ * virasoroArcCovConst) (C_line + 3 * Q.C0)
  C_unc := μ₀ * Q.arcUncConst
  C_1 := Cs
  w_star := ws
  κ_star := κs
  C_α := 0
  C_fb := C_fb
  D_1 := D_1
  η_0 := ηs
  δ_star := δ_star
  κ := κ_gap
  C_0 := max 1 C_gap
  C_L := 4 * C_fb
  γ := 1
  k_0 := 5
  hb := hb
  hCa := le_trans (mul_nonneg hμ₀.le virasoroArcCovConst_pos.le) (le_max_left _ _)
  hCunc := mul_nonneg hμ₀.le Q.arcUncConst_pos.le
  hC1 := hCs
  hw_star := hws
  hκ_star := hκs
  hCα := le_rfl
  hCfb := hC_fb
  hD1 := hD_1.le
  hη0 := hηs
  hδ_star := hδ_star
  hκ := hκ_gap
  hC0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  hCL := by linarith
  hγ := zero_le_one
  hk0 := by omega

/-- **The Clark bootstrap instance for `CommonSource`, uniform arc data** (`wone:ftlfw`, Steps 0-4, `m₀ = 2`, `u_* = z₂(α)`):
the source port of `bootstrapHB_of_YVForClark`.  The radius `R ∈ [k₁, k₁ + 1]` and the arc estimate come from the
`α`-uniform data `ClarkArcSrcData`; the node sum is `pNodesClarkSrc` (`pNodesHBSrc_clark_eq`); the node bounds are
`pnodes_lb_and_thetaClark_src`; the scalar facts go to `bootstrapHB_core_src`. -/
theorem bootstrapHB_of_YVForClassSrc {C : CommonSource} (Q : LemmaQSrcData C) {α : ℝ}
    (hsin : Real.sin α ≠ 0) {σ μ₀ : ℝ} {k₀ : ℕ} (hσα : σ ≤ |Real.sin α|) (hArcD : ClarkArcSrcData Q σ μ₀ k₀)
    {b C_fb c_YV C_gap κ_gap C_line D_1 δ κ C₁ Cs ws κs ηs W_top : ℝ}
    (hμ₀ : 0 < μ₀) (hb_pos : 0 < b) (hb_le : b ≤ Q.bV)
    (hC_fb : 1 ≤ C_fb) (hC_gap : 0 < C_gap) (hκ_gap : 0 < κ_gap) (hD_1 : 0 < D_1)
    (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hκ : 0 < κ) (hC₁ : 0 < C₁)
    (hCs_pos : 0 < Cs) (hws_pos : 0 < ws) (hκs_pos : 0 < κs) (hηs_pos : 0 < ηs)
    (hC_line : lineCaW (|clarkNode α 2| + 1) ≤ C_line)
    (hYVat : YVInputAtForSrcThr C.src (|clarkNode α 2| + 1) b (psiTildeSrc C.src) C_fb c_YV)
    (hCs : C₁ * Real.exp (|clarkNode α 1| / 4) ≤ Cs)
    (hws : ws ≤ clarkKernel α 2) (hκs : κs * clarkKernel α 2 ≤ κ * ws)
    (hηs : ηs ≤ clarkNode α 2 - clarkNode α 3) (hW : 2 / clarkKernel α 1 ≤ W_top)
    {c' T : ℝ} (hc'_Qenv : Q.cQ ≤ c') (hc'_YV : c_YV ≤ c')
    (h_c12 : (3 * π) ^ (12 : ℕ) ≤ c')
    (h_b48 : 48 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ))
    (hk₀ : (k₀ : ℝ) ≤ b ^ 2 * c' ^ (2 / 3 : ℝ))
    (hz1_b : |clarkNode α 1| + 1 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ))
    (hς_half : Q.sigma c' ≤ 1 / 2)
    (hς_arc : Q.sigma c' * (3 * π * √2 * b * c' ^ (1 / 4 : ℝ) + 1) ≤ 1)
    {g : ℝ → ℝ} (hg : C.src.IsWeaklyFeasible (c' / 12) T g)
    (hdl_bd : deltaLobeSrc C.src Q.r_1 c' g ≤ C_gap * Real.exp (-κ_gap * c'))
    (hdl_half : deltaLobeSrc C.src Q.r_1 c' g < 1 / 2)
    (hT_A2 : virasoroDeltaChart c' (Q.AC c' ^ 2) < T)
    (hT_z2 : T < virasoroDeltaChart c' (clarkNode α 2))
    (hB2 : QuantC1B2HoldsClark (Real.cos α / Real.sin α) δ κ C₁ (psiTildeSrc C.src c' g)
      (virasoroUT c' T))
    (hx_eta : virasoroUT c' T - clarkNode α 2 ≤ ηs)
    {ũ : ℝ} (hũ_near : |ũ - clarkNode α 1| ≤ D_1 * c' ^ (-(1 / 3 : ℝ)))
    (hũ_nn : 0 ≤ (psiTildeSrc C.src c' g (ũ : ℂ)).re) :
    let P := bootstrapParamsClarkSrc Q b hb_pos C_fb hC_fb C_gap κ_gap hκ_gap C_line μ₀ hμ₀
      D_1 δ Cs ws κs ηs hD_1 hδ_pos hCs_pos hws_pos hκs_pos hηs_pos
    ∃ I : BootstrapHBInstance P W_top,
      I.L ≤ P.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1) ∧
      I.c = c' ∧ I.x_tilde = virasoroUT c' T - clarkNode α 2 := by
  intro P
  have hc'_10000 : 10000 ≤ c' := Q.hcQ_10000.trans hc'_Qenv
  have hc'_pos : 0 < c' := by linarith
  have hc'_ge1 : 1 ≤ c' := by linarith
  obtain ⟨ha1_lo, ha1_hi⟩ := airyZero_one
  obtain ⟨ha2_lo, ha2_hi⟩ := airyZero_two
  have hz2_lo : airyZero 2 < clarkNode α 2 :=
    airyZero_lt_airyClarkNode (n := 2) (by norm_num) (Real.cos α / Real.sin α)
  have hz2_hi : clarkNode α 2 < airyZero 1 :=
    (airyClarkNode_succ_lt (n := 1) le_rfl (Real.cos α / Real.sin α)).1
  have hz1_gt : airyZero 1 < clarkNode α 1 :=
    airyZero_lt_airyClarkNode (n := 1) le_rfl (Real.cos α / Real.sin α)
  have hz2_neg : clarkNode α 2 < 0 := lt_trans hz2_hi (airyZero_neg 1)
  have hz2_abs : |clarkNode α 2| ≤ 5 := by
    rw [abs_of_neg hz2_neg]; linarith [ha2_lo]
  set A_thr : ℝ := |clarkNode α 2| + 1 with hA_thr
  have hA_pos : 0 < A_thr := by positivity
  have hA1 : 1 ≤ A_thr := by rw [hA_thr]; linarith [abs_nonneg (clarkNode α 2)]
  let k₁ : ℕ := ⌈b ^ 2 * c' ^ (2 / 3 : ℝ)⌉₊
  have hk₁_ge48 : 48 ≤ k₁ := by
    dsimp [k₁]
    have : (48 : ℝ) ≤ (⌈b ^ 2 * c' ^ (2 / 3 : ℝ)⌉₊ : ℝ) := h_b48.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hk₀_k₁ : k₀ ≤ k₁ := by
    have : (k₀ : ℝ) ≤ (k₁ : ℝ) := hk₀.trans (Nat.le_ceil _)
    exact_mod_cast this
  obtain ⟨R, hR_lb, hR_le_k, hnode, harc⟩ := hArcD k₁ hk₀_k₁
  have hR_bv : b ^ 2 * c' ^ (2 / 3 : ℝ) ≤ R := (Nat.le_ceil _).trans hR_lb
  have hR_48 : 48 ≤ R := (by exact_mod_cast hk₁_ge48 : (48 : ℝ) ≤ k₁).trans hR_lb
  have hR_pos : 0 < R := by linarith
  have hR_ub_ceil : R ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) + 2 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ))
    linarith
  have hR_ub_2b : R ≤ 2 * b ^ 2 * c' ^ (2 / 3 : ℝ) + 1 := by linarith
  have hlobe_AC : chartACAt b c' ^ 2 ≤ Q.AC c' ^ 2 := Q.ACAt_sq_le hb_pos.le hb_le hc'_pos.le
  have hR_ub_b : R + 1 ≤ chartACAt b c' ^ 2 := by
    rw [chartACAt_sq b c' hc'_pos.le]; linarith
  have hR_ub : R + 1 ≤ Q.AC c' ^ 2 := hR_ub_b.trans hlobe_AC
  have hR_thr : A_thr ≤ R := by
    rw [hA_thr]; linarith [hz2_abs]
  have hR_thr' : A_thr + 1 / 2 ≤ R := by linarith
  have hz1_lt_R : clarkNode α 1 < R := by linarith [le_abs_self (clarkNode α 1)]
  have hz1_R : |clarkNode α 1| + 1 ≤ R := hz1_b.trans hR_bv
  have hzR : |clarkNode α 2| ≤ R := by linarith [hz2_abs]
  have hzA : |clarkNode α 2| ≤ A_thr := by rw [hA_thr]; linarith
  have hA_AC : A_thr ≤ Q.AC c' ^ 2 := by linarith
  have hAC4 : 4 ≤ Q.AC c' ^ 2 := by linarith
  have hz2_lo_AC : -(Q.AC c' ^ 2) ≤ clarkNode α 2 := by
    linarith [hz2_abs, ha2_lo, hz2_lo]
  have hx_le_min : virasoroUT c' T - clarkNode α 2 ≤ min δ 1 := hB2.xtilde_le
  have hx_half : virasoroUT c' T - clarkNode α 2 ≤ 1 / 2 :=
    hx_le_min.trans ((min_le_left _ _).trans hδ_half)
  obtain ⟨huT_gt, huT_m1, hT_lo_m1, hT_lo_0, hT_hi_R⟩ := uT_range_of_violatorHB_src Q (R := R) hc'_Qenv
    hz2_lo_AC hz2_hi.le hAC4 hT_A2.le hT_z2 hx_half hzR (by linarith)
  obtain ⟨-, -, -, -, hT_hi_AThr⟩ := uT_range_of_violatorHB_src Q (R := A_thr) hc'_Qenv
    hz2_lo_AC hz2_hi.le hAC4 hT_A2.le hT_z2 hx_half hzA hA_AC
  have hς_arc' := sigma_arc_of_scale_src Q hb_pos hc'_ge1 hR_ub_b hς_arc
  obtain ⟨N, hN⟩ := exists_clark_count hsin hz1_lt_R (hnode α hsin hσα hz1_lt_R)
  have hN_ne := hnode α hsin hσα hz1_lt_R
  have hPN := pnodes_lb_and_thetaClark_src (α := α) (δ := δ) (κ := κ) (C₁ := C₁) hc'_Qenv hR_48 hR_ub
    hz1_R (Q.isSlackZero hc'_Qenv hg) hT_A2.le hT_z2 hδ_pos hδ_half hB2 hN P hW hCs hws hκs hηs rfl hũ_near hũ_nn
  have hW_nn : 0 ≤ W_top := (div_nonneg two_pos.le (clarkKernel_pos α 1).le).trans hW
  have hx_pos : 0 < virasoroUT c' T - clarkNode α 2 := by linarith
  obtain ⟨I, hIL, hIc, hIx⟩ := bootstrapHB_core_src (Q := Q) P (W_top := W_top) (A_thr := A_thr)
    (b := b) (C_fb := C_fb) (c_YV := c_YV) (C_gap := C_gap) (κ_gap := κ_gap) (C_line := C_line)
    (μ₀ := μ₀) (T := T) (x_tilde := virasoroUT c' T - clarkNode α 2)
    rfl rfl rfl rfl (le_max_right _ _) (le_max_right _ _) (le_max_left _ _) rfl hμ₀.le hD_1
    (show P.δ_star ≤ 1 / 2 from hδ_half) rfl hC_fb hC_gap hA1 hC_line hb_pos hYVat hc'_Qenv
    hc'_YV hς_half hg hdl_half hdl_bd hT_A2 hR_48 hR_bv hR_ub_2b hR_ub_b hR_ub hR_thr hR_thr'
    huT_m1 hT_lo_m1 hT_lo_0 hT_hi_AThr hT_hi_R hx_pos
    (le_min (hx_le_min.trans (min_le_left _ _))
      (le_min hx_eta (hx_le_min.trans (min_le_right _ _))))
    hW_nn
    (fun k ℓ => pNodesClarkSrc C.src α c' R ℓ g k N)
    (fun {k ℓ} hk0 hℓ_nn hℓ_half hYV_env hL0 => by
      have h := harc α hsin hσα hc'_Qenv h_c12 hς_arc' hR_ub hL0 hℓ_nn hℓ_half (Q.isSlackZero hc'_Qenv hg) hYV_env
        (k' := k) (show 5 ≤ k from hk0)
      rw [pNodesHBSrc_clark_eq (C := C) hsin C.src c' R ℓ g k hz1_lt_R hN hN_ne] at h
      exact h)
    (fun k ℓ hk0 hkR hℓ_mem => hPN.1 k ℓ hk0 hkR hℓ_mem)
    (fun hk0_R hℓ_mem => hPN.2.2 hk0_R hℓ_mem)
  exact ⟨I, le_of_eq hIL, hIc, hIx⟩


/-- info: 'FormalResearch.ModularBootstrap.Mixtures.exists_clark_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.exists_clark_count

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pNodesHBSrc_clark_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.pNodesHBSrc_clark_eq

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.bootstrapHB_of_YVForClassSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.bootstrapHB_of_YVForClassSrc

end FormalResearch.ModularBootstrap.Mixtures

