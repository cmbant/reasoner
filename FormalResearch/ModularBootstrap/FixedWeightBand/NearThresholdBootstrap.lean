module

public import FormalResearch.TwoEdgeBootstrap.BandFeedback
public import FormalResearch.ModularBootstrap.FixedWeightBand.BootstrapWMain
public import FormalResearch.ModularBootstrap.FixedWeightBand.BootstrapWYV
public import FormalResearch.ModularBootstrap.GeneralWeight.NearThresholdDerivBound

/-!
# Sign-Free Near-Threshold Band-Moment Feedback at Every Fixed `(w, Q)` (`teb:bootstrap` (6), `ctl:dyadic`)

Source: `CFT/common/two_edge_bootstrap.tex`, Theorem `TE.2(6)` (`teb:bootstrap`, proof near line 296),
`CFT/modular_bootstrap/paper/constant_term_lower_log.tex`, Proposition `C7a` (`ctl:dyadic`), and
`CFT/modular_bootstrap/paper/constant_term_universality.tex` (`ctu:main`, Step 1).

Re-derives the concrete fixed-weight two-edge bootstrap for near-threshold one-level tests
`Δ(a₁ + K₁ c'^{-1/3}) ≤ T ≤ Δ(a₁ - K₁ c'^{-1/3})` (equivalently `|u_T - a₁| ≤ K₁ c'^{-1/3}` in the
chart) **without** assuming `T < Δ(a₁)` (`x̃ > 0`), `QuantC1B2Holds`, or `P_theta_bound`:

* `bootstrapParamsNearThresholdForWThr`: `BootstrapParams` for `TE.2(6)` with `D₁ = 0` and general
  derivative bound `C₁ > 0` (`bootstrapParamsNearThresholdForW` specialises to `A_thr = virasoroAThr`,
  `C_line = 4 e^{6/5}`, `C₁ = nearThresholdC1`).
* `uT_range_of_nearThresholdW_thr`: sign-free chart range `|u_T - a₁| ≤ K₁ c'^{-1/3}`, `u_T ≤ -1`,
  `Δ(-1), Δ(0) ≤ T ≤ Δ(-A_thr), Δ(-R)` replacing `uT_range_of_violatorW_thr`.
* `pnodes_lb_nearThresholdW_thr`: shifted-node sum lower bound
  `-(C₁ / w_*) (ℓ + K₁ c'^{-1/3}) ≤ pNodesW prob c' R ℓ g k N` proved via
  `teb_nearThreshold_node_estimate` (`two_edge_bootstrap.tex` line 296), without `T < Δ(a₁)`.
* `bootstrapNearThreshold_of_YVForWThr`: concrete `BootstrapNearThresholdInstance P K₁` with `(B3)`
  and `YVEnvBound`, replacing `bootstrapHB_of_YVForWThr` for parts `(1)–(2)`.
* `fixedWeight_nearThreshold_band_moments`: unconditional `TE.2(6)` / `ctl:dyadic` (1) for every
  `prob : FixedWeightProblem`, producing a good Airy radius `R ∈ [b² c'^{2/3}, b² c'^{2/3} + 2]`
  with `B₁(R) + B₂(R) ≤ K_B c'^{-1/3}` and `YVEnvBound (psiTilde prob c' g) c' R L_♯`.
* `fixedWeight_nearThreshold_band_moments_of_upper`: corollary requiring only an upper threshold
  `T ≤ ξ̄ c' + A_opt c'^{1/3} + M` (using `theoremFTLFW_W_of_YVFor` for the lower side).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FixedWeightBand

open FormalResearch.Special FormalResearch.TwoEdgeBootstrap Crossing PoissonJensen TipFront
  ConcreteBootstrap FixedWeightTip GeneralWeight

variable {prob : FixedWeightProblem}

/-! ### Section 1: Near-Threshold `BootstrapParams` (`D₁ = 0`) -/

/-- Concrete `BootstrapParams` for Theorem `TE.2(6)` at fixed `(w, Q)` and scale `b > 0`, with
`D₁ = 0` (`two_edge_bootstrap.tex` line 249), line constant `C_line`, and uniform derivative bound
`C₁ > 0` on `[a₁ - 1, a₁ + 1]`. -/
noncomputable def bootstrapParamsNearThresholdForWThr (Q : LemmaQData prob)
    (b : ℝ) (hb : 0 < b)
    (C_fb : ℝ) (hC_fb : 1 ≤ C_fb)
    (C_gap κ_gap : ℝ) (_hC_gap : 0 < C_gap) (hκ_gap : 0 < κ_gap)
    (C_line C₁ : ℝ) (hC₁ : 0 < C₁) :
    BootstrapParams where
  b := b
  C_a := max virasoroArcCovConst (C_line + 3 * Q.C0)
  C_unc := Q.arcUncConst
  C_1 := C₁
  w_star := quantC1WStar
  κ_star := quantC1KappaStar
  C_α := 0
  C_fb := C_fb
  D_1 := 0
  η_0 := quantC1Eta0
  δ_star := quantC1DeltaStar
  κ := κ_gap
  C_0 := max 1 C_gap
  C_L := 4 * C_fb
  γ := 1
  k_0 := 5
  hb := hb
  hCa := le_trans virasoroArcCovConst_pos.le (le_max_left _ _)
  hCunc := Q.arcUncConst_pos.le
  hC1 := hC₁
  hw_star := quantC1WStar_pos
  hκ_star := quantC1KappaStar_pos
  hCα := le_rfl
  hCfb := hC_fb
  hD1 := le_rfl
  hη0 := quantC1Eta0_pos
  hδ_star := quantC1DeltaStar_pos
  hκ := hκ_gap
  hC0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  hCL := by linarith
  hγ := zero_le_one
  hk0 := by omega

/-- Standard near-threshold `BootstrapParams` at `A_thr = virasoroAThr`, `C_line = 4 e^{6/5}`,
and `C₁ = nearThresholdC1`. -/
noncomputable def bootstrapParamsNearThresholdForW (Q : LemmaQData prob)
    (b : ℝ) (hb : 0 < b)
    (C_fb : ℝ) (hC_fb : 1 ≤ C_fb)
    (C_gap κ_gap : ℝ) (hC_gap : 0 < C_gap) (hκ_gap : 0 < κ_gap) :
    BootstrapParams :=
  bootstrapParamsNearThresholdForWThr Q b hb C_fb hC_fb C_gap κ_gap hC_gap hκ_gap
    (4 * Real.exp (6 / 5)) nearThresholdC1 nearThresholdC1_pos

/-! ### Section 2: Sign-Free `u_T` Range and Shifted-Node Lower Bound (`TE.2(6)`) -/

section NearThresholdCore

variable [Q : LemmaQData prob]

/-- Sign-free replacement for `uT_range_of_violatorW_thr`: from the near-threshold window
`Δ(a₁ + K₁ c'^{-1/3}) ≤ T ≤ Δ(a₁ - K₁ c'^{-1/3})` with `K₁ c'^{-1/3} ≤ 1`, deduce
`|u_T - a₁| ≤ K₁ c'^{-1/3}`, `Δ(u_T) = T`, `u_T ≤ -1`, `Δ(-1), Δ(0) ≤ T ≤ Δ(-A_thr), Δ(-R)`. -/
lemma uT_range_of_nearThresholdW_thr {A_thr c' R T K₁ : ℝ}
    (hA : virasoroAThr ≤ A_thr) (hc'_Qenv : Q.cQ ≤ c') (hR_thr : A_thr ≤ R)
    (hR_ub : R + 1 ≤ Q.AC c' ^ 2)
    (hK₁_nn : 0 ≤ K₁) (hK₁_le1 : K₁ * c' ^ (-(1 / 3 : ℝ)) ≤ 1)
    (hT_lo_nt : virasoroDeltaChart c' (airyZero 1 + K₁ * c' ^ (-(1 / 3 : ℝ))) ≤ T)
    (hT_hi_nt : T ≤ virasoroDeltaChart c' (airyZero 1 - K₁ * c' ^ (-(1 / 3 : ℝ)))) :
    |virasoroUT c' T - airyZero 1| ≤ K₁ * c' ^ (-(1 / 3 : ℝ)) ∧
    virasoroDeltaChart c' (virasoroUT c' T) = T ∧
    virasoroUT c' T ≤ -1 ∧
    virasoroDeltaChart c' (-1) ≤ T ∧
    virasoroDeltaChart c' 0 ≤ T ∧
    T ≤ virasoroDeltaChart c' (-A_thr) ∧
    T ≤ virasoroDeltaChart c' (-R) := by
  have hc'_10000 : 10000 ≤ c' := Q.hcQ_10000.trans hc'_Qenv
  have hc'_pos : 0 < c' := by linarith
  have hA_pos : 0 < A_thr := lt_of_lt_of_le virasoroAThr_pos hA
  have hR_pos : 0 < R := lt_of_lt_of_le hA_pos hR_thr
  obtain ⟨ha1_lo, ha1_hi⟩ := airyZero_one
  have hAThr_eq : virasoroAThr = -airyZero 1 + 1 := by
    unfold virasoroAThr; rw [abs_of_neg (by linarith)]
  have hK_nn : 0 ≤ K₁ * c' ^ (-(1 / 3 : ℝ)) :=
    mul_nonneg hK₁_nn (Real.rpow_nonneg hc'_pos.le _)
  have hu_lo_ge : -(Q.AC c' ^ 2) ≤ airyZero 1 - K₁ * c' ^ (-(1 / 3 : ℝ)) := by linarith
  have hu_hi_le : airyZero 1 + K₁ * c' ^ (-(1 / 3 : ℝ)) ≤ Q.AC c' ^ 2 := by
    linarith [sq_nonneg (Q.AC c')]
  have hu_mem := Q.UT_between hc'_pos hu_lo_ge hu_hi_le (by linarith) hT_lo_nt hT_hi_nt
  set u_T := virasoroUT c' T
  have huT_abs_diff : |u_T - airyZero 1| ≤ K₁ * c' ^ (-(1 / 3 : ℝ)) :=
    abs_le.mpr ⟨by linarith [hu_mem.1.1], by linarith [hu_mem.1.2]⟩
  have hΔ_uT : virasoroDeltaChart c' u_T = T := hu_mem.2
  have huT_le_m1 : u_T ≤ -1 := by linarith [hu_mem.1.2]
  have huT_mem_A : u_T ∈ Icc (-(Q.AC c' ^ 2)) (Q.AC c' ^ 2) :=
    ⟨hu_lo_ge.trans hu_mem.1.1, hu_mem.1.2.trans hu_hi_le⟩
  have hT_lo_m1 : virasoroDeltaChart c' (-1) ≤ T := by
    rw [← hΔ_uT]
    exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn huT_mem_A
      ⟨by linarith [hAThr_eq], by linarith [sq_nonneg (Q.AC c')]⟩ huT_le_m1
  have hT_lo_0 : virasoroDeltaChart c' 0 ≤ T := by
    rw [← hΔ_uT]
    exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn huT_mem_A
      ⟨by linarith [sq_nonneg (Q.AC c')], sq_nonneg _⟩ (by linarith)
  have hT_hi_AThr : T ≤ virasoroDeltaChart c' (-A_thr) := by
    rw [← hΔ_uT]
    exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn
      ⟨by linarith, by linarith [hA_pos, sq_nonneg (Q.AC c')]⟩ huT_mem_A
      (by linarith [hu_mem.1.1, hAThr_eq])
  have hT_hi_R : T ≤ virasoroDeltaChart c' (-R) :=
    hT_hi_AThr.trans ((Q.deltaChart_strictAnti hc'_pos).antitoneOn
      ⟨by linarith, by linarith [hR_pos, sq_nonneg (Q.AC c')]⟩
      ⟨by linarith, by linarith [hA_pos, sq_nonneg (Q.AC c')]⟩ (by linarith))
  exact ⟨huT_abs_diff, hΔ_uT, huT_le_m1, hT_lo_m1, hT_lo_0, hT_hi_AThr, hT_hi_R⟩

/-- **Sign-free near-threshold shifted-node lower bound (`TE.2(6)`, proof near line 296)**:
for any weakly feasible test `(T, g)` in the near-threshold window `|u_T - a₁| ≤ K₁ c'^{-1/3}`
with `K₁ c'^{-1/3} ≤ 1` and uniform derivative bound `‖deriv Ψ̃‖ ≤ C₁` on `[a₁ - 1, a₁ + 1]`,
for every `0 ≤ ℓ ≤ 1 / 2` and `k : ℕ`:
`-(C₁ / quantC1WStar) * (ℓ + K₁ * c'^{-1/3}) ≤ pNodesW prob c' R ℓ g k N`. -/
lemma pnodes_lb_nearThresholdW_thr {c' R T K₁ C₁ ℓ : ℝ} {N : ℕ}
    (hc' : Q.cQ ≤ c') (hR_48 : 48 ≤ R) (hR_ub : R + 1 ≤ Q.AC c' ^ 2)
    {g : ℝ → ℝ} (hg : prob.IsWeaklyFeasible (c' / 12) T g)
    (hK₁ : 0 ≤ K₁) (hK₁_le1 : K₁ * c' ^ (-(1 / 3 : ℝ)) ≤ 1)
    (hT_lo_nt : virasoroDeltaChart c' (airyZero 1 + K₁ * c' ^ (-(1 / 3 : ℝ))) ≤ T)
    (hT_hi_nt : T ≤ virasoroDeltaChart c' (airyZero 1 - K₁ * c' ^ (-(1 / 3 : ℝ))))
    (hC₁_nn : 0 ≤ C₁)
    (hder : ∀ x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1),
      ‖deriv (psiTilde prob c' g) (x : ℂ)‖ ≤ C₁)
    (hN : ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -airyZero n < R))
    (hℓ_nn : 0 ≤ ℓ) (hℓ_half : ℓ ≤ 1 / 2) (k : ℕ) :
    -(C₁ / quantC1WStar) * (ℓ + K₁ * c' ^ (-(1 / 3 : ℝ))) ≤ pNodesW prob c' R ℓ g k N := by
  have hc'_10000 : 10000 ≤ c' := Q.hcQ_10000.trans hc'
  have hc'_pos : 0 < c' := by linarith
  have hR_pos : 0 < R := by linarith
  obtain ⟨ha1_lo, ha1_hi⟩ := airyZero_one
  obtain ⟨ha2_lo, ha2_hi⟩ := airyZero_two
  have hK_nn : 0 ≤ K₁ * c' ^ (-(1 / 3 : ℝ)) :=
    mul_nonneg hK₁ (Real.rpow_nonneg hc'_pos.le _)
  have hu_lo_ge : -(Q.AC c' ^ 2) ≤ airyZero 1 - K₁ * c' ^ (-(1 / 3 : ℝ)) := by linarith
  have hu_hi_le : airyZero 1 + K₁ * c' ^ (-(1 / 3 : ℝ)) ≤ Q.AC c' ^ 2 := by
    linarith [sq_nonneg (Q.AC c')]
  have hu_mem := Q.UT_between hc'_pos hu_lo_ge hu_hi_le (by linarith) hT_lo_nt hT_hi_nt
  set u_T := virasoroUT c' T
  have hΔ_uT : virasoroDeltaChart c' u_T = T := hu_mem.2
  have huT_mem_A : u_T ∈ Icc (-(Q.AC c' ^ 2)) (Q.AC c' ^ 2) :=
    ⟨hu_lo_ge.trans hu_mem.1.1, hu_mem.1.2.trans hu_hi_le⟩
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 N := by
    rw [Finset.mem_Icc]
    refine ⟨le_rfl, (hN 1 le_rfl).mpr (by linarith)⟩
  have h_sum_split : pNodesW prob c' R ℓ g k N =
      (shiftedFunW prob c' R ℓ g k (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 +
      ∑ n ∈ (Finset.Icc 1 N).erase 1,
        (shiftedFunW prob c' R ℓ g k (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 := by
    unfold pNodesW
    exact (Finset.add_sum_erase _ _ h1_mem).symm
  -- All nodes `n ≥ 2` satisfy `a_n + ℓ ≤ a_2 + 1/2 < -3.5 < -3.35 < a_1 - 1 ≤ u_T`
  have h_tail_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 N).erase 1,
      (shiftedFunW prob c' R ℓ g k (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 := by
    refine Finset.sum_nonneg fun n hn => ?_
    rw [Finset.mem_erase, Finset.mem_Icc] at hn
    have hn2 : 2 ≤ n := by omega
    have han_negR : -R < airyZero n := by
      have := (hN n hn.2.1).mp hn.2.2; linarith
    have han_le_a2 : airyZero n ≤ airyZero 2 :=
      airyZero_anti (by omega) (by omega : 2 ≤ n)
    have harg_le : airyZero n + ℓ ≤ u_T := by linarith [hu_mem.1.1]
    have harg_abs : |airyZero n + ℓ| ≤ Q.AC c' ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hT_le_Δ : T ≤ virasoroDeltaChart c' (airyZero n + ℓ) := by
      rw [← hΔ_uT]
      exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn (abs_le.mp harg_abs) huT_mem_A harg_le
    have hΨ_nn : 0 ≤ (psiTilde prob c' g ((airyZero n + ℓ : ℝ) : ℂ)).re :=
      (Q.part3 hc' hg).1 (airyZero n + ℓ) harg_abs hT_le_Δ
    have hpow_nn : 0 ≤ (1 + airyZero n / R) ^ (k + 1) := by
      refine pow_nonneg ?_ _
      rw [show (1 : ℝ) + airyZero n / R = (R + airyZero n) / R by field_simp [hR_pos.ne'] ]
      exact div_nonneg (by linarith) hR_pos.le
    have hrew : (shiftedFunW prob c' R ℓ g k (airyZero n : ℂ)).re =
        (1 + airyZero n / R) ^ (k + 1) *
          (psiTilde prob c' g ((airyZero n + ℓ : ℝ) : ℂ)).re := by
      unfold shiftedFunW
      have h1 : ((1 + (airyZero n : ℂ) / (R : ℂ)) ^ (k + 1)) =
          (((1 + airyZero n / R) ^ (k + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, show (airyZero n : ℂ) + (ℓ : ℂ) = ((airyZero n + ℓ : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rw [hrew]
    exact div_nonneg (mul_nonneg hpow_nn hΨ_nn) (sq_nonneg _)
  -- Terminal node `n = 1` via `teb_nearThreshold_node_estimate` (`two_edge_bootstrap.tex` line 296)
  have hΨ_an_R : AnalyticOnNhd ℂ (psiTilde prob c' g) (closedBall (0 : ℂ) (Q.AC c' ^ 2)) :=
    (Q.analytic hc' hg.1).mono fun _ hz => Q.closedBall_subset_psiDom hc'_pos hz
  have hnode1 : -C₁ * (ℓ + K₁ * c' ^ (-(1 / 3 : ℝ))) ≤
      (psiTilde prob c' g ((airyZero 1 + ℓ : ℝ) : ℂ)).re := by
    have h := teb_nearThreshold_node_estimate
      (φ := fun x : ℝ => (psiTilde prob c' g (x : ℂ)).re)
      (φ' := fun x : ℝ => (deriv (psiTilde prob c' g) (x : ℂ)).re)
      (a₁ := airyZero 1) (u_T := u_T) (r_inf := 0) (C₁ := C₁) (K₁ := K₁) (c := c') (ℓ := ℓ)
      hc'_pos hC₁_nn hK₁ hK₁_le1 hℓ_nn (by linarith) hu_mem.1.1
      (fun hle => by
        rw [neg_zero]
        have harg_abs : |airyZero 1 + ℓ| ≤ Q.AC c' ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        refine (Q.part3 hc' hg).1 (airyZero 1 + ℓ) harg_abs ?_
        rw [← hΔ_uT]
        exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn (abs_le.mp harg_abs) huT_mem_A hle)
      (fun _ => by
        rw [neg_zero]
        exact (Q.part3 hc' hg).1 u_T (abs_le.mpr huT_mem_A) (by rw [hΔ_uT]))
      (fun x hx => by
        have hx_ball : (x : ℂ) ∈ closedBall (0 : ℂ) (Q.AC c' ^ 2) := by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact ((hΨ_an_R (x : ℂ) hx_ball).differentiableAt.hasDerivAt).real_of_complex)
      (fun x hx => (Complex.abs_re_le_norm _).trans (hder x hx))
    simpa only [neg_zero, zero_sub, neg_mul] using h
  have hbase_nn : 0 ≤ 1 + airyZero 1 / R := by
    rw [show (1 : ℝ) + airyZero 1 / R = (R + airyZero 1) / R by field_simp [hR_pos.ne'] ]
    exact div_nonneg (by linarith) hR_pos.le
  have hbase_le1 : 1 + airyZero 1 / R ≤ 1 := by
    have : airyZero 1 / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR_pos.le
    linarith
  have hpow_le1 : (1 + airyZero 1 / R) ^ (k + 1) ≤ 1 := pow_le_one₀ hbase_nn hbase_le1
  have hw_pos : 0 < quantC1WStar := quantC1WStar_pos
  have h1_rew : (shiftedFunW prob c' R ℓ g k (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 =
      (1 + airyZero 1 / R) ^ (k + 1) *
        (psiTilde prob c' g ((airyZero 1 + ℓ : ℝ) : ℂ)).re / quantC1WStar := by
    unfold shiftedFunW quantC1WStar
    have h1 : ((1 + (airyZero 1 : ℂ) / (R : ℂ)) ^ (k + 1)) =
        (((1 + airyZero 1 / R) ^ (k + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, show (airyZero 1 : ℂ) + (ℓ : ℂ) = ((airyZero 1 + ℓ : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hterm_lb : -(C₁ / quantC1WStar) * (ℓ + K₁ * c' ^ (-(1 / 3 : ℝ))) ≤
      (1 + airyZero 1 / R) ^ (k + 1) *
        (psiTilde prob c' g ((airyZero 1 + ℓ : ℝ) : ℂ)).re / quantC1WStar := by
    have hmul : (1 + airyZero 1 / R) ^ (k + 1) * (-C₁ * (ℓ + K₁ * c' ^ (-(1 / 3 : ℝ)))) ≤
        (1 + airyZero 1 / R) ^ (k + 1) *
          (psiTilde prob c' g ((airyZero 1 + ℓ : ℝ) : ℂ)).re :=
      mul_le_mul_of_nonneg_left hnode1 (pow_nonneg hbase_nn _)
    have hnonneg : 0 ≤ C₁ * (ℓ + K₁ * c' ^ (-(1 / 3 : ℝ))) :=
      mul_nonneg hC₁_nn (add_nonneg hℓ_nn hK_nn)
    have h2 : -(C₁ * (ℓ + K₁ * c' ^ (-(1 / 3 : ℝ)))) ≤
        (1 + airyZero 1 / R) ^ (k + 1) * (-C₁ * (ℓ + K₁ * c' ^ (-(1 / 3 : ℝ)))) := by
      nlinarith [hpow_le1]
    have h4 : -(C₁ * (ℓ + K₁ * c' ^ (-(1 / 3 : ℝ)))) / quantC1WStar =
        -(C₁ / quantC1WStar) * (ℓ + K₁ * c' ^ (-(1 / 3 : ℝ))) := by ring
    rw [← h4]
    exact div_le_div_of_nonneg_right (h2.trans hmul) hw_pos.le
  linarith [h_sum_split, h_tail_nn, h1_rew, hterm_lb]

/-! ### Section 3: Concrete Sign-Free `BootstrapNearThresholdInstance` -/

/-- Sign-free replacement for `bootstrapHB_of_YVForWThr` (`TE.2(6)`): constructs a concrete
`BootstrapNearThresholdInstance P K₁` (with `D₁ = 0`, no `hx_pos`, no `P_theta_bound`) and its
`(B3)` / `YVEnvBound` certificates for any near-threshold test
`Δ(a₁ + K₁ c'^{-1/3}) ≤ T ≤ Δ(a₁ - K₁ c'^{-1/3})` satisfying `‖deriv Ψ̃‖ ≤ C₁` on `[a₁ - 1, a₁ + 1]`. -/
noncomputable def bootstrapNearThreshold_of_YVForWThr
    {A_thr b C_fb c_YV C_gap κ_gap C_line C₁ K₁ : ℝ}
    (hA : virasoroAThr ≤ A_thr) (_hA47 : A_thr ≤ 47)
    (hC_line : lineCaW A_thr ≤ C_line) (hb_pos : 0 < b) (hb_le : b ≤ Q.bV)
    (hC_fb : 1 ≤ C_fb) (_hc_YV : 10000 ≤ c_YV)
    (hYVat : YVInputAtForWThr prob A_thr b (psiTilde prob) C_fb c_YV)
    (hC_gap : 0 < C_gap) (hκ_gap : 0 < κ_gap)
    (hC₁ : 0 < C₁) (hK₁ : 0 ≤ K₁)
    {c' T : ℝ} (hc'_Qenv : Q.cQ ≤ c') (hc'_YV : c_YV ≤ c')
    (h_c12 : (3 * π) ^ (12 : ℕ) ≤ c')
    (h_b48 : 48 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ))
    (hς_half : Q.sigma c' ≤ 1 / 2)
    (hς_arc : Q.sigma c' * (3 * π * √2 * b * c' ^ (1 / 4 : ℝ) + 1) ≤ 1)
    (hK₁_le1 : K₁ * c' ^ (-(1 / 3 : ℝ)) ≤ 1)
    {g : ℝ → ℝ} (hg : prob.IsWeaklyFeasible (c' / 12) T g)
    (hdl_bd : deltaLobeAt prob b c' g ≤ C_gap * Real.exp (-κ_gap * c'))
    (hdl_half : deltaLobeAt prob b c' g < 1 / 2)
    (hT_A2 : virasoroDeltaChart c' (chartACAt b c' ^ 2) < T)
    (hT_lo_nt : virasoroDeltaChart c' (airyZero 1 + K₁ * c' ^ (-(1 / 3 : ℝ))) ≤ T)
    (hT_hi_nt : T ≤ virasoroDeltaChart c' (airyZero 1 - K₁ * c' ^ (-(1 / 3 : ℝ))))
    (hder : ∀ x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1),
      ‖deriv (psiTilde prob c' g) (x : ℂ)‖ ≤ C₁) :
    let P := bootstrapParamsNearThresholdForWThr Q b hb_pos C_fb hC_fb C_gap κ_gap hC_gap hκ_gap
      C_line C₁ hC₁
    { I : BootstrapNearThresholdInstance P K₁ //
      I.L = P.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1) ∧
      I.c = c' ∧
      b ^ 2 * c' ^ (2 / 3 : ℝ) ≤ I.R ∧
      I.R ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) + 2 ∧
      I.R + 1 ≤ chartACAt b c' ^ 2 ∧
      A_thr ≤ I.R ∧
      I.B_1 = bandB1W prob c' I.R T g ∧
      I.B_2 = bandB2W prob c' I.R g ∧
      YVEnvBound (psiTilde prob c' g) c' I.R I.L } := by
  intro P
  have hc'_10000 : 10000 ≤ c' := Q.hcQ_10000.trans hc'_Qenv
  have hc'_pos : 0 < c' := by linarith
  have hc'_ge1 : 1 ≤ c' := by linarith
  obtain ⟨hA2_le, hdl_bd_full, hdl_half_full, hT_A2_full⟩ :=
    lobe_scale_downW hb_pos hb_le hc'_Qenv hg hdl_bd hdl_half hT_A2
  let k₀ : ℕ := ⌈b ^ 2 * c' ^ (2 / 3 : ℝ)⌉₊
  have hk₀_ge48 : 48 ≤ k₀ := by
    dsimp [k₀]
    have : (48 : ℝ) ≤ (⌈b ^ 2 * c' ^ (2 / 3 : ℝ)⌉₊ : ℝ) :=
      h_b48.trans (Nat.le_ceil _)
    exact_mod_cast this
  have h_circ := good_circle_exists k₀ (by omega : 10 ≤ k₀)
  let R : ℝ := Classical.choose h_circ
  have hR_spec := Classical.choose_spec h_circ
  have hR_lb : (k₀ : ℝ) ≤ R := hR_spec.1
  have hR_le_k : R ≤ (k₀ : ℝ) + 1 := hR_spec.2.1
  have hR_low := hR_spec.2.2
  have hR_48 : 48 ≤ R := (by exact_mod_cast hk₀_ge48 : (48 : ℝ) ≤ k₀).trans hR_lb
  have hR_pos : 0 < R := by linarith
  have hR_bv : b ^ 2 * c' ^ (2 / 3 : ℝ) ≤ R := (Nat.le_ceil _).trans hR_lb
  have hR_ub_ceil : R ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) + 2 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ))
    linarith
  have hR_ub_2b : R ≤ 2 * b ^ 2 * c' ^ (2 / 3 : ℝ) + 1 := by linarith
  have hR_ub_b : R + 1 ≤ chartACAt b c' ^ 2 := by
    rw [chartACAt_sq b c' hc'_pos.le]; linarith
  have hR_ub : R + 1 ≤ Q.AC c' ^ 2 := hR_ub_b.trans hA2_le
  have hA_pos : 0 < A_thr := lt_of_lt_of_le virasoroAThr_pos hA
  have hR_thr : A_thr ≤ R := by linarith
  have h_good_ai : ∀ u : ℂ, ‖u‖ = R → airyAiC u ≠ 0 := by
    intro u hu h0
    have h1 := hR_low u hu
    rw [h0, norm_zero] at h1
    have h2 : 0 < 1 / (25 * π) * (1 + R) ^ (-(1 / 2 : ℝ)) * airyEnv u := by
      have := airyEnv_pos u
      have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + R) (-(1 / 2 : ℝ))
      positivity
    linarith
  have hN_ex := airy_circleData hR_pos h_good_ai
  let N : ℕ := Classical.choose hN_ex
  have hN_spec := Classical.choose_spec hN_ex
  have hN : ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -airyZero n < R) := hN_spec.1
  have hD : CftCircleData airyAiC (fun n => (airyZero n : ℂ)) (Finset.Icc 1 N) R := hN_spec.2
  have hRp : ∀ w : ℂ, ‖w‖ = R → 0 ≤ w.im →
      ‖(airyBiC w - I * airyAiC w) / airyAiC w‖ * airyEnv w ≤ 30 * √π :=
    fun w hw him => airy_Rplus_bound him (hw ▸ hR_low w hw)
  have hRm : ∀ w : ℂ, ‖w‖ = R → w.im ≤ 0 →
      ‖(airyBiC w + I * airyAiC w) / airyAiC w‖ * airyEnv w ≤ 30 * √π :=
    fun w hw him => airy_Rminus_bound him (hw ▸ hR_low w hw)
  obtain ⟨_, _, huT_le_m1, hT_lo_m1, hT_lo_0, hT_hi_AThr, hT_hi_R⟩ :=
    uT_range_of_nearThresholdW_thr hA hc'_Qenv hR_thr hR_ub hK₁ hK₁_le1 hT_lo_nt hT_hi_nt
  have hς_arc' := Q.sigma_arc_of_scale hb_pos hc'_ge1 hR_ub_b hς_arc
  have hB_sums := band_sums_leW_thr hA_pos hc'_Qenv hR_thr hR_ub hg hdl_half_full hT_lo_0 hT_hi_AThr
  have hB1_nn : 0 ≤ bandB1W prob c' R T g :=
    bandB1W_nonneg_thr hA_pos hc'_Qenv hR_thr (by linarith) hg hT_lo_0 hT_hi_AThr
  have hB2_nn : 0 ≤ bandB2W prob c' R g :=
    bandB2W_nonneg_thr hA_pos hc'_Qenv hR_thr (by linarith) hg hT_hi_AThr
  set B_1 := bandB1W prob c' R T g
  set B_2 := bandB2W prob c' R g
  set L := C_fb * (c' ^ (1 / 3 : ℝ) * (B_1 + B_2) + 1)
  have hL_lb : 1 ≤ L := by
    have h1 : 1 ≤ c' ^ (1 / 3 : ℝ) * (B_1 + B_2) + 1 := by
      have : 0 ≤ c' ^ (1 / 3 : ℝ) * (B_1 + B_2) :=
        mul_nonneg (Real.rpow_nonneg hc'_pos.le _) (by linarith)
      linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ C_fb * (c' ^ (1 / 3 : ℝ) * (B_1 + B_2) + 1) := mul_le_mul hC_fb h1 zero_le_one (by linarith)
  have hL_ub : L ≤ P.C_L * c' ^ P.γ := by
    have hc13_le : c' ^ (1 / 3 : ℝ) ≤ c' := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    have h1 : c' ^ (1 / 3 : ℝ) * (B_1 + B_2) + 1 ≤ 4 * c' := by
      have hB3_le : B_1 + B_2 ≤ 3 := by linarith [hB_sums.1, hB_sums.2]
      calc c' ^ (1 / 3 : ℝ) * (B_1 + B_2) + 1
          ≤ c' * 3 + c' := add_le_add
              (mul_le_mul hc13_le hB3_le (by linarith) hc'_pos.le) hc'_ge1
        _ = 4 * c' := by ring
    change L ≤ (4 * C_fb) * c' ^ (1 : ℝ)
    rw [Real.rpow_one]
    calc C_fb * (c' ^ (1 / 3 : ℝ) * (B_1 + B_2) + 1)
        ≤ C_fb * (4 * c') := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 4 * C_fb * c' := by ring
  have hYV_env : YVEnvBound (psiTilde prob c' g) c' R L :=
    hYVat hc'_YV hR_thr hR_bv hR_ub_b hg hT_lo_0 hT_hi_AThr
  have hL0 : 0 ≤ L := zero_le_one.trans hL_lb
  have hδ : P.δ_star ≤ 1 / 2 := quantC1DeltaStar_le
  refine ⟨{
    c := c'
    R := R
    a := √R
    B_1 := B_1
    B_2 := B_2
    L := L
    r_inf := 0
    C_err := C_gap
    hc := by linarith
    ha_lb := by
      change b * c' ^ (1 / 3 : ℝ) ≤ √R
      calc b * c' ^ (1 / 3 : ℝ)
          = √(b ^ 2 * c' ^ (2 / 3 : ℝ)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb_pos.le,
              show c' ^ (2 / 3 : ℝ) = (c' ^ (1 / 3 : ℝ)) ^ 2 by
                rw [← Real.rpow_natCast (c' ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hc'_pos.le]; norm_num,
              Real.sqrt_sq (Real.rpow_nonneg hc'_pos.le _)]
        _ ≤ √R := Real.sqrt_le_sqrt hR_bv
    ha_sq := Real.sq_sqrt hR_pos.le
    hR_ub := hR_ub_2b
    hB1 := hB1_nn
    hB2 := hB2_nn
    hL_lb := hL_lb
    hL_ub := hL_ub
    hr_inf_nn := le_rfl
    hr_inf_ub := by have := P.hC0; positivity
    hC_err_nn := hC_gap.le
    hC_err_ub := le_max_right _ _
    B_1k := fun k => bandB1kW prob c' R T g k
    B_2' := fun _ => B_2
    P_nodes := fun k ℓ => pNodesW prob c' R ℓ g k N
    I_line := fun k ℓ => ∫ x in (-R)..R, (shiftedFunW prob c' R ℓ g k (x : ℂ)).re
    Arc_cov := fun k ℓ => virasoroArcCov c' R T L ℓ g k
    Arc_unc := Q.arcUncConst * c' ^ (-(3 / 8 : ℝ))
    hB1k_nn := fun k _ _ => bandB1kW_nonneg hc'_Qenv hR_pos.le (by linarith) hg hT_A2_full.le
      hT_hi_R (by linarith [huT_le_m1]) k
    hB2'_nn := fun _ _ _ => hB2_nn
    hB_sum := fun k _ _ => by
      have := bandB1W_le_B1k hc'_Qenv hR_pos (by linarith) hg hT_lo_0 hT_hi_R k
      linarith
    hP_le := fun k ℓ hk0 _ hℓ_pos hℓ_mem => by
      have hℓ_half : ℓ ≤ 1 / 2 := hℓ_mem.2.trans ((min_le_left _ _).trans hδ)
      exact quad_arc_boundW hc'_Qenv h_c12 hς_arc'
        ((by norm_num : (10 : ℝ) ≤ 48).trans hR_48) hR_ub hL0
        hℓ_pos.le hℓ_half hg hYV_env hD hRp hRm hk0
    hArc_cov := fun k ℓ hk0 _ hℓ_pos _ => by
      have hle := virasoroArcCov_le (c' := c') (T := T)
        ((by norm_num : (10 : ℝ) ≤ 48).trans hR_48) hL0 hℓ_pos g hk0
      have hCa_le : virasoroArcCovConst ≤ P.C_a := le_max_left _ _
      have hGam : 0 < Real.Gamma ((k : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hX : 0 ≤ (2 : ℝ) ^ (k + 1) * Real.Gamma ((k : ℝ) + 1 / 2) *
          (π / (4 * ℓ * √R)) ^ ((k : ℝ) + 1 / 2) := by positivity
      have hsq : 0 ≤ (√R)⁻¹ := by positivity
      calc virasoroArcCov c' R T L ℓ g k
          ≤ virasoroArcCovConst * L * (√R)⁻¹ *
              ((2 : ℝ) ^ (k + 1) * Real.Gamma ((k : ℝ) + 1 / 2) *
                (π / (4 * ℓ * √R)) ^ ((k : ℝ) + 1 / 2)) := hle
        _ ≤ P.C_a * L * (√R)⁻¹ *
              ((2 : ℝ) ^ (k + 1) * Real.Gamma ((k : ℝ) + 1 / 2) *
                (π / (4 * ℓ * √R)) ^ ((k : ℝ) + 1 / 2)) := by gcongr
    hArc_unc := le_rfl
    hI_line := fun k ℓ hk0 hkR hℓ_pos hℓ_mem => by
      have hℓ_half : ℓ ≤ 1 / 2 := hℓ_mem.2.trans ((min_le_left _ _).trans hδ)
      have hlb := line_boundW_thr (by linarith [virasoroAThr_gt_two]) hc'_Qenv
        (Q.sigma_nonneg hc'_ge1) hς_half (by linarith) (by linarith) hR_ub hℓ_pos.le hℓ_half hg
        hT_lo_m1 hT_hi_AThr hk0 hkR
      have hCa : lineCaW A_thr + 3 * Q.C0 ≤ P.C_a :=
        (by linarith : lineCaW A_thr + 3 * Q.C0 ≤ C_line + 3 * Q.C0).trans (le_max_right _ _)
      have h_ca_term : (lineCaW A_thr + 3 * Q.C0) * ((k : ℝ) + 1) / R ≤
          P.C_a * ((k : ℝ) + 1) / R := by gcongr
      have h_exp_le : deltaLobe prob Q.D.r_1 c' g ≤ C_gap * c' * Real.exp (-κ_gap * c') := by
        calc deltaLobe prob Q.D.r_1 c' g ≤ C_gap * Real.exp (-κ_gap * c') := hdl_bd_full
          _ = 1 * (C_gap * Real.exp (-κ_gap * c')) := (one_mul _).symm
          _ ≤ c' * (C_gap * Real.exp (-κ_gap * c')) :=
              mul_le_mul_of_nonneg_right hc'_ge1 (mul_nonneg hC_gap.le (Real.exp_pos _).le)
          _ = C_gap * c' * Real.exp (-κ_gap * c') := by ring
      have hκ : P.κ = κ_gap := rfl
      rw [hκ]
      linarith
    hK₁ := hK₁
    hP_nodes_lb_nt := fun k ℓ _ _ hℓ_pos hℓ_mem => by
      have hℓ_half : ℓ ≤ 1 / 2 := hℓ_mem.2.trans ((min_le_left _ _).trans hδ)
      have hnode := pnodes_lb_nearThresholdW_thr hc'_Qenv hR_48 hR_ub hg hK₁ hK₁_le1
        hT_lo_nt hT_hi_nt hC₁.le hder hN hℓ_pos.le hℓ_half k
      simpa only [P, bootstrapParamsNearThresholdForWThr, mul_zero, sub_zero] using hnode
  }, rfl, rfl, hR_bv, hR_ub_ceil, hR_ub_b, hR_thr, rfl, rfl, hYV_env⟩

end NearThresholdCore

/-! ### Section 4: Unconditional Near-Threshold Band-Moment Feedback at Every `(w, Q)` -/

/-- **Unconditional sign-free band-moment feedback (`teb:bootstrap` (6) & `ctl:dyadic` (1))**:
for every `prob : FixedWeightProblem`, `Q : LemmaQData prob`, compatible scale `0 < b ≤ Q.bV`
(`2 b² ≤ Q.scaleThresh`), and near-threshold offset `K₁ ≥ 0`, there exist `K_B ≥ 0`, `L_♯ ≥ 1`,
and `c₀ ≥ Q.cQ` such that for every `c' ≥ c₀` and every weakly feasible test `(T, g)` with
`Δ(a₁ + K₁ c'^{-1/3}) ≤ T ≤ Δ(a₁ - K₁ c'^{-1/3})` (either sign of `u_T - a₁`), there is a good Airy
radius `R ∈ [b² c'^{2/3}, b² c'^{2/3} + 2]` satisfying BOTH:
1. `bandB1W prob c' R T g + bandB2W prob c' R g ≤ K_B * c'^{-1/3}`;
2. `YVEnvBound (psiTilde prob c' g) c' R L_♯`. -/
theorem fixedWeight_nearThreshold_band_moments (prob : FixedWeightProblem) (Q : LemmaQData prob)
    {b K₁ : ℝ} (hb_pos : 0 < b) (hb_le : b ≤ Q.bV) (hScale : 2 * b ^ 2 ≤ Q.scaleThresh)
    (hK₁ : 0 ≤ K₁) :
    ∃ K_B L_sharp c₀ : ℝ, 0 ≤ K_B ∧ 1 ≤ L_sharp ∧ Q.cQ ≤ c₀ ∧
      ∀ {c' T : ℝ}, c₀ ≤ c' → ∀ {g : ℝ → ℝ},
        prob.IsWeaklyFeasible (c' / 12) T g →
        virasoroDeltaChart c' (airyZero 1 + K₁ * c' ^ (-(1 / 3 : ℝ))) ≤ T →
        T ≤ virasoroDeltaChart c' (airyZero 1 - K₁ * c' ^ (-(1 / 3 : ℝ))) →
        ∃ R : ℝ,
          b ^ 2 * c' ^ (2 / 3 : ℝ) ≤ R ∧
          R ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) + 2 ∧
          R + 1 ≤ chartACAt b c' ^ 2 ∧
          virasoroAThr ≤ R ∧
          bandB1W prob c' R T g + bandB2W prob c' R g ≤ K_B * c' ^ (-(1 / 3 : ℝ)) ∧
          YVEnvBound (psiTilde prob c' g) c' R L_sharp := by
  let : LemmaQData prob := Q
  obtain ⟨C_fb, c_YV, hC_fb, hc_YV_10000, hYV_at⟩ := Q.yvInputForW_of_scaleCompat hb_pos hb_le hScale
  obtain ⟨c_gap, C_gap, κ_gap, _, hC_gap, hκ_gap, hQ1⟩ := lemmaQ_general_part1At Q.D hb_pos hb_le
  obtain ⟨c_der, _, hder_all⟩ := nearThreshold_deriv_bound_of_deltaChart prob hK₁
  let P := bootstrapParamsNearThresholdForW Q b hb_pos C_fb hC_fb C_gap κ_gap hC_gap hκ_gap
  let L_sharp : ℝ := tebLSharpNearThreshold P K₁
  let K_B : ℝ := tebCXNearThreshold P K₁ * (1 + Real.log L_sharp)
  have hL1 : 1 ≤ L_sharp := one_le_tebLSharpNearThreshold P K₁
  have hCX_pos : 0 < tebCXNearThreshold P K₁ := tebCXNearThreshold_pos P hK₁
  have hKB_nn : 0 ≤ K_B := mul_nonneg hCX_pos.le (by linarith [Real.log_nonneg hL1])
  have hev : ∀ᶠ c' : ℝ in atTop,
      ((3 * π) ^ (12 : ℕ) ≤ c' ∧ 48 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) ∧
        Q.sigma c' ≤ 1 / 2 ∧
        Q.sigma c' * (3 * π * √2 * b * c' ^ (1 / 4 : ℝ) + 1) ≤ 1) ∧
      K₁ * c' ^ (-(1 / 3 : ℝ)) ≤ 1 ∧
      max (max Q.cQ (max c_YV c_gap)) (max c_der (tebC2 P)) ≤ c' := by
    have hK_lim : Tendsto (fun c' : ℝ => K₁ * c' ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul K₁
    filter_upwards [Q.sigma_arc_eventuallyFor hb_pos,
      hK_lim.eventually (Iic_mem_nhds zero_lt_one),
      eventually_ge_atTop (max (max Q.cQ (max c_YV c_gap)) (max c_der (tebC2 P)))] with c' h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.mp hev
  refine ⟨K_B, L_sharp, max c_ev Q.cQ, hKB_nn, hL1, le_max_right _ _,
    fun {c' T} hc' {g} hg hT_lo hT_hi => ?_⟩
  obtain ⟨⟨hc12, hb48, hς_half, hς_arc⟩, hK₁_le1, hmax⟩ := hc_ev c' ((le_max_left _ _).trans hc')
  have hc'_Q : Q.cQ ≤ c' := (le_max_right _ _).trans hc'
  have hc'_YV : c_YV ≤ c' := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hmax)
  have hc'_gap : c_gap ≤ c' := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hmax)
  have hc'_der : c_der ≤ c' := (le_max_left _ _).trans ((le_max_right _ _).trans hmax)
  have hc'_teb : tebC2 P ≤ c' := (le_max_right _ _).trans ((le_max_right _ _).trans hmax)
  obtain ⟨_, hdl_bd, hdl_half, hT_A2⟩ := hQ1 hc'_gap hg
  have hder := (hder_all hc'_der hg hT_hi).1
  let res := bootstrapNearThreshold_of_YVForWThr (Q := Q) le_rfl
    (by linarith [virasoroAThr_lt_four]) lineCaW_virasoroAThr_le hb_pos hb_le hC_fb hc_YV_10000
    hYV_at hC_gap hκ_gap nearThresholdC1_pos hK₁ hc'_Q hc'_YV hc12 hb48 hς_half hς_arc hK₁_le1
    hg hdl_bd hdl_half hT_A2 hT_lo hT_hi hder
  let I := res.1
  have hB3 : I.L ≤ P.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1) := le_of_eq res.2.1
  have hIc : I.c = c' := res.2.2.1
  have hR_lo : b ^ 2 * c' ^ (2 / 3 : ℝ) ≤ I.R := res.2.2.2.1
  have hR_ub2 : I.R ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) + 2 := res.2.2.2.2.1
  have hR_ub_b : I.R + 1 ≤ chartACAt b c' ^ 2 := res.2.2.2.2.2.1
  have hR_thr : virasoroAThr ≤ I.R := res.2.2.2.2.2.2.1
  have hB1_eq : I.B_1 = bandB1W prob c' I.R T g := res.2.2.2.2.2.2.2.1
  have hB2_eq : I.B_2 = bandB2W prob c' I.R g := res.2.2.2.2.2.2.2.2.1
  have hYV_I : YVEnvBound (psiTilde prob c' g) c' I.R I.L := res.2.2.2.2.2.2.2.2.2
  have hboot := teb_bootstrap_nearThreshold P I (by rw [hIc]; exact hc'_teb)
  obtain ⟨hL_le, hB_le⟩ := hboot.2 hB3
  rw [hIc, hB1_eq, hB2_eq] at hB_le
  refine ⟨I.R, hR_lo, hR_ub2, hR_ub_b, hR_thr, hB_le, ?_⟩
  intro u hu_im hu_lo hu_hi hu_ang
  refine (hYV_I u hu_im hu_lo hu_hi hu_ang).trans ?_
  have hfac_nn : 0 ≤ airyEnv u * ((u ^ (1 / 2 : ℂ)).re) ^ (-(3 / 2 : ℝ)) *
      ‖u‖ ^ (-(3 / 4 : ℝ)) := by
    have hre_nn : 0 ≤ (u ^ (1 / 2 : ℂ)).re := by
      have h1 : 0 ≤ 2 * c' ^ (-(1 / 12 : ℝ)) * Real.sqrt ‖u‖ := by
        have hc0 : 0 < c' := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) hc'_Q
        positivity
      exact h1.trans hu_ang
    have := airyEnv_pos u
    positivity
  calc I.L * airyEnv u * ((u ^ (1 / 2 : ℂ)).re) ^ (-(3 / 2 : ℝ)) * ‖u‖ ^ (-(3 / 4 : ℝ))
      = I.L * (airyEnv u * ((u ^ (1 / 2 : ℂ)).re) ^ (-(3 / 2 : ℝ)) * ‖u‖ ^ (-(3 / 4 : ℝ))) := by ring
    _ ≤ L_sharp * (airyEnv u * ((u ^ (1 / 2 : ℂ)).re) ^ (-(3 / 2 : ℝ)) * ‖u‖ ^ (-(3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_right hL_le hfac_nn
    _ = L_sharp * airyEnv u * ((u ^ (1 / 2 : ℂ)).re) ^ (-(3 / 2 : ℝ)) * ‖u‖ ^ (-(3 / 4 : ℝ)) := by ring

/-- **One-sided upper-threshold corollary of `fixedWeight_nearThreshold_band_moments`**:
because `theoremFTLFW_W_of_YVFor` already forces `T ≥ ξ̄ c' + A_opt c'^{1/3} - C_J` for every
weakly feasible test, ANY fixed upper offset `T ≤ ξ̄ c' + A_opt c'^{1/3} + M` automatically places
`T` in the near-threshold window `|u_T - a₁| ≤ K₁ c'^{-1/3}` (for either sign of `u_T - a₁`) and
yields `B₁(R) + B₂(R) ≤ K_B c'^{-1/3}` and `YVEnvBound (psiTilde prob c' g) c' R L_♯`. -/
theorem fixedWeight_nearThreshold_band_moments_of_upper (prob : FixedWeightProblem)
    (Q : LemmaQData prob) {b : ℝ} (hb_pos : 0 < b) (hb_le : b ≤ Q.bV)
    (hScale : 2 * b ^ 2 ≤ Q.scaleThresh) (M : ℝ) :
    ∃ K₁ K_B L_sharp c₀ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K_B ∧ 1 ≤ L_sharp ∧ Q.cQ ≤ c₀ ∧
      ∀ {c' T : ℝ}, c₀ ≤ c' → ∀ {g : ℝ → ℝ},
        prob.IsWeaklyFeasible (c' / 12) T g →
        T ≤ xiBar * c' + Aopt * c' ^ (1 / 3 : ℝ) + M →
        virasoroDeltaChart c' (airyZero 1 + K₁ * c' ^ (-(1 / 3 : ℝ))) ≤ T ∧
        T ≤ virasoroDeltaChart c' (airyZero 1 - K₁ * c' ^ (-(1 / 3 : ℝ))) ∧
        ∃ R : ℝ,
          b ^ 2 * c' ^ (2 / 3 : ℝ) ≤ R ∧
          R ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) + 2 ∧
          R + 1 ≤ chartACAt b c' ^ 2 ∧
          virasoroAThr ≤ R ∧
          bandB1W prob c' R T g + bandB2W prob c' R g ≤ K_B * c' ^ (-(1 / 3 : ℝ)) ∧
          YVEnvBound (psiTilde prob c' g) c' R L_sharp := by
  obtain ⟨c_J, C_J, hc_J_Q, hCJ_nn, hJ⟩ :=
    theoremFTLFW_W_of_YVFor Q hb_pos hb_le (Q.yvInputForW_of_scaleCompat hb_pos hb_le hScale)
  let R₁ : ℝ := |airyZero 1| + 1
  let K₁ : ℝ := (max C_J (max M 0) + chartParams.C_xi * R₁ ^ 2 + 1) / cStar
  have hK₁_nn : 0 ≤ K₁ := by
    have := cStar_pos; have := chartParams.hCxi_nn; dsimp [K₁]; positivity
  obtain ⟨K_B, L_sharp, c_nt, hKB_nn, hL1, hc_nt_Q, hnt⟩ :=
    fixedWeight_nearThreshold_band_moments prob Q hb_pos hb_le hScale hK₁_nn
  have hev : ∀ᶠ c' : ℝ in atTop,
      max (max c_J c_nt) 1 ≤ c' ∧
      K₁ * c' ^ (-(1 / 3 : ℝ)) ≤ 1 ∧
      R₁ ≤ virasoroAC c' ^ 2 := by
    have hK_lim : Tendsto (fun c' : ℝ => K₁ * c' ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul K₁
    have hc23 : Tendsto (fun c' : ℝ => 2 * virasoroBV ^ 2 * c' ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
        (mul_pos two_pos (sq_pos_of_pos virasoroBV_pos))
    filter_upwards [eventually_ge_atTop (max (max c_J c_nt) 1),
      hK_lim.eventually (Iic_mem_nhds zero_lt_one),
      hc23.eventually_ge_atTop R₁] with c' h1 h2 h3
    have hc0 : 0 < c' := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans h1)
    exact ⟨h1, h2, by rwa [virasoroAC_sq c' hc0.le]⟩
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.mp hev
  refine ⟨K₁, K_B, L_sharp, max c_ev Q.cQ, hK₁_nn, hKB_nn, hL1, le_max_right _ _,
    fun {c' T} hc' {g} hg hT_up => ?_⟩
  obtain ⟨hc_max, hK_le1, hR₁_le⟩ := hc_ev c' ((le_max_left _ _).trans hc')
  have hc1 : 1 ≤ c' := (le_max_right _ _).trans hc_max
  have hc0 : 0 < c' := by linarith
  have hc'_J : c_J ≤ c' := (le_max_left _ _).trans ((le_max_left _ _).trans hc_max)
  have hc'_nt : c_nt ≤ c' := (le_max_right _ _).trans ((le_max_left _ _).trans hc_max)
  have hT_lo_J : xiBar * c' + Aopt * c' ^ (1 / 3 : ℝ) - C_J ≤ T := hJ hc'_J hg
  have hA_eq : -cStar * airyZero 1 = Aopt := by unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
  have hc_cancel : c' ^ (1 / 3 : ℝ) * c' ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hc0, add_neg_cancel, Real.rpow_zero]
  have hK_nn : 0 ≤ K₁ * c' ^ (-(1 / 3 : ℝ)) := mul_nonneg hK₁_nn (Real.rpow_nonneg hc0.le _)
  have hcK : cStar * K₁ = max C_J (max M 0) + chartParams.C_xi * R₁ ^ 2 + 1 := by
    dsimp [K₁]; field_simp [cStar_pos.ne']
  have hcm_le1 : c' ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hCxi_nn := chartParams.hCxi_nn
  -- Lower chart comparison `Δ(a₁ + K₁ c'^{-1/3}) ≤ T`
  have hT_lo_nt : virasoroDeltaChart c' (airyZero 1 + K₁ * c' ^ (-(1 / 3 : ℝ))) ≤ T := by
    set u_hi := airyZero 1 + K₁ * c' ^ (-(1 / 3 : ℝ))
    have hu_abs : |u_hi| ≤ R₁ := by
      calc |u_hi| ≤ |airyZero 1| + |K₁ * c' ^ (-(1 / 3 : ℝ))| := abs_add_le _ _
        _ = |airyZero 1| + K₁ * c' ^ (-(1 / 3 : ℝ)) := by rw [abs_of_nonneg hK_nn]
        _ ≤ R₁ := by dsimp [R₁]; linarith
    have herr := (abs_le.mp (virasoro_deltaChart_err hc0 (hu_abs.trans hR₁_le))).2
    have hlin : -cStar * c' ^ (1 / 3 : ℝ) * u_hi = Aopt * c' ^ (1 / 3 : ℝ) - cStar * K₁ := by
      dsimp [u_hi]
      calc -cStar * c' ^ (1 / 3 : ℝ) * (airyZero 1 + K₁ * c' ^ (-(1 / 3 : ℝ)))
          = (-cStar * airyZero 1) * c' ^ (1 / 3 : ℝ) -
              cStar * K₁ * (c' ^ (1 / 3 : ℝ) * c' ^ (-(1 / 3 : ℝ))) := by ring
        _ = Aopt * c' ^ (1 / 3 : ℝ) - cStar * K₁ := by rw [hA_eq, hc_cancel, mul_one]
    have hsq : u_hi ^ 2 ≤ R₁ ^ 2 := by
      rw [← sq_abs u_hi]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
    have he2 : chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * u_hi ^ 2 ≤ chartParams.C_xi * R₁ ^ 2 := by
      calc chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * u_hi ^ 2
          ≤ chartParams.C_xi * 1 * R₁ ^ 2 := by gcongr
        _ = chartParams.C_xi * R₁ ^ 2 := by ring
    have hCJ_le : C_J ≤ max C_J (max M 0) := le_max_left _ _
    linarith
  -- Upper chart comparison `T ≤ Δ(a₁ - K₁ c'^{-1/3})`
  have hT_hi_nt : T ≤ virasoroDeltaChart c' (airyZero 1 - K₁ * c' ^ (-(1 / 3 : ℝ))) := by
    set u_lo := airyZero 1 - K₁ * c' ^ (-(1 / 3 : ℝ))
    have hu_abs : |u_lo| ≤ R₁ := by
      calc |u_lo| ≤ |airyZero 1| + |K₁ * c' ^ (-(1 / 3 : ℝ))| := abs_sub _ _
        _ = |airyZero 1| + K₁ * c' ^ (-(1 / 3 : ℝ)) := by rw [abs_of_nonneg hK_nn]
        _ ≤ R₁ := by dsimp [R₁]; linarith
    have herr := (abs_le.mp (virasoro_deltaChart_err hc0 (hu_abs.trans hR₁_le))).1
    have hlin : -cStar * c' ^ (1 / 3 : ℝ) * u_lo = Aopt * c' ^ (1 / 3 : ℝ) + cStar * K₁ := by
      dsimp [u_lo]
      calc -cStar * c' ^ (1 / 3 : ℝ) * (airyZero 1 - K₁ * c' ^ (-(1 / 3 : ℝ)))
          = (-cStar * airyZero 1) * c' ^ (1 / 3 : ℝ) +
              cStar * K₁ * (c' ^ (1 / 3 : ℝ) * c' ^ (-(1 / 3 : ℝ))) := by ring
        _ = Aopt * c' ^ (1 / 3 : ℝ) + cStar * K₁ := by rw [hA_eq, hc_cancel, mul_one]
    have hsq : u_lo ^ 2 ≤ R₁ ^ 2 := by
      rw [← sq_abs u_lo]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
    have he2 : chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * u_lo ^ 2 ≤ chartParams.C_xi * R₁ ^ 2 := by
      calc chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * u_lo ^ 2
          ≤ chartParams.C_xi * 1 * R₁ ^ 2 := by gcongr
        _ = chartParams.C_xi * R₁ ^ 2 := by ring
    have hM_le : M ≤ max C_J (max M 0) := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  exact ⟨hT_lo_nt, hT_hi_nt, hnt hc'_nt hg hT_lo_nt hT_hi_nt⟩

/-! ### Verification Guards -/

/-- info: 'FormalResearch.ModularBootstrap.FixedWeightBand.uT_range_of_nearThresholdW_thr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uT_range_of_nearThresholdW_thr

/-- info: 'FormalResearch.ModularBootstrap.FixedWeightBand.pnodes_lb_nearThresholdW_thr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pnodes_lb_nearThresholdW_thr

/-- info: 'FormalResearch.ModularBootstrap.FixedWeightBand.bootstrapNearThreshold_of_YVForWThr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bootstrapNearThreshold_of_YVForWThr

/-- info: 'FormalResearch.ModularBootstrap.FixedWeightBand.fixedWeight_nearThreshold_band_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedWeight_nearThreshold_band_moments

/-- info: 'FormalResearch.ModularBootstrap.FixedWeightBand.fixedWeight_nearThreshold_band_moments_of_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedWeight_nearThreshold_band_moments_of_upper

end FormalResearch.ModularBootstrap.FixedWeightBand
