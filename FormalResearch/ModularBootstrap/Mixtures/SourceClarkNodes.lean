module

public import FormalResearch.ModularBootstrap.Mixtures.PowLowerBound
public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkNodeSum
public import FormalResearch.ModularBootstrap.Mixtures.SourceQuadBase
public import FormalResearch.ModularBootstrap.ConcreteBootstrap.QuantC1Clark
public import FormalResearch.ModularBootstrap.FixedWeightBand.BootstrapClarkNodes

/-!
# Node-sum lower bounds at the Clark nodes for `CommonSource` (item (a) of `genlower_two_src`)

Source port of `FixedWeightBand/BootstrapClarkNodes` (`pnodes_lb_and_thetaClark`, the `hP_nodes_lb_hb` and `P_theta_bound`
bounds of `teb:bootstrap`(4) at the Clark nodes `z_n(α)`, `m₀ = 2`), for a signed common source `C.src` and
`psiTildeSrc C.src`.  The proof is the fixed-weight one with `prob` replaced by `C.src` (feasibility, `psiTildeSrc`,
`shiftedFunSrc`) and the source Lemma Q data `LemmaQSrcData C`; the sum `pNodesClarkSrc` is the fixed-weight `pNodesClark`
with `psiTilde` replaced by `psiTildeSrc`.  Item (b) (`hbNodeSum_clark_eq`) identifies the `ShellHBData.clark` node sum with
`pNodesClarkSrc`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set Metric
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.TwoEdgeBootstrap Crossing PoissonJensen TipFront
  ConcreteBootstrap FixedWeightTip FormalResearch.SignUncertainty TwoLevel FixedWeightBand

variable {C : CommonSource} [Q : LemmaQSrcData C]

/-- The good-circle Clark node sum for a signed common source: `pNodesClark` with `psiTilde` replaced by `psiTildeSrc`. -/
noncomputable def pNodesClarkSrc (src : ShiftSource) (α c' R ℓ : ℝ) (g : ℝ → ℝ) (k N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    (shiftedFunSrc src c' R ℓ g k (clarkNode α n : ℂ)).re /
      (airyAi' (clarkNode α n) ^ 2 - clarkNode α n * airyAi (clarkNode α n) ^ 2)

lemma re_sub_le_of_deriv_le {Ψ : ℂ → ℂ} {R_dom a b C₁ x y : ℝ}
    (hΨ : AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) R_dom))
    (hdom : ∀ t ∈ Icc a b, |t| ≤ R_dom)
    (hder : ∀ t ∈ Icc a b, ‖deriv Ψ (t : ℂ)‖ ≤ C₁)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |(Ψ (y : ℂ)).re - (Ψ (x : ℂ)).re| ≤ C₁ * |y - x| := by
  have hd : ∀ t ∈ Icc a b,
      HasDerivAt (fun s : ℝ => (Ψ (s : ℂ)).re) ((deriv Ψ (t : ℂ)).re) t := by
    intro t ht
    have ht_ball : (t : ℂ) ∈ closedBall (0 : ℂ) R_dom := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact hdom t ht
    have hc : HasDerivAt Ψ (deriv Ψ (t : ℂ)) (t : ℂ) :=
      (hΨ (t : ℂ) ht_ball).differentiableAt.hasDerivAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc.comp_ofReal
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => (Ψ (s : ℂ)).re) (f' := fun t : ℝ => (deriv Ψ (t : ℂ)).re) (C := C₁)
    (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => (Complex.abs_re_le_norm _).trans (hder t ht)) (convex_Icc a b) hx hy
  simpa only [Real.norm_eq_abs] using h

/-- A lower bound for `Re Ψ` at `y` from nonnegativity at a nearby point `ũ` and the derivative bound. -/
lemma re_lower_of_nonneg_near {Ψ : ℂ → ℂ} {R_dom z ũ y C₁ d : ℝ}
    (hΨ : AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) R_dom))
    (hdom : ∀ t ∈ Icc (z - 1) (z + 1), |t| ≤ R_dom)
    (hder : ∀ t ∈ Icc (z - 1) (z + 1), ‖deriv Ψ (t : ℂ)‖ ≤ C₁)
    (hũ : ũ ∈ Icc (z - 1) (z + 1)) (hy : y ∈ Icc (z - 1) (z + 1)) (hd : |y - ũ| ≤ d)
    (hC₁ : 0 ≤ C₁) (hnn : 0 ≤ (Ψ (ũ : ℂ)).re) : -(C₁ * d) ≤ (Ψ (y : ℂ)).re := by
  have h := re_sub_le_of_deriv_le hΨ hdom hder hũ hy
  have h3 : C₁ * |y - ũ| ≤ C₁ * d := mul_le_mul_of_nonneg_left hd hC₁
  linarith [(abs_le.mp h).1]

/-- `u_T` lies above `z` when `T < Δ(z)`, below `A_{c'}²`, and `Δ(u_T) = T`. -/
lemma uT_facts {c' T z : ℝ} (hc' : Q.cQ ≤ c')
    (hz_lo : -(Q.AC c' ^ 2) ≤ z) (hz_hi : z ≤ Q.AC c' ^ 2)
    (hT_A2 : virasoroDeltaChart c' (Q.AC c' ^ 2) ≤ T)
    (hT_z : T < virasoroDeltaChart c' z) :
    z < virasoroUT c' T ∧ virasoroUT c' T ≤ Q.AC c' ^ 2 ∧
      virasoroDeltaChart c' (virasoroUT c' T) = T := by
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) hc'
  have hu_mem := Q.UT_between hc'_pos hz_lo le_rfl hz_hi hT_A2 hT_z.le
  refine ⟨?_, hu_mem.1.2, hu_mem.2⟩
  by_contra hle
  have := (Q.deltaChart_strictAnti hc'_pos).antitoneOn
    ⟨hz_lo.trans hu_mem.1.1, hu_mem.1.2⟩ ⟨hz_lo, hz_hi⟩ (not_lt.mp hle)
  linarith [hu_mem.2]

omit Q in
private lemma shiftedFunW_re_real {c' R ℓ : ℝ} {g : ℝ → ℝ} {k : ℕ} (x : ℝ) :
    (shiftedFunSrc C.src c' R ℓ g k (x : ℂ)).re =
      (1 + x / R) ^ (k + 1) * (psiTildeSrc C.src c' g ((x + ℓ : ℝ) : ℂ)).re := by
  unfold shiftedFunSrc
  have h1 : ((1 + (x : ℂ) / (R : ℂ)) ^ (k + 1)) = (((1 + x / R) ^ (k + 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, show (x : ℂ) + (ℓ : ℂ) = ((x + ℓ : ℝ) : ℂ) by push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- The nodes `z_n(α)`, `n ≥ 3`, lie below `z_3`. -/
private lemma clarkNode_le_three (α : ℝ) {n : ℕ} (hn : 3 ≤ n) : clarkNode α n ≤ clarkNode α 3 := by
  rcases hn.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (clarkNode_lt_of_lt (by norm_num) h α).le

/-- Two-node lower bound: the good-circle node sum dominates the contributions of `z₁` and `z₂`, because the
nodes `n ≥ 3` carry `Ψ̃(z_n + ℓ) ≥ 0` (`z_n + ℓ ≤ z₂ < u_T`). -/
private lemma pnodes_two_nodes_lowerClark {α c' R T ℓ η : ℝ} {N : ℕ}
    (hc' : Q.cQ ≤ c') (hR_48 : 48 ≤ R) (hR_ub : R + 1 ≤ Q.AC c' ^ 2)
    {g : ℝ → ℝ} (hg : C.src.IsSlackFeasible (c' / 12) T η g)
    (hT_A2 : virasoroDeltaChart c' (Q.AC c' ^ 2) ≤ T)
    (hT_z2 : T < virasoroDeltaChart c' (clarkNode α 2))
    (hN : ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -R < clarkNode α n))
    (hℓ_nn : 0 ≤ ℓ) (hℓ_gap : ℓ ≤ clarkNode α 2 - clarkNode α 3) (k : ℕ) :
    (1 + clarkNode α 1 / R) ^ (k + 1) *
        (psiTildeSrc C.src c' g ((clarkNode α 1 + ℓ : ℝ) : ℂ)).re / clarkKernel α 1 +
      (1 + clarkNode α 2 / R) ^ (k + 1) *
        (psiTildeSrc C.src c' g ((clarkNode α 2 + ℓ : ℝ) : ℂ)).re / clarkKernel α 2 ≤
      pNodesClarkSrc C.src α c' R ℓ g k N := by
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) hc'
  have hR_pos : 0 < R := by linarith
  obtain ⟨ha1_lo, ha1_hi⟩ := airyZero_one
  obtain ⟨ha2_lo, ha2_hi⟩ := airyZero_two
  have hz21 : clarkNode α 2 < clarkNode α 1 := clarkNode_two_lt_one α
  have hz2_lo : airyZero 2 < clarkNode α 2 := airyZero_lt_airyClarkNode (n := 2) (by norm_num) _
  have hz1_gt : airyZero 1 < clarkNode α 1 := airyZero_lt_airyClarkNode (n := 1) le_rfl _
  have hz2_hi : clarkNode α 2 < airyZero 1 := airyClarkNode_lt_airyZero (n := 2) (by norm_num) _
  have hz2_neg : clarkNode α 2 < 0 := by linarith
  have hz2_R : -R < clarkNode α 2 := by linarith
  have hz1_R : -R < clarkNode α 1 := by linarith
  have hAC : (49 : ℝ) ≤ Q.AC c' ^ 2 := by linarith
  obtain ⟨huT_gt, huT_AC, huT_Δ⟩ := uT_facts (z := clarkNode α 2) hc' (by linarith) (by linarith)
    hT_A2 hT_z2
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 N := by
    rw [Finset.mem_Icc]; exact ⟨le_rfl, (hN 1 le_rfl).mpr hz1_R⟩
  have h2_mem : (2 : ℕ) ∈ (Finset.Icc 1 N).erase 1 := by
    rw [Finset.mem_erase, Finset.mem_Icc]
    exact ⟨by norm_num, by norm_num, (hN 2 (by norm_num)).mpr hz2_R⟩
  have hsplit : pNodesClarkSrc C.src α c' R ℓ g k N =
      (shiftedFunSrc C.src c' R ℓ g k (clarkNode α 1 : ℂ)).re / clarkKernel α 1 +
      ((shiftedFunSrc C.src c' R ℓ g k (clarkNode α 2 : ℂ)).re / clarkKernel α 2 +
      ∑ n ∈ ((Finset.Icc 1 N).erase 1).erase 2,
        (shiftedFunSrc C.src c' R ℓ g k (clarkNode α n : ℂ)).re / clarkKernel α n) := by
    unfold pNodesClarkSrc
    rw [← Finset.add_sum_erase (Finset.Icc 1 N) _ h1_mem,
      ← Finset.add_sum_erase ((Finset.Icc 1 N).erase 1) _ h2_mem]
    rfl
  have htail : 0 ≤ ∑ n ∈ ((Finset.Icc 1 N).erase 1).erase 2,
      (shiftedFunSrc C.src c' R ℓ g k (clarkNode α n : ℂ)).re / clarkKernel α n := by
    refine Finset.sum_nonneg fun n hn => ?_
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_Icc] at hn
    obtain ⟨hn2, hn1, hn1', hnN⟩ := hn
    have hn3 : 3 ≤ n := by omega
    have hnR : -R < clarkNode α n := (hN n hn1').mp hnN
    have hz3 := clarkNode_le_three α hn3
    have harg_le : clarkNode α n + ℓ ≤ virasoroUT c' T := by linarith
    have harg_abs : |clarkNode α n + ℓ| ≤ Q.AC c' ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hT_le_Δ : T ≤ virasoroDeltaChart c' (clarkNode α n + ℓ) := by
      rw [← huT_Δ]
      exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, huT_AC⟩ harg_le
    have hΨ_nn : 0 ≤ (psiTildeSrc C.src c' g ((clarkNode α n + ℓ : ℝ) : ℂ)).re :=
      (Q.part3 hc' hg).1 (clarkNode α n + ℓ) harg_abs hT_le_Δ
    have hpow_nn : 0 ≤ (1 + clarkNode α n / R) ^ (k + 1) := by
      refine pow_nonneg ?_ _
      rw [show (1 : ℝ) + clarkNode α n / R = (R + clarkNode α n) / R by field_simp [hR_pos.ne'] ]
      exact div_nonneg (by linarith) hR_pos.le
    rw [shiftedFunW_re_real]
    exact div_nonneg (mul_nonneg hpow_nn hΨ_nn) (clarkKernel_pos α n).le
  rw [hsplit, shiftedFunW_re_real, shiftedFunW_re_real]
  linarith

/-- The factor `(1 + z/R)^{k+1}` at a node `z ≥ -R` is at most `exp (|z| / 4)` for `k ≤ R/5`, `R ≥ 48`. -/
private lemma pow_le_exp_quarter {z R : ℝ} {k : ℕ} (hR : 48 ≤ R) (hzR : -R ≤ z)
    (hk : (k : ℝ) ≤ R / 5) : (1 + z / R) ^ (k + 1) ≤ Real.exp (|z| / 4) := by
  have hR_pos : 0 < R := by linarith
  have hbase_nn : 0 ≤ 1 + z / R := by
    rw [show (1 : ℝ) + z / R = (R + z) / R by field_simp [hR_pos.ne'] ]
    exact div_nonneg (by linarith) hR_pos.le
  have h1 : 1 + z / R ≤ Real.exp (z / R) := by linarith [Real.add_one_le_exp (z / R)]
  have h2 : (1 + z / R) ^ (k + 1) ≤ Real.exp (z / R) ^ (k + 1) := pow_le_pow_left₀ hbase_nn h1 _
  rw [← Real.exp_nat_mul] at h2
  refine h2.trans (Real.exp_le_exp.mpr ?_)
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ R / 4 := by push_cast; linarith
  have hz_abs : z ≤ |z| := le_abs_self z
  have h3 : ((k + 1 : ℕ) : ℝ) * (z / R) ≤ ((k + 1 : ℕ) : ℝ) * (|z| / R) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz_abs hR_pos.le) (by positivity)
  have h4 : ((k + 1 : ℕ) : ℝ) * (|z| / R) ≤ (R / 4) * (|z| / R) :=
    mul_le_mul_of_nonneg_right hk1 (by positivity)
  have h5 : (R / 4) * (|z| / R) = |z| / 4 := by field_simp
  linarith

/-- **Node-sum lower bounds at the Clark nodes** (`wone:ftlfwnodes`, `wone:ftlfwtnodes`; the hypotheses
`hP_nodes_lb_hb`, `P_theta_bound` of `BootstrapHBInstance P W_top` for the node sum `pNodesClark`, `r_∞ = 0`).

Setting: `Ψ̃ = psiTildeSrc C.src c' g` of a weakly feasible `g` with violator threshold `u_T = virasoroUT c' T`
(`T < Δ(z₂)`, `Δ(A_{c'}²) ≤ T`), `hB2 : QuantC1B2HoldsClark` for the Clark pair `cot α` with constants `(δ, κ, C₁)`,
and a prescribed point `ũ` with `|ũ - z₁| ≤ D₁ c'^{-1/3}`, `Ψ̃(ũ) ≥ 0`; `N` is the number of nodes in `|z| < R`.
The parameters satisfy `w_* ≤ K₂`, `κ_* K₂ ≤ κ w_*` (equalities in the paper), `η₀ ≤ z₂ - z₃`,
`C₁ exp(|z₁|/4) ≤ C_1` (the factor `(1 + z₁/R)^{k+1} ≤ exp(|z₁|/4)` of the prescribed node), `k₀ = 5`, and
`W_top ≥ 2/K₁` (`W_top = 2/K₁ = 2/w₁*` in the paper). Then, with `Λ_N = 2 C_1 (1/w_* + W_top)` and
`θ = min (1/2) (κ_*/(8 w_* C_1 (W_top + 1)))`,

* for `ℓ ∈ [D₁ c'^{-1/3}, min δ_* (min η₀ 1)]`, `k₀ ≤ k ≤ R/5`: `-Λ_N ℓ ≤ P_nodes(k, ℓ)`;
* `P_nodes(k₀, θ x̃) ≥ κ_*/(4 w_*) x̃`, `x̃ = u_T - z₂`, when `θ x̃` lies in that interval. -/
theorem pnodes_lb_and_thetaClark_src {α c' R T η : ℝ} {N : ℕ} {δ κ C₁ : ℝ}
    (hc' : Q.cQ ≤ c') (hR_48 : 48 ≤ R) (hR_ub : R + 1 ≤ Q.AC c' ^ 2)
    (hz1_R : |clarkNode α 1| + 1 ≤ R)
    {g : ℝ → ℝ} (hg : C.src.IsSlackFeasible (c' / 12) T η g)
    (hT_A2 : virasoroDeltaChart c' (Q.AC c' ^ 2) ≤ T)
    (hT_z2 : T < virasoroDeltaChart c' (clarkNode α 2))
    (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hB2 : QuantC1B2HoldsClark (Real.cos α / Real.sin α) δ κ C₁ (psiTildeSrc C.src c' g)
      (virasoroUT c' T))
    (hN : ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -R < clarkNode α n))
    (P : BootstrapParams) {W_top : ℝ} (hW : 2 / clarkKernel α 1 ≤ W_top)
    (hP_C1 : C₁ * Real.exp (|clarkNode α 1| / 4) ≤ P.C_1)
    (hP_w : P.w_star ≤ clarkKernel α 2) (hP_κ : P.κ_star * clarkKernel α 2 ≤ κ * P.w_star)
    (hP_η : P.η_0 ≤ clarkNode α 2 - clarkNode α 3)
    (hP_k0 : P.k_0 = 5)
    {ũ : ℝ} (hũ_near : |ũ - clarkNode α 1| ≤ P.D_1 * c' ^ (-(1 / 3 : ℝ)))
    (hũ_nn : 0 ≤ (psiTildeSrc C.src c' g (ũ : ℂ)).re) :
    (∀ k : ℕ, ∀ ℓ : ℝ, P.k_0 ≤ k → (k : ℝ) ≤ R / 5 →
      ℓ ∈ Icc (P.D_1 * c' ^ (-(1 / 3 : ℝ))) (min P.δ_star (min P.η_0 1)) →
      -tebLambdaN P W_top * ℓ - P.C_α * R ^ (3 / 2 : ℝ) * 0 ≤ pNodesClarkSrc C.src α c' R ℓ g k N) ∧
    (∀ k : ℕ, P.k_0 ≤ k → (k : ℝ) ≤ R / 5 →
      tebThetaHB P W_top * (virasoroUT c' T - clarkNode α 2) ∈
        Icc (P.D_1 * c' ^ (-(1 / 3 : ℝ))) (min P.δ_star (min P.η_0 1)) →
      (P.κ_star / (512 * P.w_star)) * (virasoroUT c' T - clarkNode α 2) -
        P.C_α * R ^ (3 / 2 : ℝ) * 0 ≤
        pNodesClarkSrc C.src α c' R (tebThetaHB P W_top * (virasoroUT c' T - clarkNode α 2)) g k N) ∧
    ((P.k_0 : ℝ) ≤ R / 5 →
      tebThetaHB P W_top * (virasoroUT c' T - clarkNode α 2) ∈
        Icc (P.D_1 * c' ^ (-(1 / 3 : ℝ))) (min P.δ_star (min P.η_0 1)) →
      (P.κ_star / (4 * P.w_star)) * (virasoroUT c' T - clarkNode α 2) -
        P.C_α * R ^ (3 / 2 : ℝ) * 0 ≤
        pNodesClarkSrc C.src α c' R (tebThetaHB P W_top * (virasoroUT c' T - clarkNode α 2)) g P.k_0 N) := by
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) hc'
  have hR_pos : 0 < R := by linarith
  obtain ⟨ha1_lo, ha1_hi⟩ := airyZero_one
  obtain ⟨ha2_lo, ha2_hi⟩ := airyZero_two
  have hz21 : clarkNode α 2 < clarkNode α 1 := clarkNode_two_lt_one α
  have hz2_lo : airyZero 2 < clarkNode α 2 := airyZero_lt_airyClarkNode (n := 2) (by norm_num) _
  have hz1_gt : airyZero 1 < clarkNode α 1 := airyZero_lt_airyClarkNode (n := 1) le_rfl _
  have hz2_hi : clarkNode α 2 < airyZero 1 := airyClarkNode_lt_airyZero (n := 2) (by norm_num) _
  have hz2_neg : clarkNode α 2 < 0 := by linarith
  have hz1_R' : -R ≤ clarkNode α 1 := by linarith
  have hAC : (49 : ℝ) ≤ Q.AC c' ^ 2 := by linarith
  have hK1 := clarkKernel_pos α 1
  have hK2 := clarkKernel_pos α 2
  have hW_nn : 0 ≤ W_top := (div_nonneg two_pos.le hK1.le).trans hW
  have hder1 : ∀ x ∈ Icc (clarkNode α 1 - 1) (clarkNode α 1 + 1),
      ‖deriv (psiTildeSrc C.src c' g) (x : ℂ)‖ ≤ C₁ := hB2.deriv_le_one
  have hder2 : ∀ x ∈ Icc (clarkNode α 2 - 1) (clarkNode α 2 + 1),
      ‖deriv (psiTildeSrc C.src c' g) (x : ℂ)‖ ≤ C₁ := hB2.deriv_le_two
  have hC₁_nn : 0 ≤ C₁ :=
    (norm_nonneg _).trans (hder1 (clarkNode α 1) ⟨by linarith, by linarith⟩)
  have hE_one : 1 ≤ Real.exp (|clarkNode α 1| / 4) := Real.one_le_exp (by positivity)
  have hPC1_nn : 0 ≤ P.C_1 := P.hC1.le
  have hPC_ge : C₁ ≤ P.C_1 := (le_mul_of_one_le_right hC₁_nn hE_one).trans hP_C1
  have hw := P.hw_star
  have hκ_pos : 0 < κ :=
    (mul_pos_iff_of_pos_right hw).mp (lt_of_lt_of_le (mul_pos P.hκ_star hK2) hP_κ)
  have hΨ_an_R : AnalyticOnNhd ℂ (psiTildeSrc C.src c' g) (closedBall (0 : ℂ) (Q.AC c' ^ 2)) :=
    (Q.analytic (by linarith) hg.1).mono fun z hz => Q.closedBall_subset_psiDom hc'_pos hz
  obtain ⟨huT_gt, huT_AC, huT_Δ⟩ := uT_facts (z := clarkNode α 2) hc' (by linarith) (by linarith)
    hT_A2 hT_z2
  set u_T := virasoroUT c' T with hu_T
  have huT_nn : 0 ≤ (psiTildeSrc C.src c' g (u_T : ℂ)).re :=
    (Q.part3 hc' hg).1 u_T (abs_le.mpr ⟨by linarith, huT_AC⟩) huT_Δ.ge
  have hx_le : u_T - clarkNode α 2 ≤ min δ 1 := hB2.xtilde_le
  have hdom1 : ∀ t ∈ Icc (clarkNode α 1 - 1) (clarkNode α 1 + 1), |t| ≤ Q.AC c' ^ 2 := by
    intro t ht
    have h1 := le_abs_self (clarkNode α 1)
    have h2 := neg_abs_le (clarkNode α 1)
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdom2 : ∀ t ∈ Icc (clarkNode α 2 - 1) (clarkNode α 2 + 1), |t| ≤ Q.AC c' ^ 2 := by
    intro t ht
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hz2_nn : 0 ≤ (psiTildeSrc C.src c' g (clarkNode α 2 : ℂ)).re :=
    (Q.part3 hc' hg).1 (clarkNode α 2) (abs_le.mpr ⟨by linarith, by linarith⟩) hT_z2.le
  -- node 1: the prescribed point
  have hnode1 : ∀ ℓ : ℝ, P.D_1 * c' ^ (-(1 / 3 : ℝ)) ≤ ℓ → ℓ ≤ 1 →
      -(C₁ * (2 * ℓ)) ≤ (psiTildeSrc C.src c' g ((clarkNode α 1 + ℓ : ℝ) : ℂ)).re := by
    intro ℓ hℓ_lo hℓ_1
    have hℓ_nn : 0 ≤ ℓ := (mul_nonneg P.hD1 (Real.rpow_nonneg hc'_pos.le _)).trans hℓ_lo
    have hu_near : |ũ - clarkNode α 1| ≤ ℓ := hũ_near.trans hℓ_lo
    refine re_lower_of_nonneg_near hΨ_an_R hdom1 hder1
      ⟨by linarith [(abs_le.mp hu_near).1], by linarith [(abs_le.mp hu_near).2]⟩
      ⟨by linarith, by linarith⟩ ?_ hC₁_nn hũ_nn
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hu_near).1, (abs_le.mp hu_near).2]
  -- node 2
  have hnode2 : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      -(C₁ * ℓ) ≤ (psiTildeSrc C.src c' g ((clarkNode α 2 + ℓ : ℝ) : ℂ)).re := by
    intro ℓ hℓ_nn hℓ_1
    refine re_lower_of_nonneg_near hΨ_an_R hdom2 hder2 ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ?_ hC₁_nn hz2_nn
    rw [add_sub_cancel_left, abs_of_nonneg hℓ_nn]
  have hbase2_nn : 0 ≤ 1 + clarkNode α 2 / R := by
    rw [show (1 : ℝ) + clarkNode α 2 / R = (R + clarkNode α 2) / R by field_simp [hR_pos.ne'] ]
    exact div_nonneg (by linarith) hR_pos.le
  have hbase2_le1 : 1 + clarkNode α 2 / R ≤ 1 := by
    have : clarkNode α 2 / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz2_neg.le hR_pos.le
    linarith
  have hbase1_nn : 0 ≤ 1 + clarkNode α 1 / R := by
    rw [show (1 : ℝ) + clarkNode α 1 / R = (R + clarkNode α 1) / R by field_simp [hR_pos.ne'] ]
    exact div_nonneg (by linarith) hR_pos.le
  have hinv1 : 1 / clarkKernel α 1 ≤ W_top / 2 := by
    have : 2 / clarkKernel α 1 = 2 * (1 / clarkKernel α 1) := by ring
    linarith
  -- the prescribed-node loss, for a shift `s ≥ 0`
  have hloss1 : ∀ s : ℝ, 0 ≤ s → 2 * C₁ * Real.exp (|clarkNode α 1| / 4) * s / clarkKernel α 1 ≤
      2 * P.C_1 * W_top * s := by
    intro s hs
    have e : 2 * C₁ * Real.exp (|clarkNode α 1| / 4) * s / clarkKernel α 1 =
        (2 * (C₁ * Real.exp (|clarkNode α 1| / 4)) * s) * (1 / clarkKernel α 1) := by ring
    rw [e]
    have h0 : 0 ≤ 2 * (C₁ * Real.exp (|clarkNode α 1| / 4)) * s := by positivity
    calc (2 * (C₁ * Real.exp (|clarkNode α 1| / 4)) * s) * (1 / clarkKernel α 1)
        ≤ (2 * (C₁ * Real.exp (|clarkNode α 1| / 4)) * s) * (W_top / 2) :=
          mul_le_mul_of_nonneg_left hinv1 h0
      _ ≤ (2 * P.C_1 * s) * (W_top / 2) := by gcongr
      _ = P.C_1 * W_top * s := by ring
      _ ≤ 2 * P.C_1 * W_top * s := by linarith [mul_nonneg (mul_nonneg hPC1_nn hW_nn) hs]
  -- the prescribed-node term, for `ℓ ≥ D₁ c'^{-1/3}`
  have hterm1 : ∀ k : ℕ, (k : ℝ) ≤ R / 5 → ∀ ℓ : ℝ, P.D_1 * c' ^ (-(1 / 3 : ℝ)) ≤ ℓ → ℓ ≤ 1 →
      -(2 * P.C_1 * W_top * ℓ) ≤ (1 + clarkNode α 1 / R) ^ (k + 1) *
        (psiTildeSrc C.src c' g ((clarkNode α 1 + ℓ : ℝ) : ℂ)).re / clarkKernel α 1 := by
    intro k hkR ℓ hℓ_lo hℓ_1
    have hℓ_nn : 0 ≤ ℓ := (mul_nonneg P.hD1 (Real.rpow_nonneg hc'_pos.le _)).trans hℓ_lo
    have hE1 := pow_le_exp_quarter (k := k) hR_48 hz1_R' hkR
    have hpow1_nn : 0 ≤ (1 + clarkNode α 1 / R) ^ (k + 1) := pow_nonneg hbase1_nn _
    have h1lb := hnode1 ℓ hℓ_lo hℓ_1
    have ht1 : -(2 * C₁ * Real.exp (|clarkNode α 1| / 4) * ℓ) ≤
        (1 + clarkNode α 1 / R) ^ (k + 1) *
          (psiTildeSrc C.src c' g ((clarkNode α 1 + ℓ : ℝ) : ℂ)).re := by
      have hm := mul_le_mul_of_nonneg_left h1lb hpow1_nn
      have h2 : 0 ≤ 2 * C₁ * ℓ := by positivity
      linarith [mul_le_mul_of_nonneg_right hE1 h2]
    have ht1' := div_le_div_of_nonneg_right ht1 hK1.le
    rw [neg_div] at ht1'
    linarith [hloss1 ℓ hℓ_nn]
  refine ⟨?_, ?_, ?_⟩
  · -- `hP_nodes_lb_hb`
    intro k ℓ _ hkR hℓ_mem
    have hℓ_nn : 0 ≤ ℓ := (mul_nonneg P.hD1 (Real.rpow_nonneg hc'_pos.le _)).trans hℓ_mem.1
    have hℓ_1 : ℓ ≤ 1 := hℓ_mem.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hℓ_gap : ℓ ≤ clarkNode α 2 - clarkNode α 3 :=
      hℓ_mem.2.trans (((min_le_right _ _).trans (min_le_left _ _)).trans hP_η)
    have h_main := pnodes_two_nodes_lowerClark hc' hR_48 hR_ub hg hT_A2 hT_z2 hN hℓ_nn hℓ_gap k
    have hpow2_le1 : (1 + clarkNode α 2 / R) ^ (k + 1) ≤ 1 := pow_le_one₀ hbase2_nn hbase2_le1
    have hpow2_nn : 0 ≤ (1 + clarkNode α 2 / R) ^ (k + 1) := pow_nonneg hbase2_nn _
    have h2lb := hnode2 ℓ hℓ_nn hℓ_1
    have ht2 : -(C₁ * ℓ) ≤ (1 + clarkNode α 2 / R) ^ (k + 1) *
        (psiTildeSrc C.src c' g ((clarkNode α 2 + ℓ : ℝ) : ℂ)).re := by
      have hm := mul_le_mul_of_nonneg_left h2lb hpow2_nn
      have h2 : 0 ≤ C₁ * ℓ := mul_nonneg hC₁_nn hℓ_nn
      linarith [mul_le_of_le_one_left h2 hpow2_le1]
    have ht2' : -(C₁ * ℓ) / clarkKernel α 2 ≤
        (1 + clarkNode α 2 / R) ^ (k + 1) *
          (psiTildeSrc C.src c' g ((clarkNode α 2 + ℓ : ℝ) : ℂ)).re / clarkKernel α 2 :=
      div_le_div_of_nonneg_right ht2 hK2.le
    have hinv2 : 1 / clarkKernel α 2 ≤ 1 / P.w_star := one_div_le_one_div_of_le hw hP_w
    have hA2 : C₁ * ℓ / clarkKernel α 2 ≤ 2 * P.C_1 * (1 / P.w_star) * ℓ := by
      have e : C₁ * ℓ / clarkKernel α 2 = (C₁ * ℓ) * (1 / clarkKernel α 2) := by ring
      rw [e]
      calc (C₁ * ℓ) * (1 / clarkKernel α 2) ≤ (C₁ * ℓ) * (1 / P.w_star) :=
            mul_le_mul_of_nonneg_left hinv2 (mul_nonneg hC₁_nn hℓ_nn)
        _ ≤ (P.C_1 * ℓ) * (1 / P.w_star) := by gcongr
        _ ≤ 2 * P.C_1 * (1 / P.w_star) * ℓ := by
            have : 0 ≤ P.C_1 * ℓ * (1 / P.w_star) := by positivity
            linarith
    have hΛ : tebLambdaN P W_top = 2 * P.C_1 * (1 / P.w_star + W_top) := rfl
    have e2 : -(C₁ * ℓ) / clarkKernel α 2 = -(C₁ * ℓ / clarkKernel α 2) := neg_div _ _
    have h1 := hterm1 k hkR ℓ hℓ_mem.1 hℓ_1
    rw [hΛ]
    linarith [h_main, h1, ht2', hA2, e2]
  · -- `P_theta_bound`, for every `k ∈ [k_0, R/5]` (power bound `0.2575`, `a_N = κ*/(512 w*)`)
    intro k hk0 hkR hℓ_mem
    set θ := tebThetaHB P W_top with hθ
    have hθ_pos : 0 < θ := tebThetaHB_pos P hW_nn
    have hθ_half : θ ≤ 1 / 2 := tebThetaHB_le_half P W_top
    set x := u_T - clarkNode α 2 with hx
    have hx_pos : 0 < x := by rw [hx]; linarith
    have hx_nn : 0 ≤ x := hx_pos.le
    have hx_1 : x ≤ 1 := hx_le.trans (min_le_right _ _)
    have hℓ_nn : 0 ≤ θ * x := mul_nonneg hθ_pos.le hx_nn
    have hℓ_1 : θ * x ≤ 1 := by
      have := mul_le_mul hθ_half hx_1 hx_nn (by norm_num)
      linarith
    have hℓ_gap : θ * x ≤ clarkNode α 2 - clarkNode α 3 :=
      hℓ_mem.2.trans (((min_le_right _ _).trans (min_le_left _ _)).trans hP_η)
    have h_main := pnodes_two_nodes_lowerClark hc' hR_48 hR_ub hg hT_A2 hT_z2 hN hℓ_nn hℓ_gap k
    have hδ_x : x ≤ δ := hx_le.trans (min_le_left _ _)
    have hsec := quantC1ClarkB2_secant_lower (R_dom := Q.AC c' ^ 2) hδ_pos hδ_half
      (by show |clarkNode α 2| + 1 ≤ Q.AC c' ^ 2; rw [abs_of_neg hz2_neg]; linarith) hΨ_an_R huT_gt huT_nn hB2 hθ_pos.le (by linarith)
    have h_psi2 : κ * x ≤ (psiTildeSrc C.src c' g ((clarkNode α 2 + θ * x : ℝ) : ℂ)).re := by
      have h1 : κ * x ≤ 2 * κ * (1 - θ) * x := by
        have := mul_nonneg (mul_nonneg hκ_pos.le hx_nn) (sub_nonneg.mpr hθ_half)
        linarith
      exact h1.trans hsec
    have hz2_ge : -4.84 ≤ clarkNode α 2 := by linarith [airyZero_two.1]
    have h_pow2 : (0.2575 : ℝ) ≤ (1 + clarkNode α 2 / R) ^ (k + 1) :=
      clark_pow_quarter_le hR_48 hz2_neg.le hz2_ge hkR
    have hκx_nn : 0 ≤ κ * x := mul_nonneg hκ_pos.le hx_nn
    have ht2 : (0.2575 : ℝ) * (κ * x) ≤ (1 + clarkNode α 2 / R) ^ (k + 1) *
        (psiTildeSrc C.src c' g ((clarkNode α 2 + θ * x : ℝ) : ℂ)).re :=
      mul_le_mul h_pow2 h_psi2 hκx_nn (pow_nonneg hbase2_nn _)
    have ht2' : (0.2575 : ℝ) * (κ * x) / clarkKernel α 2 ≤
        (1 + clarkNode α 2 / R) ^ (k + 1) *
          (psiTildeSrc C.src c' g ((clarkNode α 2 + θ * x : ℝ) : ℂ)).re / clarkKernel α 2 :=
      div_le_div_of_nonneg_right ht2 hK2.le
    have h1 := hterm1 k hkR (θ * x) hℓ_mem.1 hℓ_1
    -- the node-one penalty `2 C_1 W θ x` is at most `κ*/(4 w*)·x` (`hb_theta_node_lower`)
    have hpen2 : 2 * P.C_1 * W_top * (θ * x) ≤ P.κ_star / (4 * P.w_star) * x := by
      have hn := hb_theta_node_lower P hW_nn
      rw [← hθ] at hn
      have h2 : P.κ_star / (2 * P.w_star) = 2 * (P.κ_star / (4 * P.w_star)) := by
        field_simp
        ring
      have h3 : 2 * P.C_1 * W_top * θ ≤ P.κ_star / (4 * P.w_star) := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hx_nn
      calc 2 * P.C_1 * W_top * (θ * x) = (2 * P.C_1 * W_top * θ) * x := by ring
        _ ≤ P.κ_star / (4 * P.w_star) * x := h4
    have hκ4 : P.κ_star / (4 * P.w_star) ≤ κ / (4 * clarkKernel α 2) := by
      rw [div_le_div_iff₀ (by have := P.hw_star; positivity) (by positivity)]
      linarith [hP_κ]
    have hκ512 : P.κ_star / (512 * P.w_star) ≤ κ / (512 * clarkKernel α 2) := by
      rw [div_le_div_iff₀ (by have := P.hw_star; positivity) (by positivity)]
      linarith [hP_κ]
    have hq1 : (0.2575 : ℝ) * (κ * x) / clarkKernel α 2 = 0.2575 * (κ / clarkKernel α 2) * x := by ring
    have hq2 : κ / (4 * clarkKernel α 2) * x = (1 / 4) * (κ / clarkKernel α 2) * x := by field_simp
    have hq3 : κ / (512 * clarkKernel α 2) * x = (1 / 512) * (κ / clarkKernel α 2) * x := by field_simp
    have hpos : 0 ≤ κ / clarkKernel α 2 * x := by positivity
    have hcomb : P.κ_star / (512 * P.w_star) * x ≤ (0.0075 : ℝ) * (κ / clarkKernel α 2) * x := by
      have := mul_le_mul_of_nonneg_right hκ512 hx_nn
      linarith [hq3, hpos]
    have hκ4x : P.κ_star / (4 * P.w_star) * x ≤ κ / (4 * clarkKernel α 2) * x :=
      mul_le_mul_of_nonneg_right hκ4 hx_nn
    linarith [h_main, h1, ht2', hpen2, hκ4x, hq1, hq2, hcomb, hpos]
  · -- `P_theta_bound` at `k = k_0` (power bound `1/2` by Bernoulli, `a_N = κ*/(4 w*)`, the zero-slack constant)
    intro hk0_R hℓ_mem
    set θ := tebThetaHB P W_top with hθ
    have hθ_pos : 0 < θ := tebThetaHB_pos P hW_nn
    have hθ_half : θ ≤ 1 / 2 := tebThetaHB_le_half P W_top
    set x := u_T - clarkNode α 2 with hx
    have hx_pos : 0 < x := by rw [hx]; linarith
    have hx_nn : 0 ≤ x := hx_pos.le
    have hx_1 : x ≤ 1 := hx_le.trans (min_le_right _ _)
    have hℓ_nn : 0 ≤ θ * x := mul_nonneg hθ_pos.le hx_nn
    have hℓ_1 : θ * x ≤ 1 := by
      have := mul_le_mul hθ_half hx_1 hx_nn (by norm_num)
      linarith
    have hℓ_gap : θ * x ≤ clarkNode α 2 - clarkNode α 3 :=
      hℓ_mem.2.trans (((min_le_right _ _).trans (min_le_left _ _)).trans hP_η)
    have h_main := pnodes_two_nodes_lowerClark hc' hR_48 hR_ub hg hT_A2 hT_z2 hN hℓ_nn hℓ_gap P.k_0
    have hδ_x : x ≤ δ := hx_le.trans (min_le_left _ _)
    have hsec := quantC1ClarkB2_secant_lower (R_dom := Q.AC c' ^ 2) hδ_pos hδ_half
      (by show |clarkNode α 2| + 1 ≤ Q.AC c' ^ 2; rw [abs_of_neg hz2_neg]; linarith) hΨ_an_R huT_gt huT_nn hB2 hθ_pos.le (by linarith)
    have h_psi2 : κ * x ≤ (psiTildeSrc C.src c' g ((clarkNode α 2 + θ * x : ℝ) : ℂ)).re := by
      have h1 : κ * x ≤ 2 * κ * (1 - θ) * x := by
        have := mul_nonneg (mul_nonneg hκ_pos.le hx_nn) (sub_nonneg.mpr hθ_half)
        linarith
      exact h1.trans hsec
    have h_pow2 : (1 / 2 : ℝ) ≤ (1 + clarkNode α 2 / R) ^ (P.k_0 + 1) := by
      rw [hP_k0]
      have h1 : (1 - 4.84 / 48 : ℝ) ≤ 1 + clarkNode α 2 / R := by
        have hdiv : -4.84 / 48 ≤ clarkNode α 2 / R := by
          calc -4.84 / 48 ≤ -4.84 / R := by
                rw [neg_div, neg_div, neg_le_neg_iff]
                exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR_48
            _ ≤ clarkNode α 2 / R := div_le_div_of_nonneg_right (by linarith) hR_pos.le
        linarith
      have h2 : (1 / 2 : ℝ) ≤ (1 - 4.84 / 48 : ℝ) ^ (5 + 1) := by norm_num
      exact h2.trans (pow_le_pow_left₀ (by norm_num) h1 _)
    have hκx_nn : 0 ≤ κ * x := mul_nonneg hκ_pos.le hx_nn
    have ht2 : (1 / 2 : ℝ) * (κ * x) ≤ (1 + clarkNode α 2 / R) ^ (P.k_0 + 1) *
        (psiTildeSrc C.src c' g ((clarkNode α 2 + θ * x : ℝ) : ℂ)).re :=
      mul_le_mul h_pow2 h_psi2 hκx_nn (pow_nonneg hbase2_nn _)
    have ht2' : (1 / 2 : ℝ) * (κ * x) / clarkKernel α 2 ≤
        (1 + clarkNode α 2 / R) ^ (P.k_0 + 1) *
          (psiTildeSrc C.src c' g ((clarkNode α 2 + θ * x : ℝ) : ℂ)).re / clarkKernel α 2 :=
      div_le_div_of_nonneg_right ht2 hK2.le
    have h1 := hterm1 P.k_0 hk0_R (θ * x) hℓ_mem.1 hℓ_1
    have hκw : P.κ_star / (2 * P.w_star) ≤ κ / (2 * clarkKernel α 2) := by
      rw [div_le_div_iff₀ (by have := P.hw_star; positivity) (by positivity)]
      linarith [hP_κ]
    have hhalf : (1 / 2 : ℝ) * (κ * x) / clarkKernel α 2 = κ / (2 * clarkKernel α 2) * x := by
      field_simp
    have hnodelow := hb_theta_node_lower P hW_nn
    rw [← hθ] at hnodelow
    have hfin : (P.κ_star / (4 * P.w_star)) * x ≤
        (P.κ_star / (2 * P.w_star) - 2 * P.C_1 * W_top * θ) * x :=
      mul_le_mul_of_nonneg_right hnodelow hx_nn
    have hkx : P.κ_star / (2 * P.w_star) * x ≤ κ / (2 * clarkKernel α 2) * x :=
      mul_le_mul_of_nonneg_right hκw hx_nn
    linarith [h_main, h1, ht2', hhalf, hfin, hkx]

/-- **`pnodes_lb_and_thetaClark` with constants uniform in the first level**: for `u₁` in a compact `K ⊂ (a₁, ∞)`, `α = clarkAngle u₁`,
and the constants `(δ, κ, C₁)` of `teb_quant_c1_clark_typeII_firstLevel` for the pair `γ = Ai'(u₁)/Ai(u₁)`, there are
parameters `(C_s, w_s, κ_s, η_s, W_s, R_s)` such that every `BootstrapParams` with `C_1 = C_s`, `w_* = w_s`, `κ_* = κ_s`,
`η₀ = η_s`, `k₀ = 5` satisfies both node bounds of `pnodes_lb_and_thetaClark` with `W_top = W_s`, for all `u₁ ∈ K` and all
radii `R ≥ max 48 R_s`. -/
theorem pnodes_lb_and_thetaClark_uniform_src {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Ioi (airyZero 1))
    {δ κ C₁ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hκ : 0 < κ) (hC₁ : 0 < C₁) :
    ∃ Cs ws κs ηs Ws Rs : ℝ, 0 < Cs ∧ 0 < ws ∧ 0 < κs ∧ 0 < ηs ∧ 0 ≤ Ws ∧
      ∀ P : BootstrapParams, P.C_1 = Cs → P.w_star = ws → P.κ_star = κs → P.η_0 = ηs → P.k_0 = 5 →
      ∀ u₁ ∈ K, ∀ {c' R T : ℝ} {N : ℕ}, Q.cQ ≤ c' → 48 ≤ R → Rs ≤ R → R + 1 ≤ Q.AC c' ^ 2 →
      ∀ {η : ℝ} {g : ℝ → ℝ}, C.src.IsSlackFeasible (c' / 12) T η g →
      virasoroDeltaChart c' (Q.AC c' ^ 2) ≤ T →
      T < virasoroDeltaChart c' (clarkNode (clarkAngle u₁) 2) →
      QuantC1B2HoldsClark (airyRatio u₁) δ κ C₁ (psiTildeSrc C.src c' g) (virasoroUT c' T) →
      (∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -R < clarkNode (clarkAngle u₁) n)) →
      ∀ {ũ : ℝ}, |ũ - u₁| ≤ P.D_1 * c' ^ (-(1 / 3 : ℝ)) → 0 ≤ (psiTildeSrc C.src c' g (ũ : ℂ)).re →
      (∀ k : ℕ, ∀ ℓ : ℝ, P.k_0 ≤ k → (k : ℝ) ≤ R / 5 →
        ℓ ∈ Icc (P.D_1 * c' ^ (-(1 / 3 : ℝ))) (min P.δ_star (min P.η_0 1)) →
        -tebLambdaN P Ws * ℓ - P.C_α * R ^ (3 / 2 : ℝ) * 0 ≤
          pNodesClarkSrc C.src (clarkAngle u₁) c' R ℓ g k N) ∧
      (∀ k : ℕ, P.k_0 ≤ k → (k : ℝ) ≤ R / 5 →
        tebThetaHB P Ws * (virasoroUT c' T - clarkNode (clarkAngle u₁) 2) ∈
          Icc (P.D_1 * c' ^ (-(1 / 3 : ℝ))) (min P.δ_star (min P.η_0 1)) →
        (P.κ_star / (512 * P.w_star)) * (virasoroUT c' T - clarkNode (clarkAngle u₁) 2) -
          P.C_α * R ^ (3 / 2 : ℝ) * 0 ≤
          pNodesClarkSrc C.src (clarkAngle u₁) c' R
            (tebThetaHB P Ws * (virasoroUT c' T - clarkNode (clarkAngle u₁) 2)) g k N) := by
  obtain ⟨Cs, ws, κs, ηs, Ws, Rs, hCs, hws, hκs, hηs, hWs, h⟩ :=
    pnodes_clark_constants_uniform hK hKsub hκ hC₁
  refine ⟨Cs, ws, κs, ηs, Ws, Rs, hCs, hws, hκs, hηs, hWs, ?_⟩
  intro P hC hw hκP hη hk0 u₁ hu₁ c' R T N hc' hR48 hRs hR_ub η g hg hT_A2 hT_z2 hB2 hN ũ hũ hũ_nn
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h u₁ hu₁
  have hcot : Real.cos (clarkAngle u₁) / Real.sin (clarkAngle u₁) = airyRatio u₁ :=
    cot_clarkAngle (hKsub hu₁)
  have hz1 : clarkNode (clarkAngle u₁) 1 = u₁ := (clarkAngle_spec (hKsub hu₁)).2
  obtain ⟨hA, hB, -⟩ := pnodes_lb_and_thetaClark_src (α := clarkAngle u₁) (δ := δ) (κ := κ) (C₁ := C₁) hc' hR48
    hR_ub (h6.trans hRs) hg hT_A2 hT_z2 hδ_pos hδ_half (by rw [hcot]; exact hB2) hN P h5
    (by rw [hC]; exact h1) (by rw [hw]; exact h2) (by rw [hw, hκP]; exact h3)
    (by rw [hη]; exact h4) hk0 (ũ := ũ) (by rwa [hz1]) hũ_nn
  exact ⟨hA, hB⟩



/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pnodes_lb_and_thetaClark_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.pnodes_lb_and_thetaClark_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pnodes_lb_and_thetaClark_uniform_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.pnodes_lb_and_thetaClark_uniform_src

end FormalResearch.ModularBootstrap.Mixtures
