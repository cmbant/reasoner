module

public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidityAtt
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcBridge
public import FormalResearch.ModularBootstrap.ConcreteBootstrap.QuantC1Airy
public import FormalResearch.ModularBootstrap.FiveTerm.LowerMainDefs

/-!
# Near-threshold `C¹` convergence and sign-free first-node lower bound (`ctu:main`, Step A1)

For any fixed-weight problem `prob : FixedWeightProblem` and any sequence of weakly feasible tests
`g_n` at `c_n → ∞` whose thresholds satisfy `(T_n - ξ̄ c_n) / c_n^{1/3} ≤ A_opt + o(1)`:

* `leastThreshold_apply_eq_zero`: if `0 < leastThreshold g` and `g` is continuous on `[0, ∞)` and
  eventually nonnegative, then `g (leastThreshold g) = 0`.
* `nearThreshold_psiTilde_c1`: using `isWeaklyFeasible_leastThreshold`, `att_of_upper_threshold_src`,
  and `airy_blnorm_s_src` (`Mixtures/SourceRigidityAtt`, `Mixtures/SourceBlnormS`) transported back
  from `psiS` to `psiTilde prob` via `u = -β s`, proves that `u₁(g_n) → a₁`, `Ψ̃(u₁(g_n)) = 0`,
  `Re Ψ̃(x) ≥ 0` for `x ≤ u₁(g_n)`, and `Re Ψ̃'(x) ≤ -Ai'(a₁)² / (8 L_*)` uniformly on
  `[a₁ - δ_*, a₁ + δ_*]`, without any violator hypothesis or `teb:quant_c1_near`.
* `generalWeight_nodes_lower`: sign-free first-node lower bound
  `P_R(W_6 f) ≥ (κ / 4) (u₁ - Re φ_c(a₁)) / Ai'(a₁)²` valid for either sign of `c₀*(w, Q)`.
-/

@[expose] public section

open Real Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.TipFront
open FormalResearch.ModularBootstrap.Blowup FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- Universal negative slope constant `κ_gw := Ai'(a₁)² / (8 L_*) > 0` for `Ψ̃'` near `a₁`. -/
def gwSlopeKappa : ℝ := airyAi' (airyZero 1) ^ 2 / (8 * LStar)

lemma gwSlopeKappa_pos : 0 < gwSlopeKappa := by
  unfold gwSlopeKappa
  have h1 : 0 < airyAi' (airyZero 1) ^ 2 := by
    have := airyAi'_first_pos; positivity
  have h2 : 0 < LStar := LStar_pos
  positivity

/-- If `0 < leastThreshold g`, `g` is continuous on `[0, ∞)`, and `g ≥ 0` on `[T₀, ∞)`,
then `g (leastThreshold g) = 0`. -/
lemma leastThreshold_apply_eq_zero {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0))
    {T₀ : ℝ} (hnonneg₀ : ∀ t : ℝ, T₀ ≤ t → 0 ≤ g t) (ht_pos : 0 < leastThreshold g) :
    g (leastThreshold g) = 0 := by
  have hge : 0 ≤ g (leastThreshold g) := leastThreshold_tail hg_cont hnonneg₀ _ le_rfl
  refine le_antisymm ?_ hge
  by_contra hlt
  push Not at hlt
  have hcont_at : ContinuousAt g (leastThreshold g) :=
    hg_cont.continuousAt (Ici_mem_nhds ht_pos)
  have hev : ∀ᶠ t in 𝓝 (leastThreshold g), 0 < g t :=
    hcont_at.eventually (lt_mem_nhds hlt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let δ' : ℝ := min (δ / 2) (leastThreshold g / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos ht_pos)
  have hT_nn : 0 ≤ leastThreshold g - δ' := by
    have : δ' ≤ leastThreshold g / 2 := min_le_right _ _
    linarith
  have hT_nonneg : ∀ t : ℝ, leastThreshold g - δ' ≤ t → 0 ≤ g t := by
    intro t ht
    by_cases hlt' : t < leastThreshold g
    · have hdist : dist t (leastThreshold g) < δ := by
        rw [Real.dist_eq, abs_lt]
        have : δ' ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith
      exact (hδ hdist).le
    · exact leastThreshold_tail hg_cont hnonneg₀ t (not_lt.mp hlt')
  have hle := leastThreshold_le hT_nn hT_nonneg
  linarith

/-- On `[a₁ - δ_*, a₁ + δ_*]`, `Re (deriv (normProfile airyExtremal) x) ≤ -Ai'(a₁)² / (4 L_*)`. -/
lemma normProfile_airyExtremal_deriv_le {x : ℝ}
    (hx : x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar)) :
    (deriv (normProfile airyExtremal) (x : ℂ)).re ≤ -(airyAi' (airyZero 1) ^ 2) / (4 * LStar) := by
  have hL : 0 < LStar := LStar_pos
  have hmass : profileMass airyExtremal = 2 * LStar := profileMass_airyExtremal
  have hfun : normProfile airyExtremal = fun u : ℂ => (((2 * LStar)⁻¹ : ℝ) : ℂ) * airyExtremal u := by
    funext u; unfold normProfile; rw [hmass]
  have hd : deriv (normProfile airyExtremal) (x : ℂ) =
      (((2 * LStar)⁻¹ : ℝ) : ℂ) * deriv airyExtremal (x : ℂ) := by
    rw [hfun]
    exact deriv_const_mul (((2 * LStar)⁻¹ : ℝ) : ℂ) (differentiable_airyExtremal (x : ℂ))
  rw [hd, Complex.re_ofReal_mul]
  have hspec := (quantC1DeltaStar_spec.2.2 x hx).1
  have hinv_pos : 0 < (2 * LStar)⁻¹ := inv_pos.mpr (by positivity)
  calc (2 * LStar)⁻¹ * (deriv airyExtremal (x : ℂ)).re
      ≤ (2 * LStar)⁻¹ * (-(airyAi' (airyZero 1) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hspec hinv_pos.le
    _ = -(airyAi' (airyZero 1) ^ 2) / (4 * LStar) := by field_simp [hL.ne']; ring

/-- Relation between `deriv (psiS psi c g)` and `deriv (psi c g)` via `u = -β s`. -/
private lemma deriv_psiS_eq (f : ℂ → ℂ) (s : ℂ) (hf : DifferentiableAt ℂ f (-((betaTip : ℝ) : ℂ) * s)) :
    deriv (fun z => ((betaTip : ℝ) : ℂ) * f (-((betaTip : ℝ) : ℂ) * z)) s =
      -((betaTip : ℝ) : ℂ) ^ 2 * deriv f (-((betaTip : ℝ) : ℂ) * s) := by
  have hlin : HasDerivAt (fun z : ℂ => -((betaTip : ℝ) : ℂ) * z) (-((betaTip : ℝ) : ℂ)) s := by
    simpa using (hasDerivAt_id s).const_mul (-((betaTip : ℝ) : ℂ))
  have hcomp : HasDerivAt (fun z => ((betaTip : ℝ) : ℂ) * f (-((betaTip : ℝ) : ℂ) * z))
      (((betaTip : ℝ) : ℂ) * (deriv f (-((betaTip : ℝ) : ℂ) * s) * -((betaTip : ℝ) : ℂ))) s :=
    (hf.hasDerivAt.comp s hlin).const_mul ((betaTip : ℝ) : ℂ)
  rw [hcomp.deriv]
  ring

/-- Uniform convergence of `deriv (psiS f_n)` on balls implies uniform convergence of `deriv f_n`
on balls (linear rescaling `u = -β s`). -/
private lemma tendstoUniformlyOn_deriv_of_psiS {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {R : ℝ}
    (hdiff_f : ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ (f n) u)
    (hdiff_F : ∀ u ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ F u)
    (hS : TendstoUniformlyOn
      (fun n s => deriv (fun z => ((betaTip : ℝ) : ℂ) * f n (-((betaTip : ℝ) : ℂ) * z)) s)
      (deriv (fun z => ((betaTip : ℝ) : ℂ) * F (-((betaTip : ℝ) : ℂ) * z)))
      atTop (closedBall (0 : ℂ) (R / betaTip))) :
    TendstoUniformlyOn (fun n => deriv (f n)) (deriv F) atTop (closedBall (0 : ℂ) R) := by
  have hβ : 0 < betaTip := betaTip_pos
  have hβ2 : 0 < betaTip ^ 2 := sq_pos_of_pos hβ
  rw [Metric.tendstoUniformlyOn_iff] at hS ⊢
  intro ε hε
  filter_upwards [hS (ε * betaTip ^ 2) (mul_pos hε hβ2), hdiff_f] with n hn hdn u hu
  let s : ℂ := -(((betaTip⁻¹ : ℝ) : ℂ) * u)
  have hs_mem : s ∈ closedBall (0 : ℂ) (R / betaTip) := by
    rw [mem_closedBall_zero_iff] at hu ⊢
    dsimp [s]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hβ.le)
  have hsu : -((betaTip : ℝ) : ℂ) * s = u := by
    dsimp [s]
    have hβc : ((betaTip : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    push_cast
    field_simp [hβc]
  have h1 := hn s hs_mem
  rw [deriv_psiS_eq (f n) s (hsu.symm ▸ hdn u hu),
    deriv_psiS_eq F s (hsu.symm ▸ hdiff_F u hu), hsu] at h1
  rw [dist_eq_norm] at h1 ⊢
  have hfac : -((betaTip : ℝ) : ℂ) ^ 2 * deriv F u - (-((betaTip : ℝ) : ℂ) ^ 2 * deriv (f n) u) =
      -((betaTip : ℝ) : ℂ) ^ 2 * (deriv F u - deriv (f n) u) := by ring
  rw [hfac, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ.le] at h1
  have hmul : betaTip ^ 2 * ‖deriv F u - deriv (f n) u‖ < betaTip ^ 2 * ε := by linarith
  exact lt_of_mul_lt_mul_left hmul hβ2.le

/-- **Step A1 (`nearThreshold_psiTilde_c1`)**: for any fixed-weight problem `prob` and any sequence
of weakly feasible tests `(c_n, T_n, g_n)` with `c_n → ∞` and `(T_n - ξ̄ c_n) / c_n^{1/3} ≤ A_opt + o(1)`,
letting `t₁(n) = leastThreshold (g n)` and `u₁(n) = virasoroUT (c n) (t₁ n)`, we have:
1. `u₁(n) → a₁`;
2. eventually `g_n` is weakly feasible at `t₁(n)` with `M[g_n] > 0` and `Δ(u₁(n)) = t₁(n)`;
3. eventually `u₁(n) ∈ [a₁ - δ_*, a₁ + δ_*]` and `Re Ψ̃(u₁(n)) = 0`;
4. eventually `Re Ψ̃'(x) ≤ -κ_gw` on `[a₁ - δ_*, a₁ + δ_*]`;
5. eventually `Im Ψ̃(x) = 0` on `|x| ≤ A_c²` and `Re Ψ̃(x) ≥ 0` for `x ∈ [-A_c², u₁(n)]`. -/
theorem nearThreshold_psiTilde_c1 (prob : FixedWeightProblem)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {T_up : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hT_lim : Tendsto (fun n => (T_up n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 Aopt))
    (hg_up : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ T ≤ T_up n ∧ prob.IsWeaklyFeasible (c n / 12) T (g n)) :
    let t₁ : ℕ → ℝ := fun n => leastThreshold (g n)
    let u₁ : ℕ → ℝ := fun n => virasoroUT (c n) (t₁ n)
    Tendsto u₁ atTop (𝓝 (airyZero 1)) ∧
    (∀ᶠ n in atTop, prob.IsWeaklyFeasible (c n / 12) (t₁ n) (g n) ∧
      0 < prob.cardyNorm (c n / 12) (g n) ∧
      u₁ n ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar) ∧
      virasoroDeltaChart (c n) (u₁ n) = t₁ n ∧
      (psiTilde prob (c n) (g n) (u₁ n : ℂ)).re = 0 ∧
      (∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
        (deriv (psiTilde prob (c n) (g n)) (x : ℂ)).re ≤ -gwSlopeKappa) ∧
      (∀ x : ℝ, |x| ≤ virasoroAC (c n) ^ 2 → (psiTilde prob (c n) (g n) (x : ℂ)).im = 0) ∧
      (∀ x : ℝ, |x| ≤ virasoroAC (c n) ^ 2 → x ≤ u₁ n →
        0 ≤ (psiTilde prob (c n) (g n) (x : ℂ)).re)) := by
  intro t₁ u₁
  let C : CommonSource := CommonSource.ofProblem prob
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  have hwf_src : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ T ≤ T_up n ∧
      C.src.IsWeaklyFeasible (c n / 12) T (g n) := by
    filter_upwards [hg_up] with n ⟨T, h0, hle, hwf⟩
    exact ⟨T, h0, hle, (ofProblem_isWeaklyFeasible_iff prob).mpr hwf⟩
  have hAtt := att_of_upper_threshold_src C hc hT_lim hwf_src
  have hc12 : ∀ᶠ n in atTop, 12 * C.a₀ ≤ c n := hc.eventually (eventually_ge_atTop _)
  have hcQ : ∀ᶠ n in atTop, Q.cQ ≤ c n := hc.eventually (eventually_ge_atTop _)
  have hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c n / 12) (t₁ n) 0 (g n) := by
    filter_upwards [hwf_src, hc12] with n ⟨_, _, _, hT⟩ hcn
    exact isSlackFeasible_zero_of_isWeaklyFeasible C hcn (isWeaklyFeasible_leastThreshold C hT)
  have hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop,
      (t₁ n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ S_hi :=
    ⟨Aopt + 1, hAtt.eventually (gt_mem_nhds (lt_add_one Aopt)) |>.mono fun n h => h.le⟩
  have hbl := airy_blnorm_s_src C Q (c' := c) (T := t₁) (η := fun _ => 0) (g := g)
    hc tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) hsf hS
  have hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (t₁ n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ -cStar * airyZero 1 + ε := by
    intro ε hε
    have hA : -cStar * airyZero 1 = Aopt := by unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
    filter_upwards [Metric.tendsto_nhds.mp hAtt ε hε] with n hn
    rw [Real.dist_eq] at hn; rw [hA]; linarith [(abs_lt.mp hn).2]
  obtain ⟨-, huA_lim, -, hderivS_lim, -, -, -⟩ := hbl.2 hup
  -- Relate `u₁ n = virasoroUT (c n) (t₁ n)` to `uAiry (c n) (t₁ n) → a₁`
  -- Both equal `(t₁ - ξ̄ c)/(-c_* c^{1/3}) + O(c^{-2/3})`, or directly via `virasoroDeltaChart`!
  let R₀ : ℝ := |airyZero 1| + 2
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hA2_gt : ∀ᶠ n in atTop, R₀ < virasoroAC (c n) ^ 2 := by
    have hc23 : Tendsto (fun n => 2 * virasoroBV ^ 2 * (c n) ^ (2 / 3 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc).const_mul_atTop
        (mul_pos two_pos (sq_pos_of_pos virasoroBV_pos))
    filter_upwards [hc23.eventually_gt_atTop R₀, hc.eventually (eventually_gt_atTop (0 : ℝ))] with n h1 h2
    rwa [virasoroAC_sq _ h2.le]
  have hQA2_gt : ∀ᶠ n in atTop, R₀ + 1 < Q.AC (c n) ^ 2 := by
    have hc23 : Tendsto (fun n => 2 * Q.bV ^ 2 * (c n) ^ (2 / 3 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc).const_mul_atTop
        (mul_pos two_pos (sq_pos_of_pos Q.bV_pos))
    filter_upwards [hc23.eventually_gt_atTop (R₀ + 1), hc.eventually (eventually_gt_atTop (0 : ℝ))] with n h1 h2
    rwa [Q.AC_sq _ h2.le]
  -- For every `δ ∈ (0, 1]`, eventually `Δ(a₁ + δ) < t₁ n < Δ(a₁ - δ)` and `u₁ n ∈ (a₁ - δ, a₁ + δ)` with `Δ(u₁ n) = t₁ n`
  have hu₁_band : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ᶠ n in atTop, u₁ n ∈ Ioo (airyZero 1 - δ) (airyZero 1 + δ) ∧
        virasoroDeltaChart (c n) (u₁ n) = t₁ n := by
    intro δ hδ_pos hδ_le1
    have hcs := cStar_pos
    have hA_eq : -cStar * airyZero 1 = Aopt := by unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
    have hc_err : Tendsto (fun n => chartParams.C_xi * (c n) ^ (-(2 / 3 : ℝ)) * R₀ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc
      simpa using (h1.const_mul chartParams.C_xi).mul_const (R₀ ^ 2)
    filter_upwards [Metric.tendsto_nhds.mp hAtt (cStar * δ / 2) (by positivity),
      hc_err.eventually (gt_mem_nhds (show (0 : ℝ) < cStar * δ / 2 by positivity)),
      hA2_gt, hc.eventually (eventually_gt_atTop (0 : ℝ))] with n hAtt_n herr hA2 hc0
    have hcp : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    have ha_lo : |airyZero 1 - δ| ≤ R₀ := by
      have h1 : |airyZero 1 - δ| ≤ |airyZero 1| + |δ| := abs_sub _ _
      rw [abs_of_pos hδ_pos] at h1
      dsimp [R₀]; linarith
    have ha_hi : |airyZero 1 + δ| ≤ R₀ := by
      have h1 : |airyZero 1 + δ| ≤ |airyZero 1| + |δ| := abs_add_le _ _
      rw [abs_of_pos hδ_pos] at h1
      dsimp [R₀]; linarith
    have hΔ_lo := virasoro_deltaChart_err hc0 (ha_lo.trans hA2.le)
    have hΔ_hi := virasoro_deltaChart_err hc0 (ha_hi.trans hA2.le)
    have hrpow : (c n) ^ (-(1 / 3 : ℝ)) = (c n) ^ (-(2 / 3 : ℝ)) * (c n) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hc0]; norm_num
    have herr_lo : chartParams.C_xi * (c n) ^ (-(1 / 3 : ℝ)) * (airyZero 1 - δ) ^ 2 <
        (cStar * δ / 2) * (c n) ^ ((1 : ℝ) / 3) := by
      have hsq : (airyZero 1 - δ) ^ 2 ≤ R₀ ^ 2 := by
        rw [← sq_abs (airyZero 1 - δ)]; exact pow_le_pow_left₀ (abs_nonneg _) ha_lo 2
      have h1 : chartParams.C_xi * (c n) ^ (-(2 / 3 : ℝ)) * (airyZero 1 - δ) ^ 2 ≤
          chartParams.C_xi * (c n) ^ (-(2 / 3 : ℝ)) * R₀ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg chartParams.hCxi_nn (Real.rpow_nonneg hc0.le _))
      have h2 : chartParams.C_xi * (c n) ^ (-(2 / 3 : ℝ)) * (airyZero 1 - δ) ^ 2 < cStar * δ / 2 :=
        lt_of_le_of_lt h1 herr
      rw [hrpow]
      nlinarith
    have herr_hi : chartParams.C_xi * (c n) ^ (-(1 / 3 : ℝ)) * (airyZero 1 + δ) ^ 2 <
        (cStar * δ / 2) * (c n) ^ ((1 : ℝ) / 3) := by
      have hsq : (airyZero 1 + δ) ^ 2 ≤ R₀ ^ 2 := by
        rw [← sq_abs (airyZero 1 + δ)]; exact pow_le_pow_left₀ (abs_nonneg _) ha_hi 2
      have h1 : chartParams.C_xi * (c n) ^ (-(2 / 3 : ℝ)) * (airyZero 1 + δ) ^ 2 ≤
          chartParams.C_xi * (c n) ^ (-(2 / 3 : ℝ)) * R₀ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg chartParams.hCxi_nn (Real.rpow_nonneg hc0.le _))
      have h2 : chartParams.C_xi * (c n) ^ (-(2 / 3 : ℝ)) * (airyZero 1 + δ) ^ 2 < cStar * δ / 2 :=
        lt_of_le_of_lt h1 herr
      rw [hrpow]
      nlinarith
    rw [Real.dist_eq, abs_lt] at hAtt_n
    have ht_lo : xiBar * c n + (Aopt - cStar * δ / 2) * (c n) ^ ((1 : ℝ) / 3) < t₁ n := by
      have := (lt_div_iff₀ hcp).mp (by linarith [hAtt_n.1] : Aopt - cStar * δ / 2 < (t₁ n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3))
      linarith
    have ht_hi : t₁ n < xiBar * c n + (Aopt + cStar * δ / 2) * (c n) ^ ((1 : ℝ) / 3) := by
      have := (div_lt_iff₀ hcp).mp (by linarith [hAtt_n.2] : (t₁ n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) < Aopt + cStar * δ / 2)
      linarith
    have hΔ_hi_lt : virasoroDeltaChart (c n) (airyZero 1 + δ) < t₁ n := by
      have h1 := (abs_le.mp hΔ_hi).2
      have h2 : -cStar * (airyZero 1 + δ) = Aopt - cStar * δ := by linarith [hA_eq]
      nlinarith
    have hΔ_lo_gt : t₁ n < virasoroDeltaChart (c n) (airyZero 1 - δ) := by
      have h1 := (abs_le.mp hΔ_lo).1
      have h2 : -cStar * (airyZero 1 - δ) = Aopt + cStar * δ := by linarith [hA_eq]
      nlinarith
    have hmem := virasoroUT_between hc0 (a := airyZero 1 - δ) (b := airyZero 1 + δ)
      (by linarith [(abs_le.mp (ha_lo.trans hA2.le)).1])
      ((abs_le.mp (ha_hi.trans hA2.le)).2)
      (by linarith) hΔ_hi_lt.le hΔ_lo_gt.le
    have hne_lo : u₁ n ≠ airyZero 1 - δ := fun heq => by
      have h1 : virasoroDeltaChart (c n) (u₁ n) = t₁ n := hmem.2
      rw [heq] at h1; linarith
    have hne_hi : u₁ n ≠ airyZero 1 + δ := fun heq => by
      have h1 : virasoroDeltaChart (c n) (u₁ n) = t₁ n := hmem.2
      rw [heq] at h1; linarith
    exact ⟨⟨lt_of_le_of_ne hmem.1.1 (Ne.symm hne_lo), lt_of_le_of_ne hmem.1.2 hne_hi⟩, hmem.2⟩
  -- `u₁ n → airyZero 1`
  have hu₁_lim : Tendsto u₁ atTop (𝓝 (airyZero 1)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := min ε 1
    have hδ_pos : 0 < δ := lt_min hε zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hδ_le : δ ≤ ε := min_le_left _ _
    filter_upwards [hu₁_band δ hδ_pos hδ_le1] with n ⟨⟨hlt1, hlt2⟩, _⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- Uniform convergence of `deriv (psiTilde prob (c n) (g n))` on `closedBall 0 R₀`
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (R₀ / betaTip)
  have hderiv_unif : TendstoUniformlyOn (fun n => deriv (psiTilde prob (c n) (g n)))
      (deriv (normProfile airyExtremal)) atTop (closedBall (0 : ℂ) R₀) := by
    refine tendstoUniformlyOn_deriv_of_psiS ?_ ?_ ?_
    · filter_upwards [hcQ, hwf_src, hQA2_gt, hc.eventually (eventually_gt_atTop (0 : ℝ))] with n hcQn ⟨_, _, _, hT⟩ hQA hc0 u hu
      have han := Q.analytic hcQn hT.1
      have hmem : u ∈ psiDom (c n) :=
        Q.closedBall_subset_psiDom hc0 (closedBall_subset_closedBall (by linarith) hu)
      have hd := (han u hmem).differentiableAt
      dsimp [C] at hd
      rwa [psiTildeSrc_ofProblem] at hd
    · intro u _
      unfold normProfile
      exact (differentiable_airyExtremal u).const_mul _
    · have hsub : closedBall (0 : ℂ) (R₀ / betaTip) ⊆ closedBall (0 : ℂ) ((m₀ : ℝ) + 1) :=
        closedBall_subset_closedBall (by linarith)
      have h1 := (hderivS_lim m₀).mono hsub
      have heq_fn : (fun n s => deriv (fun z => ((betaTip : ℝ) : ℂ) * psiTilde prob (c n) (g n) (-((betaTip : ℝ) : ℂ) * z)) s) =
          (fun n => deriv (psiS (psiTildeSrc C.src) (c n) (g n))) := by
        funext n s
        have hps : psiS (psiTildeSrc C.src) (c n) (g n) =
            fun z => ((betaTip : ℝ) : ℂ) * psiTilde prob (c n) (g n) (-((betaTip : ℝ) : ℂ) * z) := by
          funext z; unfold psiS; dsimp [C]; rw [psiTildeSrc_ofProblem]
        rw [hps]
      have heq_lim : deriv (fun z => ((betaTip : ℝ) : ℂ) * normProfile airyExtremal (-((betaTip : ℝ) : ℂ) * z)) =
          deriv (normProfileS airyExtremal) := by
        rfl
      rw [heq_fn, heq_lim]
      exact h1
  -- Assemble all eventual properties
  have hκ_pos : 0 < gwSlopeKappa := gwSlopeKappa_pos
  have hder_ev : ∀ᶠ n in atTop, ∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
      (deriv (psiTilde prob (c n) (g n)) (x : ℂ)).re ≤ -gwSlopeKappa := by
    rw [Metric.tendstoUniformlyOn_iff] at hderiv_unif
    filter_upwards [hderiv_unif gwSlopeKappa hκ_pos] with n hn x hx
    have hx_mem : (x : ℂ) ∈ closedBall (0 : ℂ) R₀ := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have hd_le := quantC1DeltaStar_le
      have h1 : |x| ≤ |airyZero 1| + quantC1DeltaStar := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, neg_abs_le (airyZero 1), le_abs_self (airyZero 1)]
      dsimp [R₀]; linarith
    have hdist := hn (x : ℂ) hx_mem
    rw [dist_eq_norm] at hdist
    have hre : |(deriv (normProfile airyExtremal) (x : ℂ)).re -
        (deriv (psiTilde prob (c n) (g n)) (x : ℂ)).re| < gwSlopeKappa := by
      have h1 := Complex.abs_re_le_norm (deriv (normProfile airyExtremal) (x : ℂ) -
        deriv (psiTilde prob (c n) (g n)) (x : ℂ))
      rw [Complex.sub_re] at h1
      exact lt_of_le_of_lt h1 hdist
    have hlim_le := normProfile_airyExtremal_deriv_le hx
    have h2 : -(airyAi' (airyZero 1) ^ 2) / (4 * LStar) = -2 * gwSlopeKappa := by
      unfold gwSlopeKappa; ring
    rw [h2] at hlim_le
    linarith [(abs_lt.mp hre).1]
  have ht₁_pos : ∀ᶠ n in atTop, 0 < t₁ n := by
    have hlim_inf : Tendsto (fun n => xiBar * c n + (Aopt - 1) * (c n) ^ ((1 : ℝ) / 3)) atTop atTop := by
      have hdiv : Tendsto (fun n => (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc
      have hfac : Tendsto (fun n => xiBar + (Aopt - 1) * (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 xiBar) := by
        simpa using tendsto_const_nhds.add (hdiv.const_mul (Aopt - 1))
      have hpos_ξ : 0 < xiBar := by unfold xiBar; have := xiStar_pos; positivity
      refine Filter.tendsto_atTop.2 fun M => ?_
      filter_upwards [hfac.eventually (lt_mem_nhds (half_lt_self hpos_ξ)),
        hc.eventually (eventually_ge_atTop (max 1 (2 * M / xiBar)))] with n hf hcM
      have hc1 : 1 ≤ c n := (le_max_left _ _).trans hcM
      have hc0 : 0 < c n := by linarith
      have hrp : (c n) ^ ((1 : ℝ) / 3) = c n * (c n) ^ (-(2 / 3 : ℝ)) := by
        conv_lhs => rw [show (1 : ℝ) / 3 = 1 + -(2 / 3 : ℝ) by norm_num, Real.rpow_add hc0, Real.rpow_one]
      rw [hrp]
      have hmul : xiBar * c n + (Aopt - 1) * (c n * (c n) ^ (-(2 / 3 : ℝ))) =
          c n * (xiBar + (Aopt - 1) * (c n) ^ (-(2 / 3 : ℝ))) := by ring
      rw [hmul]
      have h2M : 2 * M / xiBar ≤ c n := (le_max_right _ _).trans hcM
      have hM : M ≤ (xiBar / 2) * c n := by
        have := mul_le_mul_of_nonneg_left h2M (by positivity : 0 ≤ xiBar / 2)
        have heq : xiBar / 2 * (2 * M / xiBar) = M := by field_simp [hpos_ξ.ne']
        linarith
      nlinarith
    filter_upwards [Metric.tendsto_nhds.mp hAtt 1 zero_lt_one,
      hlim_inf.eventually_gt_atTop 0, hc.eventually (eventually_gt_atTop (0 : ℝ))] with n hAtt_n hgt hc0
    rw [Real.dist_eq, abs_lt] at hAtt_n
    have hcp : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    have h1 := (lt_div_iff₀ hcp).mp (by linarith [hAtt_n.1] : Aopt - 1 < (t₁ n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3))
    linarith
  have hu₁_in := hu₁_band quantC1DeltaStar quantC1DeltaStar_pos (quantC1DeltaStar_le.trans (by norm_num))
  refine ⟨hu₁_lim, ?_⟩
  filter_upwards [hwf_src, hcQ, hA2_gt, hc.eventually (eventually_gt_atTop (0 : ℝ)),
    hu₁_in, ht₁_pos, hder_ev] with n ⟨_, _, _, hT⟩ hcQn hA2 hc0 ⟨hu1_ioo, hΔ_eq⟩ ht1_p hder_n
  have hu1_mem : u₁ n ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar) :=
    Ioo_subset_Icc_self hu1_ioo
  have hwf_t1_src : C.src.IsWeaklyFeasible (c n / 12) (t₁ n) (g n) :=
    isWeaklyFeasible_leastThreshold C hT
  have hwf_t1 : prob.IsWeaklyFeasible (c n / 12) (t₁ n) (g n) :=
    (ofProblem_isWeaklyFeasible_iff prob).mp hwf_t1_src
  have hM_pos : 0 < prob.cardyNorm (c n / 12) (g n) := by
    rw [← ofProblem_cardyNorm]
    exact Q.cardyNorm_pos hcQn hwf_t1_src
  have hu1_abs : |u₁ n| ≤ virasoroAC (c n) ^ 2 := by
    have hd_le := quantC1DeltaStar_le
    have h1 : |u₁ n| ≤ |airyZero 1| + quantC1DeltaStar := by
      rw [abs_le]; constructor <;> linarith [hu1_mem.1, hu1_mem.2, neg_abs_le (airyZero 1), le_abs_self (airyZero 1)]
    have : |u₁ n| ≤ R₀ := by dsimp [R₀]; linarith
    exact this.trans hA2.le
  have hg_zero : g n (t₁ n) = 0 :=
    leastThreshold_apply_eq_zero hwf_t1.1.cont hwf_t1.2.2.2 ht1_p
  have hpsi_zero : (psiTilde prob (c n) (g n) (u₁ n : ℂ)).re = 0 := by
    rw [psiTilde_re_ofReal prob hc0 hwf_t1.1 hu1_abs, hΔ_eq, hg_zero, zero_mul, mul_zero]
  have him_zero : ∀ x : ℝ, |x| ≤ virasoroAC (c n) ^ 2 → (psiTilde prob (c n) (g n) (x : ℂ)).im = 0 :=
    fun x hx => psiTilde_im_ofReal prob hc0 hwf_t1.1 hx
  have hre_nn : ∀ x : ℝ, |x| ≤ virasoroAC (c n) ^ 2 → x ≤ u₁ n →
      0 ≤ (psiTilde prob (c n) (g n) (x : ℂ)).re := by
    intro x hx hxu
    rw [psiTilde_re_ofReal prob hc0 hwf_t1.1 hx]
    have hΔ_ge : t₁ n ≤ virasoroDeltaChart (c n) x := by
      rw [← hΔ_eq]
      exact (virasoroDeltaChart_strictAnti hc0).antitoneOn (abs_le.mp hx) (abs_le.mp hu1_abs) hxu
    have hg_nn : 0 ≤ g n (virasoroDeltaChart (c n) x) := hwf_t1.2.2.2 _ hΔ_ge
    have hV_nn : 0 ≤ prob.cardyV (c n / 12) (virasoroDeltaChart (c n) x) := by
      have ha_shift : prob.totalShift ≤ c n / 12 := by
        have := Q.hcQ_prob_shift
        change prob.totalShift ≤ c n / 12
        have h1 : 24 * prob.totalShift ≤ c n := (Q.hcQ_prob_shift).trans hcQn
        linarith
      exact prob.cardyV_nonneg ha_shift (virasoroDeltaChart_pos hc0 hx).le
    have hd_neg : deriv (virasoroDeltaChart (c n)) x < 0 := by
      have h1 := virasoroDeltaChart_deriv_le hc0 (abs_le.mp hx)
      have h2 : 0 < (cStar / 2) * (c n) ^ (1 / 3 : ℝ) :=
        mul_pos (half_pos cStar_pos) (Real.rpow_pos_of_pos hc0 _)
      linarith
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hM_pos.le) (by linarith)) (mul_nonneg hg_nn hV_nn)
  exact ⟨hwf_t1, hM_pos, hu1_mem, hΔ_eq, hpsi_zero, hder_n, him_zero, hre_nn⟩

/-- Mean-value lower bound: if `Ψ̃` is holomorphic near `[a, b]` with `Im Ψ̃ = 0`, `Re Ψ̃(b) = 0`,
and `Re Ψ̃'(x) ≤ -κ` on `[a, b]`, then `κ * (b - a) ≤ Re Ψ̃(a)`. -/
lemma mvt_lower_of_deriv_le {f : ℂ → ℂ} {a b κ : ℝ} (hab : a ≤ b)
    (hdiff : ∀ x ∈ Icc a b, DifferentiableAt ℂ f (x : ℂ))
    (hder : ∀ x ∈ Icc a b, (deriv f (x : ℂ)).re ≤ -κ)
    (hb0 : (f (b : ℂ)).re = 0) :
    κ * (b - a) ≤ (f (a : ℂ)).re := by
  let φ : ℝ → ℝ := fun x => (f (x : ℂ)).re
  have hd : ∀ x ∈ Icc a b, HasDerivAt φ (deriv f (x : ℂ)).re x := fun x hx =>
    (hdiff x hx).hasDerivAt.real_of_complex
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [hb0]
  · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope φ (fun x => (deriv f (x : ℂ)).re) hlt
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hd x (Ioo_subset_Icc_self hx))
    have hξ_mem : ξ ∈ Icc a b := Ioo_subset_Icc_self hξ
    have hle : (deriv f (ξ : ℂ)).re ≤ -κ := hder ξ hξ_mem
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hmul : (φ b - φ a) ≤ -κ * (b - a) := by
      have : (φ b - φ a) / (b - a) ≤ -κ := hmv ▸ hle
      exact (div_le_iff₀ hba).mp this
    dsimp [φ] at hmul
    rw [hb0, zero_sub] at hmul
    linarith

/-- **Sign-free first-node lower bound (`generalWeight_nodes_lower`)**:
for any `prob`, any `phi` holomorphic on a neighbourhood of `|u| ≤ Rm`, real on `ℝ`,
close to the identity (`‖phi u - u‖ ≤ 1`, `‖deriv phi u - 1‖ ≤ 1/2`), and any good circle
`LowerGoodCircle N R` with `2 |a₁| ≤ R ≤ Rm`, if `φ_c(a₁) ∈ [a₁ - δ_*, u₁]` and `Ψ̃` satisfies the
`C¹` slope bound from `nearThreshold_psiTilde_c1`, then
`(1 / 4) * gwSlopeKappa * (u₁ - (phi c a₁).re) / Ai'(a₁)² ≤ lowerPNodes N (lowerH prob phi c g R)`. -/
theorem generalWeight_nodes_lower (prob : FixedWeightProblem) (phi : ℝ → ℂ → ℂ)
    {c Rm R u₁ : ℝ} {N : ℕ} {g : ℝ → ℝ}
    (hρ : ∃ ρ : ℝ, Rm < ρ ∧ DifferentiableOn ℂ (phi c) (ball 0 ρ))
    (him_phi : ∀ x : ℝ, |x| ≤ Rm → (phi c (x : ℂ)).im = 0)
    (hclose : ∀ u : ℂ, ‖u‖ ≤ Rm → ‖phi c u - u‖ ≤ 1 ∧ ‖deriv (phi c) u - 1‖ ≤ 1 / 2)
    (hA : Rm + 1 ≤ virasoroAC c ^ 2)
    (hdiff_psi : ∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
      DifferentiableAt ℂ (psiTilde prob c g) (x : ℂ))
    (hder_psi : ∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
      (deriv (psiTilde prob c g) (x : ℂ)).re ≤ -gwSlopeKappa)
    (hu₁_mem : u₁ ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar))
    (hpsi_u1 : (psiTilde prob c g (u₁ : ℂ)).re = 0)
    (hpsi_im : ∀ x : ℝ, |x| ≤ virasoroAC c ^ 2 → (psiTilde prob c g (x : ℂ)).im = 0)
    (hpsi_nn : ∀ x : ℝ, |x| ≤ virasoroAC c ^ 2 → x ≤ u₁ → 0 ≤ (psiTilde prob c g (x : ℂ)).re)
    (hphi_lo : airyZero 1 - quantC1DeltaStar ≤ (phi c (airyZero 1 : ℂ)).re)
    (hphi_hi : (phi c (airyZero 1 : ℂ)).re ≤ u₁)
    (hgood : ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ |airyZero n| < R))
    (hR : R ≤ Rm) (hRa : 2 * |airyZero 1| ≤ R) :
    (1 / 4) * gwSlopeKappa * (u₁ - (phi c (airyZero 1 : ℂ)).re) / airyAi' (airyZero 1) ^ 2 ≤
      lowerPNodes N (lowerH prob phi c g R) := by
  obtain ⟨ρ, hρR, hdiff⟩ := hρ
  have ha1 : airyZero 1 < 0 := airyZero_neg 1
  have hAi_pos : 0 < airyAi' (airyZero 1) ^ 2 := by have := airyAi'_first_pos; positivity
  have hN : 1 ≤ N := by
    rw [hgood 1 le_rfl]
    have := abs_pos.mpr ha1.ne
    linarith
  set φR : ℝ → ℝ := fun x => (phi c (x : ℂ)).re
  have hnorm : ∀ x : ℝ, |x| ≤ Rm → ‖(x : ℂ)‖ ≤ Rm := fun x hx => by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have hdiffAt : ∀ x : ℝ, |x| ≤ Rm → DifferentiableAt ℂ (phi c) (x : ℂ) := fun x hx =>
    hdiff.differentiableAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith))
  have hderiv : ∀ x : ℝ, |x| ≤ Rm → HasDerivAt φR (deriv (phi c) (x : ℂ)).re x := fun x hx =>
    (hdiffAt x hx).hasDerivAt.real_of_complex
  have hder_re : ∀ x : ℝ, |x| ≤ Rm → 1 / 2 ≤ (deriv (phi c) (x : ℂ)).re := fun x hx => by
    have h := (hclose (x : ℂ) (hnorm x hx)).2
    have h2 := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
    simp only [Complex.sub_re, Complex.one_re] at h2
    linarith
  have hmono : StrictMonoOn φR (Icc (-Rm) Rm) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hderiv x (abs_le.mpr hx)).continuousAt.continuousWithinAt)
      (fun x hx => ?_)
    have hx' : x ∈ Icc (-Rm) Rm := interior_subset hx
    rw [(hderiv x (abs_le.mpr hx')).deriv]
    linarith [hder_re x (abs_le.mpr hx')]
  have hphi_eq : ∀ x : ℝ, |x| ≤ Rm → phi c (x : ℂ) = ((φR x : ℝ) : ℂ) := fun x hx =>
    Complex.ext (by simp [φR]) (by simp [him_phi x hx])
  have hφA : ∀ x : ℝ, |x| ≤ Rm → |φR x| ≤ virasoroAC c ^ 2 := fun x hx => by
    have h1 := (hclose (x : ℂ) (hnorm x hx)).1
    have h2 : |φR x - x| ≤ 1 := by
      have := (Complex.abs_re_le_norm (phi c (x : ℂ) - x)).trans h1
      simpa [φR] using this
    have h3 : |φR x| ≤ |x| + 1 := by
      calc |φR x| = |(φR x - x) + x| := by ring_nf
        _ ≤ |φR x - x| + |x| := abs_add_le _ _
        _ ≤ |x| + 1 := by linarith
    linarith
  have hFre : ∀ x : ℝ, |x| ≤ Rm →
      (lowerF prob phi c g (x : ℂ)).re =
        (psiTilde prob c g ((φR x : ℝ) : ℂ)).re * (deriv (phi c) (x : ℂ)).re := fun x hx => by
    unfold lowerF
    rw [hphi_eq x hx, Complex.mul_re, hpsi_im _ (hφA x hx), zero_mul, sub_zero]
  have han : ∀ n : ℕ, 1 ≤ n → n ≤ N → |airyZero n| ≤ Rm := fun n hn hnN =>
    ((hgood n hn).mp hnN).le.trans hR
  have hma : ∀ n : ℕ, 1 ≤ n → n ≤ N → airyZero n ∈ Icc (-Rm) Rm := fun n hn hnN =>
    abs_le.mp (han n hn hnN)
  -- Nonnegativity at all nodes `n ∈ [2, N]`
  have hfn : ∀ n : ℕ, 2 ≤ n → n ≤ N → 0 ≤ (lowerF prob phi c g (airyZero n : ℂ)).re := by
    intro n hn hnN
    have hxn := han n (by omega) hnN
    rw [hFre _ hxn]
    have hle : φR (airyZero n) ≤ φR (airyZero 1) :=
      hmono.monotoneOn (hma n (by omega) hnN) (hma 1 le_rfl hN)
        (airyZero_lt_of_lt le_rfl (by omega : 1 < n)).le
    have hle2 : φR (airyZero n) ≤ u₁ := hle.trans hphi_hi
    exact mul_nonneg (hpsi_nn _ (hφA _ hxn) hle2) (by linarith [hder_re _ hxn])
  -- Lower bound at the first node via MVT on `[φR a₁, u₁]`
  have hsub_icc : Icc (φR (airyZero 1)) u₁ ⊆ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar) :=
    fun x hx => ⟨hphi_lo.trans hx.1, hx.2.trans hu₁_mem.2⟩
  have hmvt : gwSlopeKappa * (u₁ - φR (airyZero 1)) ≤ (psiTilde prob c g ((φR (airyZero 1) : ℝ) : ℂ)).re :=
    mvt_lower_of_deriv_le hphi_hi (fun x hx => hdiff_psi x (hsub_icc hx))
      (fun x hx => hder_psi x (hsub_icc hx)) hpsi_u1
  have hx1 := han 1 le_rfl hN
  have hf1 : (1 / 2) * gwSlopeKappa * (u₁ - φR (airyZero 1)) ≤
      (lowerF prob phi c g (airyZero 1 : ℂ)).re := by
    rw [hFre _ hx1]
    have hpos : 0 ≤ gwSlopeKappa * (u₁ - φR (airyZero 1)) :=
      mul_nonneg gwSlopeKappa_pos.le (sub_nonneg.mpr hphi_hi)
    nlinarith [hder_re _ hx1]
  have hW : 1 / 2 ≤ lowerW6 R (airyZero 1) := by
    unfold lowerW6
    have hR0 : 0 < R := lt_of_lt_of_le (by have := abs_pos.mpr ha1.ne; linarith) hRa
    have habs : |airyZero 1 / R| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0]; linarith
    have hpow : (airyZero 1 / R) ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := by
      have h1 : |(airyZero 1 / R) ^ 12| = |airyZero 1 / R| ^ 12 := abs_pow _ 12
      have h2 := pow_le_pow_left₀ (abs_nonneg _) habs 12
      exact (le_abs_self _).trans (h1 ▸ h2)
    have h12 : (1 / 2 : ℝ) ^ 12 ≤ 1 / 10 := by norm_num
    nlinarith
  -- Sum over `1 ≤ n ≤ N`
  unfold lowerPNodes
  have h1 : (1 / 4) * gwSlopeKappa * (u₁ - φR (airyZero 1)) / airyAi' (airyZero 1) ^ 2 ≤
      lowerH prob phi c g R (airyZero 1) / airyAi' (airyZero 1) ^ 2 := by
    apply div_le_div_of_nonneg_right _ hAi_pos.le
    unfold lowerH
    have hL : 0 ≤ (1 / 2) * gwSlopeKappa * (u₁ - φR (airyZero 1)) :=
      mul_nonneg (mul_nonneg (by norm_num) gwSlopeKappa_pos.le) (sub_nonneg.mpr hphi_hi)
    nlinarith [mul_le_mul hW hf1 hL (sq_nonneg _)]
  refine h1.trans (Finset.single_le_sum
    (f := fun n => lowerH prob phi c g R (airyZero n) / airyAi' (airyZero n) ^ 2)
    (fun n hn => ?_) (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
  apply div_nonneg _ (sq_nonneg _)
  unfold lowerH
  by_cases h1n : n = 1
  · subst h1n
    have hL : 0 ≤ (1 / 2) * gwSlopeKappa * (u₁ - φR (airyZero 1)) :=
      mul_nonneg (mul_nonneg (by norm_num) gwSlopeKappa_pos.le) (sub_nonneg.mpr hphi_hi)
    exact mul_nonneg (sq_nonneg _) (hL.trans hf1)
  · exact mul_nonneg (sq_nonneg _) (hfn n (by omega) hnN)

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.nearThreshold_psiTilde_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.nearThreshold_psiTilde_c1

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_nodes_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_nodes_lower
