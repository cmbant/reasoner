module

public import FormalResearch.ModularBootstrap.Rigidity.QuantRigidityRatesAux
public import FormalResearch.ModularBootstrap.Duality.Primal.OneLevelClusters
public import FormalResearch.ModularBootstrap.Duality.Primal.Attainment
public import FormalResearch.ModularBootstrap.Mixtures.O1Lower

/-!
# Quantitative Rigidity Rates (`rig:R` and `sr:single-level`(a))

Paper sources:
* `CFT/modular_bootstrap/paper/rigidity.tex` (Theorem R, `rig:R`: quantitative profile,
  derivative, `L¹(ℝ)`, vacuum, and zero-location rates `(R1)`–`(R3)` under `Att` at fixed `(w, Q)`
  in setting `(H_w)`).
* `CFT/modular_bootstrap/paper/spectral_rigidity.tex` (Corollary `sr:single-level`(a);
  `CFT/modular_bootstrap/paper/dual_spectrum_limit.tex`, `dsl:hb-clusters` /
  `dsl:one-level-clusters`: quantitative Airy-coordinate position rates of the canonical
  one-level cluster locations `t_k^*`).

## Main declarations
* `rig_R_rates` (`rig:R`): for every `prob : FixedWeightProblem` and every family of weakly
  feasible tests `g` along `c' → ∞` satisfying `Att`, with the paper's exact error parameter
  `E = c'^{-1/3} log c' + |s₁(c') - s₁^*|`:
  - `(R1)` uniform error `O_{R₀, k}(E^{1/6})` for `iteratedDeriv k (Φ_c') - iteratedDeriv k Φ_*`
    on `closedBall 0 R₀` for every radius `R₀ > 0` and derivative order `k : ℕ`;
  - `(R2)` global `L¹(ℝ)` rate `‖phiExt - Φ_*‖₁ = O(E^{1/6})` and normalised vacuum rate
    `γ = g_vac / (2π M[g]) = O(E^{1/6})`;
  - `(R3)` for each fixed `n ≥ 2`, isolating disc `ball s_n r₀` with Rouché zero count `2`,
    general zero-location rate `O_n(E^{1/12})`, complex double-zero rate `O_n(E^{1/6})`, and
    automatic real-double-zero rate `O_n(E^{1/6})` with exact real `g`-zero correspondence.
* `sr_single_level_position_rate` (`sr:single-level`(a)): at the exact scope of
  `FixedWeight.one_level_clusters`, the canonical one-level Airy cluster positions `tStar` obey
  `uAiry (c n) (tStar ⟨0, hK⟩ n) = airyZero 1 + O((c n)^{-1/3})` at `k = 1` and
  `uAiry (c n) (tStar k n) = airyNode k.1 + O_k((c n)^{-1/18} (log (c n))^{1/6})` for `2 ≤ k ≤ K`
  (`1 ≤ k.1`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Blowup
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.TipFront
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.Special
open FormalResearch.ArgPrinciple

/-! ### Section 1: Quantitative Theorem R (`rig:R`, `(R1)`–`(R3)`) -/

/-- **Quantitative Theorem R (`rig:R`, `(R1)`–`(R3)`)**
(`CFT/modular_bootstrap/paper/rigidity.tex`):
For every `prob : FixedWeightProblem` (setting `(H_w)`, including `m = 0`, `Q ≡ 1`) and every
asymptotic family of weakly feasible tests `g` along `c' → ∞` satisfying `Att`, write
`E_j := (c' j)^{-1/3} log (c' j) + |s₁(c' j) - s₁^*|` with `s₁^* = s1 = |a₁| / β`:
* `s₁(c' j) → s₁^*`, `0 < E_j` eventually, and `E_j → 0`;
* **(R1)** for every radius `R₀ > 0` and every derivative order `k : ℕ`,
  `sup_{‖z‖ ≤ R₀} ‖(Φ_{c' j})^{(k)}(z) - Φ_*^{(k)}(z)‖ = O_{R₀, k}(E_j^{1/6})`;
* **(R2)** `∫_ℝ ‖phiExt_j(s) - Φ_*(s)‖ ds = O(E_j^{1/6})` and
  `0 ≤ γ_j = g_vac(g_j) / (2π M[g_j]) = O(E_j^{1/6})`;
* **(R3)** for each fixed `n ≥ 2`, there exist `r₀ > 0` and `C > 0` such that:
  - for every `0 < r ≤ r₀`, eventually `Φ_{c' j}` is nonzero on `sphere s_n r` and has
    `zeroCount (Φ_{c' j}) s_n r = 2`;
  - every zero `z ∈ ball s_n r₀` of `Φ_{c' j}` satisfies `‖z - s_n‖ ≤ C E_j^{1/12}`;
  - every double zero `ζ ∈ ball s_n r₀` (`Φ_{c' j} ζ = (Φ_{c' j})' ζ = 0`) satisfies
    `‖ζ - s_n‖ ≤ C E_j^{1/6}`;
  - every real point `x` with `|x - s_n| < r₀` satisfies
    `Φ_{c' j}(x) = 0 ↔ g_j(tipTReal (c' j) x) = 0`, and any such real zero automatically has
    `(Φ_{c' j})'(x) = 0` and `|x - s_n| ≤ C E_j^{1/6}`. -/
theorem rig_R_rates (prob : FixedWeightProblem)
    {ι : Type*} {p : Filter ι}
    {c' : ι → ℝ} (hc' : Tendsto c' p atTop) (g : ι → ℝ → ℝ)
    (hg : ∀ᶠ j in p, ∃ T : ℝ, prob.IsWeaklyFeasible (c' j / 12) T (g j))
    (hAtt : Att (blowupFamilyPackage_of_concrete_tests_general prob hc' g hg)) :
    let R := rigidityFamilyPackage_of_concrete_tests_general prob hc' g hg
    let E : ι → ℝ := fun j => (c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j) + |R.s₁ j - s1|
    (Tendsto R.s₁ p (nhds s1) ∧ (∀ᶠ j in p, 0 < E j) ∧ Tendsto E p (nhds 0)) ∧
    (∀ R₀ : ℝ, 0 < R₀ → ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ j in p, ∀ z ∈ closedBall (0 : ℂ) R₀,
        ‖iteratedDeriv k (R.Φ j) z - iteratedDeriv k phiStar z‖ ≤
          C * (E j) ^ (1 / 6 : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ j in p,
      (∫ s : ℝ, ‖phiExt R j s - phiStar (s : ℂ)‖) ≤ C * (E j) ^ (1 / 6 : ℝ) ∧
      0 ≤ R.γ j ∧ |R.γ j| ≤ C * (E j) ^ (1 / 6 : ℝ)) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ (r₀ C : ℝ), 0 < r₀ ∧ 0 < C ∧
      (∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ j in p,
        (∀ z ∈ sphere (sNode n : ℂ) r, R.Φ j z ≠ 0) ∧
        zeroCount (R.Φ j) (sNode n : ℂ) r = 2) ∧
      (∀ᶠ j in p,
        (∀ z ∈ ball (sNode n : ℂ) r₀, R.Φ j z = 0 →
          ‖z - (sNode n : ℂ)‖ ≤ C * (E j) ^ (1 / 12 : ℝ)) ∧
        (∀ ζ ∈ ball (sNode n : ℂ) r₀, R.Φ j ζ = 0 → deriv (R.Φ j) ζ = 0 →
          ‖ζ - (sNode n : ℂ)‖ ≤ C * (E j) ^ (1 / 6 : ℝ)) ∧
        (∀ x : ℝ, |x - sNode n| < r₀ →
          (R.Φ j (x : ℂ) = 0 ↔ g j (tipTReal (c' j) x) = 0) ∧
          (R.Φ j (x : ℂ) = 0 →
            deriv (R.Φ j) (x : ℂ) = 0 ∧ |x - sNode n| ≤ C * (E j) ^ (1 / 6 : ℝ))))) := by
  intro R E
  obtain ⟨D⟩ := UniformPropositionPData.of_problem prob
  obtain ⟨⟨c₀_bl, ε₀_bl, C_glob, hc₀_bl, hε₀_bl, hCglob_pos, hglob_bl⟩, hloc_bl⟩ :=
    airy_blnorm_s_quant D
  let K_E : ℝ := max 1 betaTip
  have hKE_pos : 0 < K_E := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKE_sixth_pos : 0 < K_E ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hKE_pos _
  -- Setup: `s₁ → s1`, `0 < E` eventually, `E → 0`, and comparison with `quantBlnormEps`.
  have hs₁_lim : Tendsto R.s₁ p (nhds s1) := att_tendsto_s1 R.toBlowupFamilyPackage hAtt
  have hlog_lim : Tendsto (fun j => (c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j)) p (nhds 0) :=
    tendsto_rpow_neg_third_mul_log.comp hc'
  have habs_lim : Tendsto (fun j => |R.s₁ j - s1|) p (nhds 0) := by
    have hsub : Tendsto (fun j => R.s₁ j - s1) p (nhds 0) := by
      simpa only [sub_self] using hs₁_lim.sub_const s1
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hsub
  have hE_lim : Tendsto E p (nhds 0) := by
    simpa only [add_zero] using hlog_lim.add habs_lim
  have hE_pos : ∀ᶠ j in p, 0 < E j := by
    filter_upwards [hc'.eventually (eventually_ge_atTop (Real.exp 1))] with j hcj
    have hcp : 0 < c' j := lt_of_lt_of_le (Real.exp_pos 1) hcj
    have hlg : 1 ≤ Real.log (c' j) := by
      have h1 := Real.log_le_log (Real.exp_pos 1) hcj
      rwa [Real.log_exp] at h1
    have ht1 : 0 < (c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j) :=
      mul_pos (Real.rpow_pos_of_pos hcp _) (lt_of_lt_of_le zero_lt_one hlg)
    have ht2 : 0 ≤ |R.s₁ j - s1| := abs_nonneg _
    dsimp [E]
    linarith only [ht1, ht2]
  have h_setup_ev : ∀ᶠ j in p,
      0 < c' j ∧
      24 * prob.totalShift ≤ c' j ∧
      IsSlackFeasible prob (c' j / 12) (leastThreshold (g j)) 0 (g j) ∧
      0 ≤ R.γ j ∧
      |R.γ j| =
        |(prob.cardyNorm (c' j / 12) (g j))⁻¹ *
          ∫ t in Ioi (0 : ℝ), g j t * prob.cardyV (c' j / 12) t| ∧
      0 < quantBlnormEps (c' j) (leastThreshold (g j)) 0 ∧
      quantBlnormEps (c' j) (leastThreshold (g j)) 0 ≤ K_E * E j ∧
      (quantBlnormEps (c' j) (leastThreshold (g j)) 0) ^ (1 / 6 : ℝ) ≤
        K_E ^ (1 / 6 : ℝ) * (E j) ^ (1 / 6 : ℝ) := by
    filter_upwards [hc'.eventually (eventually_ge_atTop (max (Real.exp 1) (24 * prob.totalShift))),
      hg] with j hcj ⟨T, hwf⟩
    have hc_exp : Real.exp 1 ≤ c' j := (le_max_left _ _).trans hcj
    have hc_pos : 0 < c' j := lt_of_lt_of_le (Real.exp_pos 1) hc_exp
    have hc_sh : 24 * prob.totalShift ≤ c' j := (le_max_right _ _).trans hcj
    obtain ⟨hsf, hγ_nn, hγ_abs⟩ := isSlackFeasible_zero_of_isWeaklyFeasible hc_sh hwf
    obtain ⟨_, hqb_pos, hqb_le⟩ := quantBlnormEps_zero_le_rigError (t := leastThreshold (g j)) hc_exp
    have hEj_nn : 0 ≤ E j := by
      have h1 : 0 ≤ K_E * E j := hqb_pos.le.trans hqb_le
      nlinarith only [h1, hKE_pos]
    have hqb_sixth : (quantBlnormEps (c' j) (leastThreshold (g j)) 0) ^ (1 / 6 : ℝ) ≤
        K_E ^ (1 / 6 : ℝ) * (E j) ^ (1 / 6 : ℝ) :=
      (Real.rpow_le_rpow hqb_pos.le hqb_le (by norm_num)).trans_eq
        (Real.mul_rpow hKE_pos.le hEj_nn)
    exact ⟨hc_pos, hc_sh, hsf, hγ_nn, hγ_abs, hqb_pos, hqb_le, hqb_sixth⟩
  -- Clause (R1): compact uniform rate on any `closedBall 0 R₀` for every derivative order `k`
  have hR1_all : ∀ R₀ : ℝ, 0 < R₀ → ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ j in p, ∀ z ∈ closedBall (0 : ℂ) R₀,
        ‖iteratedDeriv k (R.Φ j) z - iteratedDeriv k phiStar z‖ ≤
          C * (E j) ^ (1 / 6 : ℝ) := by
    intro R₀ hR₀ k
    obtain ⟨c_R, ε_R, C_R, _, hεR_pos, hCR_pos, hR_bl⟩ := hloc_bl hR₀
    let C_k : ℝ := (k.factorial : ℝ) * C_R * K_E ^ (1 / 6 : ℝ)
    have hCk_pos : 0 < C_k := by
      have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      dsimp [C_k]; positivity
    have hE_small : ∀ᶠ j in p, E j < ε_R / K_E :=
      hE_lim.eventually (eventually_lt_nhds (div_pos hεR_pos hKE_pos))
    refine ⟨C_k, hCk_pos, ?_⟩
    filter_upwards [hc'.eventually (eventually_ge_atTop c_R),
      R.holo_balls (R₀ + 1), h_setup_ev, hE_small] with
      j hcj_R hholo_j ⟨_, _, hsf, _, _, _, hqb_le, hqb_sixth⟩ hEj_lt z hz
    have hqb_lt : quantBlnormEps (c' j) (leastThreshold (g j)) 0 ≤ ε_R := by
      have h1 : K_E * E j < ε_R := (lt_div_iff₀' hKE_pos).mp hEj_lt
      linarith only [hqb_le, h1]
    have hdk := (hR_bl hcj_R le_rfl hsf hqb_lt z hz).2.2 k
    have hz_ball : z ∈ ball (0 : ℂ) (R₀ + 1) := by
      rw [mem_ball_zero_iff]
      have hzn : ‖z‖ ≤ R₀ := mem_closedBall_zero_iff.mp hz
      linarith only [hzn]
    have hcd1 : ContDiffAt ℂ k (R.Φ j) z :=
      (hholo_j.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz_ball)
    have hcd2 : ContDiffAt ℂ k phiStar z :=
      (differentiable_phiStar_all.analyticAt z).contDiffAt
    have hsub_eq : iteratedDeriv k (fun w => R.Φ j w - phiStar w) z =
        iteratedDeriv k (R.Φ j) z - iteratedDeriv k phiStar z :=
      iteratedDeriv_fun_sub hcd1 hcd2
    dsimp [R, rigidityFamilyPackage_of_concrete_tests_general,
      blowupFamilyPackage_of_concrete_tests_general] at hsub_eq ⊢
    rw [← hsub_eq]
    have hfac_nn : 0 ≤ (k.factorial : ℝ) * C_R := by positivity
    calc ‖iteratedDeriv k (fun w => tipRescaleW prob (c' j) (g j) w - phiStar w) z‖
        ≤ (k.factorial : ℝ) * C_R *
            (quantBlnormEps (c' j) (leastThreshold (g j)) 0) ^ (1 / 6 : ℝ) := hdk
      _ ≤ (k.factorial : ℝ) * C_R * (K_E ^ (1 / 6 : ℝ) * (E j) ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hqb_sixth hfac_nn
      _ = C_k * (E j) ^ (1 / 6 : ℝ) := by dsimp [C_k]; ring
  refine ⟨⟨hs₁_lim, hE_pos, hE_lim⟩, hR1_all, ?_, ?_⟩
  · -- Clause (R2): global `L¹(ℝ)` rate and vacuum rate `γ`
    let C₂ : ℝ := C_glob * K_E ^ (1 / 6 : ℝ)
    have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
    have hE_small : ∀ᶠ j in p, E j < ε₀_bl / K_E :=
      hE_lim.eventually (eventually_lt_nhds (div_pos hε₀_bl hKE_pos))
    refine ⟨C₂, hC₂_pos, ?_⟩
    filter_upwards [hc'.eventually (eventually_ge_atTop c₀_bl), h_setup_ev, hE_small] with
      j hcj_0 ⟨_, _, hsf, hγ_nn, hγ_abs, _, hqb_le, hqb_sixth⟩ hEj_lt
    have hqb_lt : quantBlnormEps (c' j) (leastThreshold (g j)) 0 ≤ ε₀_bl := by
      have h1 : K_E * E j < ε₀_bl := (lt_div_iff₀' hKE_pos).mp hEj_lt
      linarith only [hqb_le, h1]
    obtain ⟨hl1, hvac⟩ := hglob_bl hcj_0 le_rfl hsf hqb_lt
    have hphiExt_eq : phiExt R j =
        (Ioi (tipSMin (c' j))).indicator (fun t : ℝ => tipRescaleW prob (c' j) (g j) (t : ℂ)) :=
      rfl
    refine ⟨?_, hγ_nn, ?_⟩
    · rw [hphiExt_eq]
      exact (hl1.trans (mul_le_mul_of_nonneg_left hqb_sixth hCglob_pos.le)).trans_eq
        (by dsimp [C₂]; ring)
    · rw [hγ_abs]
      exact (hvac.trans (mul_le_mul_of_nonneg_left hqb_sixth hCglob_pos.le)).trans_eq
        (by dsimp [C₂]; ring)
  · -- Clause (R3): isolating discs, Rouché count 2, `O_n(E^{1/12})` and real/double `O_n(E^{1/6})`
    intro n hn
    obtain ⟨κ, r₁, hκ_pos, hr₁_pos, hfam⟩ :=
      rate_R3_of_order (differentiable_phiStar_all.analyticAt (sNode n : ℂ))
        (analyticOrderAt_phiStar_sNode hn)
    have hgap_pos : 0 < sNode n - s1 := sub_pos.mpr (s1_lt_sNode hn)
    let r₀ : ℝ := min (r₁ / 3) ((sNode n - s1) / 3)
    have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
    have hr₀_lt_half : r₀ < r₁ / 2 :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith only [hr₁_pos])
    have hr₀_lt_r₁ : r₀ < r₁ :=
      lt_of_lt_of_le hr₀_lt_half (by linarith only [hr₁_pos])
    let R_big : ℝ := |sNode n| + r₁ + 1
    have hRbig_pos : 0 < R_big := by
      have ha : 0 ≤ |sNode n| := abs_nonneg _
      dsimp [R_big]; linarith only [ha, hr₁_pos]
    obtain ⟨C₀, hC₀_pos, hC₀_ev⟩ := hR1_all R_big hRbig_pos 0
    have hball_sub_cl : ball (sNode n : ℂ) r₁ ⊆ closedBall (0 : ℂ) R_big := by
      intro z hz
      rw [mem_closedBall_zero_iff]
      have hzd : ‖z - (sNode n : ℂ)‖ < r₁ := by simpa only [mem_ball, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - (sNode n : ℂ)‖ + ‖(sNode n : ℂ)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - (sNode n : ℂ)) (sNode n : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      dsimp [R_big]
      linarith only [htri, hzd]
    have hball_sub_open : ball (sNode n : ℂ) r₁ ⊆ ball (0 : ℂ) (R_big + 1) :=
      hball_sub_cl.trans (closedBall_subset_ball (by linarith only))
    have hdiff_r1 : ∀ᶠ j in p, DifferentiableOn ℂ (R.Φ j) (ball (sNode n : ℂ) r₁) :=
      (R.holo_balls (R_big + 1)).mono fun _ hd => hd.mono hball_sub_open
    have hrate_r1 : ∀ᶠ j in p, ∀ z ∈ ball (sNode n : ℂ) r₁,
        ‖R.Φ j z - phiStar z‖ ≤ C₀ * (E j) ^ (1 / 6 : ℝ) := by
      filter_upwards [hC₀_ev] with j hj z hz
      simpa only [iteratedDeriv_zero] using hj z (hball_sub_cl hz)
    obtain ⟨⟨C, hC_pos, hloc_ev⟩, hrouche⟩ :=
      hfam hC₀_pos.le hE_pos hE_lim hdiff_r1 hrate_r1
    refine ⟨r₀, C, hr₀_pos, hC_pos, fun r hr hr_le => ?_, ?_⟩
    · exact hrouche r hr (lt_of_le_of_lt hr_le hr₀_lt_r₁)
    · have hs₁_near : ∀ᶠ j in p, R.s₁ j < s1 + (sNode n - s1) / 3 :=
        hs₁_lim.eventually (eventually_lt_nhds (by linarith only [hgap_pos]))
      have hε_small : ∀ᶠ j in p, tipEps (c' j) * R_big < xiStar / 2 := by
        have h0 : Tendsto (fun j => tipEps (c' j) * R_big) p (nhds 0) := by
          have hn23 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc'
          simpa only [Function.comp_def, tipEps, zero_mul] using hn23.mul_const R_big
        exact h0.eventually (eventually_lt_nhds (half_pos xiStar_pos))
      filter_upwards [hloc_ev, hdiff_r1, R.nonneg_tail, h_setup_ev, hs₁_near, hε_small] with
        j ⟨hz_12, hdz_6⟩ hdj hnn_j ⟨hc_pos, hc_sh, hsf, _⟩ hs₁_j hε_j
      have hball_r0_r1 : ball (sNode n : ℂ) r₀ ⊆ ball (sNode n : ℂ) r₁ :=
        ball_subset_ball hr₀_lt_r₁.le
      refine ⟨fun z hz h0 => hz_12 z (hball_r0_r1 hz) h0,
        fun ζ hζ _ hd0 => hdz_6 ζ (by
          have h1 : ‖ζ - (sNode n : ℂ)‖ < r₀ := by simpa only [mem_ball, dist_eq_norm] using hζ
          linarith only [h1, hr₀_lt_half]) hd0,
        fun x hx => ?_⟩
      have hx_ball_r0 : (x : ℂ) ∈ ball (sNode n : ℂ) r₀ := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hx
      have hx_abs : |x| ≤ R_big := by
        have h1 : (x : ℂ) ∈ closedBall (0 : ℂ) R_big :=
          hball_sub_cl (hball_r0_r1 hx_ball_r0)
        simpa only [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] using h1
      have hb_pos : 0 < tipBReal (c' j) x := by
        unfold tipBReal
        have hεp : 0 < tipEps (c' j) := tipEps_pos hc_pos
        have hm1 : |tipEps (c' j) * x| ≤ tipEps (c' j) * R_big := by
          rw [abs_mul, abs_of_pos hεp]
          exact mul_le_mul_of_nonneg_left hx_abs hεp.le
        have hm2 := neg_abs_le (tipEps (c' j) * x)
        have hxi := xiStar_pos
        linarith only [hm1, hm2, hε_j, hxi]
      have hiff : R.Φ j (x : ℂ) = 0 ↔ g j (tipTReal (c' j) x) = 0 :=
        tipRescaleW_real_eq_zero_iff hc_pos hc_sh hsf.1 hsf.2.1 hb_pos
      refine ⟨hiff, fun h0 => ?_⟩
      have hdiff_x : DifferentiableAt ℂ (R.Φ j) (x : ℂ) :=
        hdj.differentiableAt (isOpen_ball.mem_nhds (hball_r0_r1 hx_ball_r0))
      have hreal_ev : ∀ᶠ y : ℝ in 𝓝 x, (R.Φ j (y : ℂ)).im = 0 :=
        Eventually.of_forall fun y => tipRescaleW_im_eq_zero hc_pos hsf.1 y
      have hx_gt_s1 : R.s₁ j < x := by
        have h1 : -(r₀ : ℝ) < x - sNode n := (abs_lt.mp hx).1
        have h2 : r₀ ≤ (sNode n - s1) / 3 := min_le_right _ _
        linarith only [hs₁_j, h1, h2, hgap_pos]
      have hnn_ev : ∀ᶠ y : ℝ in 𝓝 x, 0 ≤ (R.Φ j (y : ℂ)).re := by
        filter_upwards [Ioi_mem_nhds hx_gt_s1] with y hy
        exact hnn_j y (mem_Ioi.mp hy).le
      have hderiv0 : deriv (R.Φ j) (x : ℂ) = 0 :=
        deriv_eq_zero_of_real_zero_nonneg hdiff_x hreal_ev hnn_ev h0
      have hnorm_le : ‖(x : ℂ) - (sNode n : ℂ)‖ ≤ C * (E j) ^ (1 / 6 : ℝ) :=
        hdz_6 (x : ℂ) (by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          linarith only [hx, hr₀_lt_half]) hderiv0
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm_le
      exact ⟨hderiv0, hnorm_le⟩

/-! ### Section 2: Position Rates of `sr:single-level`(a) (`OneLevelClusters`) -/

/-- Position rates for any cluster family `tStar : Fin K → ℕ → ℝ` satisfying the weak-extremal
zero and terminal-point properties of `FixedWeight.one_level_clusters`, proved directly from
`rig_R_rates`, `theorem_primal`, `fixedWeight_T_V_sub_TStar_bounded`, and
`fixedWeight_weak_lower`. -/
theorem one_level_clusters_position_rate_of_zeros (prob : FixedWeightProblem)
    (K : ℕ) (hK : 1 ≤ K) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (tStar : Fin K → ℕ → ℝ)
    (hu_tend : ∀ k : Fin K, Tendsto (fun n => uAiry (c n) (tStar k n)) atTop (𝓝 (airyNode k.1)))
    (ht_base : ∀ᶠ n in atTop,
      tStar ⟨0, hK⟩ n = prob.T_V (c n) ∧ ∀ k : Fin K, 0 < tStar k n)
    (ht_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsWeakExtremal prob (c n) ∅ (prob.T_V (c n)) gs →
      ∀ k : Fin K, gs (tStar k n) = 0) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n in atTop,
      |uAiry (c n) (tStar ⟨0, hK⟩ n) - airyZero 1| ≤
        C₁ * (c n) ^ (-(1 / 3 : ℝ))) ∧
    (∀ k : Fin K, 1 ≤ k.1 → ∃ C_k : ℝ, 0 < C_k ∧ ∀ᶠ n in atTop,
      |uAiry (c n) (tStar k n) - airyNode k.1| ≤
        C_k * (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ)) := by
  classical
  obtain ⟨c_tv, B_tv, _, hBtv_pos, htv_bd⟩ := fixedWeight_T_V_sub_TStar_bounded prob
  -- Part 1 (`k = 1`, i.e. `⟨0, hK⟩`): `|uAiry (c n) (tStar 0 n) - airyZero 1| = O((c n)^{-1/3})`
  obtain ⟨c_u0, C₁, _, hC₁_pos, hu0_bd⟩ := uAiry_sub_airyZero_one_le_of_sub_TStar_le hBtv_pos
  have h_rate1 : ∀ᶠ n in atTop,
      |uAiry (c n) (tStar ⟨0, hK⟩ n) - airyZero 1| ≤ C₁ * (c n) ^ (-(1 / 3 : ℝ)) := by
    filter_upwards [hc.eventually (eventually_ge_atTop (max c_tv c_u0)), ht_base] with
      n hcn ⟨ht0_eq, _⟩
    rw [ht0_eq]
    exact hu0_bd ((le_max_right _ _).trans hcn) (htv_bd ((le_max_left _ _).trans hcn))
  refine ⟨⟨C₁, hC₁_pos, h_rate1⟩, fun k hk1 => ?_⟩
  -- Part 2 (`2 ≤ k + 1 ≤ K`, i.e. `1 ≤ k.1`): construct primal weak-extremal family `gs`
  let gs : ℕ → ℝ → ℝ := fun n =>
    if h : 0 < c n ∧ 12 * prob.totalShift ≤ c n then
      (theorem_primal (prob := prob) h.1 h.2 (F := ∅) isCompact_empty (empty_subset _)).2.choose
    else fun _ => 0
  have hgs_spec : ∀ᶠ n in atTop,
      0 < prob.T_V (c n) ∧
      IsWeakExtremal prob (c n) ∅ (prob.T_V (c n)) (gs n) ∧
      prob.IsWeaklyFeasible (c n / 12) (prob.T_V (c n)) (gs n) := by
    filter_upwards [hc.eventually (eventually_ge_atTop (max 1 (24 * prob.totalShift)))] with n hcn
    have hc_pos : 0 < c n := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hcn)
    have hc_sh12 : 12 * prob.totalShift ≤ c n := by
      have h24 : 24 * prob.totalShift ≤ c n := (le_max_right _ _).trans hcn
      have hnn := prob.totalShift_nonneg
      linarith only [h24, hnn]
    have hcond : 0 < c n ∧ 12 * prob.totalShift ≤ c n := ⟨hc_pos, hc_sh12⟩
    have hpr := theorem_primal (prob := prob) hc_pos hc_sh12 (F := ∅) isCompact_empty (empty_subset _)
    have hgs_eq : gs n = hpr.2.choose := dite_eq_left hcond
    obtain ⟨⟨htc, hM1, hvac, hnn, _, hne0, _⟩, _⟩ := hpr.2.choose_spec
    have htc' : TestClass prob (c n / 12) (gs n) := by rwa [hgs_eq]
    have hM1' : prob.cardyNorm (c n / 12) (gs n) = 1 := by rwa [hgs_eq]
    have hvac' : prob.gVac (c n / 12) (gs n) = 0 := by rwa [hgs_eq]
    have hne0' : ∃ t : ℝ, 0 ≤ t ∧ gs n t ≠ 0 := by rwa [hgs_eq]
    have hnn' : ∀ t ∈ (∅ : Set ℝ) ∪ Ici (prob.T_V (c n)), 0 ≤ gs n t := by
      intro t ht
      rw [hgs_eq]
      exact hnn t (by rwa [constrainedThreshold_empty])
    have hwe : IsWeakExtremal prob (c n) ∅ (prob.T_V (c n)) (gs n) := ⟨htc', hM1', hvac', hnn'⟩
    have hwf : prob.IsWeaklyFeasible (c n / 12) (prob.T_V (c n)) (gs n) :=
      ⟨htc', hne0', hvac'.symm.le, fun t ht => hnn' t (Or.inr ht)⟩
    exact ⟨hpr.1.1, hwe, hwf⟩
  have hgs_wf : ∀ᶠ n in atTop, ∃ T : ℝ, prob.IsWeaklyFeasible (c n / 12) T (gs n) :=
    hgs_spec.mono fun _ ⟨_, _, hwf⟩ => ⟨_, hwf⟩
  -- Two-sided `O(1)` bound `|leastThreshold (gs n) - TStar (c n)| ≤ B₁`
  obtain ⟨c_lw, C_lw, hClw_nn, hlw_bd⟩ := fixedWeight_weak_lower prob
  let B₁ : ℝ := max C_lw B_tv + 1
  have hB₁_pos : 0 < B₁ := by
    dsimp [B₁]
    have hm : 0 ≤ max C_lw B_tv := le_max_of_le_left hClw_nn
    linarith only [hm]
  have ht₁_bd : ∀ᶠ n in atTop, |leastThreshold (gs n) - TStar (c n)| ≤ B₁ := by
    filter_upwards [hc.eventually (eventually_ge_atTop
      (max (max c_tv c_lw) (24 * prob.totalShift))), hgs_spec] with n hcn ⟨hTV_pos, _, hwf⟩
    have hcn_tv : c_tv ≤ c n := ((le_max_left _ _).trans (le_max_left _ _)).trans hcn
    have hcn_lw : c_lw ≤ c n := ((le_max_right _ _).trans (le_max_left _ _)).trans hcn
    have hsh : prob.totalShift ≤ c n / 12 := by
      have h24 : 24 * prob.totalShift ≤ c n := (le_max_right _ _).trans hcn
      have hnn := prob.totalShift_nonneg
      linarith only [h24, hnn]
    have hwf_lt : prob.IsWeaklyFeasible (c n / 12) (leastThreshold (gs n)) (gs n) :=
      (blowupTest_of_concrete_general hsh hwf).isWeaklyFeasible
    have hlo : TStar (c n) - C_lw ≤ leastThreshold (gs n) := hlw_bd hcn_lw hwf_lt
    have hhi1 : leastThreshold (gs n) ≤ prob.T_V (c n) :=
      leastThreshold_le hTV_pos.le hwf.2.2.2
    have hhi2 : prob.T_V (c n) - TStar (c n) ≤ B_tv := (abs_le.mp (htv_bd hcn_tv)).2
    have hm1 : C_lw ≤ max C_lw B_tv := le_max_left _ _
    have hm2 : B_tv ≤ max C_lw B_tv := le_max_right _ _
    dsimp [B₁]
    exact abs_le.mpr ⟨by linarith only [hlo, hm1], by linarith only [hhi1, hhi2, hm2]⟩
  -- Deduce `Att` and `E n ≤ K_err * (c n)^{-1/3} * log (c n)`
  have hAtt : Att (blowupFamilyPackage_of_concrete_tests_general prob hc gs hgs_wf) := by
    unfold Att
    rw [← tendsto_sub_nhds_zero_iff]
    have hc13 : Tendsto (fun n => (c n) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
    have hdiv0 : Tendsto (fun n => B₁ / (c n) ^ (1 / 3 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hc13
    refine squeeze_zero_norm' ?_ hdiv0
    filter_upwards [hc.eventually (eventually_gt_atTop (0 : ℝ)), ht₁_bd] with n hc_pos hbd
    have hp13_pos : 0 < (c n) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
    dsimp [blowupFamilyPackage_of_concrete_tests_general]
    have hid : (leastThreshold (gs n) - xiBar * c n) / (c n) ^ (1 / 3 : ℝ) - Aopt =
        (leastThreshold (gs n) - TStar (c n)) / (c n) ^ (1 / 3 : ℝ) := by
      unfold TStar
      have hp_ne : (c n) ^ (1 / 3 : ℝ) ≠ 0 := hp13_pos.ne'
      field_simp [hp_ne]
      ring
    rw [hid, abs_div, abs_of_pos hp13_pos]
    exact div_le_div_of_nonneg_right hbd hp13_pos.le
  obtain ⟨c_u1, C_u1, _, hCu1_pos, hu1_bd⟩ := uAiry_sub_airyZero_one_le_of_sub_TStar_le hB₁_pos
  let R_gs := rigidityFamilyPackage_of_concrete_tests_general prob hc gs hgs_wf
  obtain ⟨_, _, _, hR3⟩ := rig_R_rates prob hc gs hgs_wf hAtt
  have hm_ge2 : 2 ≤ k.1 + 1 := by omega
  obtain ⟨r₀, C_m, hr₀_pos, hCm_pos, _, hR3_ev⟩ := hR3 (k.1 + 1) hm_ge2
  let x_k : ℕ → ℝ := fun n => -uAiry (c n) (tStar k n) / betaTip
  have hx_tend : Tendsto x_k atTop (𝓝 (sNode (k.1 + 1))) := by
    have hlim := ((hu_tend k).neg).div_const betaTip
    have heq_lim : -airyNode k.1 / betaTip = sNode (k.1 + 1) := by
      change -airyZero (k.1 + 1) / betaTip = sNode (k.1 + 1)
      rw [← neg_betaTip_mul_sNode (k.1 + 1)]
      have hb_ne : betaTip ≠ 0 := betaTip_pos.ne'
      field_simp [hb_ne]
    rwa [heq_lim] at hlim
  have hx_in_r0 : ∀ᶠ n in atTop, |x_k n - sNode (k.1 + 1)| < r₀ := by
    simpa only [Metric.mem_ball, Real.dist_eq] using
      hx_tend.eventually (Metric.ball_mem_nhds (sNode (k.1 + 1)) hr₀_pos)
  let K_err : ℝ := 1 + C_u1 / betaTip
  have hKerr_pos : 0 < K_err := by
    have hb := betaTip_pos
    dsimp [K_err]; positivity
  let C_k : ℝ := betaTip * C_m * K_err ^ (1 / 6 : ℝ)
  have hCk_pos : 0 < C_k := by
    have hb := betaTip_pos
    dsimp [C_k]; positivity
  refine ⟨C_k, hCk_pos, ?_⟩
  filter_upwards [hc.eventually (eventually_ge_atTop (max (Real.exp 1) c_u1)),
    hgs_spec, ht_base, ht_zero, ht₁_bd, hR3_ev, hx_in_r0] with
    n hcn ⟨_, hwe, _⟩ ⟨_, ht_pos⟩ hzero_fn hbd ⟨_, _, hreal_fn⟩ hx_lt
  have hc_exp : Real.exp 1 ≤ c n := (le_max_left _ _).trans hcn
  have hc_pos : 0 < c n := lt_of_lt_of_le (Real.exp_pos 1) hc_exp
  have hc_u1 : c_u1 ≤ c n := (le_max_right _ _).trans hcn
  have hlog_ge1 : 1 ≤ Real.log (c n) := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hc_exp
    rwa [Real.log_exp] at h1
  have htip_eq : tipTReal (c n) (x_k n) = tStar k n :=
    tipTReal_neg_uAiry_div_betaTip hc_pos (ht_pos k).le
  have hgs0 : gs n (tipTReal (c n) (x_k n)) = 0 := by
    rw [htip_eq]
    exact hzero_fn (gs n) hwe k
  obtain ⟨hiff, hdouble⟩ := hreal_fn (x_k n) hx_lt
  have hx_rate := (hdouble (hiff.mpr hgs0)).2
  let E_n : ℝ := (c n) ^ (-(1 / 3 : ℝ)) * Real.log (c n) + |R_gs.s₁ n - s1|
  have hu1_eq : uAiry (c n) (leastThreshold (gs n)) - airyZero 1 =
      -betaTip * (R_gs.s₁ n - s1) :=
    (quantBlnormEps_zero_le_rigError (t := leastThreshold (gs n)) hc_exp).1
  have hs₁_bd : |R_gs.s₁ n - s1| ≤
      (C_u1 / betaTip) * ((c n) ^ (-(1 / 3 : ℝ)) * Real.log (c n)) := by
    have hu1 := hu1_bd hc_u1 hbd
    rw [hu1_eq, abs_mul, abs_neg, abs_of_pos betaTip_pos] at hu1
    have h1 : |R_gs.s₁ n - s1| ≤ (C_u1 / betaTip) * (c n) ^ (-(1 / 3 : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' betaTip_pos]
      exact hu1
    have hrp_pos : 0 < (c n) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc_pos _
    have h2 : (c n) ^ (-(1 / 3 : ℝ)) ≤ (c n) ^ (-(1 / 3 : ℝ)) * Real.log (c n) := by
      nlinarith only [hrp_pos, hlog_ge1]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity [betaTip_pos]))
  have hEn_pos : 0 < E_n := by
    have ht1 : 0 < (c n) ^ (-(1 / 3 : ℝ)) * Real.log (c n) :=
      mul_pos (Real.rpow_pos_of_pos hc_pos _) (lt_of_lt_of_le zero_lt_one hlog_ge1)
    have ht2 : 0 ≤ |R_gs.s₁ n - s1| := abs_nonneg _
    dsimp [E_n]; linarith only [ht1, ht2]
  have hEn_le : E_n ≤ K_err * ((c n) ^ (-(1 / 3 : ℝ)) * Real.log (c n)) := by
    dsimp [E_n, K_err]
    linarith only [hs₁_bd]
  have hpow_eq : ((c n) ^ (-(1 / 3 : ℝ)) * Real.log (c n)) ^ (1 / 6 : ℝ) =
      (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) (by linarith only [hlog_ge1]),
      ← Real.rpow_mul hc_pos.le]
    norm_num
  have hEn_sixth : E_n ^ (1 / 6 : ℝ) ≤
      K_err ^ (1 / 6 : ℝ) * ((c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ)) := by
    have hbase_nn : 0 ≤ (c n) ^ (-(1 / 3 : ℝ)) * Real.log (c n) :=
      mul_nonneg (Real.rpow_nonneg hc_pos.le _) (by linarith only [hlog_ge1])
    calc E_n ^ (1 / 6 : ℝ)
        ≤ (K_err * ((c n) ^ (-(1 / 3 : ℝ)) * Real.log (c n))) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow hEn_pos.le hEn_le (by norm_num)
      _ = K_err ^ (1 / 6 : ℝ) * ((c n) ^ (-(1 / 3 : ℝ)) * Real.log (c n)) ^ (1 / 6 : ℝ) :=
          Real.mul_rpow hKerr_pos.le hbase_nn
      _ = K_err ^ (1 / 6 : ℝ) * ((c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ)) := by
          rw [hpow_eq]
  have hu_diff : uAiry (c n) (tStar k n) - airyNode k.1 =
      -betaTip * (x_k n - sNode (k.1 + 1)) := by
    dsimp [x_k]
    change uAiry (c n) (tStar k n) - airyZero (k.1 + 1) = _
    rw [← neg_betaTip_mul_sNode (k.1 + 1)]
    have hb_ne : betaTip ≠ 0 := betaTip_pos.ne'
    field_simp [hb_ne]
    ring
  rw [hu_diff, abs_mul, abs_neg, abs_of_pos betaTip_pos]
  have hx_rate' : |x_k n - sNode (k.1 + 1)| ≤ C_m * E_n ^ (1 / 6 : ℝ) := hx_rate
  calc betaTip * |x_k n - sNode (k.1 + 1)|
      ≤ betaTip * (C_m * E_n ^ (1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hx_rate' betaTip_pos.le
    _ ≤ betaTip * (C_m * (K_err ^ (1 / 6 : ℝ) *
          ((c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hEn_sixth hCm_pos.le) betaTip_pos.le
    _ = C_k * (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ) := by
        dsimp [C_k]; ring

/-- **Quantitative cluster position rates of `sr:single-level`(a)**
(`CFT/modular_bootstrap/paper/spectral_rigidity.tex`,
`CFT/modular_bootstrap/paper/dual_spectrum_limit.tex`), stated at the exact scope of
`FixedWeight.one_level_clusters`:
For every `prob : FixedWeightProblem`, integer `K ≥ 1`, `R_K ∈ (|a_K|, |a_{K+1}|)`, and sequence
`c_n → ∞`, the canonical one-level cluster positions `tStar : Fin K → ℕ → ℝ` (exhaustively
supporting every attaining crossing measure on `{t ≥ T_V(c_n) : |uAiry (c n) t| ≤ R_K}` and
forming simple/double zeros of every weak extremal `gs`) satisfy:
* at `k = 1` (`⟨0, hK⟩`, where `tStar ⟨0, hK⟩ n = T_V(c_n)`):
  `|uAiry (c n) (tStar ⟨0, hK⟩ n) - airyZero 1| ≤ C₁ * (c n)^{-1/3}`;
* for `2 ≤ k ≤ K` (`k : Fin K` with `1 ≤ k.1`, where `airyNode k.1 = airyZero (k.1 + 1)`):
  `|uAiry (c n) (tStar k n) - airyNode k.1| ≤ C_k * (c n)^{-1/18} * (log (c n))^{1/6}`. -/
theorem sr_single_level_position_rate (prob : FixedWeightProblem) (K : ℕ) (hK : 1 ≤ K)
    {R_K : ℝ} (hRK_lo : |airyZero K| < R_K) (hRK_hi : R_K < |airyZero (K + 1)|)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∃ tStar : Fin K → ℕ → ℝ,
      (∀ᶠ n in atTop,
        StrictMono (fun k => tStar k n) ∧
        tStar ⟨0, hK⟩ n = prob.T_V (c n) ∧
        (∀ k : Fin K, 0 < tStar k n ∧ |uAiry (c n) (tStar k n)| ≤ R_K)) ∧
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsWeakExtremal prob (c n) ∅ (prob.T_V (c n)) gs →
        ∀ k : Fin K, gs (tStar k n) = 0 ∧
          analyticOrderNatAt (psiTilde prob (c n) gs) (chartUT (c n) (tStar k n) : ℂ) =
            if k.1 = 0 then 1 else 2) ∧
      (∀ᶠ n in atTop, ∀ meas : AdmissibleCrossingMeasure prob (c n / 12),
        meas.ν (Ici (prob.T_V (c n)))ᶜ = 0 →
        (∀ k : Fin K, 0 < meas.ν {tStar k n}) ∧
        meas.ν ({t ∈ Ici (prob.T_V (c n)) | |uAiry (c n) t| ≤ R_K} \
          Set.range (fun k => tStar k n)) = 0) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n in atTop,
        |uAiry (c n) (tStar ⟨0, hK⟩ n) - airyZero 1| ≤
          C₁ * (c n) ^ (-(1 / 3 : ℝ))) ∧
      (∀ k : Fin K, 1 ≤ k.1 → ∃ C_k : ℝ, 0 < C_k ∧ ∀ᶠ n in atTop,
        |uAiry (c n) (tStar k n) - airyNode k.1| ≤
          C_k * (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ)) := by
  obtain ⟨tStar, ht_lim, -, ht_ord, ht_we, ht_supp, -⟩ :=
    one_level_clusters prob K hK hRK_lo hRK_hi hc
  obtain ⟨hrate1, hrate_k⟩ := one_level_clusters_position_rate_of_zeros prob K hK hc tStar
    (fun k => (ht_lim k).1)
    (ht_ord.mono fun _ ⟨_, h0, hk⟩ => ⟨h0, fun k => (hk k).1⟩)
    (ht_we.mono fun _ hwe gs hgs k => (hwe gs hgs k).1)
  exact ⟨tStar, ht_ord, ht_we, ht_supp, hrate1, hrate_k⟩

/-! ### Axiom Checks -/

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.rig_R_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rig_R_rates

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.sr_single_level_position_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sr_single_level_position_rate

end FormalResearch.ModularBootstrap.Rigidity
