module

public import FormalResearch.ModularBootstrap.GeneralWeight.NearThresholdC1
public import FormalResearch.ModularBootstrap.GeneralWeight.MesoscopicCircle
public import FormalResearch.ModularBootstrap.Mixtures.O1Liminf
public import FormalResearch.ModularBootstrap.Mixtures.PmixJets

/-!
# General-weight constant-term lower bound: mesoscopic contradiction skeleton (`ctu:c0`, Step A9)

Assembles Steps A1 (`NearThresholdC1.lean`) and A3 (`MesoscopicCircle.lean`) with the three
remaining general-weight inputs — the shifted Airy chart `LowerChart` (Step A2), the mesoscopic
combined dual identity `MesoscopicCombinedInput` (Step A7), and the mesoscopic Boas lower bound
`MesoscopicBoasInput` (Step A8) — to prove the target weak LP lower bound:

    ∀ ε > 0, ∀ᶠ c in atTop, TStar c + c0StarOf prob.w hw prob - ε ≤ prob.T_weak c

which is the exact hypothesis `hcomp` of `pmix_liminf_of_component_c0` (`Mixtures/O1Liminf.lean`).
No sign condition on `c0StarOf prob.w hw prob` is assumed.
-/

@[expose] public section

open Real Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.TipFront FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- The mesoscopic band integral `∫_{v₀}^∞ w̃_R(v') Ψ̃(-v') [1 + 2 s_c] dv'` with cutoff
`v₀ = c^{1/3}` (written in the threshold variable `t`), matching `lowerBand` at `v₀ = c^{1/3}`. -/
def mesoscopicBand (prob : FixedWeightProblem) (Gout : ℂ → ℂ)
    (phi : ℝ → ℂ → ℂ) (uhat : ℝ → ℝ → ℝ) (c R : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (virasoroDeltaChart c (-(c ^ (1 / 3 : ℝ)))),
    lowerTaper phi uhat c R t *
      (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
      (1 + 2 * lowerSc Gout c (√(3 * t / c)))

/-- **Step A7 input contract**: mesoscopic combined dual identity at `R ∈ MesoscopicRadiusRange c`
with `lowerEta ≤ C_η`, at `o(c^{-1/3})` precision, restricted to thresholds
`T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar)` near or below the Airy edge.

Why this holds in the paper's argument (Route Step A7; `cts:combined`, `cts:rosc-uncond`(4),
`cts:dual-id`, `ctu:strip`(2)):
- `prob.IsWeaklyFeasible (c / 12) T g` gives `g ∈ prob.testClass (c / 12)` and `M[g] > 0` for
  large `c`, so the leading dual identity (Step A5) holds with remainder `O_{w,Q}(c^{-1/2} log c)`,
  `LemmaQSrcData.part2` bounds the positive-lobe and `[R, A_c²]` tails by `O(c^{-6})`, and the
  taper truncation `[0, v₀]` (`v₀ = c^{1/3}`) has remainder `O((v₀ / R)^{12}) = O(c^{-2})` against
  `∫ |g| V / M = 1`.
- `lowerEta ≤ C_η` at `R ~ c^{1/2}` together with coarse CFU (Step A6), `airy_halfdisc_rosc`, and
  `fs_pairing_1` bounds the contour, pairing, and slit-phase errors by `O(c^{-3/4})`.
- `T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar)` ensures `g ≥ 0` on
  `[virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar), ∞)` (hence `T ≤ Δ(-virasoroAThr)` as in
  `FiveTerm/LowerMain.lean`), matching the nonnegativity ray used in the combined-identity
  comparison on the negative-`u` band. -/
def MesoscopicCombinedInput (prob : FixedWeightProblem) (Gout : ℂ → ℂ)
    (phi : ℝ → ℂ → ℂ) (uhat : ℝ → ℝ → ℝ) : Prop :=
  ∀ C_η : ℝ, 0 < C_η →
    ∀ η : ℝ, 0 < η →
    ∀ᶠ c : ℝ in atTop, ∀ (T : ℝ) (g : ℝ → ℝ),
      prob.IsWeaklyFeasible (c / 12) T g →
      T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar) →
      ∀ (N : ℕ) (R : ℝ), LowerGoodCircle N R → MesoscopicRadiusRange c R →
        lowerEta prob phi c g R ≤ C_η →
        |lowerPNodes N (lowerH prob phi c g R) +
          prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
          mesoscopicBand prob Gout phi uhat c R g| ≤ η * c ^ (-(1 / 3 : ℝ))

/-- **Step A8 input contract**: mesoscopic Boas lower bound at cutoff `v₀ = c^{1/3}`, at
`-o(c^{-1/3})` precision, restricted to thresholds
`T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar)` near or below the Airy edge.

Why this holds in the paper's argument (Route Step A8; `cts:boas`, `ctu:s4`):
- Because `virasoroDeltaChart c` is strictly decreasing and `-(c^{1/3}) < airyZero 1 - quantC1DeltaStar`
  for all large `c`, the restriction `T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar)`
  guarantees `g t ≥ 0` on the entire Boas integration ray `t > virasoroDeltaChart c (-(c^{1/3}))`
  with a left buffer `[virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar), virasoroDeltaChart c (-(c^{1/3}))]`
  of width `≳ c^{1/3}` in `u` (far larger than the Boas averaging window `L₀ = C_L log c` in `ζ`,
  which corresponds to `O(c^{1/6} log c)` in `u`).
- Together with `prob.IsWeaklyFeasible (c / 12) T g` (giving `∫ |g| V / M = 1` and the polynomial-
  prefactor strip growth bound `-(p - 1/2) log |x| ≤ (1/2) log^+ |x| + C_w`), `boas_local_lower`
  (`FiveTerm/LowerBoasResidue.lean`) and first-derivative freezing at `ζ_min = (2/(3π)) c^{1/2}`
  yield `mesoscopicBand ≥ -C_{w,Q} c^{-1/2} log c ≥ -η c^{-1/3}` for all large `c`. -/
def MesoscopicBoasInput (prob : FixedWeightProblem) (Gout : ℂ → ℂ)
    (phi : ℝ → ℂ → ℂ) (uhat : ℝ → ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ᶠ c : ℝ in atTop, ∀ (T : ℝ) (g : ℝ → ℝ),
      prob.IsWeaklyFeasible (c / 12) T g →
      T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar) →
      ∀ (N : ℕ) (R : ℝ), LowerGoodCircle N R → MesoscopicRadiusRange c R →
        -(η * c ^ (-(1 / 3 : ℝ))) ≤ mesoscopicBand prob Gout phi uhat c R g

/-- **Step A9 (`generalWeight_T_weak_c0_lower_of_inputs`, `ctu:c0` weak lower bound)**:
given `LowerChart (c0StarOf prob.w hw prob) γ0 c1 phi uhat`, `MesoscopicCombinedInput`, and
`MesoscopicBoasInput`, the weak LP threshold satisfies
`∀ ε > 0, ∀ᶠ c in atTop, TStar c + c0StarOf prob.w hw prob - ε ≤ prob.T_weak c`. -/
theorem generalWeight_T_weak_c0_lower_of_inputs (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
    (Gout : ℂ → ℂ) {γ0 c1 : ℝ} (hc1_pos : 0 < c1)
    {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (hchart : LowerChart (c0StarOf prob.w hw prob) γ0 c1 phi uhat)
    (hcomb : MesoscopicCombinedInput prob Gout phi uhat)
    (hboas : MesoscopicBoasInput prob Gout phi uhat) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      TStar c + c0StarOf prob.w hw prob - ε ≤ prob.T_weak c := by
  set c0 : ℝ := c0StarOf prob.w hw prob
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  -- Extract a sequence `c_n → ∞` violating `TStar (c_n) + c0 - ε ≤ prob.T_weak (c_n)`
  have hseq : ∀ n : ℕ, ∃ c : ℝ, (n : ℝ) + 1 ≤ c ∧ prob.T_weak c < TStar c + c0 - ε := fun n => by
    have hfreq := Filter.frequently_atTop.mp hnot ((n : ℝ) + 1)
    obtain ⟨c, hcn, hlt⟩ := hfreq
    exact ⟨c, hcn, not_le.mp hlt⟩
  let c : ℕ → ℝ := fun n => (hseq n).choose
  have hc_ge : ∀ n : ℕ, (n : ℝ) + 1 ≤ c n := fun n => (hseq n).choose_spec.1
  have hc_viol : ∀ n : ℕ, prob.T_weak (c n) < TStar (c n) + c0 - ε := fun n => (hseq n).choose_spec.2
  have hc_tendsto : Tendsto c atTop atTop :=
    tendsto_atTop_mono hc_ge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- For each large `n`, pick a weakly feasible `(T_n, g_n)` with `T_n < TStar (c n) + c0 - ε / 2`
  let Csrc : CommonSource := CommonSource.ofProblem prob
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty Csrc
  have hfe : ∀ n : ℕ, Q.cQ ≤ c n →
      ∃ T : ℝ, 0 < T ∧ T < TStar (c n) + c0 - ε / 2 ∧
        ∃ g : ℝ → ℝ, prob.IsWeaklyFeasible (c n / 12) T g := by
    intro n hcn
    have hS : 12 * prob.totalShift ≤ c n := by
      have := Q.hcQ_prob_shift
      change 24 * prob.totalShift ≤ Q.cQ at this
      have hnn : 0 ≤ prob.totalShift := by
        unfold FixedWeightProblem.totalShift
        exact Finset.sum_nonneg fun l _ => (prob.hμ l).le
      linarith
    have hc0_pos : 0 < c n := by linarith [Q.hcQ_10000]
    have hT_nonempty : ({T : ℝ | 0 < T ∧ ∃ g, prob.IsWeaklyFeasible (c n / 12) T g}).Nonempty := by
      obtain ⟨-, T, hT0, ⟨g, hg⟩, -⟩ := FixedWeight.T_V_lt_top prob hc0_pos hS
      refine ⟨T, hT0, g, hg.1, ?_, hg.2.1.le, hg.2.2⟩
      by_contra h0
      push Not at h0
      have hv0 : prob.gVac (c n / 12) g = 0 := by
        unfold FixedWeightProblem.gVac
        have : (fun t => g t * prob.cardyV (c n / 12) t) =ᵐ[volume.restrict (Ioi 0)] 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          simp [h0 t (mem_Ioi.mp ht).le]
        rw [integral_congr_ae this]; simp
      linarith [hg.2.1]
    have hlt : prob.T_weak (c n) < TStar (c n) + c0 - ε / 2 := by linarith [hc_viol n]
    obtain ⟨T, ⟨hT0, g, hg⟩, hTlt⟩ := exists_lt_of_csInf_lt hT_nonempty hlt
    exact ⟨T, hT0, hTlt, g, hg⟩
  -- Choose `(T_n, g_n)` classically
  classical
  let g : ℕ → ℝ → ℝ := fun n =>
    if h : Q.cQ ≤ c n then (hfe n h).choose_spec.2.2.choose else fun _ => 0
  let T_up : ℕ → ℝ := fun n => TStar (c n) + c0 - ε / 2
  have hT_up_lim : Tendsto (fun n => (T_up n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 Aopt) := by
    have h1 : Tendsto (fun n => (c0 - ε / 2) * (c n) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc_tendsto).const_mul (c0 - ε / 2)
    have h2 : Tendsto (fun n => Aopt + (c0 - ε / 2) * (c n) ^ (-(1 / 3 : ℝ))) atTop (𝓝 Aopt) := by
      simpa only [add_zero] using tendsto_const_nhds.add h1
    refine h2.congr' ((hc_tendsto.eventually (eventually_gt_atTop (0 : ℝ))).mono fun n hc0 => ?_)
    dsimp [T_up]; unfold TStar
    have hcp : (c n) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hc0 _).ne'
    rw [Real.rpow_neg hc0.le]
    field_simp [hcp]
    ring
  have hg_up : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ T ≤ T_up n ∧ prob.IsWeaklyFeasible (c n / 12) T (g n) := by
    filter_upwards [hc_tendsto.eventually (eventually_ge_atTop Q.cQ)] with n hcn
    refine ⟨(hfe n hcn).choose, (hfe n hcn).choose_spec.1.le, (hfe n hcn).choose_spec.2.1.le, ?_⟩
    simpa [g, hcn] using (hfe n hcn).choose_spec.2.2.choose_spec
  -- Step A1: near-threshold C¹ convergence and properties of `t₁ n`, `u₁ n`
  obtain ⟨hu₁_lim, hA1⟩ := nearThreshold_psiTilde_c1 prob hc_tendsto hT_up_lim hg_up
  set t₁ : ℕ → ℝ := fun n => leastThreshold (g n)
  set u₁ : ℕ → ℝ := fun n => virasoroUT (c n) (t₁ n)
  -- Step A3: mesoscopic good circle with `O(1)` circle mass `C_η`
  obtain ⟨cc_m, C_η, hcc_m, hC_η, hmeso⟩ := mesoscopic_good_circle prob hc1_pos hchart
  -- Step A2 chart data
  obtain ⟨cc_ch, Cφ, hCφ, hch⟩ := hchart
  -- Positive margin constant `η_0` for contradiction
  let κ_node : ℝ := (1 / 4) * gwSlopeKappa * (ε / (4 * cStar)) / airyAi' (airyZero 1) ^ 2
  have hκ_node_pos : 0 < κ_node := by
    dsimp [κ_node]
    have := gwSlopeKappa_pos
    have := cStar_pos
    have := airyAi'_first_pos
    positivity
  let η : ℝ := κ_node / 4
  have hη_pos : 0 < η := by positivity
  -- Eventual gap `u₁ n - Re(phi (c n) a₁) ≥ (ε / (4 cStar)) * (c n)^{-1/3}`
  have hgap_ev : ∀ᶠ n in atTop,
      (ε / (4 * cStar)) * (c n) ^ (-(1 / 3 : ℝ)) ≤ u₁ n - (phi (c n) (airyZero 1 : ℂ)).re ∧
      airyZero 1 - quantC1DeltaStar ≤ (phi (c n) (airyZero 1 : ℂ)).re := by
    have hA_eq : -cStar * airyZero 1 = Aopt := by unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
    have hcs := cStar_pos
    let R₀ : ℝ := |airyZero 1| + 2
    have hm13 : Tendsto (fun n => (|c0 / cStar| + |γ0 * airyZero 1| + Cφ) * (c n) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc_tendsto).const_mul _
    have hm23 : Tendsto (fun n => (|γ0 * airyZero 1| + Cφ + chartParams.C_xi * R₀ ^ 2 / cStar) *
        (c n) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc_tendsto).const_mul _
    have h23_R0 : Tendsto (fun n => 2 * virasoroBV ^ 2 * (c n) ^ (2 / 3 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc_tendsto).const_mul_atTop
        (mul_pos two_pos (sq_pos_of_pos virasoroBV_pos))
    filter_upwards [hc_tendsto.eventually (eventually_ge_atTop (max cc_ch 1)),
      hg_up, hA1,
      h23_R0.eventually_ge_atTop R₀,
      hm13.eventually (Iic_mem_nhds quantC1DeltaStar_pos),
      hm23.eventually (Iic_mem_nhds (show (0 : ℝ) < ε / (4 * cStar) by positivity))] with
        n hc_ch1 ⟨T, hT0, hTle, hwfT⟩ ⟨_, _, hu1_mem, hΔ_eq, _, _, _, _⟩ hA2_R0 hphi_near hrem_sm
    have hc1 : 1 ≤ c n := (le_max_right _ _).trans hc_ch1
    have hc0 : 0 < c n := by linarith
    have hc_ch : cc_ch ≤ c n := (le_max_left _ _).trans hc_ch1
    have hphi_a1 := (hch (c n) hc_ch).2.2.2.2
    have hp13 : 0 < (c n) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
    have hp1_le : (c n) ^ (-1 : ℝ) ≤ (c n) ^ (-(1 / 3 : ℝ)) * (c n) ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hp43_le : (c n) ^ (-(4 / 3 : ℝ)) ≤ (c n) ^ (-(1 / 3 : ℝ)) * (c n) ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hp23_le1 : (c n) ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have hphi_hi : (phi (c n) (airyZero 1 : ℂ)).re ≤
        airyZero 1 - c0 / cStar * (c n) ^ (-(1 / 3 : ℝ)) +
          (|γ0 * airyZero 1| + Cφ) * (c n) ^ (-(2 / 3 : ℝ)) * (c n) ^ (-(1 / 3 : ℝ)) := by
      have hab := (abs_le.mp hphi_a1).2
      have hγ := neg_abs_le (γ0 * airyZero 1 * (c n) ^ (-1 : ℝ))
      have hγa : |γ0 * airyZero 1 * (c n) ^ (-1 : ℝ)| = |γ0 * airyZero 1| * (c n) ^ (-1 : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hc0.le _)]
      have h1 : -(γ0 * airyZero 1 * (c n) ^ (-1 : ℝ)) ≤ |γ0 * airyZero 1| * (c n) ^ (-1 : ℝ) := by
        linarith [hγ, hγa]
      have h2 : |γ0 * airyZero 1| * (c n) ^ (-1 : ℝ) + Cφ * (c n) ^ (-(4 / 3 : ℝ)) ≤
          (|γ0 * airyZero 1| + Cφ) * (c n) ^ (-(2 / 3 : ℝ)) * (c n) ^ (-(1 / 3 : ℝ)) := by
        calc |γ0 * airyZero 1| * (c n) ^ (-1 : ℝ) + Cφ * (c n) ^ (-(4 / 3 : ℝ))
            ≤ |γ0 * airyZero 1| * ((c n) ^ (-(1 / 3 : ℝ)) * (c n) ^ (-(2 / 3 : ℝ))) +
                Cφ * ((c n) ^ (-(1 / 3 : ℝ)) * (c n) ^ (-(2 / 3 : ℝ))) := by gcongr
          _ = (|γ0 * airyZero 1| + Cφ) * (c n) ^ (-(2 / 3 : ℝ)) * (c n) ^ (-(1 / 3 : ℝ)) := by ring
      linarith
    have hphi_lo : airyZero 1 - quantC1DeltaStar ≤ (phi (c n) (airyZero 1 : ℂ)).re := by
      have hab := (abs_le.mp hphi_a1).1
      have h1 : |-(c0 / cStar * (c n) ^ (-(1 / 3 : ℝ)))| = |c0 / cStar| * (c n) ^ (-(1 / 3 : ℝ)) := by
        rw [abs_neg, abs_mul, abs_of_nonneg hp13.le]
      have h2 : |γ0 * airyZero 1 * (c n) ^ (-1 : ℝ)| ≤ |γ0 * airyZero 1| * (c n) ^ (-(1 / 3 : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hc0.le _)]
        have : (c n) ^ (-1 : ℝ) ≤ (c n) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
        gcongr
      have h3 : Cφ * (c n) ^ (-(4 / 3 : ℝ)) ≤ Cφ * (c n) ^ (-(1 / 3 : ℝ)) := by
        have : (c n) ^ (-(4 / 3 : ℝ)) ≤ (c n) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
        gcongr
      linarith [neg_abs_le (-(c0 / cStar * (c n) ^ (-(1 / 3 : ℝ)))),
        le_abs_self (γ0 * airyZero 1 * (c n) ^ (-1 : ℝ)), h1, h2, h3, hphi_near]
    -- Lower bound on `u₁ n` from `virasoroDeltaChart (c n) (u₁ n) = t₁ n ≤ T ≤ TStar (c n) + c0 - ε / 2`
    have ht1_le : t₁ n ≤ TStar (c n) + c0 - ε / 2 :=
      (leastThreshold_le hT0 hwfT.2.2.2).trans hTle
    have hu1_abs : |u₁ n| ≤ R₀ := by
      have hd_le := quantC1DeltaStar_le
      rw [abs_le]; dsimp [R₀]
      constructor <;> linarith [hu1_mem.1, hu1_mem.2, neg_abs_le (airyZero 1), le_abs_self (airyZero 1)]
    have hA2_ge : R₀ ≤ virasoroAC (c n) ^ 2 := by
      rwa [virasoroAC_sq _ hc0.le]
    have hΔ_err := virasoro_deltaChart_err hc0 (hu1_abs.trans hA2_ge)
    have hΔ_lo := (abs_le.mp hΔ_err).1
    rw [hΔ_eq] at hΔ_lo
    unfold TStar at ht1_le
    have hcp : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    have hu1_sq : (u₁ n) ^ 2 ≤ R₀ ^ 2 := by
      rw [← sq_abs (u₁ n)]; exact pow_le_pow_left₀ (abs_nonneg _) hu1_abs 2
    have hdiff_u : cStar * (u₁ n - airyZero 1) * (c n) ^ ((1 : ℝ) / 3) ≥
        -(c0 - ε / 2) - chartParams.C_xi * (c n) ^ (-(1 / 3 : ℝ)) * R₀ ^ 2 := by
      have h1 : chartParams.C_xi * (c n) ^ (-(1 / 3 : ℝ)) * (u₁ n) ^ 2 ≤
          chartParams.C_xi * (c n) ^ (-(1 / 3 : ℝ)) * R₀ ^ 2 :=
        mul_le_mul_of_nonneg_left hu1_sq (mul_nonneg chartParams.hCxi_nn hp13.le)
      have h2 : -cStar * (c n) ^ ((1 : ℝ) / 3) * u₁ n - Aopt * (c n) ^ ((1 : ℝ) / 3) =
          -(cStar * (u₁ n - airyZero 1) * (c n) ^ ((1 : ℝ) / 3)) := by
        rw [← hA_eq]; ring
      linarith
    have hu1_lo : airyZero 1 - (c0 - ε / 2) / cStar * (c n) ^ (-(1 / 3 : ℝ)) -
        (chartParams.C_xi * R₀ ^ 2 / cStar) * (c n) ^ (-(1 / 3 : ℝ)) * (c n) ^ (-(1 / 3 : ℝ)) ≤ u₁ n := by
      have hdiv := div_le_div_of_nonneg_right hdiff_u (mul_pos hcs hcp).le
      have hL : cStar * (u₁ n - airyZero 1) * (c n) ^ ((1 : ℝ) / 3) / (cStar * (c n) ^ ((1 : ℝ) / 3)) =
          u₁ n - airyZero 1 := by field_simp [hcs.ne', hcp.ne']
      rw [hL] at hdiv
      have hR : (-(c0 - ε / 2) - chartParams.C_xi * (c n) ^ (-(1 / 3 : ℝ)) * R₀ ^ 2) /
            (cStar * (c n) ^ ((1 : ℝ) / 3)) =
          -((c0 - ε / 2) / cStar * (c n) ^ (-(1 / 3 : ℝ))) -
            (chartParams.C_xi * R₀ ^ 2 / cStar) * (c n) ^ (-(1 / 3 : ℝ)) * (c n) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg hc0.le]
        field_simp [hcs.ne', hcp.ne']
      linarith [hdiv, hR]
    refine ⟨?_, hphi_lo⟩
    have hcomb_rem : (|γ0 * airyZero 1| + Cφ) * (c n) ^ (-(2 / 3 : ℝ)) * (c n) ^ (-(1 / 3 : ℝ)) +
        (chartParams.C_xi * R₀ ^ 2 / cStar) * (c n) ^ (-(1 / 3 : ℝ)) * (c n) ^ (-(1 / 3 : ℝ)) ≤
        (ε / (4 * cStar)) * (c n) ^ (-(1 / 3 : ℝ)) := by
      have h23_le_13 : (c n) ^ (-(2 / 3 : ℝ)) ≤ (c n) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      have hstep : (|γ0 * airyZero 1| + Cφ) * (c n) ^ (-(2 / 3 : ℝ)) * (c n) ^ (-(1 / 3 : ℝ)) +
          (chartParams.C_xi * R₀ ^ 2 / cStar) * (c n) ^ (-(1 / 3 : ℝ)) * (c n) ^ (-(1 / 3 : ℝ)) ≤
          ((|γ0 * airyZero 1| + Cφ + chartParams.C_xi * R₀ ^ 2 / cStar) * (c n) ^ (-(1 / 3 : ℝ))) *
            (c n) ^ (-(1 / 3 : ℝ)) := by
        have h1 : (|γ0 * airyZero 1| + Cφ) * (c n) ^ (-(2 / 3 : ℝ)) ≤
            (|γ0 * airyZero 1| + Cφ) * (c n) ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h23_le_13 (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 hp13.le
        linarith
      exact hstep.trans (mul_le_mul_of_nonneg_right hrem_sm hp13.le)
    have hhalf : -((c0 - ε / 2) / cStar * (c n) ^ (-(1 / 3 : ℝ))) +
        c0 / cStar * (c n) ^ (-(1 / 3 : ℝ)) = 2 * (ε / (4 * cStar) * (c n) ^ (-(1 / 3 : ℝ))) := by
      field_simp [hcs.ne']; ring
    linarith [hu1_lo, hphi_hi, hcomb_rem, hhalf]
  -- Combine all eventual conditions at a single large index `n` and derive a contradiction
  have hlarge : ∀ᶠ n in atTop,
      cc_m ≤ c n ∧ cc_ch ≤ c n ∧ Q.cQ ≤ c n ∧ 1 ≤ c n ∧
      (9 / 400 : ℝ) * (c n) ^ (1 / 2 : ℝ) ≤ lowerRmax c1 (c n) ∧
      2 * |airyZero 1| ≤ (c n) ^ (1 / 2 : ℝ) / 100 ∧
      (9 / 400 : ℝ) * (c n) ^ (1 / 2 : ℝ) + 1 ≤ virasoroAC (c n) ^ 2 ∧
      |airyZero 1| + 2 ≤ Q.AC (c n) ^ 2 ∧
      Cφ * (c n) ^ (-(1 / 3 : ℝ)) ≤ 1 ∧
      Cφ * (c n) ^ (-1 : ℝ) ≤ 1 / 2 := by
    have h12 : Tendsto (fun n => (c n) ^ (1 / 2 : ℝ) / 100) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hc_tendsto).atTop_div_const (by norm_num)
    have h16 : Tendsto (fun n => (c n) ^ (1 / 6 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hc_tendsto
    have h23 : Tendsto (fun n => (c n) ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc_tendsto
    have hm13 : Tendsto (fun n => Cφ * (c n) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc_tendsto).const_mul Cφ
    have hm1 : Tendsto (fun n => Cφ * (c n) ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp hc_tendsto).const_mul Cφ
    filter_upwards [hc_tendsto.eventually (eventually_ge_atTop (max (max cc_m cc_ch) (max Q.cQ 1))),
      h12.eventually_ge_atTop (2 * |airyZero 1|),
      h16.eventually_ge_atTop (max ((9 / 400 : ℝ) / (4 * c1 ^ 2)) (1 / (virasoroBV ^ 2))),
      h23.eventually_ge_atTop (max ((|airyZero 1| + 2) / (2 * Q.bV ^ 2)) (1 / (virasoroBV ^ 2))),
      hm13.eventually (Iic_mem_nhds zero_lt_one),
      hm1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
        n hc_max h12_ge h16_ge h23_ge hm13_le hm1_le
    have hcm : cc_m ≤ c n := ((le_max_left _ _).trans (le_max_left _ _)).trans hc_max
    have hcch : cc_ch ≤ c n := ((le_max_right _ _).trans (le_max_left _ _)).trans hc_max
    have hcQ : Q.cQ ≤ c n := ((le_max_left _ _).trans (le_max_right _ _)).trans hc_max
    have hc1 : 1 ≤ c n := ((le_max_right _ _).trans (le_max_right _ _)).trans hc_max
    have hc0 : 0 < c n := by linarith
    have hrp23 : (c n) ^ (2 / 3 : ℝ) = (c n) ^ (1 / 2 : ℝ) * (c n) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hRmax : (9 / 400 : ℝ) * (c n) ^ (1 / 2 : ℝ) ≤ lowerRmax c1 (c n) := by
      unfold lowerRmax; rw [hrp23]
      have hb : 0 < 4 * c1 ^ 2 := by positivity
      have h1 : (9 / 400 : ℝ) ≤ (4 * c1 ^ 2) * (c n) ^ (1 / 6 : ℝ) :=
        (div_le_iff₀ hb).mp ((le_max_left _ _).trans h16_ge) |> fun h => by linarith
      nlinarith [Real.rpow_nonneg hc0.le (1 / 2 : ℝ)]
    have hRm_vir : (9 / 400 : ℝ) * (c n) ^ (1 / 2 : ℝ) + 1 ≤ virasoroAC (c n) ^ 2 := by
      rw [virasoroAC_sq _ hc0.le]
      have hbv : 0 < virasoroBV ^ 2 := sq_pos_of_pos virasoroBV_pos
      have h1 : 1 ≤ virasoroBV ^ 2 * (c n) ^ (1 / 6 : ℝ) := by
        have := (div_le_iff₀ hbv).mp ((le_max_right _ _).trans h16_ge); linarith
      have h2 : 1 ≤ virasoroBV ^ 2 * (c n) ^ (2 / 3 : ℝ) := by
        have := (div_le_iff₀ hbv).mp ((le_max_right _ _).trans h23_ge); linarith
      have h3 : (c n) ^ (1 / 2 : ℝ) ≤ virasoroBV ^ 2 * (c n) ^ (2 / 3 : ℝ) := by
        rw [hrp23]; nlinarith [Real.rpow_nonneg hc0.le (1 / 2 : ℝ)]
      linarith
    have hQA : |airyZero 1| + 2 ≤ Q.AC (c n) ^ 2 := by
      rw [Q.AC_sq _ hc0.le]
      have hb : 0 < 2 * Q.bV ^ 2 := mul_pos two_pos (sq_pos_of_pos Q.bV_pos)
      have := (div_le_iff₀ hb).mp ((le_max_left _ _).trans h23_ge)
      linarith
    exact ⟨hcm, hcch, hcQ, hc1, hRmax, h12_ge, hRm_vir, hQA, hm13_le, hm1_le⟩
  have hcomb_ev := hc_tendsto.eventually (hcomb C_η hC_η η hη_pos)
  have hboas_ev := hc_tendsto.eventually (hboas η hη_pos)
  obtain ⟨n, hA1_n, hgap_n, hlarge_n, hcomb_n, hboas_n⟩ :=
    (hA1.and (hgap_ev.and (hlarge.and (hcomb_ev.and hboas_ev)))).exists
  obtain ⟨hwf_n, hM_pos, hu1_mem, hΔ_eq, hpsi_u1, hder_n, hpsi_im, hpsi_nn⟩ := hA1_n
  obtain ⟨hgap, hphi_lo⟩ := hgap_n
  obtain ⟨hcm, hcch, hcQ, hc1, hRmax, h12_ge, hRm_le_A, hQA, hm13_le, hm1_le⟩ := hlarge_n
  have hc0 : 0 < c n := by linarith
  -- Apply Step A3 to get a good mesoscopic circle `(N, R)`
  obtain ⟨N, R, hgood, hR_range, heta_le⟩ := hmeso hcm hwf_n
  -- Apply Step A1's sign-free node lower bound with `Rm = (9/400) * (c n)^{1/2}`
  obtain ⟨⟨ρ, hρR, hdiff_phi⟩, him_phi, hcl_phi, -, -⟩ := hch (c n) hcch
  set Rm : ℝ := (9 / 400 : ℝ) * (c n) ^ (1 / 2 : ℝ)
  have hdiff_psi : ∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
      DifferentiableAt ℂ (psiTilde prob (c n) (g n)) (x : ℂ) := by
    intro x hx
    have han := Q.analytic hcQ ((ofProblem_testClass_iff prob).mpr hwf_n.1)
    have han' : AnalyticOnNhd ℂ (psiTilde prob (c n) (g n)) (psiDom (c n)) := by
      change AnalyticOnNhd ℂ (psiTildeSrc (ShiftSource.ofProblem prob) (c n) (g n)) (psiDom (c n)) at han
      rwa [psiTildeSrc_ofProblem] at han
    have hx_mem : (x : ℂ) ∈ closedBall (0 : ℂ) (Q.AC (c n) ^ 2) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have hd_le := quantC1DeltaStar_le
      have h1 : |x| ≤ |airyZero 1| + quantC1DeltaStar := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, neg_abs_le (airyZero 1), le_abs_self (airyZero 1)]
      linarith
    exact (han' (x : ℂ) (Q.closedBall_subset_psiDom hc0 hx_mem)).differentiableAt
  have hphi_hi : (phi (c n) (airyZero 1 : ℂ)).re ≤ u₁ n := by
    have : 0 < (ε / (4 * cStar)) * (c n) ^ (-(1 / 3 : ℝ)) :=
      mul_pos (div_pos hε (mul_pos (by norm_num) cStar_pos)) (Real.rpow_pos_of_pos hc0 _)
    linarith
  have hnodes := generalWeight_nodes_lower prob phi (Rm := Rm) (R := R) (u₁ := u₁ n)
    ⟨ρ, lt_of_le_of_lt hRmax hρR, hdiff_phi⟩
    (fun x hx => him_phi x (hx.trans hRmax))
    (fun u hu => ⟨(hcl_phi u (hu.trans hRmax)).1.trans hm13_le,
      (hcl_phi u (hu.trans hRmax)).2.trans hm1_le⟩)
    hRm_le_A hdiff_psi hder_n hu1_mem hpsi_u1 hpsi_im hpsi_nn
    hphi_lo hphi_hi hgood.2 hR_range.2 (h12_ge.trans hR_range.1)
  have hnodes_lb : κ_node * (c n) ^ (-(1 / 3 : ℝ)) ≤ lowerPNodes N (lowerH prob phi (c n) (g n) R) := by
    refine le_trans ?_ hnodes
    dsimp [κ_node]
    have hAi : 0 < airyAi' (airyZero 1) ^ 2 := by have := airyAi'_first_pos; positivity
    have hκ := gwSlopeKappa_pos
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hAi.le
    calc (1 / 4) * gwSlopeKappa * (ε / (4 * cStar)) * (c n) ^ (-(1 / 3 : ℝ))
        = (1 / 4) * gwSlopeKappa * ((ε / (4 * cStar)) * (c n) ^ (-(1 / 3 : ℝ))) := by ring
      _ ≤ (1 / 4) * gwSlopeKappa * (u₁ n - (phi (c n) (airyZero 1 : ℂ)).re) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
  have hvac_nn : 0 ≤ prob.gVac (c n / 12) (g n) / (2 * π * prob.cardyNorm (c n / 12) (g n)) :=
    div_nonneg hwf_n.2.2.1 (mul_nonneg (by positivity) hM_pos.le)
  have ht1_hi : t₁ n ≤ virasoroDeltaChart (c n) (airyZero 1 - quantC1DeltaStar) := by
    rw [← hΔ_eq]
    have hd_le := quantC1DeltaStar_le
    have hA_ge : |airyZero 1| + quantC1DeltaStar ≤ virasoroAC (c n) ^ 2 := by
      have : 2 * |airyZero 1| ≤ Rm := h12_ge.trans (hR_range.1.trans hR_range.2)
      have ha1_abs : 0 ≤ |airyZero 1| := abs_nonneg _
      linarith [hRm_le_A]
    have hmem_lo : airyZero 1 - quantC1DeltaStar ∈
        Icc (-(virasoroAC (c n) ^ 2)) (virasoroAC (c n) ^ 2) := by
      constructor <;> linarith [neg_abs_le (airyZero 1), le_abs_self (airyZero 1), quantC1DeltaStar_pos]
    have hmem_u1 : u₁ n ∈ Icc (-(virasoroAC (c n) ^ 2)) (virasoroAC (c n) ^ 2) := by
      constructor <;> linarith [hu1_mem.1, hu1_mem.2, neg_abs_le (airyZero 1), le_abs_self (airyZero 1),
        quantC1DeltaStar_pos]
    exact (virasoroDeltaChart_strictAnti hc0).antitoneOn hmem_lo hmem_u1 hu1_mem.1
  have hcomb_ub := (abs_le.mp (hcomb_n (t₁ n) (g n) hwf_n ht1_hi N R hgood hR_range heta_le)).2
  have hboas_lb := hboas_n (t₁ n) (g n) hwf_n ht1_hi N R hgood hR_range
  have hp13 : 0 < (c n) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hcontra : (κ_node - 2 * η) * (c n) ^ (-(1 / 3 : ℝ)) ≤ 0 := by linarith
  have hpos : 0 < (κ_node - 2 * η) * (c n) ^ (-(1 / 3 : ℝ)) := by
    dsimp [η]; exact mul_pos (by linarith) hp13
  linarith

/-- **`pmix:liminf` from per-component mesoscopic inputs**: discharges `hcomp` of
`pmix_liminf_of_component_c0` (`Mixtures/O1Liminf.lean`) with `c₀*(w, Q_i) = c0StarOf`. -/
theorem pmix_liminf_of_mesoscopic_inputs (M : MixtureData)
    (Gout : Fin M.s → ℂ → ℂ) (γ0 c1 : Fin M.s → ℝ) (hc1 : ∀ i, 0 < c1 i)
    (phi : Fin M.s → ℝ → ℂ → ℂ) (uhat : Fin M.s → ℝ → ℝ → ℝ)
    (hchart : ∀ i, LowerChart (c0StarOf (M.Q i).w (M.Q i).hw (M.Q i))
      (γ0 i) (c1 i) (phi i) (uhat i))
    (hcomb : ∀ i, MesoscopicCombinedInput (M.Q i) (Gout i) (phi i) (uhat i))
    (hboas : ∀ i, MesoscopicBoasInput (M.Q i) (Gout i) (phi i) (uhat i)) :
    let c0 : Fin M.s → ℝ := fun i => c0StarOf (M.Q i).w (M.Q i).hw (M.Q i)
    let m0 := Finset.univ.inf' ⟨⟨0, M.hs⟩, Finset.mem_univ _⟩ (fun i => c0 i - 12 * xiBar * M.r i)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      m0 - ε ≤ M.toSource.T_weak c - TStar c ∧ M.toSource.T_weak c - TStar c ≤ M.toSource.T_V c - TStar c) ∧
    (m0 ≤ Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ∧
      Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ≤
        Filter.liminf (fun c : ℝ => M.toSource.T_V c - TStar c) atTop) :=
  pmix_liminf_of_component_c0 M
    (fun i => c0StarOf (M.Q i).w (M.Q i).hw (M.Q i))
    (fun i => generalWeight_T_weak_c0_lower_of_inputs (M.Q i) (M.Q i).hw
      (Gout i) (hc1 i) (hchart i) (hcomb i) (hboas i))

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_T_weak_c0_lower_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_T_weak_c0_lower_of_inputs

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pmix_liminf_of_mesoscopic_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pmix_liminf_of_mesoscopic_inputs
