module

public import FormalResearch.ModularBootstrap.Rigidity.QuantChartTransferSrc
public import FormalResearch.ModularBootstrap.Rigidity.QuantRigidityRatesAux
public import FormalResearch.ModularBootstrap.Mixtures.SourceOneLevelClusters
public import FormalResearch.ModularBootstrap.Mixtures.SingleLevelSrc
public import FormalResearch.ModularBootstrap.Mixtures.FloorSufficiency

/-!
# Quantitative Rigidity Rates for Common and Dominated Sources (`rig:R` and `sr:single-level`(a))

Paper sources:
* `CFT/modular_bootstrap/paper/rigidity.tex` (Theorem R, `rig:R` `(R1)`–`(R3)`, and second
  Remark bullet extending `rig:R` under `Att` to any Cardy weight satisfying `(W1)`–`(W4)`).
* `CFT/modular_bootstrap/paper/positive_mixtures.tex` (Theorem PM(3), `pmix:main`;
  Theorem PM.12(a), `pmix:rigidity`; Proposition PM-S0, `pmix:floor-criterion`).
* `CFT/modular_bootstrap/paper/spectral_rigidity.tex` (Corollary `sr:single-level`(a)) and
  `CFT/modular_bootstrap/paper/dual_spectrum_limit.tex` (`dsl:hb-clusters` /
  `dsl:one-level-clusters`: quantitative Airy-coordinate position rates of the canonical
  one-level cluster locations `t_k^*` for common and uniformly dominated sources).

## Main declarations
* `rig_R_rates_src` (`rig:R`, source form): for every `C : CommonSource` and every family of
  weakly feasible source tests `g` along `c' → ∞` satisfying `Att`
  (`(leastThreshold g - ξ̄ c') / c'^{1/3} → A_opt`), with the paper's exact error parameter
  `E = c'^{-1/3} log c' + |s₁(c') - s₁^*|` (`s₁(c') = (√(3 t₁(g)/c') - ξ_*) / c'^{-2/3}`):
  - `(R1)` uniform error `O_{R₀, k}(E^{1/6})` for
    `iteratedDeriv k (tipRescaleSrc C.src c' g) - iteratedDeriv k phiStar` on `closedBall 0 R₀`
    for every radius `R₀ > 0` and derivative order `k : ℕ`;
  - `(R2)` global `L¹(ℝ)` rate `‖fullLineSrc C.src c' g - phiStar‖₁ = O(E^{1/6})` and normalised
    vacuum rate `0 ≤ γ = g_vac / (2π M[g]) = O(E^{1/6})`;
  - `(R3)` for each fixed `n ≥ 2`, isolating disc `ball s_n r₀` with Rouché zero count `2`,
    general zero-location rate `O_n(E^{1/12})`, complex double-zero rate `O_n(E^{1/6})`, and
    automatic real-double-zero rate `O_n(E^{1/6})` with exact real `g`-zero correspondence.
* `sr_single_level_position_rate_src` (`sr:single-level`(a) / `dsl:one-level-clusters`): for every
  `C : CommonSource`, `K ≥ 1`, `R_K ∈ (|a_K|, |a_{K+1}|)`, and `c_n → ∞`, the canonical one-level
  cluster positions `tStar : Fin K → ℕ → ℝ` satisfy
  `uAiry (c n) (tStar ⟨0, hK⟩ n) = airyZero 1 + O((c n)^{-1/3})` at `k = 1` and
  `uAiry (c n) (tStar k n) = airyNode k.1 + O_k((c n)^{-1/18} (log (c n))^{1/6})` for `2 ≤ k ≤ K`
  (`1 ≤ k.1`).
* `rig_R_rates_dominated` and `sr_single_level_position_rate_dominated`: direct corollaries for
  any Laplace-positive compactly supported source (`0 < src.zeroMass`, `∀ x > 0, 0 < src.ampl x`,
  `ds:uniform-floor`) via `CommonSource.ofCriterion`.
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

/-! ### Section 1: Filter-General `Att → s₁ → s1`, Real-Axis Sign/Zero Helpers, and `(R3)` Engine -/

/-- Algebraic convergence of the tip blow-up coordinate
`s(c', t) := (√(3 t / c') - ξ_*) / tipEps c'` to `s1` under `Att`
(`(t - ξ̄ c') / c'^{1/3} → Aopt`) along any filter `p` with `c' → ∞`, requiring no lower-bound
theorem (`√(3 t / c') + ξ_* → 2 ξ_* > 0`). -/
lemma tendsto_tipS1_of_att {ι : Type*} {p : Filter ι}
    {c' t : ι → ℝ} (hc' : Tendsto c' p atTop)
    (hAtt : Tendsto (fun j => (t j - xiBar * c' j) / (c' j) ^ (1 / 3 : ℝ)) p (nhds Aopt)) :
    Tendsto (fun j => (Real.sqrt (3 * t j / c' j) - xiStar) / tipEps (c' j)) p (nhds s1) := by
  have hξ : 0 < xiStar := xiStar_pos
  let q : ι → ℝ := fun j => (t j - xiBar * c' j) / (c' j) ^ (1 / 3 : ℝ)
  have hq : Tendsto q p (nhds Aopt) := hAtt
  have hc_neg : Tendsto (fun j => (c' j) ^ (-(2 / 3 : ℝ))) p (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc'
  have hrem : Tendsto (fun j => 3 * q j * (c' j) ^ (-(2 / 3 : ℝ))) p (nhds 0) := by
    simpa only [mul_zero] using (hq.const_mul (3 : ℝ)).mul hc_neg
  have hrad_lim : Tendsto (fun j => 3 * t j / c' j) p (nhds (xiStar ^ 2)) := by
    have h1 : Tendsto (fun j => xiStar ^ 2 + 3 * q j * (c' j) ^ (-(2 / 3 : ℝ))) p
        (nhds (xiStar ^ 2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hrem
    refine h1.congr' ?_
    filter_upwards [hc'.eventually (eventually_gt_atTop (0 : ℝ))] with j hcp
    have hp13 : (c' j) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hcp _).ne'
    have ht_eq : t j = xiBar * c' j + q j * (c' j) ^ (1 / 3 : ℝ) := by
      dsimp [q]; field_simp [hp13]; ring
    have hpow : (c' j) ^ (1 / 3 : ℝ) / c' j = (c' j) ^ (-(2 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hcp]; norm_num
    rw [ht_eq]
    symm
    calc 3 * (xiBar * c' j + q j * (c' j) ^ (1 / 3 : ℝ)) / c' j
        = 3 * xiBar + 3 * q j * ((c' j) ^ (1 / 3 : ℝ) / c' j) := by
            field_simp [hcp.ne']
      _ = xiStar ^ 2 + 3 * q j * (c' j) ^ (-(2 / 3 : ℝ)) := by
            rw [hpow]; unfold xiBar; ring
  have hsqrt_lim : Tendsto (fun j => Real.sqrt (3 * t j / c' j)) p (nhds xiStar) := by
    have h1 := (Real.continuous_sqrt.tendsto (xiStar ^ 2)).comp hrad_lim
    rwa [Real.sqrt_sq hξ.le] at h1
  have hden_lim : Tendsto (fun j => Real.sqrt (3 * t j / c' j) + xiStar) p
      (nhds (2 * xiStar)) := by
    simpa only [Function.comp_def, two_mul] using hsqrt_lim.add_const xiStar
  have h2ξ_ne : 2 * xiStar ≠ 0 := by positivity
  have hquot_lim : Tendsto (fun j => (3 * q j) / (Real.sqrt (3 * t j / c' j) + xiStar)) p
      (nhds ((3 * Aopt) / (2 * xiStar))) :=
    (hq.const_mul (3 : ℝ)).div hden_lim h2ξ_ne
  have hlim_eq : (3 * Aopt) / (2 * xiStar) = s1 := by
    rw [Aopt_eq_mul_s1]
    field_simp [hξ.ne']
  rw [hlim_eq] at hquot_lim
  refine hquot_lim.congr' ?_
  filter_upwards [hc'.eventually (eventually_gt_atTop (0 : ℝ)),
    hrad_lim.eventually (eventually_ge_nhds (show (0 : ℝ) < xiStar ^ 2 by positivity))] with
    j hcp hrad_nn
  have hε_pos : 0 < tipEps (c' j) := tipEps_pos hcp
  have hden_pos : 0 < Real.sqrt (3 * t j / c' j) + xiStar :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hξ
  have hp13 : (c' j) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hcp _).ne'
  have ht_eq : t j = xiBar * c' j + q j * (c' j) ^ (1 / 3 : ℝ) := by
    dsimp [q]; field_simp [hp13]; ring
  have hpow : (c' j) ^ (1 / 3 : ℝ) / c' j = tipEps (c' j) := by
    unfold tipEps
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hcp]; norm_num
  have hsq_diff : (Real.sqrt (3 * t j / c' j)) ^ 2 - xiStar ^ 2 = 3 * q j * tipEps (c' j) := by
    rw [Real.sq_sqrt hrad_nn, ht_eq]
    calc 3 * (xiBar * c' j + q j * (c' j) ^ (1 / 3 : ℝ)) / c' j - xiStar ^ 2
        = 3 * xiBar + 3 * q j * ((c' j) ^ (1 / 3 : ℝ) / c' j) - xiStar ^ 2 := by
            field_simp [hcp.ne']
      _ = 3 * q j * tipEps (c' j) := by
            rw [hpow]; unfold xiBar; ring
  rw [div_eq_div_iff hden_pos.ne' hε_pos.ne']
  calc 3 * q j * tipEps (c' j)
      = (Real.sqrt (3 * t j / c' j)) ^ 2 - xiStar ^ 2 := hsq_diff.symm
    _ = (Real.sqrt (3 * t j / c' j) - xiStar) * (Real.sqrt (3 * t j / c' j) + xiStar) := by ring

/-- Zero-slack bridge for a weakly feasible `CommonSource` test at `12 * C.a₀ ≤ c'`:
weak feasibility and zero-slack feasibility hold at `leastThreshold g`, with nonnegative normalised
vacuum pairing `γ = gVac / (2π M[g]) = -(M[g]⁻¹ ∫₀^∞ g V)`. -/
lemma isSlackFeasible_zero_of_isWeaklyFeasible_src (C : CommonSource) {c' T : ℝ}
    (hc'_a₀ : 12 * C.a₀ ≤ c') {g : ℝ → ℝ}
    (hwf : C.src.IsWeaklyFeasible (c' / 12) T g) :
    C.src.IsWeaklyFeasible (c' / 12) (leastThreshold g) g ∧
    C.src.IsSlackFeasible (c' / 12) (leastThreshold g) 0 g ∧
    0 ≤ C.src.gVac (c' / 12) g / (2 * π * C.src.cardyNorm (c' / 12) g) ∧
    |C.src.gVac (c' / 12) g / (2 * π * C.src.cardyNorm (c' / 12) g)| =
      |(C.src.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t| := by
  have ha : C.a₀ ≤ c' / 12 := by linarith only [hc'_a₀]
  have hwf_lt : C.src.IsWeaklyFeasible (c' / 12) (leastThreshold g) g :=
    ⟨hwf.1, hwf.2.1, hwf.2.2.1, leastThreshold_tail hwf.1.cont (fun t ht => hwf.2.2.2 t ht)⟩
  have hM_pos : 0 < C.src.cardyNorm (c' / 12) g :=
    cardyNorm_pos_of_nonzero_src C ha hwf.1 hwf.2.1
  have hsf : C.src.IsSlackFeasible (c' / 12) (leastThreshold g) 0 g :=
    hwf_lt.toSlackZero hM_pos
  have hvac_nn : 0 ≤ C.src.gVac (c' / 12) g := hwf.2.2.1
  have hγ_nn : 0 ≤ C.src.gVac (c' / 12) g / (2 * π * C.src.cardyNorm (c' / 12) g) :=
    div_nonneg hvac_nn (by positivity [Real.pi_pos, hM_pos])
  have hγ_eq : C.src.gVac (c' / 12) g / (2 * π * C.src.cardyNorm (c' / 12) g) =
      -((C.src.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t) := by
    unfold ShiftSource.gVac
    have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
    have hM_ne : C.src.cardyNorm (c' / 12) g ≠ 0 := hM_pos.ne'
    field_simp [hpi_ne, hM_ne]
  exact ⟨hwf_lt, hsf, hγ_nn, by rw [hγ_eq, abs_neg]⟩

/-- Real-axis tail nonnegativity of `tipRescaleSrc src c' g` above
`s₁ = (√(3 t₁ / c') - ξ_*) / tipEps c'` whenever `0 ≤ cardyV` on `[0, ∞)` and `0 ≤ g` on `[t₁, ∞)`. -/
lemma tipRescaleSrc_nonneg_tail {src : ShiftSource} {c' t₁ : ℝ} (hc' : 0 < c') (ht₁ : 0 ≤ t₁)
    (hV_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ src.cardyV (c' / 12) t)
    {g : ℝ → ℝ} (hg : TestClass src (c' / 12) g) (hM_pos : 0 < src.cardyNorm (c' / 12) g)
    (htail : ∀ t ≥ t₁, 0 ≤ g t) {s : ℝ}
    (hs : (Real.sqrt (3 * t₁ / c') - xiStar) / tipEps c' ≤ s) :
    0 ≤ (tipRescaleSrc src c' g (s : ℂ)).re := by
  have hε_pos : 0 < tipEps c' := tipEps_pos hc'
  let s₁ : ℝ := (Real.sqrt (3 * t₁ / c') - xiStar) / tipEps c'
  have hbs₁ : tipBReal c' s₁ = Real.sqrt (3 * t₁ / c') := by
    unfold tipBReal; dsimp [s₁]; field_simp [hε_pos.ne']; ring
  have hbs₁_nn : 0 ≤ tipBReal c' s₁ := hbs₁ ▸ Real.sqrt_nonneg _
  have hbs_ge : tipBReal c' s₁ ≤ tipBReal c' s := by
    unfold tipBReal
    have hm := mul_le_mul_of_nonneg_left hs hε_pos.le
    linarith only [hm]
  have hbs_nn : 0 ≤ tipBReal c' s := hbs₁_nn.trans hbs_ge
  have hts_ge : t₁ ≤ tipTReal c' s := by
    unfold tipTReal
    have hsq_ge : (tipBReal c' s₁) ^ 2 ≤ (tipBReal c' s) ^ 2 :=
      pow_le_pow_left₀ hbs₁_nn hbs_ge 2
    have hts₁ : c' * (tipBReal c' s₁) ^ 2 / 3 = t₁ := by
      rw [hbs₁, Real.sq_sqrt (by positivity)]; field_simp [hc'.ne']
    calc t₁ = c' * (tipBReal c' s₁) ^ 2 / 3 := hts₁.symm
      _ ≤ c' * (tipBReal c' s) ^ 2 / 3 := by
          have hm := mul_le_mul_of_nonneg_left hsq_ge hc'.le
          linarith only [hm]
  have hts_nn : 0 ≤ tipTReal c' s := ht₁.trans hts_ge
  rw [tipRescaleSrc_real_on_real hc' hg s, Complex.ofReal_re]
  have hV_s : 0 ≤ src.cardyV (c' / 12) (tipTReal c' s) := hV_nn hts_nn
  have hg_s : 0 ≤ g (tipTReal c' s) := htail _ hts_ge
  positivity

/-- On `{x : ℝ | 0 < tipBReal c' x}`, real zeros of `tipRescaleSrc src c' g` coincide with zeros
of `g (tipTReal c' x)` whenever `0 < src.cardyV (c' / 12) t` on `(0, ∞)`. -/
lemma tipRescaleSrc_real_eq_zero_iff {src : ShiftSource} {c' x : ℝ} (hc' : 0 < c')
    (hV_pos : ∀ {t : ℝ}, 0 < t → 0 < src.cardyV (c' / 12) t)
    {g : ℝ → ℝ} (hg : TestClass src (c' / 12) g)
    (hM_pos : 0 < src.cardyNorm (c' / 12) g) (hb_pos : 0 < tipBReal c' x) :
    tipRescaleSrc src c' g (x : ℂ) = 0 ↔ g (tipTReal c' x) = 0 := by
  have ht_pos : 0 < tipTReal c' x := by unfold tipTReal; positivity
  have hVt : 0 < src.cardyV (c' / 12) (tipTReal c' x) := hV_pos ht_pos
  have hε_pos : 0 < tipEps c' := tipEps_pos hc'
  rw [tipRescaleSrc_real_on_real hc' hg x, Complex.ofReal_eq_zero]
  have hpref_pos : 0 < tipEps c' * (2 * c' / 3) * tipBReal c' x *
      src.cardyV (c' / 12) (tipTReal c' x) := by positivity
  rw [div_eq_zero_iff]
  constructor
  · rintro (hmul | hM0)
    · exact (mul_eq_zero.mp hmul).resolve_left hpref_pos.ne'
    · exact absurd hM0 hM_pos.ne'
  · intro hg0
    left
    rw [hg0, mul_zero]

/-- Reusable `(R1) ⟹ (R3)` zero-location engine (`rig:R`(R3), `rigidity.tex`):
given compact uniform `O(E^{1/6})` convergence of `Φ j` to `phiStar`, disc holomorphy, real-axis
reality and tail nonnegativity above `s₁ j → s1`, and real zero correspondence with `g j`,
deduces isolating discs `ball (sNode n) r₀` (`n ≥ 2`) with Rouché count `2`, `O_n(E^{1/12})`
zero-location rate, `O_n(E^{1/6})` double-zero rate, and automatic real-double-zero rate
`O_n(E^{1/6})`. -/
lemma rig_R3_rates_of_profile {ι : Type*} {p : Filter ι}
    {c' s₁ E : ι → ℝ} {Φ : ι → ℂ → ℂ} {g : ι → ℝ → ℝ}
    (hc' : Tendsto c' p atTop)
    (hs₁_lim : Tendsto s₁ p (nhds s1))
    (hE_pos : ∀ᶠ j in p, 0 < E j)
    (hE_lim : Tendsto E p (nhds 0))
    (hholo : ∀ R : ℝ, 0 < R → ∀ᶠ j in p, DifferentiableOn ℂ (Φ j) (ball (0 : ℂ) R))
    (hR1_0 : ∀ R₀ : ℝ, 0 < R₀ → ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ᶠ j in p, ∀ z ∈ closedBall (0 : ℂ) R₀, ‖Φ j z - phiStar z‖ ≤ C₀ * (E j) ^ (1 / 6 : ℝ))
    (hreal_im : ∀ᶠ j in p, ∀ y : ℝ, (Φ j (y : ℂ)).im = 0)
    (hreal_nn : ∀ᶠ j in p, ∀ y : ℝ, s₁ j ≤ y → 0 ≤ (Φ j (y : ℂ)).re)
    (hzero_iff : ∀ᶠ j in p, ∀ x : ℝ, 0 < tipBReal (c' j) x →
      (Φ j (x : ℂ) = 0 ↔ g j (tipTReal (c' j) x) = 0)) :
    ∀ n : ℕ, 2 ≤ n → ∃ (r₀ C : ℝ), 0 < r₀ ∧ 0 < C ∧
      (∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ j in p,
        (∀ z ∈ sphere (sNode n : ℂ) r, Φ j z ≠ 0) ∧
        zeroCount (Φ j) (sNode n : ℂ) r = 2) ∧
      (∀ᶠ j in p,
        (∀ z ∈ ball (sNode n : ℂ) r₀, Φ j z = 0 →
          ‖z - (sNode n : ℂ)‖ ≤ C * (E j) ^ (1 / 12 : ℝ)) ∧
        (∀ ζ ∈ ball (sNode n : ℂ) r₀, Φ j ζ = 0 → deriv (Φ j) ζ = 0 →
          ‖ζ - (sNode n : ℂ)‖ ≤ C * (E j) ^ (1 / 6 : ℝ)) ∧
        (∀ x : ℝ, |x - sNode n| < r₀ →
          (Φ j (x : ℂ) = 0 ↔ g j (tipTReal (c' j) x) = 0) ∧
          (Φ j (x : ℂ) = 0 →
            deriv (Φ j) (x : ℂ) = 0 ∧ |x - sNode n| ≤ C * (E j) ^ (1 / 6 : ℝ)))) := by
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
  obtain ⟨C₀, hC₀_pos, hC₀_ev⟩ := hR1_0 R_big hRbig_pos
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
  have hdiff_r1 : ∀ᶠ j in p, DifferentiableOn ℂ (Φ j) (ball (sNode n : ℂ) r₁) :=
    (hholo (R_big + 1) (by linarith only [hRbig_pos])).mono fun _ hd => hd.mono hball_sub_open
  have hrate_r1 : ∀ᶠ j in p, ∀ z ∈ ball (sNode n : ℂ) r₁,
      ‖Φ j z - phiStar z‖ ≤ C₀ * (E j) ^ (1 / 6 : ℝ) := by
    filter_upwards [hC₀_ev] with j hj z hz
    exact hj z (hball_sub_cl hz)
  obtain ⟨⟨C, hC_pos, hloc_ev⟩, hrouche⟩ :=
    hfam hC₀_pos.le hE_pos hE_lim hdiff_r1 hrate_r1
  refine ⟨r₀, C, hr₀_pos, hC_pos, fun r hr hr_le =>
    hrouche r hr (lt_of_le_of_lt hr_le hr₀_lt_r₁), ?_⟩
  have hs₁_near : ∀ᶠ j in p, s₁ j < s1 + (sNode n - s1) / 3 :=
    hs₁_lim.eventually (eventually_lt_nhds (by linarith only [hgap_pos]))
  have hε_small : ∀ᶠ j in p, tipEps (c' j) * R_big < xiStar / 2 := by
    have h0 : Tendsto (fun j => tipEps (c' j) * R_big) p (nhds 0) := by
      have hn23 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc'
      simpa only [Function.comp_def, tipEps, zero_mul] using hn23.mul_const R_big
    exact h0.eventually (eventually_lt_nhds (half_pos xiStar_pos))
  filter_upwards [hc'.eventually (eventually_gt_atTop (0 : ℝ)), hloc_ev, hdiff_r1,
    hreal_im, hreal_nn, hzero_iff, hs₁_near, hε_small] with
    j hc_pos ⟨hz_12, hdz_6⟩ hdj him_j hnn_j hiff_j hs₁_j hε_j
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
  refine ⟨hiff_j x hb_pos, fun h0 => ?_⟩
  have hdiff_x : DifferentiableAt ℂ (Φ j) (x : ℂ) :=
    hdj.differentiableAt (isOpen_ball.mem_nhds (hball_r0_r1 hx_ball_r0))
  have hreal_ev : ∀ᶠ y : ℝ in 𝓝 x, (Φ j (y : ℂ)).im = 0 :=
    Eventually.of_forall him_j
  have hx_gt_s1 : s₁ j < x := by
    have h1 : -(r₀ : ℝ) < x - sNode n := (abs_lt.mp hx).1
    have h2 : r₀ ≤ (sNode n - s1) / 3 := min_le_right _ _
    linarith only [hs₁_j, h1, h2, hgap_pos]
  have hnn_ev : ∀ᶠ y : ℝ in 𝓝 x, 0 ≤ (Φ j (y : ℂ)).re := by
    filter_upwards [Ioi_mem_nhds hx_gt_s1] with y hy
    exact hnn_j y (mem_Ioi.mp hy).le
  have hderiv0 : deriv (Φ j) (x : ℂ) = 0 :=
    deriv_eq_zero_of_real_zero_nonneg hdiff_x hreal_ev hnn_ev h0
  have hnorm_le : ‖(x : ℂ) - (sNode n : ℂ)‖ ≤ C * (E j) ^ (1 / 6 : ℝ) :=
    hdz_6 (x : ℂ) (by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith only [hx, hr₀_lt_half]) hderiv0
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm_le
  exact ⟨hderiv0, hnorm_le⟩

/-! ### Section 2: Quantitative Theorem R (`rig:R`, `(R1)`–`(R3)`) for `CommonSource` -/

/-- **Quantitative Theorem R (`rig:R`, `(R1)`–`(R3)`) for every `CommonSource`**
(`CFT/modular_bootstrap/paper/rigidity.tex`, Theorem R and second Remark bullet;
`CFT/modular_bootstrap/paper/positive_mixtures.tex`, Theorem PM.12(a)):
For every `C : CommonSource` and every asymptotic family of weakly feasible tests `g` along
`c' → ∞` satisfying `Att` (`(leastThreshold (g j) - ξ̄ (c' j)) / (c' j)^{1/3} → Aopt`), write
`Φ_j := tipRescaleSrc C.src (c' j) (g j)`,
`s₁(c' j) := (√(3 leastThreshold (g j) / c' j) - ξ_*) / tipEps (c' j)`,
`γ_j := C.src.gVac (c' j / 12) (g j) / (2π M_src[g j])`, and
`E_j := (c' j)^{-1/3} log (c' j) + |s₁(c' j) - s₁^*|` (`s₁^* = s1 = |a₁| / β`):
* `s₁(c' j) → s₁^*`, `0 < E_j` eventually, and `E_j → 0`;
* **(R1)** for every radius `R₀ > 0` and every derivative order `k : ℕ`,
  `sup_{‖z‖ ≤ R₀} ‖(Φ_j)^{(k)}(z) - Φ_*^{(k)}(z)‖ = O_{R₀, k}(E_j^{1/6})`;
* **(R2)** `∫_ℝ ‖fullLineSrc C.src (c' j) (g j) s - Φ_*(s)‖ ds = O(E_j^{1/6})` and
  `0 ≤ γ_j = O(E_j^{1/6})`;
* **(R3)** for each fixed `n ≥ 2`, there exist `r₀ > 0` and `C > 0` such that:
  - for every `0 < r ≤ r₀`, eventually `Φ_j` is nonzero on `sphere s_n r` and has
    `zeroCount Φ_j s_n r = 2`;
  - every zero `z ∈ ball s_n r₀` of `Φ_j` satisfies `‖z - s_n‖ ≤ C E_j^{1/12}`;
  - every double zero `ζ ∈ ball s_n r₀` (`Φ_j ζ = Φ_j' ζ = 0`) satisfies
    `‖ζ - s_n‖ ≤ C E_j^{1/6}`;
  - every real point `x` with `|x - s_n| < r₀` satisfies
    `Φ_j(x) = 0 ↔ g_j(tipTReal (c' j) x) = 0`, and any such real zero automatically has
    `Φ_j'(x) = 0` and `|x - s_n| ≤ C E_j^{1/6}`. -/
theorem rig_R_rates_src (C : CommonSource)
    {ι : Type*} {p : Filter ι}
    {c' : ι → ℝ} (hc' : Tendsto c' p atTop) (g : ι → ℝ → ℝ)
    (hg : ∀ᶠ j in p, ∃ T : ℝ, C.src.IsWeaklyFeasible (c' j / 12) T (g j))
    (hAtt : Tendsto (fun j => (leastThreshold (g j) - xiBar * c' j) / (c' j) ^ (1 / 3 : ℝ))
      p (nhds Aopt)) :
    let Φ : ι → ℂ → ℂ := fun j => tipRescaleSrc C.src (c' j) (g j)
    let s₁ : ι → ℝ := fun j =>
      (Real.sqrt (3 * leastThreshold (g j) / c' j) - xiStar) / tipEps (c' j)
    let γ : ι → ℝ := fun j =>
      C.src.gVac (c' j / 12) (g j) / (2 * Real.pi * C.src.cardyNorm (c' j / 12) (g j))
    let E : ι → ℝ := fun j => (c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j) + |s₁ j - s1|
    (Tendsto s₁ p (nhds s1) ∧ (∀ᶠ j in p, 0 < E j) ∧ Tendsto E p (nhds 0)) ∧
    (∀ R₀ : ℝ, 0 < R₀ → ∀ k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧
      ∀ᶠ j in p, ∀ z ∈ closedBall (0 : ℂ) R₀,
        ‖iteratedDeriv k (Φ j) z - iteratedDeriv k phiStar z‖ ≤
          C_k * (E j) ^ (1 / 6 : ℝ)) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ j in p,
      (∫ s : ℝ, ‖fullLineSrc C.src (c' j) (g j) s - phiStar (s : ℂ)‖) ≤
        C₂ * (E j) ^ (1 / 6 : ℝ) ∧
      0 ≤ γ j ∧ |γ j| ≤ C₂ * (E j) ^ (1 / 6 : ℝ)) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ (r₀ C_n : ℝ), 0 < r₀ ∧ 0 < C_n ∧
      (∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ j in p,
        (∀ z ∈ sphere (sNode n : ℂ) r, Φ j z ≠ 0) ∧
        zeroCount (Φ j) (sNode n : ℂ) r = 2) ∧
      (∀ᶠ j in p,
        (∀ z ∈ ball (sNode n : ℂ) r₀, Φ j z = 0 →
          ‖z - (sNode n : ℂ)‖ ≤ C_n * (E j) ^ (1 / 12 : ℝ)) ∧
        (∀ ζ ∈ ball (sNode n : ℂ) r₀, Φ j ζ = 0 → deriv (Φ j) ζ = 0 →
          ‖ζ - (sNode n : ℂ)‖ ≤ C_n * (E j) ^ (1 / 6 : ℝ)) ∧
        (∀ x : ℝ, |x - sNode n| < r₀ →
          (Φ j (x : ℂ) = 0 ↔ g j (tipTReal (c' j) x) = 0) ∧
          (Φ j (x : ℂ) = 0 →
            deriv (Φ j) (x : ℂ) = 0 ∧ |x - sNode n| ≤ C_n * (E j) ^ (1 / 6 : ℝ))))) := by
  intro Φ s₁ γ E
  obtain ⟨⟨c₀_bl, ε₀_bl, C_glob, hc₀_bl, hε₀_bl, hCglob_pos, hglob_bl⟩, hloc_bl⟩ :=
    airy_blnorm_s_quant_of_common C
  obtain ⟨c₀_H, _, hholo_tip⟩ := tipRescaleSrc_holo_exists C
  let K_E : ℝ := max 1 betaTip
  have hKE_pos : 0 < K_E := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKE_sixth_pos : 0 < K_E ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hKE_pos _
  have hs₁_lim : Tendsto s₁ p (nhds s1) := tendsto_tipS1_of_att hc' hAtt
  have hlog_lim : Tendsto (fun j => (c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j)) p (nhds 0) :=
    tendsto_rpow_neg_third_mul_log.comp hc'
  have habs_lim : Tendsto (fun j => |s₁ j - s1|) p (nhds 0) := by
    have hsub : Tendsto (fun j => s₁ j - s1) p (nhds 0) := by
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
    have ht2 : 0 ≤ |s₁ j - s1| := abs_nonneg _
    dsimp [E]
    linarith only [ht1, ht2]
  have h_setup_ev : ∀ᶠ j in p,
      0 < c' j ∧
      C.a₀ ≤ c' j / 12 ∧
      C.src.IsWeaklyFeasible (c' j / 12) (leastThreshold (g j)) (g j) ∧
      C.src.IsSlackFeasible (c' j / 12) (leastThreshold (g j)) 0 (g j) ∧
      0 ≤ γ j ∧
      |γ j| =
        |(C.src.cardyNorm (c' j / 12) (g j))⁻¹ *
          ∫ t in Ioi (0 : ℝ), g j t * C.src.cardyV (c' j / 12) t| ∧
      0 < quantBlnormEps (c' j) (leastThreshold (g j)) 0 ∧
      quantBlnormEps (c' j) (leastThreshold (g j)) 0 ≤ K_E * E j ∧
      (quantBlnormEps (c' j) (leastThreshold (g j)) 0) ^ (1 / 6 : ℝ) ≤
        K_E ^ (1 / 6 : ℝ) * (E j) ^ (1 / 6 : ℝ) := by
    filter_upwards [hc'.eventually (eventually_ge_atTop (max (Real.exp 1) (24 * C.a₀))),
      hg] with j hcj ⟨T, hwf⟩
    have hc_exp : Real.exp 1 ≤ c' j := (le_max_left _ _).trans hcj
    have hc_pos : 0 < c' j := lt_of_lt_of_le (Real.exp_pos 1) hc_exp
    have hc_24 : 24 * C.a₀ ≤ c' j := (le_max_right _ _).trans hcj
    have ha0 : 0 < C.a₀ := (C.at_ le_rfl).pos
    have hc_12 : 12 * C.a₀ ≤ c' j := by linarith only [hc_24, ha0]
    have ha : C.a₀ ≤ c' j / 12 := by linarith only [hc_12]
    obtain ⟨hwf_lt, hsf, hγ_nn, hγ_abs⟩ := isSlackFeasible_zero_of_isWeaklyFeasible_src C hc_12 hwf
    obtain ⟨_, hqb_pos, hqb_le⟩ := quantBlnormEps_zero_le_rigError (t := leastThreshold (g j)) hc_exp
    have hEj_nn : 0 ≤ E j := by
      have h1 : 0 ≤ K_E * E j := hqb_pos.le.trans hqb_le
      nlinarith only [h1, hKE_pos]
    have hqb_sixth : (quantBlnormEps (c' j) (leastThreshold (g j)) 0) ^ (1 / 6 : ℝ) ≤
        K_E ^ (1 / 6 : ℝ) * (E j) ^ (1 / 6 : ℝ) :=
      (Real.rpow_le_rpow hqb_pos.le hqb_le (by norm_num)).trans_eq
        (Real.mul_rpow hKE_pos.le hEj_nn)
    exact ⟨hc_pos, ha, hwf_lt, hsf, hγ_nn, hγ_abs, hqb_pos, hqb_le, hqb_sixth⟩
  have hholo_balls : ∀ R : ℝ, 0 < R → ∀ᶠ j in p,
      DifferentiableOn ℂ (Φ j) (ball (0 : ℂ) R) := fun R hR => by
    have hε0 : Tendsto (fun j => 2 * R * tipEps (c' j)) p (nhds 0) := by
      have hn23 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc'
      simpa only [Function.comp_def, tipEps, mul_zero] using hn23.const_mul (2 * R)
    filter_upwards [hc'.eventually (eventually_ge_atTop c₀_H), h_setup_ev,
      hε0.eventually (eventually_lt_nhds zero_lt_one)] with
      j hcj_H ⟨hc_pos, _, _, hsf, _⟩ hR_lt
    exact tipRescaleSrc_holo_ball hc_pos hR_lt (hholo_tip hcj_H hsf.1)
  -- Clause (R1): compact uniform rate on any `closedBall 0 R₀` for every derivative order `k`
  have hR1_all : ∀ R₀ : ℝ, 0 < R₀ → ∀ k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧
      ∀ᶠ j in p, ∀ z ∈ closedBall (0 : ℂ) R₀,
        ‖iteratedDeriv k (Φ j) z - iteratedDeriv k phiStar z‖ ≤
          C_k * (E j) ^ (1 / 6 : ℝ) := by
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
      hholo_balls (R₀ + 1) (by linarith only [hR₀]), h_setup_ev, hE_small] with
      j hcj_R hholo_j ⟨_, _, _, hsf, _, _, _, hqb_le, hqb_sixth⟩ hEj_lt z hz
    have hqb_lt : quantBlnormEps (c' j) (leastThreshold (g j)) 0 ≤ ε_R := by
      have h1 : K_E * E j < ε_R := (lt_div_iff₀' hKE_pos).mp hEj_lt
      linarith only [hqb_le, h1]
    have hdk := (hR_bl hcj_R le_rfl hsf hqb_lt z hz).2.2 k
    have hz_ball : z ∈ ball (0 : ℂ) (R₀ + 1) := by
      rw [mem_ball_zero_iff]
      have hzn : ‖z‖ ≤ R₀ := mem_closedBall_zero_iff.mp hz
      linarith only [hzn]
    have hcd1 : ContDiffAt ℂ k (Φ j) z :=
      (hholo_j.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz_ball)
    have hcd2 : ContDiffAt ℂ k phiStar z :=
      (differentiable_phiStar_all.analyticAt z).contDiffAt
    have hsub_eq : iteratedDeriv k (fun w => Φ j w - phiStar w) z =
        iteratedDeriv k (Φ j) z - iteratedDeriv k phiStar z :=
      iteratedDeriv_fun_sub hcd1 hcd2
    rw [← hsub_eq]
    have hfac_nn : 0 ≤ (k.factorial : ℝ) * C_R := by positivity
    calc ‖iteratedDeriv k (fun w => tipRescaleSrc C.src (c' j) (g j) w - phiStar w) z‖
        ≤ (k.factorial : ℝ) * C_R *
            (quantBlnormEps (c' j) (leastThreshold (g j)) 0) ^ (1 / 6 : ℝ) := hdk
      _ ≤ (k.factorial : ℝ) * C_R * (K_E ^ (1 / 6 : ℝ) * (E j) ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hqb_sixth hfac_nn
      _ = C_k * (E j) ^ (1 / 6 : ℝ) := by dsimp [C_k]; ring
  refine ⟨⟨hs₁_lim, hE_pos, hE_lim⟩, hR1_all, ?_, ?_⟩
  · -- Clause (R2): global `L¹(ℝ)` rate and normalised vacuum rate `γ`
    let C₂ : ℝ := C_glob * K_E ^ (1 / 6 : ℝ)
    have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
    have hE_small : ∀ᶠ j in p, E j < ε₀_bl / K_E :=
      hE_lim.eventually (eventually_lt_nhds (div_pos hε₀_bl hKE_pos))
    refine ⟨C₂, hC₂_pos, ?_⟩
    filter_upwards [hc'.eventually (eventually_ge_atTop c₀_bl), h_setup_ev, hE_small] with
      j hcj_0 ⟨_, _, _, hsf, hγ_nn, hγ_abs, _, hqb_le, hqb_sixth⟩ hEj_lt
    have hqb_lt : quantBlnormEps (c' j) (leastThreshold (g j)) 0 ≤ ε₀_bl := by
      have h1 : K_E * E j < ε₀_bl := (lt_div_iff₀' hKE_pos).mp hEj_lt
      linarith only [hqb_le, h1]
    obtain ⟨hl1, hvac⟩ := hglob_bl hcj_0 le_rfl hsf hqb_lt
    refine ⟨?_, hγ_nn, ?_⟩
    · exact (hl1.trans (mul_le_mul_of_nonneg_left hqb_sixth hCglob_pos.le)).trans_eq
        (by dsimp [C₂]; ring)
    · rw [hγ_abs]
      exact (hvac.trans (mul_le_mul_of_nonneg_left hqb_sixth hCglob_pos.le)).trans_eq
        (by dsimp [C₂]; ring)
  · -- Clause (R3): apply `rig_R3_rates_of_profile`
    refine rig_R3_rates_of_profile hc' hs₁_lim hE_pos hE_lim hholo_balls
      (fun R₀ hR₀ => by
        obtain ⟨C₀, hC₀_pos, h0⟩ := hR1_all R₀ hR₀ 0
        exact ⟨C₀, hC₀_pos, h0.mono fun j hj z hz => by simpa only [iteratedDeriv_zero] using hj z hz⟩)
      (h_setup_ev.mono fun j ⟨hc_pos, _, _, hsf, _⟩ y =>
        tipRescaleSrc_im_eq_zero hc_pos hsf.1 y)
      (h_setup_ev.mono fun j ⟨hc_pos, ha, hwf_lt, hsf, _⟩ y hy =>
        tipRescaleSrc_nonneg_tail hc_pos (leastThreshold_nonneg (g j))
          (fun {t} ht => (C.at_ ha).nonneg_V ht) hsf.1 hsf.2.1 hwf_lt.2.2.2 hy)
      (h_setup_ev.mono fun j ⟨hc_pos, ha, _, hsf, _⟩ x hb_pos =>
        tipRescaleSrc_real_eq_zero_iff hc_pos (fun {t} ht => (C.at_ ha).pos_V ht)
          hsf.1 hsf.2.1 hb_pos)

/-! ### Section 3: Quantitative Cluster Position Rates (`sr:single-level`(a)) for `CommonSource` -/

/-- Position rates for any cluster family `tStar : Fin K → ℕ → ℝ` satisfying the weak-extremal
zero and terminal-point properties of `Mixtures.src_one_level_clusters`, proved directly from
`rig_R_rates_src`, `source_weakExtremal_primal`, and `pmix_o1_common`. -/
theorem src_one_level_clusters_position_rate_of_zeros (C : CommonSource)
    (K : ℕ) (hK : 1 ≤ K) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (tStar : Fin K → ℕ → ℝ)
    (hu_tend : ∀ k : Fin K, Tendsto (fun n => uAiry (c n) (tStar k n)) atTop (𝓝 (airyNode k.1)))
    (ht_base : ∀ᶠ n in atTop,
      tStar ⟨0, hK⟩ n = C.src.T_V (c n) ∧ ∀ k : Fin K, 0 < tStar k n)
    (ht_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremal C.src (c n) gs →
      ∀ k : Fin K, gs (tStar k n) = 0) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n in atTop,
      |uAiry (c n) (tStar ⟨0, hK⟩ n) - airyZero 1| ≤
        C₁ * (c n) ^ (-(1 / 3 : ℝ))) ∧
    (∀ k : Fin K, 1 ≤ k.1 → ∃ C_k : ℝ, 0 < C_k ∧ ∀ᶠ n in atTop,
      |uAiry (c n) (tStar k n) - airyNode k.1| ≤
        C_k * (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ)) := by
  classical
  obtain ⟨c₁, D_m, D_p, hDm_nn, hDp_nn, h12_c₁, ho1⟩ := pmix_o1_common C
  let B_tv : ℝ := max D_m D_p + 1
  have hBtv_pos : 0 < B_tv := by
    have hm : 0 ≤ max D_m D_p := le_max_of_le_left hDm_nn
    dsimp [B_tv]; linarith only [hm]
  have htv_bd : ∀ {x : ℝ}, c₁ ≤ x → |C.src.T_V x - TStar x| ≤ B_tv := fun {x} hx => by
    obtain ⟨h1, h2, h3, _⟩ := ho1 hx
    have hm1 : D_m ≤ max D_m D_p := le_max_left _ _
    have hm2 : D_p ≤ max D_m D_p := le_max_right _ _
    dsimp [B_tv]
    exact abs_le.mpr ⟨by linarith only [h1, h2, hm1], by linarith only [h3, hm2]⟩
  -- Part 1 (`k = 1`, i.e. `⟨0, hK⟩`): `|uAiry (c n) (tStar 0 n) - airyZero 1| = O((c n)^{-1/3})`
  obtain ⟨c_u0, C₁, _, hC₁_pos, hu0_bd⟩ := uAiry_sub_airyZero_one_le_of_sub_TStar_le hBtv_pos
  have h_rate1 : ∀ᶠ n in atTop,
      |uAiry (c n) (tStar ⟨0, hK⟩ n) - airyZero 1| ≤ C₁ * (c n) ^ (-(1 / 3 : ℝ)) := by
    filter_upwards [hc.eventually (eventually_ge_atTop (max c₁ c_u0)), ht_base] with
      n hcn ⟨ht0_eq, _⟩
    rw [ht0_eq]
    exact hu0_bd ((le_max_right _ _).trans hcn) (htv_bd ((le_max_left _ _).trans hcn))
  refine ⟨⟨C₁, hC₁_pos, h_rate1⟩, fun k hk1 => ?_⟩
  -- Part 2 (`2 ≤ k + 1 ≤ K`, i.e. `1 ≤ k.1`): construct primal weak-extremal family `gs`
  let gs : ℕ → ℝ → ℝ := fun n =>
    if h : 12 * C.a₀ ≤ c n then
      (source_weakExtremal_primal C h).1.choose
    else fun _ => 0
  have hgs_spec : ∀ᶠ n in atTop,
      0 < C.src.T_V (c n) ∧
      IsSourceWeakExtremal C.src (c n) (gs n) ∧
      C.src.IsWeaklyFeasible (c n / 12) (C.src.T_V (c n)) (gs n) := by
    filter_upwards [hc.eventually (eventually_ge_atTop (12 * C.a₀))] with n hcn
    have hpr := source_weakExtremal_primal C hcn
    have hgs_eq : gs n = hpr.1.choose := dite_eq_left hcn
    have hwe : IsSourceWeakExtremal C.src (c n) (gs n) := by
      simpa only [← hgs_eq] using hpr.1.choose_spec
    have ⟨htc, hM1, hvac, hnn⟩ := hwe
    have hne0 : ∃ t : ℝ, 0 ≤ t ∧ gs n t ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : EqOn (fun t : ℝ => |gs n t| * C.src.cardyV (c n / 12) t) (fun _ => 0) (Ioi 0) :=
        fun t ht => by simp [hall t (mem_Ioi.mp ht).le]
      have hM0 : C.src.cardyNorm (c n / 12) (gs n) = 0 := by
        unfold ShiftSource.cardyNorm
        rw [setIntegral_congr_fun measurableSet_Ioi h0, integral_zero]
      linarith only [hM1, hM0]
    have hwf : C.src.IsWeaklyFeasible (c n / 12) (C.src.T_V (c n)) (gs n) :=
      ⟨htc, hne0, hvac.symm.le, hnn⟩
    exact ⟨T_V_pos_of_common C hcn, hwe, hwf⟩
  have hgs_wf : ∀ᶠ n in atTop, ∃ T : ℝ, C.src.IsWeaklyFeasible (c n / 12) T (gs n) :=
    hgs_spec.mono fun _ ⟨_, _, hwf⟩ => ⟨_, hwf⟩
  -- Two-sided `O(1)` bound `|leastThreshold (gs n) - TStar (c n)| ≤ B_tv`
  have ht₁_bd : ∀ᶠ n in atTop, |leastThreshold (gs n) - TStar (c n)| ≤ B_tv := by
    filter_upwards [hc.eventually (eventually_ge_atTop c₁), hgs_spec] with n hcn ⟨hTV_pos, _, hwf⟩
    have hwf_lt : C.src.IsWeaklyFeasible (c n / 12) (leastThreshold (gs n)) (gs n) :=
      (isSlackFeasible_zero_of_isWeaklyFeasible_src C (h12_c₁.trans hcn) hwf).1
    obtain ⟨_, _, h3, h4⟩ := ho1 hcn
    have hlo : TStar (c n) - D_m ≤ leastThreshold (gs n) := h4 hwf_lt
    have hhi1 : leastThreshold (gs n) ≤ C.src.T_V (c n) :=
      leastThreshold_le hTV_pos.le hwf.2.2.2
    have hm1 : D_m ≤ max D_m D_p := le_max_left _ _
    have hm2 : D_p ≤ max D_m D_p := le_max_right _ _
    dsimp [B_tv]
    exact abs_le.mpr ⟨by linarith only [hlo, hm1], by linarith only [hhi1, h3, hm2]⟩
  -- Deduce `Att` and `E n ≤ K_err * (c n)^{-1/3} * log (c n)`
  have hAtt : Tendsto (fun n => (leastThreshold (gs n) - xiBar * c n) / (c n) ^ (1 / 3 : ℝ))
      atTop (nhds Aopt) := by
    rw [← tendsto_sub_nhds_zero_iff]
    have hc13 : Tendsto (fun n => (c n) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
    have hdiv0 : Tendsto (fun n => B_tv / (c n) ^ (1 / 3 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hc13
    refine squeeze_zero_norm' ?_ hdiv0
    filter_upwards [hc.eventually (eventually_gt_atTop (0 : ℝ)), ht₁_bd] with n hc_pos hbd
    have hp13_pos : 0 < (c n) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
    have hid : (leastThreshold (gs n) - xiBar * c n) / (c n) ^ (1 / 3 : ℝ) - Aopt =
        (leastThreshold (gs n) - TStar (c n)) / (c n) ^ (1 / 3 : ℝ) := by
      unfold TStar
      have hp_ne : (c n) ^ (1 / 3 : ℝ) ≠ 0 := hp13_pos.ne'
      field_simp [hp_ne]; ring
    rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos hp13_pos]
    exact div_le_div_of_nonneg_right hbd hp13_pos.le
  obtain ⟨c_u1, C_u1, _, hCu1_pos, hu1_bd⟩ := uAiry_sub_airyZero_one_le_of_sub_TStar_le hBtv_pos
  obtain ⟨_, _, _, hR3⟩ := rig_R_rates_src C hc gs hgs_wf hAtt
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
  let s₁_n : ℝ := (Real.sqrt (3 * leastThreshold (gs n) / c n) - xiStar) / tipEps (c n)
  let E_n : ℝ := (c n) ^ (-(1 / 3 : ℝ)) * Real.log (c n) + |s₁_n - s1|
  have hu1_eq : uAiry (c n) (leastThreshold (gs n)) - airyZero 1 =
      -betaTip * (s₁_n - s1) :=
    (quantBlnormEps_zero_le_rigError (t := leastThreshold (gs n)) hc_exp).1
  have hs₁_bd : |s₁_n - s1| ≤
      (C_u1 / betaTip) * ((c n) ^ (-(1 / 3 : ℝ)) * Real.log (c n)) := by
    have hu1 := hu1_bd hc_u1 hbd
    rw [hu1_eq, abs_mul, abs_neg, abs_of_pos betaTip_pos] at hu1
    have h1 : |s₁_n - s1| ≤ (C_u1 / betaTip) * (c n) ^ (-(1 / 3 : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' betaTip_pos]
      exact hu1
    have hrp_pos : 0 < (c n) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc_pos _
    have h2 : (c n) ^ (-(1 / 3 : ℝ)) ≤ (c n) ^ (-(1 / 3 : ℝ)) * Real.log (c n) := by
      nlinarith only [hrp_pos, hlog_ge1]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity [betaTip_pos]))
  have hEn_pos : 0 < E_n := by
    have ht1 : 0 < (c n) ^ (-(1 / 3 : ℝ)) * Real.log (c n) :=
      mul_pos (Real.rpow_pos_of_pos hc_pos _) (lt_of_lt_of_le zero_lt_one hlog_ge1)
    have ht2 : 0 ≤ |s₁_n - s1| := abs_nonneg _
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
    field_simp [hb_ne]; ring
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

/-- **Quantitative cluster position rates of `sr:single-level`(a) for every `CommonSource`**
(`CFT/modular_bootstrap/paper/spectral_rigidity.tex`, Corollary `sr:single-level`(a);
`CFT/modular_bootstrap/paper/dual_spectrum_limit.tex`, `dsl:hb-clusters` and
`dsl:one-level-clusters`), stated at the exact scope of `Mixtures.src_one_level_clusters`:
For every `C : CommonSource`, integer `K ≥ 1`, `R_K ∈ (|a_K|, |a_{K+1}|)`, and sequence `c_n → ∞`,
the canonical one-level cluster positions `tStar : Fin K → ℕ → ℝ` (exhaustively supporting every
attaining source crossing measure on `{t ≥ T_V(c_n) : |uAiry (c n) t| ≤ R_K}` and forming
simple/double zeros of every source weak extremal `gs`) satisfy:
* at `k = 1` (`⟨0, hK⟩`, where `tStar ⟨0, hK⟩ n = C.src.T_V (c n)`):
  `|uAiry (c n) (tStar ⟨0, hK⟩ n) - airyZero 1| ≤ C₁ * (c n)^{-1/3}`;
* for `2 ≤ k ≤ K` (`k : Fin K` with `1 ≤ k.1`, where `airyNode k.1 = airyZero (k.1 + 1)`):
  `|uAiry (c n) (tStar k n) - airyNode k.1| ≤ C_k * (c n)^{-1/18} * (log (c n))^{1/6}`. -/
theorem sr_single_level_position_rate_src (C : CommonSource) (K : ℕ) (hK : 1 ≤ K)
    {R_K : ℝ} (hRK_lo : |airyZero K| < R_K) (hRK_hi : R_K < |airyZero (K + 1)|)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∃ tStar : Fin K → ℕ → ℝ,
      (∀ᶠ n in atTop,
        StrictMono (fun k => tStar k n) ∧
        tStar ⟨0, hK⟩ n = C.src.T_V (c n) ∧
        (∀ k : Fin K, 0 < tStar k n ∧ |uAiry (c n) (tStar k n)| ≤ R_K)) ∧
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsSourceWeakExtremal C.src (c n) gs →
        ∀ k : Fin K, gs (tStar k n) = 0 ∧
          analyticOrderNatAt (psiTildeSrc C.src (c n) gs) (chartUT (c n) (tStar k n) : ℂ) =
            if k.1 = 0 then 1 else 2) ∧
      (∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure C.src (c n / 12),
        m.ν (Ici (C.src.T_V (c n)))ᶜ = 0 →
        (∀ k : Fin K, 0 < m.ν {tStar k n}) ∧
        m.ν.support ∩ {t ∈ Ici (C.src.T_V (c n)) | |uAiry (c n) t| ≤ R_K} =
          Set.range (fun k => tStar k n)) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n in atTop,
        |uAiry (c n) (tStar ⟨0, hK⟩ n) - airyZero 1| ≤
          C₁ * (c n) ^ (-(1 / 3 : ℝ))) ∧
      (∀ k : Fin K, 1 ≤ k.1 → ∃ C_k : ℝ, 0 < C_k ∧ ∀ᶠ n in atTop,
        |uAiry (c n) (tStar k n) - airyNode k.1| ≤
          C_k * (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ)) := by
  obtain ⟨tStar, ht_lim, -, ht_ord, ht_we, ht_supp, -, -, -⟩ :=
    src_one_level_clusters C K hK hRK_lo hRK_hi hc
  obtain ⟨hrate1, hrate_k⟩ := src_one_level_clusters_position_rate_of_zeros C K hK hc tStar
    (fun k => (ht_lim k).1)
    (ht_ord.mono fun _ ⟨_, h0, hk⟩ => ⟨h0, fun k => (hk k).1⟩)
    (ht_we.mono fun _ hwe gs hgs k => (hwe gs hgs k).1)
  exact ⟨tStar, ht_ord, ht_we, ht_supp, hrate1, hrate_k⟩

/-! ### Section 4: Direct Corollaries for Laplace-Positive Dominated Sources (`ds:uniform-floor`) -/

/-- **Quantitative Theorem R (`rig:R`, `(R1)`–`(R3)`) for any Laplace-positive compactly supported
source** (`positive_mixtures.tex`, Proposition PM-S0, `pmix:floor-criterion`, and
`dual_spectrum.tex`, `ds:uniform-floor`: `src.zeroMass > 0` and `src.ampl x > 0` for `x > 0`). -/
theorem rig_R_rates_dominated (src : ShiftSource)
    (hZ : 0 < src.zeroMass) (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x)
    {ι : Type*} {p : Filter ι}
    {c' : ι → ℝ} (hc' : Tendsto c' p atTop) (g : ι → ℝ → ℝ)
    (hg : ∀ᶠ j in p, ∃ T : ℝ, src.IsWeaklyFeasible (c' j / 12) T (g j))
    (hAtt : Tendsto (fun j => (leastThreshold (g j) - xiBar * c' j) / (c' j) ^ (1 / 3 : ℝ))
      p (nhds Aopt)) :
    let Φ : ι → ℂ → ℂ := fun j => tipRescaleSrc src (c' j) (g j)
    let s₁ : ι → ℝ := fun j =>
      (Real.sqrt (3 * leastThreshold (g j) / c' j) - xiStar) / tipEps (c' j)
    let γ : ι → ℝ := fun j =>
      src.gVac (c' j / 12) (g j) / (2 * Real.pi * src.cardyNorm (c' j / 12) (g j))
    let E : ι → ℝ := fun j => (c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j) + |s₁ j - s1|
    (Tendsto s₁ p (nhds s1) ∧ (∀ᶠ j in p, 0 < E j) ∧ Tendsto E p (nhds 0)) ∧
    (∀ R₀ : ℝ, 0 < R₀ → ∀ k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧
      ∀ᶠ j in p, ∀ z ∈ closedBall (0 : ℂ) R₀,
        ‖iteratedDeriv k (Φ j) z - iteratedDeriv k phiStar z‖ ≤
          C_k * (E j) ^ (1 / 6 : ℝ)) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ j in p,
      (∫ s : ℝ, ‖fullLineSrc src (c' j) (g j) s - phiStar (s : ℂ)‖) ≤
        C₂ * (E j) ^ (1 / 6 : ℝ) ∧
      0 ≤ γ j ∧ |γ j| ≤ C₂ * (E j) ^ (1 / 6 : ℝ)) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ (r₀ C_n : ℝ), 0 < r₀ ∧ 0 < C_n ∧
      (∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ j in p,
        (∀ z ∈ sphere (sNode n : ℂ) r, Φ j z ≠ 0) ∧
        zeroCount (Φ j) (sNode n : ℂ) r = 2) ∧
      (∀ᶠ j in p,
        (∀ z ∈ ball (sNode n : ℂ) r₀, Φ j z = 0 →
          ‖z - (sNode n : ℂ)‖ ≤ C_n * (E j) ^ (1 / 12 : ℝ)) ∧
        (∀ ζ ∈ ball (sNode n : ℂ) r₀, Φ j ζ = 0 → deriv (Φ j) ζ = 0 →
          ‖ζ - (sNode n : ℂ)‖ ≤ C_n * (E j) ^ (1 / 6 : ℝ)) ∧
        (∀ x : ℝ, |x - sNode n| < r₀ →
          (Φ j (x : ℂ) = 0 ↔ g j (tipTReal (c' j) x) = 0) ∧
          (Φ j (x : ℂ) = 0 →
            deriv (Φ j) (x : ℂ) = 0 ∧ |x - sNode n| ≤ C_n * (E j) ^ (1 / 6 : ℝ))))) :=
  rig_R_rates_src (CommonSource.ofCriterion src hZ hA) hc' g hg hAtt

/-- **Quantitative cluster position rates of `sr:single-level`(a) / `dsl:one-level-clusters`
for any Laplace-positive compactly supported source** (`ds:uniform-floor`). -/
theorem sr_single_level_position_rate_dominated (src : ShiftSource)
    (hZ : 0 < src.zeroMass) (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x)
    (K : ℕ) (hK : 1 ≤ K)
    {R_K : ℝ} (hRK_lo : |airyZero K| < R_K) (hRK_hi : R_K < |airyZero (K + 1)|)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∃ tStar : Fin K → ℕ → ℝ,
      (∀ᶠ n in atTop,
        StrictMono (fun k => tStar k n) ∧
        tStar ⟨0, hK⟩ n = src.T_V (c n) ∧
        (∀ k : Fin K, 0 < tStar k n ∧ |uAiry (c n) (tStar k n)| ≤ R_K)) ∧
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsSourceWeakExtremal src (c n) gs →
        ∀ k : Fin K, gs (tStar k n) = 0 ∧
          analyticOrderNatAt (psiTildeSrc src (c n) gs) (chartUT (c n) (tStar k n) : ℂ) =
            if k.1 = 0 then 1 else 2) ∧
      (∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure src (c n / 12),
        m.ν (Ici (src.T_V (c n)))ᶜ = 0 →
        (∀ k : Fin K, 0 < m.ν {tStar k n}) ∧
        m.ν.support ∩ {t ∈ Ici (src.T_V (c n)) | |uAiry (c n) t| ≤ R_K} =
          Set.range (fun k => tStar k n)) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n in atTop,
        |uAiry (c n) (tStar ⟨0, hK⟩ n) - airyZero 1| ≤
          C₁ * (c n) ^ (-(1 / 3 : ℝ))) ∧
      (∀ k : Fin K, 1 ≤ k.1 → ∃ C_k : ℝ, 0 < C_k ∧ ∀ᶠ n in atTop,
        |uAiry (c n) (tStar k n) - airyNode k.1| ≤
          C_k * (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ)) :=
  sr_single_level_position_rate_src (CommonSource.ofCriterion src hZ hA) K hK hRK_lo hRK_hi hc

/-! ### Verification -/

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.rig_R_rates_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rig_R_rates_src

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.sr_single_level_position_rate_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sr_single_level_position_rate_src

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.rig_R_rates_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rig_R_rates_dominated

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.sr_single_level_position_rate_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sr_single_level_position_rate_dominated

end FormalResearch.ModularBootstrap.Rigidity
