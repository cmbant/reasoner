module

public import FormalResearch.ModularBootstrap.Mixtures.DominatedFloorSmall
public import FormalResearch.ModularBootstrap.Mixtures.FloorLarge

/-!
# PM-S0 sufficiency, middle and large-`k/a` ranges via Borel continuity from above
(`positive_mixtures.tex`, Proposition PM-S0 `pmix:floor-criterion`, lines 656–668)

For any finite real signed Borel measure `λ : SignedMeasure ℝ` supported on `[0, R]` (`0 ≤ R`):

* **`exists_eta_small_pos_variation`** (Borel replacement for `FloorLarge.exists_rho`, which used a
  smallest positive atom and fails when `supp(λ)` accumulates at `0`): by dominated convergence /
  continuity from above on `(0, η]` as `η ↓ 0`, `|λ|((0, η]) → 0`; hence when `λ({0}) > 0` there
  exists `η > 0` with `|λ|((0, η]) ≤ λ({0}) / 4`.
* **`lamU_ge_large_of_eta`**: splitting `[0, R] = {0} ⊔ (0, η] ⊔ (η, R]` pointwise yields
  `U_{a,k} ≥ (3/4) λ({0}) - ‖λ‖_TV e^{-η k/a}` for `a ≥ R`, `a > 0`.
* **`lamU_sub_g`**: `|U_{a,k} - g(k/a)| ≤ ‖λ‖_TV k R² / a²` for `a ≥ R`, `a > 0`.
* **`large_lower_dom`**: under `λ({0}) > 0` and `A(x) > 0` (`x > 0`), for every `δ > 0` there exist
  `c₀ > 0` and `a₀ > 0` such that `c₀ ≤ U_{a,k}` for all `a ≥ a₀` and `k ≥ δ a`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Mixtures.FloorCriterion

lemma continuous_lamAmp {R : ℝ} {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) :
    Continuous (lamAmp lam) := by
  have hs := lamSupp hsupp
  have hd : Differentiable ℝ (lamAmp lam) := fun x => by
    have h := hasDerivAt_sInt_exp hs 0 x
    simp only [pow_zero, one_mul] at h
    exact h.differentiableAt
  exact hd.continuous

lemma continuous_lamGfun {R : ℝ} {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) :
    Continuous (lamGfun lam) := by
  have heq : lamGfun lam = fun y => lamAmp lam (y / (4 * π)) :=
    funext (lamGfun_eq_lamAmp lam)
  rw [heq]
  exact (continuous_lamAmp hsupp).comp (continuous_id.div_const _)

lemma abs_lamU_le {R : ℝ} {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) {a : ℝ} (ha : R ≤ a) (ha0 : 0 < a) (k : ℕ) :
    |lamU lam a k| ≤ lamTv lam := by
  unfold lamU
  have h := abs_sInt_le (lamSupp hsupp) (f := fun r => (1 - r / a) ^ k) (ε := 1) fun r hr => by
    obtain ⟨h0, h1⟩ := abs_one_sub_div_le hr.1 hr.2 ha ha0
    rw [abs_pow, abs_of_nonneg h0]
    exact pow_le_one₀ h0 h1
  rwa [one_mul, ← lamTv_eq] at h

/-! ### 1. Continuity from above: `|λ|((0, η]) ≤ λ({0}) / 4` -/

private lemma tendsto_measureReal_Ioc_inv (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ => μ.real (Ioc 0 ((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
  have heq : (fun n : ℕ => μ.real (Ioc 0 ((n : ℝ) + 1)⁻¹)) =
      fun n : ℕ => ∫ r, (Ioc (0 : ℝ) ((n : ℝ) + 1)⁻¹).indicator (fun _ => (1 : ℝ)) r ∂μ := by
    ext n
    simp only [integral_indicator_const (1 : ℝ) measurableSet_Ioc, smul_eq_mul, mul_one]
  have h0 : (0 : ℝ) = ∫ _r : ℝ, (0 : ℝ) ∂μ := (integral_zero ℝ ℝ).symm
  rw [heq, h0]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
    (integrable_const (1 : ℝ)) ?_
  · exact Eventually.of_forall fun _ =>
      (aestronglyMeasurable_const.indicator measurableSet_Ioc)
  · refine Eventually.of_forall fun n => Eventually.of_forall fun r => ?_
    by_cases hr : r ∈ Ioc (0 : ℝ) ((n : ℝ) + 1)⁻¹ <;> simp [hr]
  · refine Eventually.of_forall fun r => ?_
    by_cases hr : 0 < r
    · obtain ⟨N, hN⟩ := exists_nat_gt r⁻¹
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlt : ((n : ℝ) + 1)⁻¹ < r := by
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [inv_lt_comm₀ hn_pos hr]
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith only [hN, hN_le]
      have hnot : r ∉ Ioc (0 : ℝ) ((n : ℝ) + 1)⁻¹ := fun hmem => not_lt_of_ge hmem.2 hlt
      simp [hnot]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      have hnot : r ∉ Ioc (0 : ℝ) ((n : ℝ) + 1)⁻¹ := fun hmem => hr hmem.1
      simp [hnot]

lemma totalVariation_Ioc_toReal (lam : SignedMeasure ℝ) (η : ℝ) :
    (lam.totalVariation (Ioc 0 η)).toReal =
      (lamPos lam).real (Ioc 0 η) + (lamNeg lam).real (Ioc 0 η) := by
  unfold lamPos lamNeg Measure.real
  rw [SignedMeasure.totalVariation, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- **Continuity from above near `0`** (Borel replacement for `FloorLarge.exists_rho`):
for any finite real signed Borel measure `λ` with `λ({0}) > 0`, there exists `η > 0` such that
`|λ|((0, η]) ≤ λ({0}) / 4`. -/
theorem exists_eta_small_pos_variation (lam : SignedMeasure ℝ) (hZ : 0 < lam {0}) :
    ∃ η : ℝ, 0 < η ∧ (lam.totalVariation (Ioc 0 η)).toReal ≤ lam {0} / 4 := by
  have htend : Tendsto (fun n : ℕ => (lam.totalVariation (Ioc 0 ((n : ℝ) + 1)⁻¹)).toReal)
      atTop (𝓝 0) := by
    have hsum := (tendsto_measureReal_Ioc_inv (lamPos lam)).add
      (tendsto_measureReal_Ioc_inv (lamNeg lam))
    rw [add_zero] at hsum
    exact hsum.congr fun n => (totalVariation_Ioc_toReal lam _).symm
  obtain ⟨n, hn⟩ :=
    (htend.eventually (gt_mem_nhds (by positivity [hZ] : (0 : ℝ) < lam {0} / 4))).exists
  exact ⟨((n : ℝ) + 1)⁻¹, by positivity, hn.le⟩

/-! ### 2. Large-`k/a` lower bound and middle-`k/a` exponential approximation -/

/-- **Large-`k/a` bound via `|λ|((0, η]) ≤ λ({0}) / 4`** (`positive_mixtures.tex`, Proposition PM-S0
`pmix:floor-criterion`, lines 661–667): for `a ≥ R`, `a > 0`, and `η > 0` with
`|λ|((0, η]) ≤ λ({0}) / 4`, one has `(3/4) λ({0}) - ‖λ‖_TV e^{-η k/a} ≤ U_{a,k}` for every `k : ℕ`. -/
theorem lamU_ge_large_of_eta {R η : ℝ} {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) (_hη : 0 < η)
    (hvar : (lam.totalVariation (Ioc 0 η)).toReal ≤ lam {0} / 4)
    {a : ℝ} (ha : R ≤ a) (ha0 : 0 < a) (k : ℕ) :
    (3 / 4 : ℝ) * lam {0} - lamTv lam * Real.exp (-η * (k : ℝ) / a) ≤ lamU lam a k := by
  have hs := lamSupp hsupp
  let fk : ℝ → ℝ := fun r => (1 - r / a) ^ k
  let z0 : ℝ → ℝ := ({0} : Set ℝ).indicator fun _ => (1 : ℝ)
  let wη : ℝ → ℝ := (Ioc 0 η).indicator fun _ => (1 : ℝ)
  set E : ℝ := Real.exp (-η * (k : ℝ) / a)
  have hpt : ∀ r ∈ Icc 0 R, |fk r - z0 r| ≤ wη r + E := fun r hr => by
    by_cases hr0 : r = 0
    · subst hr0
      have hw_nn : 0 ≤ wη 0 := Set.indicator_nonneg (fun _ _ => zero_le_one) 0
      simp only [fk, z0, zero_div, sub_zero, one_pow, Set.mem_singleton_iff, Set.indicator_of_mem,
        sub_self, abs_zero]
      linarith only [hw_nn, Real.exp_pos (-η * (k : ℝ) / a)]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      have hz : z0 r = 0 := Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hr0) _
      obtain ⟨h0, h1⟩ := abs_one_sub_div_le hr.1 hr.2 ha ha0
      rw [hz, sub_zero, abs_of_nonneg (pow_nonneg h0 k)]
      by_cases hrη : r ≤ η
      · have hw1 : wη r = 1 := Set.indicator_of_mem (s := Ioc 0 η) ⟨hr_pos, hrη⟩ _
        rw [hw1]
        have hfk1 : fk r ≤ 1 := pow_le_one₀ h0 h1
        linarith only [hfk1, Real.exp_pos (-η * (k : ℝ) / a)]
      · push Not at hrη
        have hw0 : wη r = 0 :=
          Set.indicator_of_notMem (s := Ioc 0 η) (fun hm => not_le_of_gt hrη hm.2) _
        rw [hw0, zero_add]
        calc (1 - r / a) ^ k ≤ (Real.exp (-(r / a))) ^ k :=
              pow_le_pow_left₀ h0 (by have h := Real.add_one_le_exp (-(r / a)); linarith only [h]) k
          _ = Real.exp (-r * (k : ℝ) / a) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-η * (k : ℝ) / a) := by
              refine Real.exp_le_exp.mpr ?_
              rw [div_le_div_iff_of_pos_right ha0]
              have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              nlinarith only [hrη, hk_nn]
  have hint_diff : ∀ {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ r ∂μ, r ∈ Icc 0 R) →
      |∫ r, fk r ∂μ - μ.real {0}| ≤ μ.real (Ioc 0 η) + μ.real univ * E := by
    intro μ _ hμ
    have hfk_int : Integrable fk μ := integrable_of_cont hμ (by unfold fk; fun_prop)
    have hz_int : Integrable z0 μ :=
      (integrable_indicator_iff (measurableSet_singleton (0 : ℝ))).mpr integrableOn_const
    have hw_int : Integrable wη μ :=
      (integrable_indicator_iff measurableSet_Ioc).mpr integrableOn_const
    have hz_val : ∫ r, z0 r ∂μ = μ.real {0} := by
      simp only [z0, integral_indicator_const (1 : ℝ) (measurableSet_singleton (0 : ℝ)),
        smul_eq_mul, mul_one]
    have hw_val : ∫ r, (wη r + E) ∂μ = μ.real (Ioc 0 η) + μ.real univ * E := by
      rw [integral_add hw_int (integrable_const E)]
      simp only [wη, integral_indicator_const (1 : ℝ) measurableSet_Ioc, integral_const,
        smul_eq_mul, mul_one]
    rw [← hz_val, ← integral_sub hfk_int hz_int, ← hw_val]
    calc |∫ r, (fk r - z0 r) ∂μ|
        ≤ ∫ r, |fk r - z0 r| ∂μ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun r => fk r - z0 r)
      _ ≤ ∫ r, (wη r + E) ∂μ := by
          refine integral_mono_ae (hfk_int.sub hz_int).abs (hw_int.add (integrable_const E)) ?_
          filter_upwards [hμ] with r hr using hpt r hr
  have hp_bd := hint_diff hs.p
  have hn_bd := hint_diff hs.n
  have hz_eq : lam {0} = (lamPos lam).real {0} - (lamNeg lam).real {0} :=
    SignedMeasure.apply_eq_posPart_real_sub_negPart_real lam (measurableSet_singleton (0 : ℝ))
  have hdiff_id : lamU lam a k - lam {0} =
      (∫ r, fk r ∂lamPos lam - (lamPos lam).real {0}) -
        (∫ r, fk r ∂lamNeg lam - (lamNeg lam).real {0}) := by
    rw [hz_eq]; unfold lamU sInt; ring
  have habs : |lamU lam a k - lam {0}| ≤
      (lam.totalVariation (Ioc 0 η)).toReal + lamTv lam * E := by
    rw [hdiff_id, totalVariation_Ioc_toReal, lamTv_eq]
    have htri := abs_sub (∫ r, fk r ∂lamPos lam - (lamPos lam).real {0})
      (∫ r, fk r ∂lamNeg lam - (lamNeg lam).real {0})
    linarith only [htri, hp_bd, hn_bd]
  have hlo := (abs_le.mp habs).1
  linarith only [hlo, hvar]

/-- **Middle-`k/a` bound** (`positive_mixtures.tex`, Proposition PM-S0 `pmix:floor-criterion`,
lines 656–661): `|U_{a,k} - g(k/a)| ≤ ‖λ‖_TV k R² / a²` for `a ≥ R`, `a > 0`. -/
theorem lamU_sub_g {R : ℝ} {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0) {a : ℝ} (ha : R ≤ a) (ha0 : 0 < a) (k : ℕ) :
    |lamU lam a k - lamGfun lam ((k : ℝ) / a)| ≤ lamTv lam * ((k : ℝ) * R ^ 2 / a ^ 2) := by
  have hs := lamSupp hsupp
  unfold lamU lamGfun
  rw [← sInt_sub hs (by fun_prop) (by fun_prop)]
  have h := abs_sInt_le hs (f := fun r => (1 - r / a) ^ k - Real.exp (-r * ((k : ℝ) / a)))
      (ε := (k : ℝ) * R ^ 2 / a ^ 2) fun r hr => by
    obtain ⟨h0, h1⟩ := abs_one_sub_div_le hr.1 hr.2 ha ha0
    set u : ℝ := r / a with hu
    have hu0 : 0 ≤ u := div_nonneg hr.1 ha0.le
    have hu1 : u ≤ 1 := by rw [hu, div_le_one ha0]; exact hr.2.trans ha
    have hy : Real.exp (-r * ((k : ℝ) / a)) = (Real.exp (-u)) ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; rw [hu]; ring
    rw [hy]
    have hx0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    have hy1 : Real.exp (-u) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith only [hu0]
    have hdiff : |(1 - u) - Real.exp (-u)| ≤ u ^ 2 := by
      have hb := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu1)
        (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add] at hb
      rw [abs_neg, abs_of_nonneg hu0] at hb
      have h3 : |(1 - u) - Real.exp (-u)| = |Real.exp (-u) - (1 + -u)| := by
        rw [abs_sub_comm]; congr 1
      rw [h3]
      refine hb.trans ?_
      norm_num [Nat.factorial]
      nlinarith only [sq_nonneg u]
    have hpow := abs_pow_sub_pow_le (1 - u) (Real.exp (-u)) k
    have hmax : max |1 - u| |Real.exp (-u)| ^ (k - 1) ≤ 1 := by
      refine pow_le_one₀ (le_max_iff.mpr (Or.inl (abs_nonneg _))) ?_
      refine max_le ?_ ?_
      · rw [abs_of_nonneg h0]; exact h1
      · rw [abs_of_nonneg hx0]; exact hy1
    calc |(1 - r / a) ^ k - Real.exp (-u) ^ k|
        ≤ |(1 - u) - Real.exp (-u)| * (k : ℝ) * max |1 - u| |Real.exp (-u)| ^ (k - 1) := hpow
      _ ≤ u ^ 2 * (k : ℝ) * 1 := by gcongr
      _ = r ^ 2 / a ^ 2 * (k : ℝ) := by rw [hu]; ring
      _ ≤ R ^ 2 / a ^ 2 * (k : ℝ) := by
          have hr0 := hr.1
          have hrR := hr.2
          gcongr
      _ = (k : ℝ) * R ^ 2 / a ^ 2 := by ring
  rwa [← lamTv_eq, mul_comm] at h

/-- **Combined middle and large-`k/a` lower bound** (`positive_mixtures.tex`, Proposition PM-S0
`pmix:floor-criterion`): under `λ({0}) > 0` and `A(x) > 0` (`x > 0`), for every `δ > 0` there exist
`c₀ > 0` and `a₀ > 0` such that `c₀ ≤ U_{a,k}` whenever `a ≥ a₀` and `k ≥ δ a`. -/
theorem large_lower_dom {R : ℝ} (hR : 0 ≤ R) {lam : SignedMeasure ℝ}
    (hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0)
    (hZ : 0 < lam {0}) (hA : ∀ x : ℝ, 0 < x → 0 < lamAmp lam x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ k : ℕ, δ * a ≤ (k : ℝ) → c₀ ≤ lamU lam a k := by
  obtain ⟨η, hη, hvar⟩ := exists_eta_small_pos_variation lam hZ
  set TV : ℝ := lamTv lam
  have hTV : 0 ≤ TV := lamTv_nonneg lam
  have hL0 : ∃ L₀ : ℝ, TV * Real.exp (-η * L₀) ≤ lam {0} / 4 := by
    have hlim : Tendsto (fun L : ℝ => TV * Real.exp (-η * L)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℝ => -η * L) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith only [hη])
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul TV
    obtain ⟨L₀, hL₀⟩ :=
      (hlim.eventually (gt_mem_nhds (by positivity [hZ] : (0 : ℝ) < lam {0} / 4))).exists
    exact ⟨L₀, hL₀.le⟩
  obtain ⟨L₀, hL₀⟩ := hL0
  set L : ℝ := max L₀ δ
  have hδL : δ ≤ L := le_max_right _ _
  have hL₀L : L₀ ≤ L := le_max_left _ _
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_Icc (a := δ) (b := L)).exists_isMinOn
    ⟨δ, Set.left_mem_Icc.mpr hδL⟩ (continuous_lamGfun hsupp).continuousOn
  set γ : ℝ := lamGfun lam y₀
  have hγ : 0 < γ := by
    rw [show γ = lamGfun lam y₀ from rfl, lamGfun_eq_lamAmp]
    have hy₀_pos : 0 < y₀ := lt_of_lt_of_le hδ hy₀.1
    exact hA (y₀ / (4 * π)) (by positivity [Real.pi_pos, hy₀_pos])
  have hLpos : 0 < L := lt_of_lt_of_le hδ hδL
  refine ⟨min (γ / 2) (lam {0} / 2), lt_min (half_pos hγ) (half_pos hZ),
    max (R + 1) (2 * TV * L * R ^ 2 / γ + 1), lt_max_of_lt_left (by linarith only [hR]), ?_⟩
  intro a ha k hk
  have haR : R + 1 ≤ a := (le_max_left _ _).trans ha
  have haR' : 2 * TV * L * R ^ 2 / γ + 1 ≤ a := (le_max_right _ _).trans ha
  have ha0 : 0 < a := by linarith only [hR, haR]
  have haR0 : R ≤ a := by linarith only [haR]
  by_cases hkL : L * a ≤ (k : ℝ)
  · have h1 := lamU_ge_large_of_eta hsupp hη hvar haR0 ha0 k
    have hk1 : L₀ * a ≤ (k : ℝ) := (mul_le_mul_of_nonneg_right hL₀L ha0.le).trans hkL
    have h2 : -η * (k : ℝ) / a ≤ -η * L₀ := by
      rw [div_le_iff₀ ha0]
      have hmul := mul_le_mul_of_nonneg_left hk1 hη.le
      nlinarith only [hmul]
    have h3 : TV * Real.exp (-η * (k : ℝ) / a) ≤ TV * Real.exp (-η * L₀) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hTV
    have h4 : min (γ / 2) (lam {0} / 2) ≤ lam {0} / 2 := min_le_right _ _
    linarith only [h1, h3, hL₀, h4]
  · push Not at hkL
    have hy1 : δ ≤ (k : ℝ) / a := (le_div_iff₀ ha0).mpr hk
    have hy2 : (k : ℝ) / a ≤ L := (div_le_iff₀ ha0).mpr hkL.le
    have hgy : γ ≤ lamGfun lam ((k : ℝ) / a) := hmin ⟨hy1, hy2⟩
    have hsub := lamU_sub_g hsupp haR0 ha0 k
    have hbd : TV * ((k : ℝ) * R ^ 2 / a ^ 2) ≤ γ / 2 := by
      have e1 : (k : ℝ) * R ^ 2 / a ^ 2 ≤ L * R ^ 2 / a := by
        rw [div_le_div_iff₀ (pow_pos ha0 2) ha0]
        have hk_le : (k : ℝ) ≤ L * a := hkL.le
        have hmul := mul_le_mul_of_nonneg_right hk_le (sq_nonneg R)
        nlinarith only [hmul, ha0]
      have e2 : TV * (L * R ^ 2 / a) ≤ γ / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ ha0]
        have ha_ge : 2 * TV * L * R ^ 2 / γ ≤ a := by linarith only [haR']
        have hmul := (div_le_iff₀ hγ).mp ha_ge
        nlinarith only [hmul]
      exact (mul_le_mul_of_nonneg_left e1 hTV).trans e2
    have h4 : min (γ / 2) (lam {0} / 2) ≤ γ / 2 := min_le_left _ _
    have hlo := (abs_le.mp hsub).1
    linarith only [hgy, hlo, hbd, h4]

end FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.exists_eta_small_pos_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.exists_eta_small_pos_variation

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.large_lower_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.large_lower_dom
