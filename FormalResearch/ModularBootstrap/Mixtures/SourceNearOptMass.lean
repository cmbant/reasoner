module

public import FormalResearch.ModularBootstrap.Duality.Primal.OneLevelMass
public import FormalResearch.ModularBootstrap.Mixtures.SourceNearOptMoment
public import FormalResearch.ModularBootstrap.Mixtures.SourceCardyJacobian

/-!
# Raw first-cluster mass for near-optimal common sources

Source: Proposition E'-M, `dsl:near-opt-mass`, `dsl:D1-exact` and `dsl:d1-asym`.
The Cardy density and the Airy coordinate use the charge of the common source.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FixedWeight Upper.Rigidity
open FormalResearch.Special FormalResearch.SignUncertainty

/-- **Near-optimal raw first-cluster mass for `CommonSource`** (`dsl:near-opt-mass`).
For a sequence of crossing measures with gap loss at most `exp(-γ c^(1/3))`,
the open window of radius `r` has the normalized mass `dsl:D1-exact` and the
raw asymptotic `dsl:d1-asym` with offset `T_V(c) - T_*(c)`. The weight and
charge are those of the source, including when it comes from a rebased mixture. -/
theorem src_one_level_near_opt_mass (C : CommonSource) {r γ : ℝ}
    (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ m : SourceCrossingMeasure C.src (c n / 12),
      ν n = m.ν ∧ m.ν (Ici (C.src.T_V (c n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
        (2 * Real.pi * C.src.cardyV (c n / 12) (C.src.T_V (c n)) * jAiry (c n) (C.src.T_V (c n))))
      atTop (𝓝 (airyNodeWeight 0)) ∧
    (let amp := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) * C.src.ampl xiStar /
        (Real.sqrt 3 * betaTip)
    Tendsto (fun n => (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
        (amp * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
          Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
            (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
            (Real.pi / xiStar) * (C.src.T_V (c n) - TStar (c n))))) atTop (𝓝 1)) := by
  let B n := C.src.T_V (c n)
  let W n := {t : ℝ | |uAiry (c n) t - airyZero 1| < r}
  let P n := 2 * Real.pi * C.src.cardyV (c n / 12) (B n) * jAiry (c n) (B n)
  have hγ_pos : 0 < γ := lt_of_le_of_lt (by have := betaTip_pos; positivity) hγ
  obtain ⟨hη₀, hηo⟩ := near_opt_slack_limits hc hγ_pos hη
  have hτ := src_T_V_sub_eventually_pos C hc hηo
  have hB := src_uAiry_T_V_tendsto C hc
  have hs : ∀ᶠ n in atTop, ν n (Ici (B n - η n))ᶜ = 0 := hν.mono fun _ ⟨_, hm, hs⟩ => hm ▸ hs
  have hfin : ∀ᶠ n in atTop, ∀ t, ν n (Icc 0 t) < ∞ :=
    hν.mono fun _ ⟨m, hm, _⟩ t => hm ▸ measure_Icc_lt_top_src m t
  obtain ⟨D, hD, hmom⟩ := src_one_level_near_opt_first_moment C hc (hη.mono fun _ h => h.1) hηo hr hr_sep hν
  have hμ := (src_near_opt_first_node_mass C hc hηo hν hr hr_sep).1
  obtain ⟨hAs, _, _, hApos, _⟩ := pmix_weight_b C (half_pos xiStar_pos)
  have hVpos : ∀ᶠ n in atTop, ∀ t > 0, 0 < C.src.cardyV (c n / 12) t := by
    filter_upwards [hc.eventually_ge_atTop (12 * C.a₀)] with n hn t ht
    exact (C.at_ (by linarith only [hn])).pos_V ht
  have hpref := cardy_pref_ratio_tendsto_of_asymptotic C.src.cardyV C.src.w C.src.ampl
    C.src.continuous_ampl hApos hAs hc hVpos hB r
  have hD1 : Tendsto (fun n => (ν n (W n)).toReal / P n) atTop (𝓝 (airyNodeWeight 0)) :=
    one_level_d1_exact_of_first_moment C.src.cardyV hr hγ hc hB hη hη₀ hτ ν
      (fun n => spectralMeasureSrc C.src (c n) (ν n)) hs hfin C.src.continuous_cardyV hVpos
      (fun _ => rfl) hμ hpref hD hmom
  refine ⟨hD1, ?_⟩
  intro amp
  let e n := (c n) ^ (-(1 / 6 : ℝ)) *
    Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
      (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
      (Real.pi / xiStar) * (B n - TStar (c n)))
  have he : Tendsto (fun n => P n / (amp * e n)) atTop (𝓝 1) :=
    src_airy_cardyV_mul_jAiry_asymp C hc hB
  have hw := (airyNodeWeight_pos 0).ne'
  have h := (hD1.div_const (airyNodeWeight 0)).mul he
  rw [div_self hw, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hVpos, hc.eventually_gt_atTop 0, eventually_pos_of_uAiry_tendsto hc hB] with n hv hn ht
  have hP : P n ≠ 0 := (mul_pos (mul_pos Real.two_pi_pos (hv _ ht)) (jAiry_pos hn ht)).ne'
  rw [mul_assoc (amp * airyNodeWeight 0)]
  change ((ν n (W n)).toReal / P n / airyNodeWeight 0) * (P n / (amp * e n)) =
    (ν n (W n)).toReal / (amp * airyNodeWeight 0 * e n)
  field_simp [hP, hw]

/-- Proposition E'-M for a positive finite mixture, using the rebased charge in
the Airy coordinate, Jacobian, amplitude and asymptotic scale. The crossing
measures, physical threshold and Cardy density are the original ones. -/
theorem mixture_one_level_near_opt_mass_rebased (M : MixtureData) {r γ : ℝ}
    (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ m : SourceCrossingMeasure M.toSource (c n / 12),
      ν n = m.ν ∧ m.ν (Ici (M.toSource.T_V (c n) - η n))ᶜ = 0) :
    let c' n := c n - 12 * M.rmin
    let B n := M.toSource.T_V (c n)
    let D n := (ν n {t : ℝ | |uAiry (c' n) t - airyZero 1| < r}).toReal
    let amp := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.rebase.toSource.w - 1) *
      M.rebase.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)
    Tendsto (fun n => D n / (2 * Real.pi * M.toSource.cardyV (c n / 12) (B n) * jAiry (c' n) (B n)))
      atTop (𝓝 (airyNodeWeight 0)) ∧
    Tendsto (fun n => D n / (amp * airyNodeWeight 0 * (c' n) ^ (-(1 / 6 : ℝ)) *
      Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c' n +
        (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c' n) ^ ((1 : ℝ) / 3) +
        (Real.pi / xiStar) * (B n - TStar (c' n))))) atTop (𝓝 1) := by
  intro c' B D amp
  have hγ_pos : 0 < γ := lt_of_le_of_lt (by have := betaTip_pos; positivity) hγ
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  obtain ⟨hc', _, hν'⟩ := mixture_rebased_hypotheses M hi₀ hc (near_opt_slack_limits hc hγ_pos hη).2 hν
  have hη' : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c' n) ^ ((1 : ℝ) / 3)) := by
    filter_upwards [hη, hc'.eventually_gt_atTop 0] with n hn hcₙ
    refine ⟨hn.1, hn.2.trans (Real.exp_le_exp.mpr ?_)⟩
    have hle : c' n ≤ c n := by dsimp only [c']; linarith only [M.rmin_nonneg]
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow hcₙ.le hle (by norm_num)) (neg_nonpos.mpr hγ_pos.le)
  have h := src_one_level_near_opt_mass (M.rebase.commonSource hi₀) hr hr_sep hγ hc' hη' ν hν'
  change Tendsto (fun n => D n / (2 * Real.pi * M.rebase.toSource.cardyV (c' n / 12)
      (M.rebase.toSource.T_V (c' n)) * jAiry (c' n) (M.rebase.toSource.T_V (c' n))))
      atTop (𝓝 (airyNodeWeight 0)) ∧
    Tendsto (fun n => D n / (amp * airyNodeWeight 0 * (c' n) ^ (-(1 / 6 : ℝ)) *
      Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c' n +
        (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c' n) ^ ((1 : ℝ) / 3) +
        (Real.pi / xiStar) * (M.rebase.toSource.T_V (c' n) - TStar (c' n))))) atTop (𝓝 1) at h
  simpa only [c', B, M.rebase_T_V, M.rebase_charge, M.rebase_cardyV] using h

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_one_level_near_opt_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_one_level_near_opt_mass

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mixture_one_level_near_opt_mass_rebased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixture_one_level_near_opt_mass_rebased

end FormalResearch.ModularBootstrap.Mixtures
