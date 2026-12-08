module

public import FormalResearch.ModularBootstrap.Mixtures.MixtureD1
public import FormalResearch.ModularBootstrap.Mixtures.MixtureRebaseHelpers
public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidityFull
public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidityLater

/-!
# Theorem PM (`pmix:main`), clause (3): qualitative functional rigidity (`rig:R`) for mixtures

Source: `CFT/modular_bootstrap/paper/positive_mixtures.tex`, Theorem PM (`pmix:main`) clause (3) and
Theorem PM.12 (`pmix:rigidity`) (a), together with `rigidity.tex` (`rig:R`, `(R1)`–`(R3)`),
`blowup_limit.tex` (`bl:T`), and `dual_spectrum.tex` line 190.

Transports the qualitative common-source rigidity package (`SourceRigidity`, `SourceRigidityFull`,
`SourceRigidityLater`) to any positive finite mixture `M : MixtureData` in the original central-charge
parameter `c = n` and original chart `u_n = uAiry c`:

1. `att_of_upper_threshold_mixture`: `Att` (`(leastThreshold (g_n) - ξ̄ c_n) / c_n^{1/3} → A_opt`)
   from an upper feasibility threshold `T_up n = ξ̄ c_n + A_opt c_n^{1/3} + o(c_n^{1/3})`.
2. `rig_R1_mixture`: `(R1)` (`u_{c_n}(leastThreshold g_n) → a_1`, `-u_{c_n}/β → s_1`, locally
   uniform convergence on `ℂ` of the holomorphic chart blow-up in the rebased strip coordinate
   `c_n - 12 r_min` to `Φ_* = phiStar`, and `g_{n,vac,mix} / (2π M_mix[g_n]) → 0`).
3. `rig_R2_full_mixture`: `(R2)` full-line `L¹` convergence to `Φ_*` and no escaping `L¹` mass,
   proved directly for the **original-parameter** full-line profile `fullLineSrc M.toSource (c n) (g n)`
   via the exact affine identity `fullLineSrc_rebase_eq`.
4. `rig_R3_mixture`: `(R3)` Hurwitz zero rigidity (unique simple real zero near `s_1`, real double
   zero or conjugate simple pair near `s_k` for `k ≥ 2`, zero-freeness off `{s_k}`, and zero spacing
   of `tScale (c_n - 12 r_min) (z_n)` in both the rebased and original `c^{1/3}` scalings).

Shared rebase asymptotic helpers (`mix_scale_ratio_rpow_tendsto_one`, `mix_chartAffine_zero_tendsto`,
`mix_uAiry_rebase_tendsto_iff`, `mix_rebase_position_tendsto_iff`, `mix_eta_littleO_rebase`) are
provided by `Mixtures/MixtureRebaseHelpers`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.ArgPrinciple
  FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.WeightAxioms
  FormalResearch.ModularBootstrap.ConcreteBootstrap FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.TipFront FormalResearch.ModularBootstrap.Upper.Rigidity

/-! ### Qualitative functional rigidity (`rig:R`) for positive finite mixtures -/

private lemma rebase_hwf_iff (M : MixtureData) {c : ℝ} {g : ℝ → ℝ} :
    (∃ T : ℝ, 0 ≤ T ∧ M.rebase.toSource.IsWeaklyFeasible ((c - 12 * M.rmin) / 12) T g) ↔
      ∃ T : ℝ, 0 ≤ T ∧ M.toSource.IsWeaklyFeasible (c / 12) T g := by
  refine exists_congr fun T => and_congr_right fun _ => ?_
  rw [M.rebase_charge c, M.rebase_isWeaklyFeasible_iff]

/-- **`rig:R` (`Att` from an upper threshold) for positive finite mixtures** in the original
parameter `c = n`. -/
theorem att_of_upper_threshold_mixture (M : MixtureData)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {T_up : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hT_lim : Tendsto (fun n => (T_up n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 Aopt))
    (hg_up : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ T ≤ T_up n ∧
      M.toSource.IsWeaklyFeasible (c n / 12) T (g n)) :
    Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3))
      atTop (𝓝 Aopt) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hg' : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ T ≤ T_up n ∧
      (M.rebase.commonSource hi₀).src.IsWeaklyFeasible ((c n - 12 * M.rmin) / 12) T (g n) := by
    filter_upwards [hg_up] with n hn
    obtain ⟨T, h0, hle, hw⟩ := hn
    refine ⟨T, h0, hle, ?_⟩
    change M.rebase.toSource.IsWeaklyFeasible ((c n - 12 * M.rmin) / 12) T (g n)
    rw [M.rebase_charge (c n), M.rebase_isWeaklyFeasible_iff]
    exact hw
  exact (mix_rebase_position_tendsto_iff M hc Aopt).1
    (att_of_upper_threshold_src (M.rebase.commonSource hi₀) hc'
      ((mix_rebase_position_tendsto_iff M hc Aopt).2 hT_lim) hg')

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.att_of_upper_threshold_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms att_of_upper_threshold_mixture

/-- **`rig:R` `(R1)` for positive finite mixtures** (`rigidity.tex`, Theorem R `(R1)`,
`pmix:main` (3)): under `Att` in the original parameter `c = n`, `u_{c_n}(leastThreshold g_n) → a_1`,
`-u_{c_n}(leastThreshold g_n) / β → s_1`, the holomorphic chart blow-up (in the rebased strip
coordinate `c_n - 12 r_min`, `dual_spectrum.tex` line 190) converges locally uniformly on `ℂ` to
`Φ_* = phiStar`, and `g_{n,vac,mix} / (2π M_mix[g_n]) → 0`. -/
theorem rig_R1_mixture (M : MixtureData)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} (hc : Tendsto c atTop atTop)
    (hwf : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ M.toSource.IsWeaklyFeasible (c n / 12) T (g n))
    (hAtt : Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3))
      atTop (𝓝 Aopt)) :
    Tendsto (fun n => uAiry (c n) (leastThreshold (g n))) atTop (𝓝 (airyZero 1)) ∧
    Tendsto (fun n => -uAiry (c n) (leastThreshold (g n)) / betaTip) atTop (𝓝 s1) ∧
    TendstoLocallyUniformlyOn
      (fun n => psiS (psiTildeSrc M.rebase.toSource) (c n - 12 * M.rmin) (g n)) phiStar atTop univ ∧
    Tendsto (fun n => M.toSource.gVac (c n / 12) (g n) /
      (2 * π * M.toSource.cardyNorm (c n / 12) (g n))) atTop (𝓝 0) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hwf' : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧
      C.src.IsWeaklyFeasible ((c n - 12 * M.rmin) / 12) T (g n) :=
    hwf.mono fun n h => (rebase_hwf_iff M).2 h
  obtain ⟨hu', -, hpsi, hvac'⟩ :=
    rig_R1_src C hc' hwf' ((mix_rebase_position_tendsto_iff M hc Aopt).2 hAtt)
  have hu := (mix_uAiry_rebase_tendsto_iff M hc (airyZero 1)).1 hu'
  have hs1 : -airyZero 1 / betaTip = s1 := by
    unfold s1 sNode; rw [abs_of_neg (airyZero_neg 1)]
  refine ⟨hu, hs1 ▸ (hu.neg.div_const betaTip), hpsi, ?_⟩
  refine hvac'.congr fun n => ?_
  change M.rebase.toSource.gVac ((c n - 12 * M.rmin) / 12) (g n) /
      (2 * π * M.rebase.toSource.cardyNorm ((c n - 12 * M.rmin) / 12) (g n)) = _
  rw [M.rebase_charge (c n), M.rebase_gVac, M.rebase_cardyNorm]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.rig_R1_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rig_R1_mixture

private noncomputable def fullLineAffine (c c' s : ℝ) : ℝ :=
  ((c' / c) ^ ((1 : ℝ) / 6)) * s +
    xiStar * (c' ^ ((1 : ℝ) / 6)) * (Real.sqrt c - Real.sqrt c')

private lemma fullLineSrc_rebase_eq (M : MixtureData) {c : ℝ}
    (hc' : 0 < c - 12 * M.rmin) {g : ℝ → ℝ} (hg : TestClass M.toSource (c / 12) g) (s : ℝ) :
    fullLineSrc M.toSource c g s =
      ((((c - 12 * M.rmin) / c) ^ ((1 : ℝ) / 6) : ℝ) : ℂ) *
        fullLineSrc M.rebase.toSource (c - 12 * M.rmin) g
          (fullLineAffine c (c - 12 * M.rmin) s) := by
  have hc : 0 < c := by have := M.rmin_nonneg; linarith
  set q : ℝ := c ^ ((1 : ℝ) / 6)
  set q' : ℝ := (c - 12 * M.rmin) ^ ((1 : ℝ) / 6)
  have hq : 0 < q := Real.rpow_pos_of_pos hc _
  have hq' : 0 < q' := Real.rpow_pos_of_pos hc' _
  have hq6 : c = q ^ 6 := by
    dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hq'6 : c - 12 * M.rmin = q' ^ 6 := by
    dsimp [q']; rw [← Real.rpow_natCast, ← Real.rpow_mul hc'.le]; norm_num
  have hsq : Real.sqrt c = q ^ 3 := by
    calc Real.sqrt c = Real.sqrt ((q ^ 3) ^ 2) := by
          congr 1; rw [hq6]; ring
      _ = q ^ 3 := Real.sqrt_sq (by positivity)
  have hsq' : Real.sqrt (c - 12 * M.rmin) = q' ^ 3 := by
    calc Real.sqrt (c - 12 * M.rmin) = Real.sqrt ((q' ^ 3) ^ 2) := by
          congr 1; rw [hq'6]; ring
      _ = q' ^ 3 := Real.sqrt_sq (by positivity)
  have hm23 : c ^ (-(2 / 3 : ℝ)) = (q ^ 4)⁻¹ := by
    dsimp [q]; rw [Real.rpow_neg hc.le, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hm23' : (c - 12 * M.rmin) ^ (-(2 / 3 : ℝ)) = (q' ^ 4)⁻¹ := by
    dsimp [q']; rw [Real.rpow_neg hc'.le, ← Real.rpow_natCast, ← Real.rpow_mul hc'.le]; norm_num
  have hrat16 : ((c - 12 * M.rmin) / c) ^ ((1 : ℝ) / 6) = q' / q :=
    Real.div_rpow hc'.le hc.le _
  set b := xiStar + c ^ (-(2 / 3 : ℝ)) * s
  set b' := xiStar + (c - 12 * M.rmin) ^ (-(2 / 3 : ℝ)) * fullLineAffine c (c - 12 * M.rmin) s
  have hb_rel : b' = (q ^ 3 / q' ^ 3) * b := by
    change xiStar + (c - 12 * M.rmin) ^ (-(2 / 3 : ℝ)) *
        (((c - 12 * M.rmin) / c) ^ ((1 : ℝ) / 6) * s +
          xiStar * q' * (Real.sqrt c - Real.sqrt (c - 12 * M.rmin))) =
      (q ^ 3 / q' ^ 3) * (xiStar + c ^ (-(2 / 3 : ℝ)) * s)
    rw [hm23, hm23', hsq, hsq', hrat16]
    field_simp [hq.ne', hq'.ne']
    ring
  have hb_iff : 0 < b' ↔ 0 < b := by
    rw [hb_rel]
    exact mul_pos_iff_of_pos_left (by positivity)
  have ht_eq : (c - 12 * M.rmin) * b' ^ 2 / 3 = c * b ^ 2 / 3 := by
    have h1 : (c - 12 * M.rmin) * b' ^ 2 / 3 = q' ^ 6 * ((q ^ 3 / q' ^ 3) * b) ^ 2 / 3 :=
      congrArg (· / 3) (congrArg₂ (· * ·) hq'6 (congrArg (· ^ 2) hb_rel))
    have h2 : c * b ^ 2 / 3 = q ^ 6 * b ^ 2 / 3 :=
      congrArg (· / 3) (congrArg (· * b ^ 2) hq6)
    rw [h1, h2]
    field_simp [hq'.ne']
  have hpref : ((c - 12 * M.rmin) / c) ^ ((1 : ℝ) / 6) *
      ((c - 12 * M.rmin) ^ (-(2 / 3 : ℝ)) * (2 * (c - 12 * M.rmin) * b' / 3)) =
      c ^ (-(2 / 3 : ℝ)) * (2 * c * b / 3) := by
    have hlhs : ((c - 12 * M.rmin) / c) ^ ((1 : ℝ) / 6) *
        ((c - 12 * M.rmin) ^ (-(2 / 3 : ℝ)) * (2 * (c - 12 * M.rmin) * b' / 3)) =
        (q' / q) * ((q' ^ 4)⁻¹ * (2 * q' ^ 6 * ((q ^ 3 / q' ^ 3) * b) / 3)) :=
      congrArg₂ (· * ·) hrat16 (congrArg₂ (· * ·) hm23'
        (congrArg (· / 3) (congrArg₂ (· * ·) (congrArg (2 * ·) hq'6) hb_rel)))
    have hrhs : c ^ (-(2 / 3 : ℝ)) * (2 * c * b / 3) =
        (q ^ 4)⁻¹ * (2 * q ^ 6 * b / 3) :=
      congrArg₂ (· * ·) hm23 (congrArg (fun x => 2 * x * b / 3) hq6)
    rw [hlhs, hrhs]
    field_simp [hq.ne', hq'.ne']
  have hg' : TestClass M.rebase.toSource ((c - 12 * M.rmin) / 12) g := by
    rw [M.rebase_charge c, M.rebase_testClass_iff]; exact hg
  unfold fullLineSrc
  change (if 0 < b then _ else 0) =
    ((((c - 12 * M.rmin) / c) ^ ((1 : ℝ) / 6) : ℝ) : ℂ) * (if 0 < b' then _ else 0)
  by_cases hb : 0 < b
  · have hb' : 0 < b' := hb_iff.2 hb
    rw [ite_eq_left hb, ite_eq_left hb']
    rw [hankelContinuationW_ofReal M.toSource.hw hc hg.cont hg.int_lift hg.fourier_odd b,
      hankelContinuationW_ofReal M.rebase.toSource.hw hc' hg'.cont hg'.int_lift hg'.fourier_odd b',
      ht_eq]
    have hV : M.rebase.toSource.cardyV ((c - 12 * M.rmin) / 12) (c * b ^ 2 / 3) =
        M.toSource.cardyV (c / 12) (c * b ^ 2 / 3) := by
      rw [M.rebase_charge c, M.rebase_cardyV]
    have hM : M.rebase.toSource.cardyNorm ((c - 12 * M.rmin) / 12) g =
        M.toSource.cardyNorm (c / 12) g := by
      rw [M.rebase_charge c, M.rebase_cardyNorm]
    rw [hV, hM]
    simp only [← Complex.ofReal_mul]
    congr 1
    change c ^ (-(2 / 3 : ℝ)) * (2 * c * b / 3) * M.toSource.cardyV (c / 12) (c * b ^ 2 / 3) /
        M.toSource.cardyNorm (c / 12) g * g (c * b ^ 2 / 3) =
      ((c - 12 * M.rmin) / c) ^ ((1 : ℝ) / 6) *
        ((c - 12 * M.rmin) ^ (-(2 / 3 : ℝ)) * (2 * (c - 12 * M.rmin) * b' / 3) *
          M.toSource.cardyV (c / 12) (c * b ^ 2 / 3) / M.toSource.cardyNorm (c / 12) g *
          g (c * b ^ 2 / 3))
    rw [← hpref]
    ring
  · have hb' : ¬ 0 < b' := fun h => hb (hb_iff.1 h)
    rw [ite_eq_right hb, ite_eq_right hb', mul_zero]

/-- **`rig:R` `(R2)` full-line `L¹` convergence and no-escape for positive finite mixtures**
(`rigidity.tex`, Theorem R `(R2)`, `pmix:main` (3)), stated directly for the **original-parameter**
full-line profile `fullLineSrc M.toSource (c n) (g n)` (`∫_ℝ ‖fullLineSrc‖ = 1`):
* `∫_ℝ ‖fullLineSrc M.toSource (c n) (g n) s - Φ_*(s)‖ ds → 0`;
* `lim_{R → ∞} limsup_{n → ∞} ∫_{|s| > R} ‖fullLineSrc M.toSource (c n) (g n) s‖ ds = 0`. -/
theorem rig_R2_full_mixture (M : MixtureData)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} (hc : Tendsto c atTop atTop)
    (hwf : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ M.toSource.IsWeaklyFeasible (c n / 12) T (g n))
    (hAtt : Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3))
      atTop (𝓝 Aopt)) :
    Tendsto (fun n => ∫ s : ℝ, ‖fullLineSrc M.toSource (c n) (g n) s - phiStar (s : ℂ)‖)
      atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
      ∫ s in {s : ℝ | R < |s|}, ‖fullLineSrc M.toSource (c n) (g n) s‖ < ε) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hwf' : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧
      C.src.IsWeaklyFeasible ((c n - 12 * M.rmin) / 12) T (g n) :=
    hwf.mono fun n h => (rebase_hwf_iff M).2 h
  have hR2' := (rig_R2_full_src C Q hc' hwf' ((mix_rebase_position_tendsto_iff M hc Aopt).2 hAtt)).1
  obtain ⟨cg, Cg, κg, -, -, hgood⟩ := lemmaQSrc_part1_uniform Q
  have hgE : ∀ᶠ n in atTop, TestClass M.toSource (c n / 12) (g n) := by
    filter_upwards [hwf] with n hn
    obtain ⟨_, -, hT⟩ := hn
    exact hT.1
  have hcpos : ∀ᶠ n in atTop, 0 < c n := hc.eventually_gt_atTop 0
  have hc'pos : ∀ᶠ n in atTop, 0 < c n - 12 * M.rmin := hc'.eventually_gt_atTop 0
  have hMpos : ∀ᶠ n in atTop, 0 < M.toSource.cardyNorm (c n / 12) (g n) := by
    filter_upwards [hwf', hc'.eventually_ge_atTop cg] with n hn hcn
    obtain ⟨_, -, hT⟩ := hn
    have h1 := (hgood hcn hT).1
    change 0 < M.rebase.toSource.cardyNorm ((c n - 12 * M.rmin) / 12) (g n) at h1
    rwa [M.rebase_charge (c n), M.rebase_cardyNorm] at h1
  have hVnn : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → 0 ≤ M.toSource.cardyV (c n / 12) t := by
    filter_upwards [hc'.eventually_ge_atTop (12 * C.a₀)] with n hn t ht
    have h1 := (C.at_ (by linarith : C.a₀ ≤ (c n - 12 * M.rmin) / 12)).nonneg_V ht
    change 0 ≤ M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) t at h1
    rwa [M.rebase_charge (c n), M.rebase_cardyV] at h1
  have hk_lim : Tendsto (fun n => ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) :=
    mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 6)
  have hd_lim : Tendsto (fun n =>
      xiStar * ((c n - 12 * M.rmin) ^ ((1 : ℝ) / 6)) *
        (Real.sqrt (c n) - Real.sqrt (c n - 12 * M.rmin))) atTop (𝓝 0) := by
    have h1 := mix_chartAffine_zero_tendsto hc M.rmin_nonneg
    have h2 := h1.mul hk_lim
    rw [zero_mul] at h2
    have h3 := h2.div_const betaTip
    rw [zero_div] at h3
    refine h3.congr' ?_
    filter_upwards [hcpos, hc'pos] with n h0 h0'
    have hm : 0 < (c n) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos h0 _
    have hcube1 : ((c n) ^ ((1 : ℝ) / 6)) ^ 3 = Real.sqrt (c n) := by
      have h6 : ((c n) ^ ((1 : ℝ) / 6)) ^ 6 = c n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
      conv_rhs => rw [← h6, show ((c n) ^ ((1 : ℝ) / 6)) ^ 6 = (((c n) ^ ((1 : ℝ) / 6)) ^ 3) ^ 2 by ring]
      exact (Real.sqrt_sq (by positivity)).symm
    have hcube2 : ((c n - 12 * M.rmin) ^ ((1 : ℝ) / 6)) ^ 3 = Real.sqrt (c n - 12 * M.rmin) := by
      have h6 : ((c n - 12 * M.rmin) ^ ((1 : ℝ) / 6)) ^ 6 = c n - 12 * M.rmin := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0'.le]; norm_num
      conv_rhs => rw [← h6, show ((c n - 12 * M.rmin) ^ ((1 : ℝ) / 6)) ^ 6 =
          (((c n - 12 * M.rmin) ^ ((1 : ℝ) / 6)) ^ 3) ^ 2 by ring]
      exact (Real.sqrt_sq (by positivity)).symm
    unfold chartAffine
    rw [mul_zero, zero_add, hcube1, hcube2, Real.div_rpow h0'.le h0.le]
    field_simp [betaTip_pos.ne', hm.ne']
  have hIcc : ∀ R : ℝ, 0 < R → Tendsto (fun n => ∫ s in Icc (-R) R,
      ‖fullLineSrc M.toSource (c n) (g n) s - phiStar (s : ℂ)‖) atTop (𝓝 0) := by
    intro R hR
    have hφc : Continuous fun s : ℝ => phiStar (s : ℂ) :=
      differentiable_phiStar.continuous.comp Complex.continuous_ofReal
    have huc : UniformContinuousOn (fun s : ℝ => phiStar (s : ℂ)) (Icc (-(2 * R + 1)) (2 * R + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hφc.continuousOn
    obtain ⟨B, hB0, hφB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc (-(2 * R + 1)) (2 * R + 1),
        ‖phiStar (s : ℂ)‖ ≤ B := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφc.continuousOn
      exact ⟨max B 0, le_max_right _ _, fun s hs => (hB s hs).trans (le_max_left _ _)⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₀, hδ₀, huc_δ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (6 * R)) (by positivity)
    have hmin_k : 0 < min 1 (min (δ₀ / (2 * (R + 1))) (ε / (6 * R * (B + 1)))) :=
      lt_min one_pos (lt_min (by positivity) (by positivity))
    have hk_ev : ∀ᶠ n in atTop, |((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) - 1| <
        min 1 (min (δ₀ / (2 * (R + 1))) (ε / (6 * R * (B + 1)))) :=
      (Metric.tendsto_nhds.1 hk_lim _ hmin_k).mono fun n h => by rwa [Real.dist_eq] at h
    have hmin_d : 0 < min 1 (δ₀ / 2) := lt_min one_pos (by positivity)
    have hd_ev : ∀ᶠ n in atTop,
        |xiStar * ((c n - 12 * M.rmin) ^ ((1 : ℝ) / 6)) *
          (Real.sqrt (c n) - Real.sqrt (c n - 12 * M.rmin))| < min 1 (δ₀ / 2) :=
      (Metric.tendsto_nhds.1 hd_lim _ hmin_d).mono fun n h => by rwa [Real.dist_eq, sub_zero] at h
    have hR2_ev : ∀ᶠ n in atTop,
        ∫ u : ℝ, ‖fullLineSrc M.rebase.toSource (c n - 12 * M.rmin) (g n) u - phiStar (u : ℂ)‖ <
          ε / 3 :=
      (Metric.tendsto_nhds.1 hR2' (ε / 3) (by positivity)).mono fun n h => by
        change dist (∫ u : ℝ,
            ‖fullLineSrc M.rebase.toSource (c n - 12 * M.rmin) (g n) u - phiStar (u : ℂ)‖) 0 <
          ε / 3 at h
        have hnn : 0 ≤ ∫ u : ℝ,
            ‖fullLineSrc M.rebase.toSource (c n - 12 * M.rmin) (g n) u - phiStar (u : ℂ)‖ :=
          integral_nonneg fun _ => norm_nonneg _
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    filter_upwards [hcpos, hc'pos, hgE, hVnn, hMpos, hk_ev, hd_ev, hR2_ev]
      with n h0 h0' hgn hVn hMn hkn hdn hR2n
    set kn := ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6)
    set dn := xiStar * ((c n - 12 * M.rmin) ^ ((1 : ℝ) / 6)) *
      (Real.sqrt (c n) - Real.sqrt (c n - 12 * M.rmin))
    have hkn_pos : 0 < kn := Real.rpow_pos_of_pos (div_pos h0' h0) _
    have hfi : Integrable (fun s : ℝ => ‖fullLineSrc M.toSource (c n) (g n) s‖) :=
      Integrable.of_integral_ne_zero (by rw [fullLineSrc_integral_norm _ h0 hgn hVn hMn]; norm_num)
    have hdi : Integrable (fun s : ℝ => ‖fullLineSrc M.toSource (c n) (g n) s - phiStar (s : ℂ)‖) :=
      fullLine_sub_norm_integrable h0 hgn hfi
    have hg'_tc : TestClass M.rebase.toSource ((c n - 12 * M.rmin) / 12) (g n) := by
      rw [M.rebase_charge (c n), M.rebase_testClass_iff]; exact hgn
    have hV'_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) t := by
      intro t ht; rw [M.rebase_charge (c n), M.rebase_cardyV]; exact hVn t ht
    have hM'_pos : 0 < M.rebase.toSource.cardyNorm ((c n - 12 * M.rmin) / 12) (g n) := by
      rw [M.rebase_charge (c n), M.rebase_cardyNorm]; exact hMn
    have hfi' : Integrable (fun u : ℝ =>
        ‖fullLineSrc M.rebase.toSource (c n - 12 * M.rmin) (g n) u‖) :=
      Integrable.of_integral_ne_zero
        (by rw [fullLineSrc_integral_norm _ h0' hg'_tc hV'_nn hM'_pos]; norm_num)
    have hdi' : Integrable (fun u : ℝ =>
        ‖fullLineSrc M.rebase.toSource (c n - 12 * M.rmin) (g n) u - phiStar (u : ℂ)‖) :=
      fullLine_sub_norm_integrable h0' hg'_tc hfi'
    let E1 : ℝ → ℝ := fun s =>
      kn * ‖fullLineSrc M.rebase.toSource (c n - 12 * M.rmin) (g n)
        (fullLineAffine (c n) (c n - 12 * M.rmin) s) -
          phiStar ((fullLineAffine (c n) (c n - 12 * M.rmin) s : ℝ) : ℂ)‖
    let E2 : ℝ → ℝ := fun s =>
      ‖((kn : ℝ) : ℂ) * phiStar ((fullLineAffine (c n) (c n - 12 * M.rmin) s : ℝ) : ℂ) -
        phiStar (s : ℂ)‖
    have hE1_int : Integrable E1 :=
      ((hdi'.comp_add_right dn).comp_mul_left' hkn_pos.ne').const_mul kn
    have hE1_eq : ∫ s : ℝ, E1 s =
        ∫ u : ℝ, ‖fullLineSrc M.rebase.toSource (c n - 12 * M.rmin) (g n) u - phiStar (u : ℂ)‖ := by
      dsimp [E1, fullLineAffine]
      rw [integral_const_mul,
        Measure.integral_comp_mul_left (fun v =>
          ‖fullLineSrc M.rebase.toSource (c n - 12 * M.rmin) (g n) (v + dn) -
            phiStar ((v + dn : ℝ) : ℂ)‖) (a := kn),
        integral_add_right_eq_self (fun u =>
          ‖fullLineSrc M.rebase.toSource (c n - 12 * M.rmin) (g n) u - phiStar (u : ℂ)‖) dn]
      simp only [abs_inv, abs_of_pos hkn_pos, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hkn_pos.ne', one_mul]
    have hE2_cont : Continuous E2 := by
      dsimp [E2, fullLineAffine]
      exact ((continuous_const.mul (hφc.comp (by fun_prop))).sub hφc).norm
    have hE2_bound : ∀ s ∈ Icc (-R) R, E2 s ≤ ε / (3 * R) := by
      intro s hs
      have hs_abs : |s| ≤ R := abs_le.2 hs
      have hk1 : |kn - 1| < 1 := lt_of_lt_of_le hkn (min_le_left _ _)
      have hd1 : |dn| < 1 := lt_of_lt_of_le hdn (min_le_left _ _)
      have hkn_le : kn ≤ 2 := by linarith [(abs_lt.1 hk1).2]
      have haff_in : fullLineAffine (c n) (c n - 12 * M.rmin) s ∈ Icc (-(2 * R + 1)) (2 * R + 1) := by
        have h1 : |fullLineAffine (c n) (c n - 12 * M.rmin) s| ≤ kn * |s| + |dn| := by
          dsimp [fullLineAffine]
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hkn_pos])
        have h2 : kn * |s| ≤ 2 * R := mul_le_mul hkn_le hs_abs (abs_nonneg _) (by positivity)
        have h3 : |fullLineAffine (c n) (c n - 12 * M.rmin) s| ≤ 2 * R + 1 := by linarith
        exact abs_le.1 h3
      have hs_in : s ∈ Icc (-(2 * R + 1)) (2 * R + 1) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have haff_dist : dist (fullLineAffine (c n) (c n - 12 * M.rmin) s) s < δ₀ := by
        rw [Real.dist_eq]
        have eq1 : fullLineAffine (c n) (c n - 12 * M.rmin) s - s = (kn - 1) * s + dn := by
          dsimp [fullLineAffine]; ring
        rw [eq1]
        have hkδ : |kn - 1| < δ₀ / (2 * (R + 1)) :=
          lt_of_lt_of_le hkn ((min_le_right _ _).trans (min_le_left _ _))
        have hdδ : |dn| < δ₀ / 2 := lt_of_lt_of_le hdn (min_le_right _ _)
        have hmul : |kn - 1| * |s| < δ₀ / 2 := by
          calc |kn - 1| * |s| ≤ |kn - 1| * R :=
                mul_le_mul_of_nonneg_left hs_abs (abs_nonneg _)
            _ < (δ₀ / (2 * (R + 1))) * (R + 1) :=
                mul_lt_mul' hkδ.le (by linarith) hR.le (by positivity)
            _ = δ₀ / 2 := by field_simp
        have htri := abs_add_le ((kn - 1) * s) dn
        rw [abs_mul] at htri
        linarith
      have hφ_diff : ‖phiStar ((fullLineAffine (c n) (c n - 12 * M.rmin) s : ℝ) : ℂ) -
          phiStar (s : ℂ)‖ < ε / (6 * R) := by
        simpa [Complex.dist_eq] using huc_δ _ haff_in _ hs_in haff_dist
      have hφ_scale : ‖(((kn - 1 : ℝ)) : ℂ) *
          phiStar ((fullLineAffine (c n) (c n - 12 * M.rmin) s : ℝ) : ℂ)‖ < ε / (6 * R) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hkε : |kn - 1| < ε / (6 * R * (B + 1)) :=
          lt_of_lt_of_le hkn ((min_le_right _ _).trans (min_le_right _ _))
        calc |kn - 1| * ‖phiStar ((fullLineAffine (c n) (c n - 12 * M.rmin) s : ℝ) : ℂ)‖
            ≤ |kn - 1| * B :=
              mul_le_mul_of_nonneg_left (hφB _ haff_in) (abs_nonneg _)
          _ < (ε / (6 * R * (B + 1))) * (B + 1) :=
              mul_lt_mul' hkε.le (by linarith) hB0 (by positivity)
          _ = ε / (6 * R) := by field_simp
      dsimp [E2]
      have eq2 : ((kn : ℝ) : ℂ) * phiStar ((fullLineAffine (c n) (c n - 12 * M.rmin) s : ℝ) : ℂ) -
          phiStar (s : ℂ) =
          (((kn - 1 : ℝ)) : ℂ) * phiStar ((fullLineAffine (c n) (c n - 12 * M.rmin) s : ℝ) : ℂ) +
            (phiStar ((fullLineAffine (c n) (c n - 12 * M.rmin) s : ℝ) : ℂ) - phiStar (s : ℂ)) := by
        push_cast; ring
      rw [eq2]
      have htri := norm_add_le
        ((((kn - 1 : ℝ)) : ℂ) * phiStar ((fullLineAffine (c n) (c n - 12 * M.rmin) s : ℝ) : ℂ))
        (phiStar ((fullLineAffine (c n) (c n - 12 * M.rmin) s : ℝ) : ℂ) - phiStar (s : ℂ))
      have hsum : ε / (6 * R) + ε / (6 * R) = ε / (3 * R) := by field_simp [hR.ne']; ring
      linarith
    have hpt : ∀ s : ℝ, ‖fullLineSrc M.toSource (c n) (g n) s - phiStar (s : ℂ)‖ ≤ E1 s + E2 s := by
      intro s
      rw [fullLineSrc_rebase_eq M h0' hgn s]
      have eq3 : ((kn : ℝ) : ℂ) *
          fullLineSrc M.rebase.toSource (c n - 12 * M.rmin) (g n)
            (fullLineAffine (c n) (c n - 12 * M.rmin) s) - phiStar (s : ℂ) =
          ((kn : ℝ) : ℂ) *
            (fullLineSrc M.rebase.toSource (c n - 12 * M.rmin) (g n)
              (fullLineAffine (c n) (c n - 12 * M.rmin) s) -
              phiStar ((fullLineAffine (c n) (c n - 12 * M.rmin) s : ℝ) : ℂ)) +
            (((kn : ℝ) : ℂ) * phiStar ((fullLineAffine (c n) (c n - 12 * M.rmin) s : ℝ) : ℂ) -
              phiStar (s : ℂ)) := by ring
      rw [eq3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hkn_pos.le]
    have hint_le : ∫ s in Icc (-R) R, ‖fullLineSrc M.toSource (c n) (g n) s - phiStar (s : ℂ)‖ ≤
        (∫ s in Icc (-R) R, E1 s) + ∫ s in Icc (-R) R, E2 s := by
      rw [← integral_add hE1_int.integrableOn hE2_cont.integrableOn_Icc]
      exact integral_mono hdi.integrableOn (hE1_int.integrableOn.add hE2_cont.integrableOn_Icc) hpt
    have hE1_le : ∫ s in Icc (-R) R, E1 s ≤ ∫ s : ℝ, E1 s :=
      setIntegral_le_integral hE1_int (Eventually.of_forall fun _ => by dsimp [E1]; positivity)
    have hE2_le : ∫ s in Icc (-R) R, E2 s ≤ 2 * R * (ε / (3 * R)) := by
      have hconst : IntegrableOn (fun _ : ℝ => ε / (3 * R)) (Icc (-R) R) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      calc ∫ s in Icc (-R) R, E2 s
          ≤ ∫ _ in Icc (-R) R, (ε / (3 * R)) :=
            setIntegral_mono_on hE2_cont.integrableOn_Icc hconst measurableSet_Icc hE2_bound
        _ = 2 * R * (ε / (3 * R)) := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
            ring
    have h2R : 2 * R * (ε / (3 * R)) = 2 * ε / 3 := by field_simp [hR.ne']
    have hnn : 0 ≤ ∫ s in Icc (-R) R, ‖fullLineSrc M.toSource (c n) (g n) s - phiStar (s : ℂ)‖ :=
      integral_nonneg fun _ => norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    rw [hE1_eq] at hE1_le
    linarith
  have htail : ∀ R : ℝ, ∀ᶠ n in atTop,
      (∫ s in {s : ℝ | R < |s|}, ‖fullLineSrc M.toSource (c n) (g n) s‖) ≤
          (∫ s in {s : ℝ | R < |s|}, ‖phiStar (s : ℂ)‖) +
            ∫ s in Icc (-R) R, ‖fullLineSrc M.toSource (c n) (g n) s - phiStar (s : ℂ)‖ ∧
        (∫ s : ℝ, ‖fullLineSrc M.toSource (c n) (g n) s - phiStar (s : ℂ)‖) ≤
          2 * (∫ s in Icc (-R) R, ‖fullLineSrc M.toSource (c n) (g n) s - phiStar (s : ℂ)‖) +
            2 * (∫ s in {s : ℝ | R < |s|}, ‖phiStar (s : ℂ)‖) := by
    intro R
    filter_upwards [hcpos, hgE, hVnn, hMpos] with n h1 h2 h3 h4
    exact fullLine_tail_bound h1 h2 h3 h4 R
  constructor
  · refine Metric.tendsto_nhds.mpr fun η hη => ?_
    obtain ⟨R, hR, hτ⟩ := phiStar_tail_real (show 0 < η / 4 by positivity)
    have hAR := (hIcc R hR).eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
    filter_upwards [htail R, hAR] with n hn hAn
    obtain ⟨-, h2⟩ := hn
    have hnn : 0 ≤ ∫ s : ℝ, ‖fullLineSrc M.toSource (c n) (g n) s - phiStar (s : ℂ)‖ :=
      integral_nonneg fun _ => norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · intro ε hε
    obtain ⟨R, hR, hτ⟩ := phiStar_tail_real (show 0 < ε / 2 by positivity)
    have hAR := (hIcc R hR).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
    refine ⟨R, hR, ?_⟩
    filter_upwards [htail R, hAR] with n hn hAn
    obtain ⟨h1, -⟩ := hn
    linarith

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.rig_R2_full_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rig_R2_full_mixture

/-- **`rig:R` `(R3)` Hurwitz zero rigidity for positive finite mixtures** (`rigidity.tex`,
Theorem R `(R3)`, `pmix:main` (3)), under `Att` in the original parameter `c = n`, for the
holomorphic chart blow-up `Φ_n = psiS (psiTildeSrc M.rebase.toSource) (c_n - 12 r_min) g_n`:
* **(i)** near `s_1`: unique zero in `ball s_1 r`, simple and real;
* **(ii)** near `s_k` (`k ≥ 2`): `zeroCount = 2`, either one real double zero or a conjugate pair
  `z, conj z` of non-real simple zeros;
* **(iii)** zero-free on every compact `K ⊂ ℂ` avoiding `{s_k : k ≥ 1}`;
* **(iv)** zero spacing for the physical zero position `tScale (c_n - 12 r_min) (z_n)` of `Φ n`
  (which is defined in the rebased Langer-strip parameter `c_n - 12 r_min`), both in the rebased
  normalisation `(tScale (c_n - 12 r_min) (z_n) - ξ̄ (c_n - 12 r_min)) / (c_n - 12 r_min)^{1/3} →
  (|a_k| / |a_1|) A_opt` and in the original parameter normalisation
  `(tScale (c_n - 12 r_min) (z_n) - ξ̄ c_n) / c_n^{1/3} → (|a_k| / |a_1|) A_opt` (the two differ by
  `O(c_n^{-1/3})`). -/
theorem rig_R3_mixture (M : MixtureData)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} (hc : Tendsto c atTop atTop)
    (hwf : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ M.toSource.IsWeaklyFeasible (c n / 12) T (g n))
    (hAtt : Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3))
      atTop (𝓝 Aopt)) :
    let Φ := fun n (s : ℂ) => psiS (psiTildeSrc M.rebase.toSource) (c n - 12 * M.rmin) (g n) s
    (∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 → ∀ᶠ n in atTop,
      zeroCount (Φ n) (s1 : ℂ) r = 1 ∧
      ∃ z ∈ ball (s1 : ℂ) r, Φ n z = 0 ∧ z.im = 0 ∧
        analyticOrderNatAt (Φ n) z = 1 ∧
        ∀ w ∈ ball (s1 : ℂ) r, Φ n w = 0 → w = z) ∧
    (∀ k : ℕ, 2 ≤ k → ∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 → ∀ᶠ n in atTop,
      zeroCount (Φ n) (sNode k : ℂ) r = 2 ∧
      ((∃ z ∈ ball (sNode k : ℂ) r, Φ n z = 0 ∧ z.im = 0 ∧
          analyticOrderNatAt (Φ n) z = 2 ∧
          ∀ w ∈ ball (sNode k : ℂ) r, Φ n w = 0 → w = z) ∨
       (∃ z ∈ ball (sNode k : ℂ) r, z.im ≠ 0 ∧ Φ n z = 0 ∧
          starRingEnd ℂ z ∈ ball (sNode k : ℂ) r ∧
          Φ n (starRingEnd ℂ z) = 0 ∧
          analyticOrderNatAt (Φ n) z = 1 ∧
          analyticOrderNatAt (Φ n) (starRingEnd ℂ z) = 1 ∧
          ∀ w ∈ ball (sNode k : ℂ) r, Φ n w = 0 → w = z ∨ w = starRingEnd ℂ z))) ∧
    (∀ K : Set ℂ, IsCompact K → (∀ k : ℕ, 1 ≤ k → (sNode k : ℂ) ∉ K) → ∀ᶠ n in atTop,
      ∀ z ∈ K, Φ n z ≠ 0) ∧
    (∀ k : ℕ, 2 ≤ k → ∃ r0 > 0, ∀ z : ℕ → ℂ,
      (∀ᶠ n in atTop, dist (z n) (sNode k : ℂ) ≤ r0 ∧ Φ n (z n) = 0) →
      Tendsto (fun n => (tScale (c n - 12 * M.rmin) (z n) -
          ((xiBar * (c n - 12 * M.rmin) : ℝ) : ℂ)) /
          ((((c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ)) atTop
        (𝓝 ((((|airyZero k| / |airyZero 1|) * Aopt : ℝ)) : ℂ)) ∧
      Tendsto (fun n => (tScale (c n - 12 * M.rmin) (z n) - ((xiBar * c n : ℝ) : ℂ)) /
          (((c n) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) atTop
        (𝓝 ((((|airyZero k| / |airyZero 1|) * Aopt : ℝ)) : ℂ))) := by
  intro Φ
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hwf' : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧
      C.src.IsWeaklyFeasible ((c n - 12 * M.rmin) / 12) T (g n) :=
    hwf.mono fun n h => (rebase_hwf_iff M).2 h
  have hAtt' := (mix_rebase_position_tendsto_iff M hc Aopt).2 hAtt
  obtain ⟨h1, -, h3, -⟩ := rig_R3_src_real C Q hc' hwf' hAtt'
  have hF : TendstoLocallyUniformlyOn Φ phiStar atTop univ := (rig_R1_src C hc' hwf' hAtt').2.2.1
  refine ⟨h1, fun k hk => rig_R3_src_later_alt C Q hc' hwf' hAtt' k hk, h3, fun k hk => ?_⟩
  obtain ⟨r0, hr0, hlim⟩ := zeros_tendsto_node (F := Φ) hF hk
  refine ⟨r0, hr0, fun z hz => ?_⟩
  have hzs := hlim z hz
  have ha' : Tendsto (fun n => (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hc'
  have hsq' : Tendsto (fun n => (3 * ((c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) ^ 2 : ℝ)) atTop atTop :=
    (by simpa only [sq] using ha'.atTop_mul_atTop₀ ha' :
      Tendsto (fun n => ((c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) ^ 2) atTop atTop).const_mul_atTop
      (by norm_num)
  have hinv' : Tendsto (fun n => (((3 * ((c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) ^ 2 : ℝ))⁻¹ : ℝ))
      atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hsq'
  have hinvC' : Tendsto (fun n =>
      ((3 * ((c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) ^ 2 : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp hinv'
    rw [Complex.ofReal_zero] at h
    exact h.congr fun n => by simp only [Function.comp_apply, Complex.ofReal_inv]
  have hlimfun : Tendsto (fun n => ((2 * xiStar / 3 : ℝ) : ℂ) * z n + (z n) ^ 2 *
      ((3 * ((c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) ^ 2 : ℝ) : ℂ)⁻¹) atTop
      (𝓝 (((2 * xiStar / 3 : ℝ) : ℂ) * (sNode k : ℂ) + (sNode k : ℂ) ^ 2 * 0)) :=
    (hzs.const_mul _).add ((hzs.pow 2).mul hinvC')
  rw [mul_zero, add_zero, ← Complex.ofReal_mul, two_thirds_xiStar_sNode k] at hlimfun
  have hreb : Tendsto (fun n => (tScale (c n - 12 * M.rmin) (z n) -
      ((xiBar * (c n - 12 * M.rmin) : ℝ) : ℂ)) /
      ((((c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ)) atTop
      (𝓝 ((((|airyZero k| / |airyZero 1|) * Aopt : ℝ)) : ℂ)) := by
    refine hlimfun.congr' ?_
    filter_upwards [hc'.eventually_gt_atTop 0] with n hn
    rw [tScale_spacing_identity hn (z n)]
    push_cast
    ring
  refine ⟨hreb, ?_⟩
  have hshiftR : Tendsto (fun n => (12 * xiBar * M.rmin) / (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha'
  have hshiftC : Tendsto (fun n =>
      (((12 * xiBar * M.rmin) / (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp hshiftR
    rw [Complex.ofReal_zero] at h
    exact h
  have hratC : Tendsto (fun n => ((((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 3) : ℝ) : ℂ))
      atTop (𝓝 1) := by
    have h := (Complex.continuous_ofReal.tendsto 1).comp
      (mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 3))
    rw [Complex.ofReal_one] at h
    exact h
  have horig := (hreb.sub hshiftC).mul hratC
  rw [sub_zero, mul_one] at horig
  refine horig.congr' ?_
  filter_upwards [hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n h0 h0'
  have hp : (((c n) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos h0 _).ne'
  have hp' : ((((c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos h0' _).ne'
  rw [Real.div_rpow h0'.le h0.le]
  push_cast
  field_simp [hp, hp']
  ring

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.rig_R3_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rig_R3_mixture

end FormalResearch.ModularBootstrap.Mixtures
