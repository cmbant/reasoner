module

public import FormalResearch.ModularBootstrap.Mixtures.SingleLevelMixture
public import FormalResearch.ModularBootstrap.Mixtures.MixtureSpectralVague
public import FormalResearch.ModularBootstrap.Duality.Primal.ClusterCharts

/-!
# Shared Rebase Asymptotic Helpers for Positive Finite Mixtures

Consolidates the sequence-level Airy-chart and threshold rebase transport lemmas shared across
`Mixtures/MixtureRigidityR`, `Mixtures/MixtureOneLevelComplete`, `Mixtures/MixtureHBClusters`,
`Mixtures/MixtureHBMass`, `Mixtures/MixtureHBRawMass`, and `Mixtures/MixtureHBRawMassGeneral`:

* `mix_scale_ratio_rpow_tendsto_one` (general exponent `p : ℝ`, extending `tendsto_sixth_ratio` of
  `Mixtures/MixtureSpectralVague`) and `mix_sixth_ratio_tendsto_one`.
* `mix_chartAffine_zero_tendsto`: vanishing of `chartAffine c_j (c_j - 12 r) 0` at rate
  `O(c_j^{-1/3})`, derived directly from `uAiry_sub_small` (`Mixtures/SingleLevelMixture`).
* `mix_uAiry_sub_eventually_lt` and `mix_uAiry_rebase_tendsto_iff`: uniform `O(c_n^{-1/3})`
  window proximity and two-way convergence equivalence between `uAiry (c_n - 12 r_min)` and
  `uAiry c_n`.
* `mix_chartUT_tendsto_of_uAiry`, `mix_rebase_position_tendsto_iff`, and `mix_eta_littleO_rebase`.
-/

@[expose] public section

open Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Duality
  FormalResearch.ModularBootstrap.FoldTip FormalResearch.ModularBootstrap.FixedWeightTip

/-- For `c_j → ∞`, `((c_j - δ) / c_j)^p → 1` (general-exponent companion to
`MixtureSpectralVague.tendsto_sixth_ratio`, which handles `p = -1/6` on `ℝ`). -/
lemma mix_scale_ratio_rpow_tendsto_one {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) (δ p : ℝ) :
    Tendsto (fun j => ((c j - δ) / c j) ^ p) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j => δ / c j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hc
  have h2 : Tendsto (fun j => 1 - δ / c j) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have h3 : Tendsto (fun j => (c j - δ) / c j) atTop (𝓝 1) := by
    refine h2.congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0] with j hj
    field_simp
  simpa using h3.rpow_const (Or.inl one_ne_zero)

/-- Sequence composition of `MixtureSpectralVague.tendsto_sixth_ratio`:
`c_j^{1/6} / (c_j - δ)^{1/6} → 1` along `c_j → ∞`. -/
lemma mix_sixth_ratio_tendsto_one {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) (δ : ℝ) :
    Tendsto (fun j => (c j) ^ ((1 : ℝ) / 6) / (c j - δ) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) :=
  (tendsto_sixth_ratio δ).comp hc

/-- The additive translation `chartAffine c_j (c_j - 12 r) 0` between the rebased and original Airy
charts vanishes at rate `O(c_j^{-1/3})` as `c_j → ∞` (derived directly from `uAiry_sub_small` and
`uAiry_eq_chartAffine` at `t_j = (c_j - 12 r) ξ_*^2 / 3`, where `uAiry (c_j - 12 r) t_j = 0`). -/
lemma mix_chartAffine_zero_tendsto {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun j => chartAffine (c j) (c j - 12 * r) 0) atTop (𝓝 0) := by
  have hc13 : Tendsto (fun j => (c j) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have hhi : Tendsto (fun j => betaTip * (12 * r) * (8 * xiStar + 6) / (c j) ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc13
  refine squeeze_zero_norm' ?_ hhi
  filter_upwards [hc.eventually_ge_atTop (max (2 * (12 * r)) (12 * r + 1))] with j hj
  have hc2 : 2 * (12 * r) ≤ c j := (le_max_left _ _).trans hj
  have hc1 : 1 ≤ c j - 12 * r := by have := (le_max_right _ _).trans hj; linarith
  have hc'0 : 0 < c j - 12 * r := by linarith
  have hc0 : 0 < c j := by linarith
  set t : ℝ := (c j - 12 * r) * xiStar ^ 2 / 3
  have ht0 : 0 ≤ t := by positivity
  have hu' : uAiry (c j - 12 * r) t = 0 := by
    unfold uAiry
    have h1 : 3 * t / (c j - 12 * r) = xiStar ^ 2 := by dsimp [t]; field_simp [hc'0.ne']
    rw [h1, Real.sqrt_sq xiStar_pos.le]
    ring
  have hu : uAiry (c j) t = chartAffine (c j) (c j - 12 * r) 0 := by
    rw [uAiry_eq_chartAffine hc0 hc'0 ht0, hu']
  have hd := uAiry_sub_small (c := c j) (Δ := 12 * r) (K := 0) (by linarith) hc2 hc1
    (by rw [zero_div]; positivity) (by rw [zero_div]; positivity) t
    (Or.inr (by rw [hu', abs_zero]))
  rwa [hu, hu', sub_zero, ← Real.norm_eq_abs] at hd

/-- Uniform `O(c_n^{-1/3})` proximity of `uAiry (c n)` and `uAiry (c n - 12 r_min)` on bounded
windows (eventual filter wrapper around `SingleLevelMixture.uAiry_sub_small`). -/
lemma mix_uAiry_sub_eventually_lt (M : MixtureData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {B ε : ℝ} (_hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ,
      |uAiry (c n) t| ≤ B ∨ |uAiry (c n - 12 * M.rmin) t| ≤ B →
      |uAiry (c n) t - uAiry (c n - 12 * M.rmin) t| < ε := by
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hΔ0 : 0 ≤ 12 * M.rmin := by linarith [M.rmin_nonneg]
  have hcpow : Tendsto (fun n => c n ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hc
  have hc'pow : Tendsto (fun n => (c n - 12 * M.rmin) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hc'
  have hεT : Tendsto (fun n => betaTip * (12 * M.rmin) * (8 * xiStar + 6) / c n ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num)).comp hc)
  filter_upwards [hc.eventually_ge_atTop (2 * (12 * M.rmin)),
    hc'.eventually_ge_atTop 1, hc'pow.eventually_ge_atTop (B / betaTip),
    hcpow.eventually_ge_atTop (B / betaTip), hεT.eventually (gt_mem_nhds hε)]
    with n h1 h2 h3 h4 h5 t ht
  exact (uAiry_sub_small hΔ0 h1 h2 h3 h4 t ht).trans_lt h5

/-- Two-way equivalence of `uAiry` convergence between the rebased parameter `c_n - 12 r_min` and
the original parameter `c_n` (derived directly from `mix_uAiry_sub_eventually_lt`). -/
lemma mix_uAiry_rebase_tendsto_iff (M : MixtureData) {c t : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) (z : ℝ) :
    Tendsto (fun n => uAiry (c n - 12 * M.rmin) (t n)) atTop (𝓝 z) ↔
      Tendsto (fun n => uAiry (c n) (t n)) atTop (𝓝 z) := by
  constructor
  · intro h
    have hdiff : Tendsto (fun n => uAiry (c n) (t n) - uAiry (c n - 12 * M.rmin) (t n))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h.eventually (Metric.ball_mem_nhds z zero_lt_one),
        mix_uAiry_sub_eventually_lt M hc (B := |z| + 1) (by positivity) hε] with n hb hsub
      rw [Real.dist_eq] at hb ⊢
      rw [sub_zero]
      have huB : |uAiry (c n - 12 * M.rmin) (t n)| ≤ |z| + 1 := by
        have h1 := abs_add_le (uAiry (c n - 12 * M.rmin) (t n) - z) z
        rw [sub_add_cancel] at h1; linarith
      exact hsub (t n) (Or.inr huB)
    simpa using h.add hdiff
  · intro h
    have hdiff : Tendsto (fun n => uAiry (c n) (t n) - uAiry (c n - 12 * M.rmin) (t n))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h.eventually (Metric.ball_mem_nhds z zero_lt_one),
        mix_uAiry_sub_eventually_lt M hc (B := |z| + 1) (by positivity) hε] with n hb hsub
      rw [Real.dist_eq] at hb ⊢
      rw [sub_zero]
      have huB : |uAiry (c n) (t n)| ≤ |z| + 1 := by
        have h1 := abs_add_le (uAiry (c n) (t n) - z) z
        rw [sub_add_cancel] at h1; linarith
      exact hsub (t n) (Or.inl huB)
    simpa using h.sub hdiff

/-- `uAiry (c n) (t n) → L` implies `chartUT (c n) (t n) → L`. -/
lemma mix_chartUT_tendsto_of_uAiry {c t : ℕ → ℝ} (hc : Tendsto c atTop atTop) {L : ℝ}
    (hu : Tendsto (fun n => uAiry (c n) (t n)) atTop (𝓝 L)) :
    Tendsto (fun n => chartUT (c n) (t n)) atTop (𝓝 L) := by
  have ht_pos := eventually_pos_of_uAiry_tendsto hc hu
  obtain ⟨CB, cB, _, _, hCB⟩ := chartUT_sub_uAiry_err (show 0 ≤ |L| + 1 by positivity)
  have hev : ∀ᶠ n in atTop,
      |uAiry (c n) (t n) - chartUT (c n) (t n)| ≤ CB * (c n) ^ (-(2 / 3 : ℝ)) := by
    filter_upwards [hc.eventually_ge_atTop cB, ht_pos,
      hu.eventually (Metric.ball_mem_nhds L zero_lt_one)] with n hcn htn hball
    rw [Real.dist_eq] at hball
    have huM : |uAiry (c n) (t n)| ≤ |L| + 1 := by
      have h1 := abs_add_le (uAiry (c n) (t n) - L) L
      rw [sub_add_cancel] at h1
      linarith
    exact (hCB hcn htn huM).2.2
  have h0 : Tendsto (fun n => CB * (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc).const_mul CB
  have hdiff : Tendsto (fun n => uAiry (c n) (t n) - chartUT (c n) (t n)) atTop (𝓝 0) :=
    squeeze_zero_norm' (hev.mono fun _ h => by rwa [Real.norm_eq_abs]) h0
  simpa using hu.sub hdiff

/-- Equivalence of `c^{1/3}`-scaled threshold asymptotics between the rebased parameter
`c_n - 12 r_min` and the original parameter `c_n`. -/
lemma mix_rebase_position_tendsto_iff (M : MixtureData) {c T : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) (L : ℝ) :
    Tendsto (fun n => (T n - xiBar * (c n - 12 * M.rmin)) / (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3))
        atTop (𝓝 L) ↔
      Tendsto (fun n => (T n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 L) := by
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hc13 : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have hc'13 : Tendsto (fun n => (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc'
  have hrat := mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 3)
  constructor
  · intro h
    have hshift : Tendsto (fun n => (12 * xiBar * M.rmin) / (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hc'13
    have h1 := (h.sub hshift).mul hrat
    rw [sub_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n h0 h0'
    have hp : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h0 _
    have hp' : 0 < (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h0' _
    rw [Real.div_rpow h0'.le h0.le]
    field_simp [hp.ne', hp'.ne']
    ring
  · intro h
    have hshift : Tendsto (fun n => (12 * xiBar * M.rmin) / (c n) ^ ((1 : ℝ) / 3))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hc13
    have hrat_inv : Tendsto (fun n => (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 3))⁻¹)
        atTop (𝓝 1) := by simpa using hrat.inv₀ one_ne_zero
    have h1 := (h.add hshift).mul hrat_inv
    rw [add_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n h0 h0'
    have hp : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h0 _
    have hp' : 0 < (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h0' _
    rw [Real.div_rpow h0'.le h0.le, inv_div]
    field_simp [hp.ne', hp'.ne']
    ring

/-- Gap-defect `o(c_n^{1/3})` transports to `o((c_n - 12 r_min)^{1/3})`. -/
lemma mix_eta_littleO_rebase (M : MixtureData) {c η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0)) :
    Tendsto (fun n => η n / (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hrat_inv : Tendsto (fun n => (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 3))⁻¹)
      atTop (𝓝 1) := by
    simpa using (mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 3)).inv₀ one_ne_zero
  have h := hη.mul hrat_inv
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n h0 h0'
  have hp : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h0 _
  have hp' : 0 < (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h0' _
  rw [Real.div_rpow h0'.le h0.le, inv_div]
  field_simp [hp.ne', hp'.ne']

end FormalResearch.ModularBootstrap.Mixtures
