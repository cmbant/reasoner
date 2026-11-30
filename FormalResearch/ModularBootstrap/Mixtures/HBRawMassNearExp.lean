module

public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassNearTerminal
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassNear
public import FormalResearch.ModularBootstrap.Upper.Rigidity.SpectrumCorollary
public import FormalResearch.ModularBootstrap.Upper.Rigidity.CrossingDictionary

/-!
# Exponential rate for the near-raw masses (`dsl:hb-near-raw`, `exp(-γ n^{1/3})` corollary)

Paper: `dual_spectrum_limit.tex`, `dsl:hb-near-raw` and its last sentence: `η_n ≤ exp(-γ n^{1/3})` with
`γ > 2π r/(3β)` suffices in both the terminal and the double-node case.

Route: on the fixed window `W = {t > 0 : |u_n(t) - z| < r}` with a node-approximating point `T_n`
(`u_n(T_n) → z`), the chart identity `position_identity` gives `D_n / n^{1/3} → c_* r`
(`nearD_div_tendsto`) and `q_n → π/ξ_*` (`nearQ_tendsto`), with `c_* = 2ξ_*/(3β)`. Hence
`q_n D_n ≤ (2π r/(3β) + δ) n^{1/3}` and `D_n ≥ 1` eventually, and the exponential criterion holds.
Headlines: `gt_hb_near_raw_terminal_exp_src`, `gt_hb_near_raw_double_exp_src` (common source).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ArgPrinciple

/-- **Chart difference.** For `t, T ≥ 0`, `(t - T)/c^{1/3} = -c_* (u(t) - u(T)) + ε (u(t)-u(T))(u(t)+u(T))/(3β²)`. -/
lemma chart_ratio_diff {c t T : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hT : 0 ≤ T) :
    (t - T) / c ^ ((1 : ℝ) / 3) = -cStar * (uAiry c t - uAiry c T) +
      epsAiry c * ((uAiry c t - uAiry c T) * (uAiry c t + uAiry c T)) / (3 * betaTip ^ 2) := by
  have hcp : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc _
  have h1 := position_identity hc ht
  have h2 := position_identity hc hT
  have h3 : t - T = c ^ ((1 : ℝ) / 3) * ((-cStar * uAiry c t + epsAiry c * uAiry c t ^ 2 / (3 * betaTip ^ 2)) -
      (-cStar * uAiry c T + epsAiry c * uAiry c T ^ 2 / (3 * betaTip ^ 2))) := by
    have e : t - T = (t - xiBar * c) - (T - xiBar * c) := by ring
    rw [e, h1, h2]
    ring
  rw [h3, mul_div_cancel_left₀ _ hcp.ne']
  ring

/-- **Chart error.** If `|u(t) + u(T)| ≤ M`, then `|(t - T)/c^{1/3} + c_*(u(t) - u(T))| ≤ ε |u(t) - u(T)| M/(3β²)`. -/
lemma chart_ratio_abs_le {c t T M : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hS : |uAiry c t + uAiry c T| ≤ M) :
    |(t - T) / c ^ ((1 : ℝ) / 3) + cStar * (uAiry c t - uAiry c T)| ≤
      epsAiry c * |uAiry c t - uAiry c T| * M / (3 * betaTip ^ 2) := by
  have he : (t - T) / c ^ ((1 : ℝ) / 3) + cStar * (uAiry c t - uAiry c T) =
      epsAiry c * ((uAiry c t - uAiry c T) * (uAiry c t + uAiry c T)) / (3 * betaTip ^ 2) := by
    rw [chart_ratio_diff hc ht hT]; ring
  rw [he, abs_div, abs_mul, abs_mul, abs_of_pos (epsAiry_pos hc),
    abs_of_pos (mul_pos (by norm_num) (pow_pos betaTip_pos 2))]
  have hpos : 0 ≤ epsAiry c * |uAiry c t - uAiry c T| :=
    mul_nonneg (epsAiry_pos hc).le (abs_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hS hpos
  have h2 : epsAiry c * |uAiry c t - uAiry c T| * |uAiry c t + uAiry c T| ≤
      epsAiry c * |uAiry c t - uAiry c T| * M := hmul
  exact div_le_div_of_nonneg_right (by linarith [h2, mul_assoc (epsAiry c) |uAiry c t - uAiry c T| |uAiry c t + uAiry c T|]) (mul_pos (by norm_num) (pow_pos betaTip_pos 2)).le

/-- The point of the Airy window with prescribed Airy coordinate, for `c > 0` and `u` with
`u ε/β < ξ_*`: `t = (c/3)(ξ_* - u ε/β)²` has `u(t) = u`. -/
lemma exists_pos_uAiry_eq {c u : ℝ} (hc : 0 < c) (hpos : 0 < xiStar - u * slopeAiry c) :
    0 < c / 3 * (xiStar - u * slopeAiry c) ^ 2 ∧ uAiry c (c / 3 * (xiStar - u * slopeAiry c) ^ 2) = u := by
  set t := c / 3 * (xiStar - u * slopeAiry c) ^ 2 with ht
  have ht_pos : 0 < t := mul_pos (div_pos hc (by norm_num)) (pow_pos hpos 2)
  have hsq : √(3 * t / c) = xiStar - u * slopeAiry c := by
    rw [ht, show 3 * (c / 3 * (xiStar - u * slopeAiry c) ^ 2) / c = (xiStar - u * slopeAiry c) ^ 2 by
      field_simp]
    exact Real.sqrt_sq hpos.le
  have hx := xi_sub_uAiry_mul_slope hc t
  rw [hsq] at hx
  have hs : 0 < slopeAiry c := div_pos (epsAiry_pos hc) betaTip_pos
  refine ⟨ht_pos, ?_⟩
  have : uAiry c t * slopeAiry c = u * slopeAiry c := by linarith
  exact mul_right_cancel₀ hs.ne' this

/-- The error term of the chart comparison on the window of radius `r`, for a point at Airy distance `δ`. -/
noncomputable def nearErr (c z r δ : ℝ) : ℝ :=
  epsAiry c * (r + δ) * (2 * |z| + 2 * r + 2) / (3 * betaTip ^ 2)

lemma nearErr_nonneg {c z r δ : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (hδ : 0 ≤ δ) :
    0 ≤ nearErr c z r δ := by
  unfold nearErr
  have h1 := epsAiry_pos hc
  have h2 : 0 ≤ 2 * |z| + 2 * r + 2 := by linarith [abs_nonneg z]
  exact div_nonneg (mul_nonneg (mul_nonneg h1.le (by linarith)) h2) (by positivity)

/-- Chart comparison for two points of the window: `|(t - T)/c^{1/3} + c_*(u(t) - u(T))|` is at most the
error term, when `|u(t) - z| ≤ r` and `|u(T) - z| ≤ δ ≤ 1`. -/
lemma chart_err_bound {c z r δ t T : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hT : 0 ≤ T) (hr : 0 ≤ r)
    (hδ1 : δ ≤ 1) (hut : |uAiry c t - z| ≤ r) (huT : |uAiry c T - z| ≤ δ) :
    |(t - T) / c ^ ((1 : ℝ) / 3) + cStar * (uAiry c t - uAiry c T)| ≤ nearErr c z r δ := by
  have hut' : |uAiry c t| ≤ |z| + r := by
    have := abs_add_le (uAiry c t - z) z
    rw [sub_add_cancel] at this
    linarith
  have huT' : |uAiry c T| ≤ |z| + 1 := by
    have := abs_add_le (uAiry c T - z) z
    rw [sub_add_cancel] at this
    linarith
  have hS : |uAiry c t + uAiry c T| ≤ 2 * |z| + 2 * r + 2 := by
    have := abs_add_le (uAiry c t) (uAiry c T)
    linarith
  have hΔ : |uAiry c t - uAiry c T| ≤ r + δ := by
    have h := abs_sub_le (uAiry c t) z (uAiry c T)
    rw [abs_sub_comm z] at h
    linarith
  have hkey := chart_ratio_abs_le hc ht hT hS
  have hε : 0 ≤ epsAiry c := (epsAiry_pos hc).le
  have hM : 0 ≤ 2 * |z| + 2 * r + 2 := by linarith [abs_nonneg z]
  have hden : (0 : ℝ) ≤ 3 * betaTip ^ 2 := by positivity
  refine hkey.trans ?_
  unfold nearErr
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hε) hM) hden

/-- Splitting `|w|` along a multiple of an absolute difference. -/
lemma abs_le_abs_add_mul (w a b : ℝ) (hb : 0 ≤ b) : |w| ≤ |w + b * a| + b * |a| := by
  have h := abs_add_le (w + b * a) (-(b * a))
  have e : w + b * a + -(b * a) = w := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg hb] at h
  exact h

/-- Splitting `b |a|` along `w`. -/
lemma mul_abs_le_abs_add_abs (w a b : ℝ) (hb : 0 ≤ b) : b * |a| ≤ |w + b * a| + |w| := by
  have h := abs_add_le (w + b * a) (-w)
  have e : w + b * a + -w = b * a := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg hb] at h
  exact h

/-- A node-approximating sequence eventually lies in the fixed window. -/
lemma eventually_mem_shrinkW_of_uAiry {c T : ℕ → ℝ} {z r : ℝ} (hc : Tendsto c atTop atTop) (hr : 0 < r)
    (hT : Tendsto (fun n => uAiry (c n) (T n)) atTop (𝓝 z)) :
    ∀ᶠ n in atTop, T n ∈ shrinkW (c n) z r := by
  have hpos := eventually_pos_of_uAiry_tendsto hc hT
  have hball := hT.eventually (Metric.ball_mem_nhds z hr)
  filter_upwards [hpos, hball] with n hp hb
  rw [Real.dist_eq] at hb
  have h := abs_sub_lt_iff.mp hb
  exact ⟨hp, by linarith [h.1], by linarith [h.2]⟩

/-- **Window diameter.** For `T_n` with `u_n(T_n) → z`, `D_{k,n}/n^{1/3} → c_* r`, where
`D_{k,n} = sup{|t - T_n| : t > 0, |u_n(t) - z| < r}` (`nearD`). -/
lemma nearD_div_tendsto {c T : ℕ → ℝ} {z r : ℝ} (hc : Tendsto c atTop atTop) (hr : 0 < r)
    (hT : Tendsto (fun n => uAiry (c n) (T n)) atTop (𝓝 z)) :
    Tendsto (fun n => nearD (c n) z r (T n) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 (cStar * r)) := by
  have hδ : Tendsto (fun n => |uAiry (c n) (T n) - z|) atTop (𝓝 0) := by
    have h := (continuous_abs.tendsto (z - z)).comp (hT.sub_const z)
    simpa [Function.comp_def] using h
  have hθ : Tendsto (fun n => (c n) ^ (-((1 : ℝ) / 3))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have hε : Tendsto (fun n => epsAiry (c n)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc
  have hrc : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) := tendsto_const_nhds
  have hE : Tendsto (fun n => nearErr (c n) z r |uAiry (c n) (T n) - z|) atTop (𝓝 0) := by
    have h := ((hε.mul (hrc.add hδ)).mul_const (2 * |z| + 2 * r + 2)).div_const
      (3 * betaTip ^ 2)
    simpa [nearErr] using h
  obtain ⟨c₁, hc₁, hfacts⟩ := shrinkW_sup_facts z r hr.le
  have hcpos : ∀ᶠ n in atTop, c₁ ≤ c n := hc.eventually_ge_atTop c₁
  have hmem : ∀ᶠ n in atTop, T n ∈ shrinkW (c n) z r := eventually_mem_shrinkW_of_uAiry hc hr hT
  have hpos : ∀ᶠ n in atTop, 0 < T n := eventually_pos_of_uAiry_tendsto hc hT
  have hδ1 : ∀ᶠ n in atTop, |uAiry (c n) (T n) - z| < min 1 r :=
    hδ.eventually (gt_mem_nhds (lt_min one_pos hr))
  have hθ_r : ∀ᶠ n in atTop, (c n) ^ (-((1 : ℝ) / 3)) < r := hθ.eventually (gt_mem_nhds hr)
  have hslope : Tendsto (fun n => (|z| + r) * slopeAiry (c n)) atTop (𝓝 0) := by
    have h := (hε.div_const betaTip).const_mul (|z| + r)
    simpa [slopeAiry] using h
  have hslope_lt : ∀ᶠ n in atTop, (|z| + r) * slopeAiry (c n) < xiStar :=
    hslope.eventually (gt_mem_nhds xiStar_pos)
  -- upper bound
  have hup : ∀ᶠ n in atTop, nearD (c n) z r (T n) / (c n) ^ ((1 : ℝ) / 3) ≤
      cStar * (r + |uAiry (c n) (T n) - z|) + nearErr (c n) z r |uAiry (c n) (T n) - z| := by
    filter_upwards [hc.eventually_gt_atTop 0, hcpos, hmem, hδ1, hpos] with n hcn hcn₁ hTn hδn hTp
    have hx : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hcn _
    have hδ0 : 0 ≤ |uAiry (c n) (T n) - z| := abs_nonneg _
    have hδ1' : |uAiry (c n) (T n) - z| ≤ 1 := (hδn.trans_le (min_le_left _ _)).le
    have hub : nearD (c n) z r (T n) ≤
        (c n) ^ ((1 : ℝ) / 3) * (cStar * (r + |uAiry (c n) (T n) - z|) +
          nearErr (c n) z r |uAiry (c n) (T n) - z|) := by
      unfold nearD
      apply Real.sSup_le
      · rintro _ ⟨t, ht, rfl⟩
        dsimp only
        have hut : |uAiry (c n) t - z| ≤ r := by
          have h1 := ht.2.1
          have h2 := ht.2.2
          exact (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩).le
        have hw := chart_err_bound hcn ht.1.le hTp.le hr.le hδ1' hut le_rfl
        have hΔ : |uAiry (c n) t - uAiry (c n) (T n)| ≤ r + |uAiry (c n) (T n) - z| := by
          have h := abs_sub_le (uAiry (c n) t) z (uAiry (c n) (T n))
          rw [abs_sub_comm z] at h
          linarith
        have hsplit := abs_le_abs_add_mul ((t - T n) / (c n) ^ ((1 : ℝ) / 3))
          (uAiry (c n) t - uAiry (c n) (T n)) cStar cStar_pos.le
        have hTx : |t - T n| = (c n) ^ ((1 : ℝ) / 3) * |(t - T n) / (c n) ^ ((1 : ℝ) / 3)| := by
          rw [abs_div, abs_of_pos hx]; field_simp
        rw [hTx]
        refine mul_le_mul_of_nonneg_left ?_ hx.le
        have h2 := mul_le_mul_of_nonneg_left hΔ cStar_pos.le
        linarith
      · have hnn := nearErr_nonneg (z := z) hcn hr.le hδ0
        exact mul_nonneg hx.le (add_nonneg (mul_nonneg cStar_pos.le (by linarith)) hnn)
    rw [div_le_iff₀ hx]
    linarith [hub]
  -- lower bound
  have hlo : ∀ᶠ n in atTop, cStar * (r - (c n) ^ (-((1 : ℝ) / 3)) - |uAiry (c n) (T n) - z|) -
      nearErr (c n) z r |uAiry (c n) (T n) - z| ≤ nearD (c n) z r (T n) / (c n) ^ ((1 : ℝ) / 3) := by
    filter_upwards [hc.eventually_gt_atTop 0, hcpos, hmem, hδ1, hθ_r, hslope_lt, hpos]
      with n hcn hcn₁ hTn hδn hθn hsl hTp
    have hx : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hcn _
    have hθp : 0 < (c n) ^ (-((1 : ℝ) / 3)) := Real.rpow_pos_of_pos hcn _
    have hδ0 : 0 ≤ |uAiry (c n) (T n) - z| := abs_nonneg _
    have hδ1' : |uAiry (c n) (T n) - z| ≤ 1 := (hδn.trans_le (min_le_left _ _)).le
    have hslope_nn : 0 ≤ slopeAiry (c n) := div_nonneg (epsAiry_pos hcn).le betaTip_pos.le
    -- the point `upo = z + (r - θ)` of the window and its preimage `tpo`
    have hupoz : |(z + (r - (c n) ^ (-((1 : ℝ) / 3)))) - z| = r - (c n) ^ (-((1 : ℝ) / 3)) := by
      rw [show z + (r - (c n) ^ (-((1 : ℝ) / 3))) - z = r - (c n) ^ (-((1 : ℝ) / 3)) by ring]
      exact abs_of_pos (by linarith)
    have hupole : z + (r - (c n) ^ (-((1 : ℝ) / 3))) ≤ |z| + r := by
      have := le_abs_self z
      linarith
    have hpospo : 0 < xiStar - (z + (r - (c n) ^ (-((1 : ℝ) / 3)))) * slopeAiry (c n) := by
      have := mul_le_mul_of_nonneg_right hupole hslope_nn
      linarith
    obtain ⟨htp, hupoeq⟩ := exists_pos_uAiry_eq hcn hpospo
    have htpoW : c n / 3 * (xiStar - (z + (r - (c n) ^ (-((1 : ℝ) / 3)))) * slopeAiry (c n)) ^ 2 ∈
        shrinkW (c n) z r := by
      refine ⟨htp, ?_⟩
      rw [hupoeq]
      constructor <;> linarith
    have hfl := (hfacts hcn₁ hTn).2.2.1 _ htpoW
    have hutpo : |uAiry (c n) (c n / 3 * (xiStar - (z + (r - (c n) ^ (-((1 : ℝ) / 3)))) * slopeAiry (c n)) ^ 2)
        - z| ≤ r := by
      rw [hupoeq, show z + (r - (c n) ^ (-((1 : ℝ) / 3))) - z = r - (c n) ^ (-((1 : ℝ) / 3)) by ring,
        abs_of_pos (by linarith)]
      linarith
    have hw := chart_err_bound hcn htp.le hTp.le hr.le hδ1' hutpo le_rfl
    rw [hupoeq] at hw
    set tpo := c n / 3 * (xiStar - (z + (r - (c n) ^ (-((1 : ℝ) / 3)))) * slopeAiry (c n)) ^ 2 with htpodef
    have ha : (r - (c n) ^ (-((1 : ℝ) / 3)) - |uAiry (c n) (T n) - z|) ≤
        |z + (r - (c n) ^ (-((1 : ℝ) / 3))) - uAiry (c n) (T n)| := by
      have h := abs_sub_abs_le_abs_sub (z + (r - (c n) ^ (-((1 : ℝ) / 3))) - z) (uAiry (c n) (T n) - z)
      rw [hupoz] at h
      have e : z + (r - (c n) ^ (-((1 : ℝ) / 3))) - z - (uAiry (c n) (T n) - z) =
          z + (r - (c n) ^ (-((1 : ℝ) / 3))) - uAiry (c n) (T n) := by ring
      rw [e] at h
      linarith
    have hsplit := mul_abs_le_abs_add_abs ((tpo - T n) / (c n) ^ ((1 : ℝ) / 3))
      (z + (r - (c n) ^ (-((1 : ℝ) / 3))) - uAiry (c n) (T n)) cStar cStar_pos.le
    have hwabs : |(tpo - T n) / (c n) ^ ((1 : ℝ) / 3)| = |tpo - T n| / (c n) ^ ((1 : ℝ) / 3) := by
      rw [abs_div, abs_of_pos hx]
    have hfl' : |tpo - T n| / (c n) ^ ((1 : ℝ) / 3) ≤
        nearD (c n) z r (T n) / (c n) ^ ((1 : ℝ) / 3) :=
      div_le_div_of_nonneg_right hfl hx.le
    have hF1 := mul_le_mul_of_nonneg_left ha cStar_pos.le
    linarith [hsplit, hw, hwabs, hfl', hF1]
  have hLo : Tendsto (fun n => cStar * (r - (c n) ^ (-((1 : ℝ) / 3)) - |uAiry (c n) (T n) - z|) -
      nearErr (c n) z r |uAiry (c n) (T n) - z|) atTop (𝓝 (cStar * r)) := by
    have h := (((hrc.sub hθ).sub hδ).const_mul cStar).sub hE
    simpa using h
  have hUp : Tendsto (fun n => cStar * (r + |uAiry (c n) (T n) - z|) +
      nearErr (c n) z r |uAiry (c n) (T n) - z|) atTop (𝓝 (cStar * r)) := by
    have h := ((hrc.add hδ).const_mul cStar).add hE
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hUp hlo hup

/-- `q_{k,n} → π/ξ_*` for the supremum of `π/√(3t/c)` over the window (`nearQ`). -/
lemma nearQ_tendsto {c T : ℕ → ℝ} {z r : ℝ} (hc : Tendsto c atTop atTop) (hr : 0 < r)
    (hT : Tendsto (fun n => uAiry (c n) (T n)) atTop (𝓝 z)) :
    Tendsto (fun n => nearQ (c n) z r) atTop (𝓝 (Real.pi / xiStar)) := by
  have hε : Tendsto (fun n => epsAiry (c n)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc
  have hslope : Tendsto (fun n => slopeAiry (c n)) atTop (𝓝 0) := by
    have h := hε.div_const betaTip
    simpa [slopeAiry] using h
  have hKup : Tendsto (fun n => (|z| + r) * slopeAiry (c n)) atTop (𝓝 0) := by
    simpa using hslope.const_mul (|z| + r)
  obtain ⟨c₁, hc₁, hfacts⟩ := shrinkW_sup_facts z r hr.le
  have hcpos : ∀ᶠ n in atTop, c₁ ≤ c n := hc.eventually_ge_atTop c₁
  have hmem : ∀ᶠ n in atTop, T n ∈ shrinkW (c n) z r := eventually_mem_shrinkW_of_uAiry hc hr hT
  have hKlt : ∀ᶠ n in atTop, (|z| + r) * slopeAiry (c n) < xiStar :=
    hKup.eventually (gt_mem_nhds xiStar_pos)
  -- upper bound: every value of `π/√(3t/c)` on the window is at most `π/(ξ_* - (|z|+r) ε/β)`
  have hup : ∀ᶠ n in atTop, nearQ (c n) z r ≤
      Real.pi / (xiStar - (|z| + r) * slopeAiry (c n)) := by
    filter_upwards [hc.eventually_gt_atTop 0, hKlt] with n hcn hKn
    have hs : 0 ≤ slopeAiry (c n) := div_nonneg (epsAiry_pos hcn).le betaTip_pos.le
    have hpos : 0 < xiStar - (|z| + r) * slopeAiry (c n) := by linarith
    unfold nearQ
    apply Real.sSup_le
    · rintro _ ⟨t, ht, rfl⟩
      dsimp only
      have hut : |uAiry (c n) t| ≤ |z| + r := abs_uAiry_le_of_mem ht
      have hsq := xi_sub_uAiry_mul_slope hcn t
      have hle : (|z| + r) * slopeAiry (c n) ≥ uAiry (c n) t * slopeAiry (c n) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hut) hs
      have hlow : xiStar - (|z| + r) * slopeAiry (c n) ≤ √(3 * t / c n) := by linarith
      exact div_le_div_of_nonneg_left Real.pi_pos.le hpos hlow
    · exact (div_nonneg Real.pi_pos.le hpos.le)
  -- lower bound: the value at the node-approximating point
  have hlow : ∀ᶠ n in atTop, Real.pi / (xiStar - uAiry (c n) (T n) * slopeAiry (c n)) ≤
      nearQ (c n) z r := by
    filter_upwards [hc.eventually_gt_atTop 0, hcpos, hmem] with n hcn hcn₁ hTn
    have hQT := (hfacts hcn₁ hTn).2.2.2.2.2.2
    rw [xi_sub_uAiry_mul_slope hcn (T n)]
    exact hQT
  have hπ : Tendsto (fun _ : ℕ => Real.pi) atTop (𝓝 Real.pi) := tendsto_const_nhds
  have hξ : Tendsto (fun _ : ℕ => xiStar) atTop (𝓝 xiStar) := tendsto_const_nhds
  have hLim_up : Tendsto (fun n => Real.pi / (xiStar - (|z| + r) * slopeAiry (c n))) atTop
      (𝓝 (Real.pi / xiStar)) := by
    have hne : xiStar - 0 ≠ 0 := by rw [sub_zero]; exact xiStar_pos.ne'
    have h := hπ.div (hξ.sub hKup) hne
    rw [sub_zero] at h
    exact h
  have hLim_lo : Tendsto (fun n => Real.pi / (xiStar - uAiry (c n) (T n) * slopeAiry (c n))) atTop
      (𝓝 (Real.pi / xiStar)) := by
    have hTs : Tendsto (fun n => uAiry (c n) (T n) * slopeAiry (c n)) atTop (𝓝 (z * 0)) :=
      hT.mul hslope
    have hne : xiStar - z * 0 ≠ 0 := by rw [mul_zero, sub_zero]; exact xiStar_pos.ne'
    have h := hπ.div (hξ.sub hTs) hne
    rw [mul_zero, sub_zero] at h
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLim_lo hLim_up hlow hup

/-- The product `q_{k,n} D_{k,n}/n^{1/3}` tends to `2π r/(3β)`. -/
lemma nearQ_mul_nearD_div_tendsto {c T : ℕ → ℝ} {z r : ℝ} (hc : Tendsto c atTop atTop) (hr : 0 < r)
    (hT : Tendsto (fun n => uAiry (c n) (T n)) atTop (𝓝 z)) :
    Tendsto (fun n => nearQ (c n) z r * (nearD (c n) z r (T n) / (c n) ^ ((1 : ℝ) / 3)))
      atTop (𝓝 (2 * Real.pi * r / (3 * betaTip))) := by
  have h := (nearQ_tendsto hc hr hT).mul (nearD_div_tendsto hc hr hT)
  have hval : Real.pi / xiStar * (cStar * r) = 2 * Real.pi * r / (3 * betaTip) := by
    have h1 := xiStar_pos.ne'
    have h2 := betaTip_pos.ne'
    unfold cStar
    field_simp
  rw [hval] at h
  exact h

/-- Exponential criterion, window part: eventually `D_{k,n} ≥ 1` and `q_{k,n} D_{k,n} ≤ (A + δ) n^{1/3}`,
where `A = 2π r/(3β)` and `δ = (γ - A)/2 > 0`. -/
lemma exp_window_facts {c T : ℕ → ℝ} {z r γ : ℝ} (hc : Tendsto c atTop atTop) (hr : 0 < r)
    (hT : Tendsto (fun n => uAiry (c n) (T n)) atTop (𝓝 z))
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ) :
    ∀ᶠ n in atTop, 1 ≤ nearD (c n) z r (T n) ∧
      nearQ (c n) z r * nearD (c n) z r (T n) ≤
        (2 * Real.pi * r / (3 * betaTip) + (γ - 2 * Real.pi * r / (3 * betaTip)) / 2) *
          (c n) ^ ((1 : ℝ) / 3) := by
  have hD := nearD_div_tendsto hc hr hT
  have hP := nearQ_mul_nearD_div_tendsto hc hr hT
  have hK : 0 < cStar * r := mul_pos cStar_pos hr
  have hxtop : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have h1 : ∀ᶠ n in atTop, nearQ (c n) z r * (nearD (c n) z r (T n) / (c n) ^ ((1 : ℝ) / 3)) <
      2 * Real.pi * r / (3 * betaTip) + (γ - 2 * Real.pi * r / (3 * betaTip)) / 2 :=
    hP.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ n in atTop, cStar * r / 2 < nearD (c n) z r (T n) / (c n) ^ ((1 : ℝ) / 3) :=
    hD.eventually (lt_mem_nhds (half_lt_self hK))
  have h3 : ∀ᶠ n in atTop, 2 / (cStar * r) ≤ (c n) ^ ((1 : ℝ) / 3) :=
    hxtop.eventually_ge_atTop _
  filter_upwards [h1, h2, h3, hc.eventually_gt_atTop 0] with n h1n h2n h3n hcn
  have hx : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hcn _
  constructor
  · have hmul : cStar * r / 2 * (c n) ^ ((1 : ℝ) / 3) ≤
        nearD (c n) z r (T n) / (c n) ^ ((1 : ℝ) / 3) * (c n) ^ ((1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right h2n.le hx.le
    have hDx : nearD (c n) z r (T n) / (c n) ^ ((1 : ℝ) / 3) * (c n) ^ ((1 : ℝ) / 3) =
        nearD (c n) z r (T n) := div_mul_cancel₀ _ hx.ne'
    have h4 : 2 ≤ (c n) ^ ((1 : ℝ) / 3) * (cStar * r) := (div_le_iff₀ hK).mp h3n
    linarith
  · have hqD : nearQ (c n) z r * nearD (c n) z r (T n) =
        nearQ (c n) z r * (nearD (c n) z r (T n) / (c n) ^ ((1 : ℝ) / 3)) * (c n) ^ ((1 : ℝ) / 3) := by
      rw [mul_assoc, div_mul_cancel₀ _ hx.ne']
    rw [hqD]
    exact mul_le_mul_of_nonneg_right h1n.le hx.le

/-- `y exp(-δ y) → 0` as `y → ∞`, for `δ > 0`. -/
lemma tendsto_mul_exp_neg_scaled {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun y : ℝ => y * Real.exp (-(δ * y))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hδ)).const_mul (1 / δ)
  rw [mul_zero] at h
  refine h.congr (fun y => ?_)
  simp only [Function.comp_apply, pow_one, id]
  field_simp

/-- The exponential step: `η e^q ≤ e^{-δ x}` when `η ≤ e^{-γ x}`, `γ = A + 2δ` and `q ≤ (A + δ) x`. -/
lemma exp_step {η x q γ A δ : ℝ} (hηle : η ≤ Real.exp (-γ * x))
    (hγA : γ = A + 2 * δ) (hqD : q ≤ (A + δ) * x) :
    η * Real.exp q ≤ Real.exp (-(δ * x)) := by
  have h1 : η * Real.exp q ≤ Real.exp (-γ * x) * Real.exp q :=
    mul_le_mul_of_nonneg_right hηle (Real.exp_nonneg _)
  have h3 : -γ * x + q ≤ -(δ * x) := by
    rw [hγA]
    linarith
  calc η * Real.exp q ≤ Real.exp (-γ * x) * Real.exp q := h1
    _ = Real.exp (-γ * x + q) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(δ * x)) := Real.exp_le_exp.mpr h3

/-- Positivity of `A = 2π r/(3β)` and the splitting `γ = A + 2δ`. -/
lemma exp_rate_params {r γ : ℝ} (hr : 0 < r) (hγ : 2 * Real.pi * r / (3 * betaTip) < γ) :
    0 < 2 * Real.pi * r / (3 * betaTip) ∧ ∃ δ : ℝ, 0 < δ ∧ γ = 2 * Real.pi * r / (3 * betaTip) + 2 * δ := by
  have hA : 0 < 2 * Real.pi * r / (3 * betaTip) :=
    div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hr) (mul_pos (by norm_num) betaTip_pos)
  refine ⟨hA, (γ - 2 * Real.pi * r / (3 * betaTip)) / 2, by linarith, by ring⟩

/-- **Terminal rate.** `η_n e^{q_n D_n}/D_n → 0` under `0 ≤ η_n ≤ e^{-γ n^{1/3}}`, `γ > 2π r/(3β)`. -/
lemma exp_rate_terminal {c η T : ℕ → ℝ} {z r γ : ℝ} (hc : Tendsto c atTop atTop) (hr : 0 < r)
    (hT : Tendsto (fun n => uAiry (c n) (T n)) atTop (𝓝 z))
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3))) :
    Tendsto (fun n => η n * Real.exp (nearQ (c n) z r * nearD (c n) z r (T n)) /
      nearD (c n) z r (T n)) atTop (𝓝 0) := by
  obtain ⟨_, δ, hδ, hγA⟩ := exp_rate_params hr hγ
  have hδeq : (γ - 2 * Real.pi * r / (3 * betaTip)) / 2 = δ := by linarith
  have hxtop : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have hfac := exp_window_facts hc hr hT hγ
  rw [hδeq] at hfac
  have hbound : ∀ᶠ n in atTop, 0 ≤ η n * Real.exp (nearQ (c n) z r * nearD (c n) z r (T n)) /
        nearD (c n) z r (T n) ∧
      η n * Real.exp (nearQ (c n) z r * nearD (c n) z r (T n)) / nearD (c n) z r (T n) ≤
        Real.exp (-(δ * (c n) ^ ((1 : ℝ) / 3))) := by
    filter_upwards [hfac, hη] with n hfn hηn
    obtain ⟨hD1, hqD⟩ := hfn
    obtain ⟨hη0, hηle⟩ := hηn
    have hnum : 0 ≤ η n * Real.exp (nearQ (c n) z r * nearD (c n) z r (T n)) :=
      mul_nonneg hη0 (Real.exp_nonneg _)
    refine ⟨div_nonneg hnum (by linarith), ?_⟩
    calc η n * Real.exp (nearQ (c n) z r * nearD (c n) z r (T n)) / nearD (c n) z r (T n)
        ≤ η n * Real.exp (nearQ (c n) z r * nearD (c n) z r (T n)) := div_le_self hnum hD1
      _ ≤ Real.exp (-(δ * (c n) ^ ((1 : ℝ) / 3))) :=
        exp_step hηle hγA hqD
  have hlim : Tendsto (fun n => Real.exp (-(δ * (c n) ^ ((1 : ℝ) / 3)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hxtop.const_mul_atTop hδ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun n h => h.1) (hbound.mono fun n h => h.2)

/-- **Double-node rate.** `n^{1/3} η_n e^{q_n D_n}/D_n^2 → 0` under the exponential criterion. -/
lemma exp_rate_double {c η T : ℕ → ℝ} {z r γ : ℝ} (hc : Tendsto c atTop atTop) (hr : 0 < r)
    (hT : Tendsto (fun n => uAiry (c n) (T n)) atTop (𝓝 z))
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3))) :
    Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) z r * nearD (c n) z r (T n)) /
      (nearD (c n) z r (T n)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨_, δ, hδ, hγA⟩ := exp_rate_params hr hγ
  have hδeq : (γ - 2 * Real.pi * r / (3 * betaTip)) / 2 = δ := by linarith
  have hxtop : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have hfac := exp_window_facts hc hr hT hγ
  rw [hδeq] at hfac
  have hbound : ∀ᶠ n in atTop, 0 ≤ (c n) ^ ((1 : ℝ) / 3) * η n *
        Real.exp (nearQ (c n) z r * nearD (c n) z r (T n)) / (nearD (c n) z r (T n)) ^ 2 ∧
      (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) z r * nearD (c n) z r (T n)) /
          (nearD (c n) z r (T n)) ^ 2 ≤ (c n) ^ ((1 : ℝ) / 3) * Real.exp (-(δ * (c n) ^ ((1 : ℝ) / 3))) := by
    filter_upwards [hfac, hη, hc.eventually_gt_atTop 0] with n hfn hηn hcn
    obtain ⟨hD1, hqD⟩ := hfn
    obtain ⟨hη0, hηle⟩ := hηn
    have hx : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hcn _
    have hnum : 0 ≤ (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) z r * nearD (c n) z r (T n)) :=
      mul_nonneg (mul_nonneg hx.le hη0) (Real.exp_nonneg _)
    have hD2 : 1 ≤ (nearD (c n) z r (T n)) ^ 2 := by nlinarith
    refine ⟨div_nonneg hnum (sq_nonneg _), ?_⟩
    calc (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) z r * nearD (c n) z r (T n)) /
          (nearD (c n) z r (T n)) ^ 2
        ≤ (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) z r * nearD (c n) z r (T n)) :=
          div_le_self hnum hD2
      _ = (c n) ^ ((1 : ℝ) / 3) * (η n * Real.exp (nearQ (c n) z r * nearD (c n) z r (T n))) := by ring
      _ ≤ (c n) ^ ((1 : ℝ) / 3) * Real.exp (-(δ * (c n) ^ ((1 : ℝ) / 3))) :=
          mul_le_mul_of_nonneg_left (exp_step hηle hγA hqD) hx.le
  have hlim : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * Real.exp (-(δ * (c n) ^ ((1 : ℝ) / 3))))
      atTop (𝓝 0) :=
    (tendsto_mul_exp_neg_scaled hδ).comp hxtop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun n h => h.1) (hbound.mono fun n h => h.2)

/-- `n^{1/3} η_n → 0` and `η_n / n^{1/3} → 0` under `0 ≤ η_n ≤ e^{-γ n^{1/3}}`. -/
lemma exp_rate_eta_tendsto {c η : ℕ → ℝ} {γ : ℝ} (hc : Tendsto c atTop atTop) (hγ : 0 < γ)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3))) :
    Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) ∧
      Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n) atTop (𝓝 0) := by
  have hxtop : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have hexp : Tendsto (fun n => Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hxtop.const_mul_atTop hγ)
    simpa [neg_mul, Function.comp_def] using h
  have hscaled : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
      atTop (𝓝 0) := by
    have h := (tendsto_mul_exp_neg_scaled hγ).comp hxtop
    simpa [neg_mul, Function.comp_def] using h
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
    · filter_upwards [hη, hxtop.eventually_ge_atTop 1] with n hn hx1
      exact div_nonneg hn.1 (by linarith)
    · filter_upwards [hη, hxtop.eventually_ge_atTop 1] with n hn hx1
      exact (div_le_self hn.1 hx1).trans hn.2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled ?_ ?_
    · filter_upwards [hη, hxtop.eventually_ge_atTop 0] with n hn hx0
      exact mul_nonneg hx0 hn.1
    · filter_upwards [hη, hxtop.eventually_ge_atTop 0] with n hn hx0
      exact mul_le_mul_of_nonneg_left hn.2 hx0

/-- **`dsl:hb-near-raw`, `exp(-γ n^{1/3})` corollary, terminal node** (common source, every strict
Hermite-Biehler level). Under `0 ≤ η_n ≤ exp(-γ n^{1/3})` with `γ > 2π r/(3β)`, the terminal near-raw limit
`gt_hb_near_raw_terminal_src` holds with no separate rate hypothesis (the criterion is derived from the
window asymptotics `D_{k,n}/n^{1/3} → c_* r` and `q_{k,n} → π/ξ_*`, proved above). Axioms as the source
headline. -/
theorem gt_hb_near_raw_terminal_exp_src (C : CommonSource) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} {γ : ℝ}
    (k : Fin CD.K) (hk : CD.z k = D.tm)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < D.tm - r) (hr_b : D.tm + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
      (2 * Real.pi * C.src.cardyV (c n / 12) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) *
        jAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n))))
      atTop (𝓝 (CD.ω k)) := by
  have hBtend := hbSitesSrc_B_tend D hc hs C
  have hT_u : Tendsto (fun n => uAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))
      atTop (𝓝 (CD.z k)) := by rw [hk]; exact hBtend
  have hγ0 : 0 < γ := lt_trans (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hr_pos)
    (mul_pos (by norm_num) betaTip_pos)) hγ
  have hη_nn : ∀ᶠ n in atTop, 0 ≤ η n := hη.mono fun _ h => h.1
  have hη_o := (exp_rate_eta_tendsto hc hγ0 hη).1
  exact gt_hb_near_raw_terminal_src C D hc hs K hK ha_lo ha_hi hb CD hCD hη_nn hη_o k hk hr_pos hr_a hr_b
    hr_sep ν hν (exp_rate_terminal (T := fun n => constrainedThresholdS C.src (c n) (hbPrescribedSet s n))
      hc hr_pos hT_u hγ hη)

/-- **`dsl:hb-near-raw`, `exp(-γ n^{1/3})` corollary, double node** (`k > m_0`, `z_k ∉ D.S`, common source).
Under `0 ≤ η_n ≤ exp(-γ n^{1/3})` with `γ > 2π r/(3β)`, the double-node near-raw limit
`gt_hb_near_raw_double_src` holds for every position sequence with the double-zero property. -/
theorem gt_hb_near_raw_double_exp_src (C : CommonSource) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η tStar : ℕ → ℝ} {γ : ℝ}
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    (htStar_tend : Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)))
    (htStar_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc C.src (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
      (2 * Real.pi * C.src.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
      atTop (𝓝 (CD.ω k)) := by
  have hγ0 : 0 < γ := lt_trans (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hr_pos)
    (mul_pos (by norm_num) betaTip_pos)) hγ
  have hη_nn : ∀ᶠ n in atTop, 0 ≤ η n := hη.mono fun _ h => h.1
  have hpow := (exp_rate_eta_tendsto hc hγ0 hη).2
  exact gt_hb_near_raw_double_src C D hc hs K hK ha_lo ha_hi hb CD hCD hη_nn hpow k hkS htStar_tend
    htStar_zero hr_pos hr_a hr_b hr_sep ν hν (exp_rate_double hc hr_pos htStar_tend hγ hη)

/-- **`dsl:hb-near-raw`, `exp(-γ n^{1/3})` corollary, terminal node, fixed weight** (`CommonSource.ofProblem`
of the fixed-weight problem; statement of `gt_hb_near_raw_terminal_fixedWeight` with the rate hypothesis replaced
by `0 ≤ η_n ≤ exp(-γ n^{1/3})`, `γ > 2π r/(3β)`). -/
theorem gt_hb_near_raw_terminal_exp_fixedWeight (prob : FixedWeightProblem) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} {γ : ℝ}
    (k : Fin CD.K) (hk : CD.z k = D.tm)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < D.tm - r) (hr_b : D.tm + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
      (2 * Real.pi * prob.cardyV (c n / 12) (constrainedThreshold prob (c n) (hbPrescribedSet s n)) *
        jAiry (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n))))
      atTop (𝓝 (CD.ω k)) := by
  have hγ0 : 0 < γ := lt_trans (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hr_pos)
    (mul_pos (by norm_num) betaTip_pos)) hγ
  have hT_u : Tendsto (fun n => uAiry (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n)))
      atTop (𝓝 (CD.z k)) := by
    rw [hk]
    simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using
      hbSitesSrc_B_tend D hc hs (CommonSource.ofProblem prob)
  have hη_nn : ∀ᶠ n in atTop, 0 ≤ η n := hη.mono fun _ h => h.1
  have hη_o := (exp_rate_eta_tendsto hc hγ0 hη).1
  have hrate := exp_rate_terminal (T := fun n => constrainedThreshold prob (c n) (hbPrescribedSet s n))
    hc hr_pos hT_u hγ hη
  exact gt_hb_near_raw_terminal_fixedWeight prob D hc hs K hK ha_lo ha_hi hb CD hCD hη_nn hη_o k hk hr_pos
    hr_a hr_b hr_sep ν hν hrate

/-- **`dsl:hb-near-raw`, `exp(-γ n^{1/3})` corollary, double node, fixed weight** (`k > m_0`, `z_k ∉ D.S`). -/
theorem gt_hb_near_raw_double_exp_fixedWeight (prob : FixedWeightProblem) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η tStar : ℕ → ℝ} {γ : ℝ}
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    (htStar_tend : Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)))
    (htStar_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsWeakExtremal prob (c n) (hbPrescribedSet s n)
        (constrainedThreshold prob (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTilde prob (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
      (2 * Real.pi * prob.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
      atTop (𝓝 (CD.ω k)) := by
  have hγ0 : 0 < γ := lt_trans (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hr_pos)
    (mul_pos (by norm_num) betaTip_pos)) hγ
  have hη_nn : ∀ᶠ n in atTop, 0 ≤ η n := hη.mono fun _ h => h.1
  have hpow := (exp_rate_eta_tendsto hc hγ0 hη).2
  exact gt_hb_near_raw_double_fixedWeight prob D hc hs K hK ha_lo ha_hi hb CD hCD hη_nn hpow k hkS
    htStar_tend htStar_zero hr_pos hr_a hr_b hr_sep ν hν (exp_rate_double hc hr_pos htStar_tend hγ hη)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_terminal_exp_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_terminal_exp_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_double_exp_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_double_exp_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_terminal_exp_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_terminal_exp_fixedWeight

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_double_exp_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_double_exp_fixedWeight

end FormalResearch.ModularBootstrap.Mixtures
