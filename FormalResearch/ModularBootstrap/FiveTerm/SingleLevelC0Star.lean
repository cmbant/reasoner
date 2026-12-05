module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuO1GW
public import FormalResearch.ModularBootstrap.Duality.Primal.OneLevelMass

/-!
# `sr:single-level` and `dsl:d1-asym` with the exact offset `b = c_0^*(w,Q)` (wiring of FIVE-W `ctu:main`)

Sources: `CFT/modular_bootstrap/paper/spectral_rigidity.tex` (`sr:single-level`, `sr:ed1-asym`) and
`dual_spectrum_limit.tex` (`dsl:one-level-clusters`, `dsl:near-opt-mass`, `dsl:d1-asym`).

At `(H_w)` the paper writes the offset in the first-atom asymptotic as `b_n = c_0^*(w,Q)`, using `ctu:main`. The Lean
statements `one_level_clusters` and `one_level_near_opt_mass` (`Duality/Primal`) carry the explicit offset
`T_V(c_n) - T_*(c_n)`. The unconditional two-sided `ctu:O1` (`CtuO1GW.ctu_O1_gw`, a corollary of
`UpperGWUncond.ctu_main_gw_uncond`) identifies it:

* `T_V_sub_TStar_tendsto`: `T_V(c) - T_*(c) → c_0^*(w,Q)` (indeed with error `O(c^{-1/3})`);
* `one_level_d1_asym_c0`: the first atom `d_1 = ν({T_V})` of every attaining crossing measure obeys `sr:ed1-asym`
  with `b = c_0^*(w,Q)`, uniformly over attaining measures;
* `one_level_near_opt_mass_c0`: the raw first-cluster mass of exponentially near-optimal crossing measures obeys
  `sr:ed1-asym` with `b = c_0^*(w,Q)` (`sr:single-level` (b)).

Class: proved. The mixture and dominated forms keep `b = T_mix - T_*` as in the paper, so nothing changes there.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.FiveTerm.SingleLevelC0Star

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.Special FormalResearch.SignUncertainty

/-- **`T_V - T_* → c_0^*` at every `FixedWeightProblem`** (`ctu:O1` second display, from `ctu:main`):
`T_V(c) - T_*(c) - c_0^*(w,Q) = O(c^{-1/3})`, in particular the limit. -/
theorem T_V_sub_TStar_tendsto (prob : FixedWeightProblem) :
    Tendsto (fun c : ℝ => prob.T_V c - TStar c) atTop (𝓝 (Mixtures.c0StarOf prob.w prob.hw prob)) := by
  obtain ⟨c₀, C, -, h⟩ := CtuO1GW.ctu_O1_gw.{0} prob
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (a := fun c : ℝ => C * c ^ (-(1 / 3) : ℝ)) ?_
  · filter_upwards [eventually_ge_atTop c₀] with c hc
    have h2 := (h c hc).2.1
    have e : prob.T_V c - TStar c - Mixtures.c0StarOf prob.w prob.hw prob =
        prob.Delta_best c - c / lambdaV - Aopt * c ^ (1 / 3 : ℝ) - Mixtures.c0StarOf prob.w prob.hw prob := by
      have := TStar_add_div_twelve c
      have hD : prob.Delta_best c = c / 12 + prob.T_V c := rfl
      linarith only [this, hD]
    rw [Real.norm_eq_abs, e]
    exact h2
  · simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).const_mul C

/-- The offset `b_n` may be replaced by its limit inside the exponential of `sr:ed1-asym`. -/
lemma ratio_swap (x A S q b c₀ : ℝ) :
    x / (A * Real.exp (S + q * c₀)) = x / (A * Real.exp (S + q * b)) * Real.exp (q * (b - c₀)) := by
  have h : Real.exp (S + q * b) = Real.exp (S + q * c₀) * Real.exp (q * (b - c₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h]
  by_cases hA : A = 0
  · simp [hA]
  have h1 := Real.exp_pos (S + q * c₀)
  have h2 := Real.exp_pos (q * (b - c₀))
  field_simp

/-- The factor `exp(q (b_n - c_0^*)) → 1` along `c_n → ∞`. -/
lemma offset_factor_tendsto (prob : FixedWeightProblem) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) (q : ℝ) :
    Tendsto (fun n => Real.exp (q * (prob.T_V (c n) - TStar (c n) - Mixtures.c0StarOf prob.w prob.hw prob)))
      atTop (𝓝 1) := by
  have h := ((T_V_sub_TStar_tendsto prob).comp hc).sub_const (Mixtures.c0StarOf prob.w prob.hw prob)
  have h0 : Tendsto (fun n => q * (prob.T_V (c n) - TStar (c n) - Mixtures.c0StarOf prob.w prob.hw prob))
      atTop (𝓝 0) := by simpa [Function.comp] using h.const_mul q
  have h3 := (Real.continuous_exp.tendsto 0).comp h0
  rw [Real.exp_zero] at h3
  exact h3

/-- **First atom of an attaining measure, with `b = c_0^*(w,Q)`** (`sr:single-level` (a), `sr:ed1-asym`;
`dsl:one-level-clusters` (b), `dsl:d1-asym`). For every `prob : FixedWeightProblem` and `c_n → ∞`, uniformly over the
attaining crossing measures `ν` at `c_n/12` (those with `ν((T_V,∞)ᶜ) = 0`), the first atomic weight
`d_1 = ν({T_V(c_n)})` satisfies
`d_1 ~ amp · Ai'(a_1)^{-2} · c_n^{-1/6} · exp[(2/3) arsinh(1) c_n + (2π|a_1|/(3β)) c_n^{1/3} + (π/ξ_*) c_0^*(w,Q)]`
with `amp = 2 √ξ_* (2ξ_*)^{w-1} Q(e^{-4πξ_*}) / (√3 β)`. -/
theorem one_level_d1_asym_c0 (prob : FixedWeightProblem) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    let amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (prob.w - 1) *
      prob.nullPoly (Real.exp (-4 * Real.pi * xiStar)) / (Real.sqrt 3 * betaTip)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ meas : AdmissibleCrossingMeasure prob (c n / 12),
        meas.ν (Ici (prob.T_V (c n)))ᶜ = 0 →
        |(meas.ν {prob.T_V (c n)}).toReal /
            (amp * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
              Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
                (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
                (Real.pi / xiStar) * Mixtures.c0StarOf prob.w prob.hw prob)) - 1| ≤ ε := by
  intro amp ε hε
  have h21 : airyNode 1 < airyNode 0 := airyNode_strictAnti zero_lt_one
  have ha1 : airyZero 1 < 0 := airyZero_neg 1
  have ha2 : airyZero 2 < 0 := airyZero_neg 2
  have hR1 : |airyZero 1| < (|airyZero 1| + |airyZero 2|) / 2 := by
    have : airyZero 2 < airyZero 1 := h21
    rw [abs_of_neg ha1, abs_of_neg ha2] at *
    linarith
  have hR2 : (|airyZero 1| + |airyZero 2|) / 2 < |airyZero (1 + 1)| := by
    have : airyZero 2 < airyZero 1 := h21
    rw [abs_of_neg ha1, abs_of_neg ha2]
    linarith
  obtain ⟨tS, -, -, h3, -, -, -, -, hlast⟩ :=
    one_level_clusters prob 1 le_rfl hR1 hR2 hc
  obtain ⟨-, hε'⟩ := hlast
  have he := offset_factor_tendsto prob hc (Real.pi / xiStar)
  have hδ : (0 : ℝ) < min (ε / 2) 1 := lt_min (by linarith) one_pos
  filter_upwards [hε' (ε / 4) (by linarith), h3, he.eventually (Metric.ball_mem_nhds 1 hδ)]
    with n hn h3n hen meas hmeas
  have hT : tS ⟨0, Nat.one_pos⟩ n = prob.T_V (c n) := h3n.2.1
  have hn' := hn meas hmeas
  simp only [hT] at hn'
  set b := prob.T_V (c n) - TStar (c n) with hb
  set S := (2 / 3 : ℝ) * Real.arsinh 1 * c n +
    (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) with hS
  set A := amp * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) with hA
  set x := (meas.ν {prob.T_V (c n)}).toReal with hx
  set c0 := Mixtures.c0StarOf prob.w prob.hw prob with hc0
  set q := Real.pi / xiStar with hq
  set r := x / (A * Real.exp (S + q * b)) with hr
  set e := Real.exp (q * (b - c0)) with he'
  have hsw := ratio_swap x A S q b c0
  rw [← hr, ← he'] at hsw
  rw [hsw]
  rw [Real.dist_eq, abs_lt] at hen
  have hmin1 := min_le_left (ε / 2) 1
  have hmin2 := min_le_right (ε / 2) 1
  have habs : |e| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [hen.1, hen.2]
  have h1 : |r * e - 1| ≤ |r - 1| * |e| + |e - 1| := by
    have : r * e - 1 = (r - 1) * e + (e - 1) := by ring
    rw [this]
    calc |(r - 1) * e + (e - 1)| ≤ |(r - 1) * e| + |e - 1| := abs_add_le _ _
      _ = |r - 1| * |e| + |e - 1| := by rw [abs_mul]
  have h2 : |r - 1| * |e| ≤ ε / 4 * 2 :=
    mul_le_mul hn' habs (abs_nonneg _) (by linarith)
  have h3' : |e - 1| ≤ ε / 2 := by
    rw [abs_le]; constructor <;> linarith [hen.1, hen.2]
  linarith only [h1, h2, h3']

/-- **Raw first-cluster mass of exponentially near-optimal measures, with `b = c_0^*(w,Q)`**
(`sr:single-level` (b), `sr:ed1-asym`; `dsl:near-opt-mass`, `dsl:d1-asym`). For every `prob : FixedWeightProblem`,
`r ∈ (0, |a_1 - a_2|)`, `γ > 2π r/(3β)`, `c_n → ∞`, `0 ≤ η_n ≤ exp(-γ c_n^{1/3})` and crossing measures `ν_n`
supported on `[T_V(c_n) - η_n, ∞)`, the raw mass `ν_n({|u_{c_n}(t) - a_1| < r})` is asymptotic to
`amp · Ai'(a_1)^{-2} · c_n^{-1/6} · exp[(2/3) arsinh(1) c_n + (2π|a_1|/(3β)) c_n^{1/3} + (π/ξ_*) c_0^*(w,Q)]`. -/
theorem one_level_near_opt_mass_c0 (prob : FixedWeightProblem) {r γ : ℝ}
    (hr_pos : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη_bd : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν_seq : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (prob.T_V (c n) - η n))ᶜ = 0) :
    let amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (prob.w - 1) *
      prob.nullPoly (Real.exp (-4 * Real.pi * xiStar)) / (Real.sqrt 3 * betaTip)
    Tendsto (fun n => (ν_seq n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
        (amp * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
          Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
            (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
            (Real.pi / xiStar) * Mixtures.c0StarOf prob.w prob.hw prob)))
      atTop (𝓝 1) := by
  intro amp
  have h := (one_level_near_opt_mass prob hr_pos hr_sep hγ hc hη_bd ν_seq hν).2
  have he := offset_factor_tendsto prob hc (Real.pi / xiStar)
  have h' := h.mul he
  rw [one_mul] at h'
  refine h'.congr fun n => ?_
  exact (ratio_swap _ _ _ _ _ _).symm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.SingleLevelC0Star.T_V_sub_TStar_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms T_V_sub_TStar_tendsto

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.SingleLevelC0Star.one_level_d1_asym_c0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_level_d1_asym_c0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.SingleLevelC0Star.one_level_near_opt_mass_c0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_level_near_opt_mass_c0

end FormalResearch.ModularBootstrap.FiveTerm.SingleLevelC0Star
